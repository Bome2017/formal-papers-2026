module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubeyb Gurdogan, Georg Menz, "A Sharp
   Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation",
   arXiv:2609.12271, https://arxiv.org/abs/2609.12271. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12271.FactorModel

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.Projection.FrobeniusSine
import TauCeti.Analysis.InnerProductSpace.Projection.Gap
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.InnerProductSpace.YuWangSamworth.SinTheta
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Global Signal Eigengap, Davis–Kahan Alignment, and Projected SLLN Separation

Order-`p` global signal eigengap, orthogonal tail vanishing of pervasive factor loadings,
Yu–Wang–Samworth Davis–Kahan subspace projection alignment, pervasive projection approximation,
and projected signal separation for rescaled PCA scores under standard Lean axioms, following
Section 3 and Subsection 4.2.4 of Hubeyb Gurdogan and Georg Menz, *A Sharp Signal-to-Noise
Threshold for Quasi-Maximum Likelihood Breakpoint Estimation* (`arXiv:2609.12271`).

## Main declarations

- `dk_projection_spectralNorm_le`
- `globalSignal_eigengap_and_tail`
- `pervasive_projection_tendsto_zero`
- `tendsto_empSecondMoment_sub_approx`
- `prop_projected_slln_factor`, `prop_projected_slln_factor'`

## Source correspondence

`main.tex` (`arXiv:2609.12271`):
`prop:projected_slln_factor`, `equ:eigengap_signal`, `equ:Lambda_tail_small`,
`equ:DK_projection`, `equ:pervasive_projection_estimate`, `equ:diff_decomp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2609_12271

/-! ### 1. Global Signal Eigengap, Tail Vanishing, and Davis–Kahan Alignment -/

private lemma mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma span_cols_eq_range_toEuclideanLin {m q : ℕ} (U : Matrix (Fin m) (Fin q) ℝ) :
    Submodule.span ℝ (Set.range fun j ↦ U.toEuclideanLin (EuclideanSpace.single j 1)) =
      LinearMap.range U.toEuclideanLin := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ ⟨EuclideanSpace.single j 1, rfl⟩)
    fun _ ⟨x, hx⟩ ↦ hx ▸ ?_
  rw [show x = ∑ j : Fin q, x.ofLp j • EuclideanSpace.single j (1 : ℝ) by
    ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply], map_sum]
  exact Submodule.sum_mem _ fun j _ ↦ by
    rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma fromBlocks_posDef_of_posDef {qLe qGt : ℕ}
    {A : Matrix (Fin qLe) (Fin qLe) ℝ} {D : Matrix (Fin qGt) (Fin qGt) ℝ}
    (hA : A.PosDef) (hD : D.PosDef) : (Matrix.fromBlocks A 0 0 D).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose,
      show Aᵀ = A by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1.eq,
      show Dᵀ = D by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.1.eq]
    simp only [Matrix.transpose_zero]
  · rw [show star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.mul_sum]]
    rcases (by by_contra! h; apply hx; ext (i | j); exacts [congrFun h.1 i, congrFun h.2 j] :
        x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0) with h1 | h2
    · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h1)
        (hD.posSemidef.dotProduct_mulVec_nonneg _)
    · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
        (hD.dotProduct_mulVec_pos h2)

private lemma rank_sandwich_isUnit_det {qLe qGt : ℕ}
    {S D : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ} (hunit : IsUnit D.det) :
    (D * S * D).rank = S.rank := by
  have hDm : (D * S).rank = S.rank := le_antisymm (Matrix.rank_mul_le_right D S) <| by
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul D hunit, Matrix.one_mul] using
      Matrix.rank_mul_le_right D⁻¹ (D * S)
  refine le_antisymm ((Matrix.rank_mul_le_left (D * S) D).trans_eq hDm) ?_
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv D hunit, Matrix.mul_one, hDm] using
    Matrix.rank_mul_le_left (D * S * D) D⁻¹

private lemma isLeadingEigenBasis_smul_pos {m q : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin q) ℝ} {c : ℝ} (hc : 0 < c) (hU : IsLeadingEigenBasis M U) :
    IsLeadingEigenBasis (c • M) U := by
  obtain ⟨hM, hq, hframe⟩ := (isLeadingEigenBasis_def M U).mp hU
  have hMc : (c • M).IsHermitian := hM.smul (isSelfAdjoint_iff.mpr rfl)
  refine (isLeadingEigenBasis_def (c • M) U).mpr ⟨hMc, hq, ?_⟩
  have hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hSymC := Matrix.isSymmetric_toEuclideanLin_iff.mpr hMc
  have hm := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)
  have heig : hSymC.eigenvalues hm = fun i ↦ c * hSym.eigenvalues hm i :=
    hSymC.eigenvalues_eq_of_eigenbasis hm (hSym.eigenvectorBasis hm)
      (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hSym.eigenvalues_antitone hm hij) hc.le)
      fun i ↦ by
        rw [map_smul, LinearMap.smul_apply, hSym.apply_eigenvectorBasis hm i, smul_smul]; rfl
  rw [LinearMap.IsSymmetric.isOrderedEigenframe_iff] at hframe ⊢
  refine ⟨hframe.orthonormal, fun j ↦ ?_⟩
  change (c • M).toEuclideanLin (U.toEuclideanLin (EuclideanSpace.single j 1)) =
    (hSymC.eigenvalues hm (Fin.castLEEmb hq j) : ℝ) •
      (U.toEuclideanLin (EuclideanSpace.single j 1))
  conv_lhs => rw [map_smul, LinearMap.smul_apply, hframe.apply_eq j, smul_smul]
  exact congrArg (· • _) (congrFun heig (Fin.castLEEmb hq j)).symm

private lemma ereal_liminf_eq_of_sub_tendsto_zero {u v : ℕ → ℝ}
    (htend : Filter.Tendsto (fun n ↦ u n - v n) Filter.atTop (nhds 0)) :
    Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop =
      Filter.liminf (fun n ↦ (v n : EReal)) Filter.atTop := by
  have hle : ∀ a b : ℕ → ℝ, Filter.Tendsto (fun n ↦ a n - b n) Filter.atTop (nhds 0) →
      Filter.liminf (fun n ↦ (a n : EReal)) Filter.atTop ≤
        Filter.liminf (fun n ↦ (b n : EReal)) Filter.atTop := fun a b hab ↦ by
    have hlim0 : Filter.limsup (fun n ↦ ((a n - b n : ℝ) : EReal)) Filter.atTop = 0 := by
      simpa only [EReal.coe_zero] using (EReal.tendsto_coe.mpr hab).limsup_eq
    rw [show (fun n ↦ (a n : EReal)) =
        (fun n ↦ ((a n - b n : ℝ) : EReal)) + (fun n ↦ (b n : EReal)) from
      funext fun n ↦ by change (a n : EReal) = ((a n - b n : ℝ) : EReal) + (b n : EReal)
                        rw [← EReal.coe_add, sub_add_cancel]]
    simpa only [hlim0, zero_add] using EReal.liminf_add_le (f := Filter.atTop)
      (u := fun n ↦ ((a n - b n : ℝ) : EReal)) (v := fun n ↦ (b n : EReal))
      (Or.inl (by rw [hlim0]; simp)) (Or.inl (by rw [hlim0]; simp))
  exact le_antisymm (hle u v htend)
    (hle v u (by simpa only [neg_sub, neg_zero] using htend.neg))

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) (f : α → ℕ → ℝ)
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ a ∈ s, f a n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    simpa only [zero_add] using
      (hf a (Finset.mem_insert_self a t)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma eigenvalues_fin_eq_eigenvalues₀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (i : Fin m) :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)) i =
      hA.eigenvalues₀ ⟨i.1, by simpa only [Fintype.card_fin] using i.2⟩ :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_cast
    finrank_euclideanSpace (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m))
    (Fintype.card_fin m) ⟨i.1, by simpa only [Fintype.card_fin] using i.2⟩).symm

private lemma gram_eigenvalues₀_spec_and_zero {m κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype κ] [DecidableEq κ] (B : Matrix m κ ℝ)
    (hBBt : (B * Bᵀ).IsHermitian) (hBtB : (Bᵀ * B).IsHermitian) :
    (∀ j : Fin (Fintype.card m), ∀ hj : (j : ℕ) < Fintype.card κ,
      hBBt.eigenvalues₀ j = hBtB.eigenvalues₀ ⟨j.1, hj⟩) ∧
    (∀ j : Fin (Fintype.card m), Fintype.card κ ≤ (j : ℕ) → hBBt.eigenvalues₀ j = 0) := by
  have hm : Module.finrank ℝ (EuclideanSpace ℝ m) = Fintype.card m := finrank_euclideanSpace
  have hk : Module.finrank ℝ (EuclideanSpace ℝ κ) = Fintype.card κ := finrank_euclideanSpace
  have hgramL : (B * Bᵀ).toEuclideanLin =
      B.toEuclideanLin ∘ₗ LinearMap.adjoint B.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact LinearMap.ext fun x ↦ mul_toEuclideanLin_apply B Bᵀ x
  have hgramR : (Bᵀ * B).toEuclideanLin =
      LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact LinearMap.ext fun x ↦ mul_toEuclideanLin_apply Bᵀ B x
  have hSymL := Matrix.isSymmetric_toEuclideanLin_iff.mpr hBBt
  have hSymR := Matrix.isSymmetric_toEuclideanLin_iff.mpr hBtB
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [Matrix.IsHermitian.eigenvalues₀, Matrix.IsHermitian.eigenvalues₀,
      LinearMap.IsSymmetric.eigenvalues_congr hgramL hSymL
        B.toEuclideanLin.isSymmetric_self_comp_adjoint,
      LinearMap.IsSymmetric.eigenvalues_congr hgramR hSymR
        B.toEuclideanLin.isSymmetric_adjoint_comp_self]
    exact (B.toEuclideanLin.eigenvalues_adjoint_comp_self_eq_eigenvalues_self_comp_adjoint
      hk hm hj j.2).symm
  · rw [Matrix.IsHermitian.eigenvalues₀, LinearMap.IsSymmetric.eigenvalues_congr hgramL hSymL
      B.toEuclideanLin.isSymmetric_self_comp_adjoint,
      ← B.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint hm j.2,
      B.toEuclideanLin.singularValues_of_finrank_le (by rw [hk]; exact hj), zero_pow two_ne_zero]

/-- Yu–Wang–Samworth Davis–Kahan spectral-norm bound between the orthogonal projectors onto two
leading-`q` eigenbases under an eigengap `δ > 0`. -/
theorem dk_projection_spectralNorm_le {m q : ℕ} (hq : q ≤ m)
    {A B : Matrix (Fin m) (Fin m) ℝ} {UA UB : Matrix (Fin m) (Fin q) ℝ}
    (hUA : IsLeadingEigenBasis A UA) (hUB : IsLeadingEigenBasis B UB)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ (i : Fin q) (k : Fin m), k ∉ Set.range (Fin.castLEEmb hq) →
      δ ≤ |(Matrix.isSymmetric_toEuclideanLin_iff.mpr hUA.isHermitian).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)) (Fin.castLEEmb hq i) -
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hUA.isHermitian).eigenvalues
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)) k|) :
    Matrix.spectralNorm (UB * UBᵀ - UA * UAᵀ) ≤
      2 * (Real.sqrt q * Matrix.spectralNorm (B - A)) / δ := by
  have hUA_orth := hUA.isOrthonormalCols; have hUB_orth := hUB.isOrthonormalCols
  obtain ⟨_, _, hAf⟩ := (isLeadingEigenBasis_def A UA).mp hUA
  obtain ⟨_, _, hBf⟩ := (isLeadingEigenBasis_def B UB).mp hUB
  have hsin := LinearMap.IsSymmetric.sinThetaFrobenius_orderedEigenframe_le hAf hBf hδ hgap
  have hproj : Matrix.spectralNorm (UB * UBᵀ - UA * UAᵀ) = Submodule.projectionGap
      (Submodule.span ℝ (Set.range fun j ↦ UA.toEuclideanLin (EuclideanSpace.single j 1)))
      (Submodule.span ℝ (Set.range fun j ↦ UB.toEuclideanLin (EuclideanSpace.single j 1))) := by
    rw [Submodule.projectionGap_comm, Submodule.projectionGap_def,
      span_cols_eq_range_toEuclideanLin UB, span_cols_eq_range_toEuclideanLin UA,
      ← hUB_orth.toEuclideanLin_mul_transpose_eq_starProjection,
      ← hUA_orth.toEuclideanLin_mul_transpose_eq_starProjection, ← map_sub, Matrix.spectralNorm_def]
    congr 1; ext x; simp
  rw [hproj, Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq _ _
    (hAf.finrank_span.trans hBf.finrank_span.symm)]
  refine (Submodule.directedProjectionGap_le_sinThetaFrobenius _ _).trans (hsin.trans ?_)
  rw [Fintype.card_fin, ← map_sub, show ‖LinearMap.toContinuousLinearMap (B - A).toEuclideanLin‖ =
    Matrix.spectralNorm (B - A) from rfl]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two) hδ.le

private lemma sum_fin_ite_eq_of_zero {m₁ m₂ : ℕ} (q : ℕ) (f : Fin m₁ → ℝ) (g : Fin m₂ → ℝ)
    (heq : ∀ i (hi1 : i < m₁) (hi2 : i < m₂), f ⟨i, hi1⟩ = g ⟨i, hi2⟩)
    (hf0 : ∀ i : Fin m₁, m₂ ≤ (i : ℕ) → f i = 0)
    (hg0 : ∀ j : Fin m₂, m₁ ≤ (j : ℕ) → g j = 0) :
    (∑ i : Fin m₁, if q ≤ (i : ℕ) then f i else 0) =
      ∑ j : Fin m₂, if q ≤ (j : ℕ) then g j else 0 := by
  have hsum : ∀ {a b : ℕ} (hab : a ≤ b) (h : Fin b → ℝ) (h0 : ∀ j : Fin b, a ≤ (j : ℕ) → h j = 0),
      (∑ j : Fin b, if q ≤ (j : ℕ) then h j else 0) =
        ∑ i : Fin a, if q ≤ (i : ℕ) then h ⟨i.1, lt_of_lt_of_le i.2 hab⟩ else 0 := by
    intro a b hab h h0; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [Fin.sum_univ_add]
    have ht : (∑ j : Fin d, if q ≤ ((Fin.natAdd a j : Fin (a + d)) : ℕ)
        then h (Fin.natAdd a j) else 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      split_ifs; exacts [h0 _ (by simp), rfl]
    rw [ht, add_zero]; rfl
  rcases le_total m₁ m₂ with hle | hle
  · rw [hsum hle g hg0]; exact Finset.sum_congr rfl fun i _ ↦ by
      split_ifs; exacts [heq i.1 i.2 (lt_of_lt_of_le i.2 hle), rfl]
  · rw [hsum hle f hf0]; exact Finset.sum_congr rfl fun j _ ↦ by
      split_ifs; exacts [heq j.1 (lt_of_lt_of_le j.2 hle) j.2, rfl]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_perp_mul_gram_eq_tail_sum {m q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hq : q ≤ m) {B : Matrix (Fin m) κ ℝ} {U : Matrix (Fin m) (Fin q) ℝ}
    (hU : IsLeadingEigenBasis (B * Bᵀ) U) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ (i : Fin q) (j : Fin m), j ∉ Set.range (Fin.castLEEmb hq) →
      δ ≤ |(Matrix.isSymmetric_toEuclideanLin_iff.mpr hU.isHermitian).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)) (Fin.castLEEmb hq i) -
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hU.isHermitian).eigenvalues
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)) j|) :
    ‖(1 - U * Uᵀ) * B‖ ^ 2 = ∑ j : Fin (Fintype.card κ), if q ≤ (j : ℕ) then
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self B : (Bᵀ * B).PosSemidef).isHermitian.eigenvalues₀
          j else 0 := by
  have hU_orth := hU.isOrthonormalCols
  obtain ⟨hA_herm, _, hA_frame⟩ := (isLeadingEigenBasis_def (B * Bᵀ) U).mp hU
  have hSymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA_herm
  set hm := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)
  set emb : Fin q ↪ Fin m := Fin.castLEEmb hq; set b := hSymA.eigenvectorBasis hm
  have horth_span := b.orthogonal_spanIndices (Set.range emb)
  have hrange_perp : (1 - U * Uᵀ).toEuclideanLin =
      (b.spanIndices (Set.range emb)ᶜ).starProjection.toLinearMap := by
    have hsub : (LinearMap.range U.toEuclideanLin)ᗮ = b.spanIndices (Set.range emb)ᶜ := by
      rw [← span_cols_eq_range_toEuclideanLin, hA_frame.span_eq_spanIndices hδ hgap, horth_span]
    exact LinearMap.ext fun v ↦ by
      simpa [hsub] using ContinuousLinearMap.ext_iff.mp
        hU_orth.toEuclideanLin_one_sub_mul_transpose_eq_starProjection v
  set Q := 1 - U * Uᵀ
  have hnorm_frob : ‖Q * B‖ ^ 2 = ∑ k : Fin m, ‖(Bᵀ * Q).toEuclideanLin (b k)‖ ^ 2 := by
    rw [← Matrix.frobenius_norm_transpose (Q * B), Matrix.transpose_mul,
      show Qᵀ = Q by rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]]
    conv_lhs => rw [show Bᵀ * Q = (Bᵀ * Q).toEuclideanLin.toMatrix
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (EuclideanSpace.basisFun κ ℝ).toBasis by
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin],
      LinearMap.frobenius_norm_toMatrix]
    exact TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b (Bᵀ * Q).toEuclideanLin
  have hterm : ∀ k : Fin m, ‖(Bᵀ * Q).toEuclideanLin (b k)‖ ^ 2 =
      if q ≤ (k : ℕ) then hA_herm.eigenvalues₀ ⟨k.1, by simp⟩ else 0 := fun k ↦ by
    rw [mul_toEuclideanLin_apply, hrange_perp, ContinuousLinearMap.coe_coe]
    by_cases hk : q ≤ (k : ℕ)
    · have hnot : k ∉ Set.range emb := by
        rintro ⟨i, hi⟩; have hlt : (emb i : ℕ) < q := i.2; rw [hi] at hlt; omega
      rw [Submodule.starProjection_eq_self_iff.mpr (b.mem_spanIndices_of_mem hnot),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk h), ← real_inner_self_eq_norm_sq,
        show ⟪Bᵀ.toEuclideanLin (b k), Bᵀ.toEuclideanLin (b k)⟫_ℝ =
            ⟪b k, (B * Bᵀ).toEuclideanLin (b k)⟫_ℝ by
          rw [← LinearMap.adjoint_inner_right, show LinearMap.adjoint Bᵀ.toEuclideanLin =
            B.toEuclideanLin by rw [show Bᵀ = Bᴴ by ext i j; simp [Matrix.conjTranspose_apply],
              Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_adjoint],
            ← mul_toEuclideanLin_apply],
        hSymA.apply_eigenvectorBasis hm k, inner_smul_right, real_inner_self_eq_norm_sq,
        b.norm_eq_one k, one_pow, mul_one, eigenvalues_fin_eq_eigenvalues₀ hA_herm k]; rfl
    · have hmem : b k ∈ (b.spanIndices (Set.range emb)ᶜ)ᗮ := by
        rw [← horth_span, Submodule.orthogonal_orthogonal]
        exact b.mem_spanIndices_of_mem ⟨⟨k.1, not_le.mp hk⟩, Fin.ext rfl⟩
      rw [(b.spanIndices (Set.range emb)ᶜ).starProjection_apply_eq_zero_iff.mpr hmem,
        map_zero, norm_zero, zero_pow two_ne_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
  rw [hnorm_frob]; simp_rw [hterm]
  have hBtB_herm : (Bᵀ * B).IsHermitian :=
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B : (Bᵀ * B).PosSemidef).isHermitian
  have h1 := gram_eigenvalues₀_spec_and_zero B hA_herm hBtB_herm
  have h2 := gram_eigenvalues₀_spec_and_zero Bᵀ (by simpa only [Matrix.transpose_transpose] using
    hBtB_herm) (by simpa only [Matrix.transpose_transpose] using hA_herm)
  rw [show (∑ k : Fin m, if q ≤ (k : ℕ) then hA_herm.eigenvalues₀ ⟨k.1, by simp⟩ else 0) =
      ∑ k : Fin (Fintype.card (Fin m)), if q ≤ (k : ℕ) then hA_herm.eigenvalues₀ k else 0 from
    Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_fin m).symm).toEquiv _ _ fun _ ↦ rfl]
  exact sum_fin_ite_eq_of_zero q hA_herm.eigenvalues₀ hBtB_herm.eigenvalues₀
    (fun i hi1 hi2 ↦ h1.1 ⟨i, hi1⟩ hi2) h1.2 (fun j hj ↦ h2.2 j hj)

open scoped Matrix.Norms.Frobenius in
/-- Uniform `(p n)⁻¹`-rescaled eigengap of `globalSignalMoment` at the pervasive rank `q` and
asymptotic vanishing of the orthogonal tail `(√p_n)⁻¹ ‖(1 - U_n U_nᵀ) [Λ_≤ Λ_>]‖_F`. -/
theorem globalSignal_eigengap_and_tail {p : ℕ → ℕ} {qLe qGt q : ℕ}
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    {SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ} {SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q)
    (hFLe : SigmaFLe.PosDef) (hFGt : SigmaFGt.PosDef) (hq : 0 < q) :
    ∃ γ₀ > 0,
      (∀ᶠ n in Filter.atTop, ∃ (_ : 0 < p n) (hqn : q ≤ p n)
        (hSig : ((p n : ℝ)⁻¹ •
          globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt).IsHermitian),
        ∀ (i : Fin q) (k : Fin (p n)), k ∉ Set.range (Fin.castLEEmb hqn) →
          γ₀ ≤ |(Matrix.isSymmetric_toEuclideanLin_iff.mpr hSig).eigenvalues
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p n)) (Fin.castLEEmb hqn i) -
            (Matrix.isSymmetric_toEuclideanLin_iff.mpr hSig).eigenvalues
              (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p n)) k|) ∧
      (∀ U : ∀ n, Matrix (Fin (p n)) (Fin q) ℝ, (∀ᶠ n in Filter.atTop,
          IsLeadingEigenBasis (globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt)
            (U n)) →
        Filter.Tendsto (fun n ↦ (Real.sqrt (p n : ℝ))⁻¹ *
          ‖(1 - U n * (U n)ᵀ) * combinedLoading (LambdaLe n) (LambdaGt n)‖)
          Filter.atTop (nhds 0)) := by
  obtain ⟨hp_top, hSL_psd, hSL_rank, hSL_tend⟩ :=
    (hasPervasiveLoadings_def p LambdaLe LambdaGt SigmaLambda q).mp hF1
  set Dbar := Matrix.fromBlocks (θ • SigmaFLe) 0 0 ((1 - θ) • SigmaFGt)
  have hDbar : Dbar.PosDef := fromBlocks_posDef_of_posDef (hFLe.smul hθ.1)
    (hFGt.smul (sub_pos.mpr hθ.2))
  set R := CFC.sqrt Dbar
  have hR_sq : R * R = Dbar := CFC.sqrt_mul_sqrt_self Dbar hDbar.posSemidef.nonneg
  have hR_sym : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Dbar)).isHermitian.eq]
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have hpos := hDbar.det_pos; rw [← hR_sq, Matrix.det_mul, h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  set M_inf := R * SigmaLambda * R
  have hMinf_psd : M_inf.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hR_sym] using
      hSL_psd.mul_mul_conjTranspose_same R
  have hMinf_rank : M_inf.rank = q := (rank_sandwich_isUnit_det hR_unit).trans hSL_rank
  have hq_le_K : q ≤ Fintype.card (Fin qLe ⊕ Fin qGt) := by
    rw [← hMinf_rank, hMinf_psd.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
    exact (Fintype.card_subtype_le
      (fun i ↦ hMinf_psd.isHermitian.eigenvalues₀ i ≠ 0)).trans_eq (Fintype.card_fin _)
  have hlamq_pos : 0 < hMinf_psd.isHermitian.eigenvalues₀ ⟨q - 1, by omega⟩ := by
    refine lt_of_le_of_ne (hMinf_psd.eigenvalues₀_nonneg _) (Ne.symm fun h0 ↦ ?_)
    have hle : M_inf.rank ≤ q - 1 := (hMinf_psd.rank_le_iff_eigenvalues₀_eq_zero (q - 1)).mpr
      fun j hj ↦ le_antisymm ((hMinf_psd.isHermitian.eigenvalues₀_antitone
        (show (⟨q - 1, by omega⟩ : Fin _) ≤ j from hj)).trans_eq h0)
        (hMinf_psd.eigenvalues₀_nonneg j)
    omega
  set γ₀ := hMinf_psd.isHermitian.eigenvalues₀ ⟨q - 1, by omega⟩ / 2
  have hγ0 : 0 < γ₀ := half_pos hlamq_pos
  set B : ∀ n, Matrix (Fin (p n)) (Fin qLe ⊕ Fin qGt) ℝ := fun n ↦
    (Real.sqrt (p n : ℝ))⁻¹ • (combinedLoading (LambdaLe n) (LambdaGt n) * R)
  have hBBt : ∀ n, B n * (B n)ᵀ = (p n : ℝ)⁻¹ •
      globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt := fun n ↦ by
    dsimp only [B]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg (p n)), Matrix.transpose_mul, hR_sym,
      globalSignalMoment_eq_combinedLoading]
    congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc R R, hR_sq]
  have hBtB : ∀ n, (B n)ᵀ * B n = R * ((p n : ℝ)⁻¹ •
      ((combinedLoading (LambdaLe n) (LambdaGt n))ᵀ *
        combinedLoading (LambdaLe n) (LambdaGt n))) * R := fun n ↦ by
    dsimp only [B]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg (p n)), Matrix.transpose_mul, hR_sym,
      Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  have hBtB_psd : ∀ n, ((B n)ᵀ * B n).PosSemidef := fun n ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (B n)
  have hBBt_psd : ∀ n, (B n * (B n)ᵀ).PosSemidef := fun n ↦ by
    simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one (R := ℝ)).mul_mul_conjTranspose_same (B n)
  have htend_diff : Filter.Tendsto (fun n ↦ Matrix.spectralNorm ((B n)ᵀ * B n - M_inf))
      Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun n ↦ (B n)ᵀ * B n) Filter.atTop (nhds M_inf) := by
      simp_rw [hBtB]; exact (tendsto_const_nhds.mul hSL_tend).mul tendsto_const_nhds
    simpa only [sub_self, Matrix.spectralNorm_zero] using
      tendsto_spectralNorm_matrix (ht.sub_const M_inf)
  have hweyl : ∀ n (j : Fin (Fintype.card (Fin qLe ⊕ Fin qGt))),
      |(hBtB_psd n).isHermitian.eigenvalues₀ j - hMinf_psd.isHermitian.eigenvalues₀ j| ≤
        Matrix.spectralNorm ((B n)ᵀ * B n - M_inf) :=
    open scoped Matrix.Norms.L2Operator in fun n j ↦ by
      simpa only [Matrix.spectralNorm_eq_l2OpNorm] using
        (hBtB_psd n).isHermitian.abs_eigenvalues₀_sub_le_norm hMinf_psd.isHermitian j
  have hgap_ev : ∀ᶠ n in Filter.atTop, ∃ (_ : 0 < p n) (hqn : q ≤ p n)
      (hSig : ((p n : ℝ)⁻¹ •
        globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt).IsHermitian),
      ∀ (i : Fin q) (k : Fin (p n)), k ∉ Set.range (Fin.castLEEmb hqn) →
        γ₀ ≤ |(Matrix.isSymmetric_toEuclideanLin_iff.mpr hSig).eigenvalues
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p n)) (Fin.castLEEmb hqn i) -
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hSig).eigenvalues
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p n)) k| := by
    filter_upwards [hp_top.eventually_ge_atTop q,
      htend_diff.eventually (gt_mem_nhds (half_pos hγ0))] with n hqn hpert
    have hSig : ((p n : ℝ)⁻¹ •
        globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt).IsHermitian :=
      hBBt n ▸ (hBBt_psd n).isHermitian
    refine ⟨lt_of_lt_of_le hq hqn, hqn, hSig, fun i k hk ↦ ?_⟩
    have hk_ge : q ≤ k.1 := by
      by_contra! hlt; exact hk ⟨⟨k.1, hlt⟩, Fin.ext rfl⟩
    have hgr := gram_eigenvalues₀_spec_and_zero (B n) (hBBt_psd n).isHermitian
      (hBtB_psd n).isHermitian
    have hi_eq : (Matrix.isSymmetric_toEuclideanLin_iff.mpr hSig).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p n)) (Fin.castLEEmb hqn i) =
        (hBtB_psd n).isHermitian.eigenvalues₀ ⟨i.1, lt_of_lt_of_le i.2 hq_le_K⟩ := by
      rw [eigenvalues_fin_eq_eigenvalues₀ hSig]; simp only [Fin.castLEEmb_apply, Fin.val_castLE]
      have hhe : hSig.eigenvalues₀ = (hBBt_psd n).isHermitian.eigenvalues₀ := by
        congr 1; exact (hBBt n).symm
      rw [hhe]; exact hgr.1 ⟨i.1, by simp [lt_of_lt_of_le i.2 hqn]⟩ (lt_of_lt_of_le i.2 hq_le_K)
    have hi_lb : 3 * γ₀ / 2 ≤ (hBtB_psd n).isHermitian.eigenvalues₀
        ⟨i.1, lt_of_lt_of_le i.2 hq_le_K⟩ := by
      have hanti := hMinf_psd.isHermitian.eigenvalues₀_antitone
        (show (⟨i.1, lt_of_lt_of_le i.2 hq_le_K⟩ : Fin _) ≤ ⟨q - 1, by omega⟩ by
          change i.1 ≤ q - 1; omega)
      have hw := (abs_le.mp (hweyl n ⟨i.1, lt_of_lt_of_le i.2 hq_le_K⟩)).1
      dsimp only [γ₀] at hpert ⊢; linarith
    have hk_ub : (Matrix.isSymmetric_toEuclideanLin_iff.mpr hSig).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p n)) k ≤ γ₀ / 2 := by
      rw [eigenvalues_fin_eq_eigenvalues₀ hSig]
      have hhe : hSig.eigenvalues₀ = (hBBt_psd n).isHermitian.eigenvalues₀ := by
        congr 1; exact (hBBt n).symm
      rw [hhe]
      by_cases hkK : k.1 < Fintype.card (Fin qLe ⊕ Fin qGt)
      · rw [hgr.1 ⟨k.1, by simp⟩ hkK]
        have h0 := hMinf_psd.eigenvalues₀_eq_zero_of_rank_le hMinf_rank.le ⟨k.1, hkK⟩ hk_ge
        have hw := (abs_le.mp (hweyl n ⟨k.1, hkK⟩)).2
        linarith
      · rw [hgr.2 ⟨k.1, by simp⟩ (not_lt.mp hkK)]; linarith
    exact (by linarith : γ₀ ≤ _).trans (le_abs_self _)
  refine ⟨γ₀, hγ0, hgap_ev, fun U hU ↦ ?_⟩
  have htail_sum : Filter.Tendsto (fun n ↦ ∑ j : Fin (Fintype.card (Fin qLe ⊕ Fin qGt)),
      if q ≤ (j : ℕ) then (hBtB_psd n).isHermitian.eigenvalues₀ j else 0)
      Filter.atTop (nhds 0) := by
    refine tendsto_finset_sum_zero Finset.univ _ fun j _ ↦ ?_
    by_cases hj : q ≤ (j : ℕ)
    · simp only [hj, ↓reduceIte]
      refine squeeze_zero (fun n ↦ (hBtB_psd n).eigenvalues₀_nonneg j) (fun n ↦ ?_) htend_diff
      have h0 := hMinf_psd.eigenvalues₀_eq_zero_of_rank_le hMinf_rank.le j hj
      have hw := (abs_le.mp (hweyl n j)).2; linarith
    · simp only [hj, ↓reduceIte]; exact tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [Real.sqrt_zero, zero_mul] using
      (htail_sum.sqrt).mul_const (Matrix.spectralNorm R⁻¹))
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (norm_nonneg _)) ?_
  filter_upwards [hgap_ev, hU] with n ⟨hp, hqn, _, hgap⟩ hUn
  have hUn' : IsLeadingEigenBasis (B n * (B n)ᵀ) (U n) := by
    rw [hBBt n]; exact isLeadingEigenBasis_smul_pos (inv_pos.mpr (Nat.cast_pos.mpr hp)) hUn
  have hgap' : ∀ (i : Fin q) (j : Fin (p n)), j ∉ Set.range (Fin.castLEEmb hqn) →
      γ₀ ≤ |(Matrix.isSymmetric_toEuclideanLin_iff.mpr hUn'.isHermitian).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p n)) (Fin.castLEEmb hqn i) -
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hUn'.isHermitian).eigenvalues
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p n)) j| := by
    have hB_eq := hBBt n
    revert hUn'; rw [hB_eq]; intro _; exact hgap
  have hfrobB : ‖(1 - U n * (U n)ᵀ) * B n‖ = Real.sqrt (∑ j : Fin (Fintype.card
      (Fin qLe ⊕ Fin qGt)), if q ≤ (j : ℕ) then (hBtB_psd n).isHermitian.eigenvalues₀ j else 0) :=
    (Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun j _ ↦ by
      split_ifs; exacts [(hBtB_psd n).eigenvalues₀_nonneg j, le_rfl]) (norm_nonneg _)).mpr
      (frobenius_perp_mul_gram_eq_tail_sum hqn hUn' hγ0 hgap').symm |>.symm
  have hfact : (Real.sqrt (p n : ℝ))⁻¹ •
      ((1 - U n * (U n)ᵀ) * combinedLoading (LambdaLe n) (LambdaGt n)) =
      ((1 - U n * (U n)ᵀ) * B n) * R⁻¹ := by
    dsimp only [B]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R hR_unit, Matrix.mul_one]
  have hnorm_eq : (Real.sqrt (p n : ℝ))⁻¹ *
      ‖(1 - U n * (U n)ᵀ) * combinedLoading (LambdaLe n) (LambdaGt n)‖ =
      ‖((1 - U n * (U n)ᵀ) * B n) * R⁻¹‖ := by
    rw [← hfact, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  rw [hnorm_eq, ← hfrobB]; exact Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _

open scoped Matrix.Norms.Frobenius in
/-- Pervasive projection approximation: for any fixed matrix `A` and leading-`q` eigenbasis `U` of
`globalSignalMoment`, `(p n)⁻¹ ‖Λ_n A Λ_nᵀ - (U_n U_nᵀ) Λ_n A Λ_nᵀ (U_n U_nᵀ)‖_F → 0`. -/
theorem pervasive_projection_tendsto_zero {p : ℕ → ℕ} {qLe qGt q : ℕ}
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    {SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ} {SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q)
    (hFLe : SigmaFLe.PosDef) (hFGt : SigmaFGt.PosDef)
    (U : ∀ n, Matrix (Fin (p n)) (Fin q) ℝ)
    (hU : ∀ᶠ n in Filter.atTop,
      IsLeadingEigenBasis (globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt) (U n))
    (A : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ) :
    Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ *
      ‖combinedLoading (LambdaLe n) (LambdaGt n) * A *
          (combinedLoading (LambdaLe n) (LambdaGt n))ᵀ -
        (U n * (U n)ᵀ) * (combinedLoading (LambdaLe n) (LambdaGt n) * A *
          (combinedLoading (LambdaLe n) (LambdaGt n))ᵀ) * (U n * (U n)ᵀ)‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨_, _, hSL_rank, _⟩ :=
    (hasPervasiveLoadings_def p LambdaLe LambdaGt SigmaLambda q).mp hF1
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hSL0 : SigmaLambda = 0 := by
      rw [← Matrix.spectralNorm_eq_zero_iff, ← Matrix.singularValue_zero_eq_spectralNorm,
        Matrix.singularValue_eq_zero_iff, hSL_rank]
    have htL := tendsto_inv_mul_spectralNorm_combinedLoading_sq hF1
    rw [hSL0, Matrix.spectralNorm_zero] at htL
    refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _))
      (fun n ↦ ?_) (by simpa only [mul_zero] using
        (htL.const_mul (Real.sqrt ((qLe + qGt : ℕ) : ℝ) * Matrix.spectralNorm A)))
    have hP0 : U n * (U n)ᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
    rw [hP0, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
    linarith [mul_le_mul_of_nonneg_left
      (frobenius_combinedLoading_quad_le (LambdaLe n) (LambdaGt n) A)
      (inv_nonneg.mpr (Nat.cast_nonneg (p n)))]
  · obtain ⟨_, _, _, htail⟩ := globalSignal_eigengap_and_tail hθ hF1 hFLe hFGt hq
    have ht_perp := htail U hU
    have ht_L : Filter.Tendsto (fun n ↦ (Real.sqrt (p n : ℝ))⁻¹ *
        Matrix.spectralNorm (combinedLoading (LambdaLe n) (LambdaGt n)))
        Filter.atTop (nhds (Real.sqrt (Matrix.spectralNorm SigmaLambda))) := by
      have heq : ∀ n, (Real.sqrt (p n : ℝ))⁻¹ *
          Matrix.spectralNorm (combinedLoading (LambdaLe n) (LambdaGt n)) =
          Real.sqrt ((p n : ℝ)⁻¹ *
            Matrix.spectralNorm (combinedLoading (LambdaLe n) (LambdaGt n)) ^ 2) := fun n ↦ by
        rw [Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), Real.sqrt_inv,
          Real.sqrt_sq (Matrix.spectralNorm_nonneg _)]
      simp_rw [heq]; exact (tendsto_inv_mul_spectralNorm_combinedLoading_sq hF1).sqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_mul, mul_zero] using
        (ht_perp.mul ht_L).const_mul (2 * Matrix.spectralNorm A))
      (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _)) ?_
    filter_upwards [hU] with n hUn
    set L := combinedLoading (LambdaLe n) (LambdaGt n)
    set P := U n * (U n)ᵀ; set Q := 1 - P; set M := L * A * Lᵀ
    have hdecomp : M - P * M * P = Q * M + P * (M * Q) := by
      dsimp only [Q]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub,
        Matrix.mul_assoc]; abel
    have hQsym : Qᵀ = Q := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    have hT1 : ‖Q * M‖ ≤ ‖Q * L‖ * Matrix.spectralNorm A * Matrix.spectralNorm L := by
      dsimp only [M]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      refine (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _).trans ?_
      rw [Matrix.spectralNorm_transpose]
      exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ A)
        (Matrix.spectralNorm_nonneg L)
    have hT2 : ‖P * (M * Q)‖ ≤ ‖Q * L‖ * Matrix.spectralNorm A * Matrix.spectralNorm L := by
      have h1 := Matrix.frobenius_norm_mul_le_spectralNorm_mul P (M * Q)
      have hP1 : Matrix.spectralNorm P ≤ 1 :=
        hUn.isOrthonormalCols.spectralNorm_mul_transpose_self_le_one
      have hMQ : M * Q = (L * A) * (Q * L)ᵀ := by
        dsimp only [M]; rw [Matrix.transpose_mul, hQsym, Matrix.mul_assoc]
      have h2 : ‖M * Q‖ ≤ Matrix.spectralNorm L * Matrix.spectralNorm A * ‖Q * L‖ := by
        rw [hMQ]
        refine (Matrix.frobenius_norm_mul_le_spectralNorm_mul (L * A) (Q * L)ᵀ).trans ?_
        rw [Matrix.frobenius_norm_transpose]
        exact mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le L A) (norm_nonneg _)
      calc ‖P * (M * Q)‖ ≤ 1 * ‖M * Q‖ :=
            h1.trans (mul_le_mul_of_nonneg_right hP1 (norm_nonneg _))
        _ = ‖M * Q‖ := one_mul _
        _ ≤ ‖Q * L‖ * Matrix.spectralNorm A * Matrix.spectralNorm L := by linarith
    have hinv : (p n : ℝ)⁻¹ = (Real.sqrt (p n : ℝ))⁻¹ * (Real.sqrt (p n : ℝ))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg (p n))]
    have htri : ‖M - P * M * P‖ ≤
        2 * Matrix.spectralNorm A * (‖Q * L‖ * Matrix.spectralNorm L) := by
      rw [hdecomp]; linarith [norm_add_le (Q * M) (P * (M * Q))]
    calc (p n : ℝ)⁻¹ * ‖M - P * M * P‖
        ≤ (p n : ℝ)⁻¹ * (2 * Matrix.spectralNorm A * (‖Q * L‖ * Matrix.spectralNorm L)) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 2 * Matrix.spectralNorm A *
            ((Real.sqrt (p n : ℝ))⁻¹ * ‖Q * L‖ *
              ((Real.sqrt (p n : ℝ))⁻¹ * Matrix.spectralNorm L)) := by rw [hinv]; ring

/-! ### 2. Projected SLLN and Signal Separation -/

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm approximation of differences of empirical block second moments of
`rescaledPcaSignal` by the compressed signal moment difference `(p n)⁻¹ • (Û_nᵀ R_n Û_n)`. -/
theorem tendsto_empSecondMoment_sub_approx {p : ℕ → ℕ} {qLe qGt q r : ℕ}
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {fLe : ∀ n, Fin n → Fin qLe → ℝ} {fGt : ∀ n, Fin n → Fin qGt → ℝ}
    {e : ∀ n, Fin n → Fin (p n) → ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    {SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ} {SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q)
    (hF2 : HasFactorSLLN θ fLe fGt SigmaFLe SigmaFGt) (hF4 : HasNegligibleFactorError p e)
    (Uhat : ∀ n, Matrix (Fin (p n)) (Fin r) ℝ)
    (hUhat : ∀ᶠ n in Filter.atTop,
      IsLeadingEigenBasis (TauCeti.sampleSecondMoment (factorObs θ LambdaLe LambdaGt fLe fGt e n))
        (Uhat n))
    {a₁ b₁ a₂ b₂ : ℝ} (h1 : 0 ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ 1) (h2 : 0 ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ 1)
    (R : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (hR : Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ * Matrix.spectralNorm
      (factorBlockMoment (factorSignal θ LambdaLe LambdaGt fLe fGt) n a₁ b₁ -
        factorBlockMoment (factorSignal θ LambdaLe LambdaGt fLe fGt) n a₂ b₂ - R n))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ‖(empSecondMoment
        (rescaledPcaSignal Uhat (factorObs θ LambdaLe LambdaGt fLe fGt e)) n a₁ b₁ -
      empSecondMoment (rescaledPcaSignal Uhat (factorObs θ LambdaLe LambdaGt fLe fGt e)) n a₂ b₂) -
      (p n : ℝ)⁻¹ • ((Uhat n)ᵀ * R n * Uhat n)‖) Filter.atTop (nhds 0) := by
  have hF4' := (hasNegligibleFactorError_def p e).mp hF4
  set s := factorSignal θ LambdaLe LambdaGt fLe fGt
  set x := factorObs θ LambdaLe LambdaGt fLe fGt e
  set y := rescaledPcaSignal Uhat x
  have hC1 := tendsto_inv_mul_crossMoment hθ hF1 hF2 hF4 h1.1 h1.2.1 h1.2.2
  have hC2 := tendsto_inv_mul_crossMoment hθ hF1 hF2 hF4 h2.1 h2.2.1 h2.2.2
  have hE1 := hF4' a₁ b₁ h1.1 h1.2.1 h1.2.2; have hE2 := hF4' a₂ b₂ h2.1 h2.2.1 h2.2.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero, mul_zero] using
      ((((hR.add hC1).add hC2).add hE1).add hE2).const_mul (Real.sqrt (r : ℝ)))
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hUhat] with n hUn
  have hfrob : ‖(empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂) -
      (p n : ℝ)⁻¹ • ((Uhat n)ᵀ * R n * Uhat n)‖ ≤ Real.sqrt (r : ℝ) * Matrix.spectralNorm
      ((empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂) -
        (p n : ℝ)⁻¹ • ((Uhat n)ᵀ * R n * Uhat n)) := by
    simpa only [Fintype.card_fin, ← Matrix.spectralNorm_eq_l2OpNorm] using
      Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm
        ((empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂) -
          (p n : ℝ)⁻¹ • ((Uhat n)ᵀ * R n * Uhat n))
  refine hfrob.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [empSecondMoment_rescaledPcaSignal, empSecondMoment_rescaledPcaSignal, ← smul_sub, ← smul_sub,
    Matrix.spectralNorm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    show (Uhat n)ᵀ * factorBlockMoment x n a₁ b₁ * Uhat n -
        (Uhat n)ᵀ * factorBlockMoment x n a₂ b₂ * Uhat n - (Uhat n)ᵀ * R n * Uhat n =
      (Uhat n)ᵀ * ((factorBlockMoment s n a₁ b₁ - factorBlockMoment s n a₂ b₂ - R n) +
        factorCrossMoment s e n a₁ b₁ - factorCrossMoment s e n a₂ b₂ +
        factorBlockMoment e n a₁ b₁ - factorBlockMoment e n a₂ b₂) * Uhat n by
      rw [show x = fun k t ↦ s k t + e k t by funext k t; simp [x, s],
        factorBlockMoment_add, factorBlockMoment_add]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]; abel]
  refine (mul_le_mul_of_nonneg_left (proj_spectralNorm_le_spectralNorm hUn.isOrthonormalCols _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  simp only [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (p n)))
  exact (Matrix.spectralNorm_sub_le _ _).trans
    (add_le_add ((Matrix.spectralNorm_add_le _ _).trans
      (add_le_add ((Matrix.spectralNorm_sub_le _ _).trans
        (add_le_add (Matrix.spectralNorm_add_le _ _) le_rfl)) le_rfl)) le_rfl)

open scoped Matrix.Norms.Frobenius in
/-- Projected SLLN and signal separation for a regime-switching pervasive factor model: the
`p⁻¹/²`-rescaled PCA score series `y` satisfies bounded break-anchored second moments, zero
within-regime separation `Δ_within = 0`, exact between-regime separation
`Δ_between = liminf (p n)⁻¹ ‖Σ_≤^sig - Σ_>^sig‖_F`, and a posteriori signal separation for every
ridge `ε > 0`. -/
theorem prop_projected_slln_factor {p : ℕ → ℕ} {qLe qGt q : ℕ}
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {fLe : ∀ n, Fin n → Fin qLe → ℝ} {fGt : ∀ n, Fin n → Fin qGt → ℝ}
    {e : ∀ n, Fin n → Fin (p n) → ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    {SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ} {SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q)
    (hF2 : HasFactorSLLN θ fLe fGt SigmaFLe SigmaFGt)
    (hF3 : HasFactorRegimeSep p LambdaLe LambdaGt SigmaFLe SigmaFGt)
    (hF4 : HasNegligibleFactorError p e)
    (Uhat : ∀ n, Matrix (Fin (p n)) (Fin q) ℝ)
    (hUhat : ∀ᶠ n in Filter.atTop,
      IsLeadingEigenBasis (TauCeti.sampleSecondMoment (factorObs θ LambdaLe LambdaGt fLe fGt e n))
        (Uhat n)) :
    let y := rescaledPcaSignal Uhat (factorObs θ LambdaLe LambdaGt fLe fGt e)
    HasBoundedSecondMoment y θ ∧
    withinSeparation y θ = 0 ∧
    betweenSeparation y θ = Filter.liminf (fun n ↦ ((p n : ℝ)⁻¹ *
      ‖regimeSignalMoment (LambdaLe n) SigmaFLe -
        regimeSignalMoment (LambdaGt n) SigmaFGt‖ : EReal)) Filter.atTop ∧
    (∀ ε : ℝ, 0 < ε → @HasAposterioriSignalSep q y ⟨(pervasive_rank_pos hF1 hF3).ne'⟩ θ ε) := by
  intro y
  obtain ⟨hp_top, _, _, _⟩ :=
    (hasPervasiveLoadings_def p LambdaLe LambdaGt SigmaLambda q).mp hF1
  obtain ⟨hFLe_pd, hFGt_pd, hSLLN_L, hSLLN_R⟩ :=
    (hasFactorSLLN_def θ fLe fGt SigmaFLe SigmaFGt).mp hF2
  have hF3' := (hasFactorRegimeSep_def p LambdaLe LambdaGt SigmaFLe SigmaFGt).mp hF3
  have hF4' := (hasNegligibleFactorError_def p e).mp hF4
  set s := factorSignal θ LambdaLe LambdaGt fLe fGt
  set x := factorObs θ LambdaLe LambdaGt fLe fGt e
  have hq : 0 < q := pervasive_rank_pos hF1 hF3
  have hbounds : ∀ {a b : ℝ},
      InLeftRegime θ a b ∨ InRightRegime θ a b → 0 ≤ a ∧ a < b ∧ b ≤ 1 := by
    rintro a b (hL | hR)
    · obtain ⟨ha, hab, hb⟩ := (inLeftRegime_def θ a b).mp hL
      exact ⟨ha, hab, hb.trans hθ.2.le⟩
    · obtain ⟨ha, hab, hb⟩ := (inRightRegime_def θ a b).mp hR
      exact ⟨hθ.1.le.trans ha, hab, hb⟩
  have hA1 : HasBoundedSecondMoment y θ := by
    rw [hasBoundedSecondMoment_def]
    set B := (Matrix.spectralNorm SigmaLambda + 1) *
      max (Matrix.spectralNorm SigmaFLe) (Matrix.spectralNorm SigmaFGt) + 1
    refine lt_of_le_of_lt (spectralCeiling_le y fun a b hba ↦ ?_) (EReal.coe_lt_top (B + 1))
    obtain ⟨ha, hab, hb⟩ := hbounds hba.inLeft_or_inRight
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hUhat, eventually_inv_mul_factorBlockMoment_signal_le hθ hF1 hF2 ha hab hb,
      (tendsto_inv_mul_crossMoment hθ hF1 hF2 hF4 ha hab hb).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (hF4' a b ha hab hb).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hUn hS hC hE
    rw [EReal.coe_le_coe_iff, empSecondMoment_rescaledPcaSignal, Matrix.spectralNorm_smul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    refine (mul_le_mul_of_nonneg_left
      (proj_spectralNorm_le_spectralNorm hUn.isOrthonormalCols (factorBlockMoment x n a b))
      (inv_nonneg.mpr (Nat.cast_nonneg (p n)))).trans ?_
    rw [show x = fun k t ↦ s k t + e k t by funext k t; simp [x, s], factorBlockMoment_add]
    have htri := mul_le_mul_of_nonneg_left
      ((Matrix.spectralNorm_add_le (factorBlockMoment s n a b + factorCrossMoment s e n a b)
        (factorBlockMoment e n a b)).trans
        (add_le_add (Matrix.spectralNorm_add_le (factorBlockMoment s n a b)
          (factorCrossMoment s e n a b)) le_rfl))
      (inv_nonneg.mpr (Nat.cast_nonneg (p n)))
    rw [mul_add, mul_add] at htri
    dsimp only [B, s] at htri ⊢; linarith
  have hwithin : withinSeparation y θ = 0 := by
    refine le_antisymm (withinSeparation_le y fun a₁ b₁ a₂ b₂ hsr ↦ ?_)
      (withinSeparation_nonneg y hθ)
    have hpair : ∀ {a₁ b₁ a₂ b₂ : ℝ} (h1 : 0 ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ 1)
        (h2 : 0 ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ 1) (R : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ),
        Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ *
          Matrix.spectralNorm (factorBlockMoment s n a₁ b₁ - R n)) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ *
          Matrix.spectralNorm (factorBlockMoment s n a₂ b₂ - R n)) Filter.atTop (nhds 0) →
        Filter.limsup (fun n ↦ (‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ : EReal))
          Filter.atTop ≤ 0 := fun {a₁ b₁ a₂ b₂} h1 h2 R ht1 ht2 ↦ by
      have htS : Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ * Matrix.spectralNorm
          (factorBlockMoment s n a₁ b₁ - factorBlockMoment s n a₂ b₂ - 0))
          Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Matrix.spectralNorm_nonneg _)) (fun n ↦ ?_) (by simpa only [add_zero] using ht1.add ht2)
        rw [sub_zero, show factorBlockMoment s n a₁ b₁ - factorBlockMoment s n a₂ b₂ =
          (factorBlockMoment s n a₁ b₁ - R n) - (factorBlockMoment s n a₂ b₂ - R n) by abel]
        simpa only [mul_add] using mul_le_mul_of_nonneg_left (Matrix.spectralNorm_sub_le _ _)
          (inv_nonneg.mpr (Nat.cast_nonneg (p n)))
      have ht := tendsto_empSecondMoment_sub_approx hθ hF1 hF2 hF4 Uhat hUhat h1 h2
        (fun _ ↦ 0) htS
      simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero] at ht
      rw [(EReal.tendsto_coe.mpr ht).limsup_eq]; rfl
    rcases sameRegimePairs_iff.mp hsr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hpair (hbounds (.inl h1)) (hbounds (.inl h2))
        (fun n ↦ regimeSignalMoment (LambdaLe n) SigmaFLe)
        (tendsto_inv_mul_signal_sub_regime hF1 LambdaLe SigmaFLe
          (fun _ ↦ (spectralNorm_Lambda_sq_le _ _).1) (fun n ↦ empSecondMoment fLe n a₁ b₁)
          (hSLLN_L a₁ b₁ h1) (factorBlockMoment_signal_left LambdaLe LambdaGt fLe fGt h1))
        (tendsto_inv_mul_signal_sub_regime hF1 LambdaLe SigmaFLe
          (fun _ ↦ (spectralNorm_Lambda_sq_le _ _).1) (fun n ↦ empSecondMoment fLe n a₂ b₂)
          (hSLLN_L a₂ b₂ h2) (factorBlockMoment_signal_left LambdaLe LambdaGt fLe fGt h2))
    · exact hpair (hbounds (.inr h1)) (hbounds (.inr h2))
        (fun n ↦ regimeSignalMoment (LambdaGt n) SigmaFGt)
        (tendsto_inv_mul_signal_sub_regime hF1 LambdaGt SigmaFGt
          (fun _ ↦ (spectralNorm_Lambda_sq_le _ _).2) (fun n ↦ empSecondMoment fGt n a₁ b₁)
          (hSLLN_R a₁ b₁ h1) (factorBlockMoment_signal_right LambdaLe LambdaGt fLe fGt h1))
        (tendsto_inv_mul_signal_sub_regime hF1 LambdaGt SigmaFGt
          (fun _ ↦ (spectralNorm_Lambda_sq_le _ _).2) (fun n ↦ empSecondMoment fGt n a₂ b₂)
          (hSLLN_R a₂ b₂ h2) (factorBlockMoment_signal_right LambdaLe LambdaGt fLe fGt h2))
  have hbetween : betweenSeparation y θ = Filter.liminf (fun n ↦ ((p n : ℝ)⁻¹ *
      ‖regimeSignalMoment (LambdaLe n) SigmaFLe -
        regimeSignalMoment (LambdaGt n) SigmaFGt‖ : EReal)) Filter.atTop := by
    have hSig_herm : ∀ n,
        (globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt).IsHermitian :=
      fun n ↦ by
        rw [globalSignalMoment_def]
        have hLe : (regimeSignalMoment (LambdaLe n) SigmaFLe).IsHermitian := by
          simpa only [regimeSignalMoment_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
            (hFLe_pd.posSemidef.mul_mul_conjTranspose_same (LambdaLe n)).isHermitian
        have hGt : (regimeSignalMoment (LambdaGt n) SigmaFGt).IsHermitian := by
          simpa only [regimeSignalMoment_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
            (hFGt_pd.posSemidef.mul_mul_conjTranspose_same (LambdaGt n)).isHermitian
        exact (hLe.smul (isSelfAdjoint_iff.mpr rfl)).add (hGt.smul (isSelfAdjoint_iff.mpr rfl))
    let Usig : ∀ n, Matrix (Fin (p n)) (Fin q) ℝ := fun n ↦
      if hqn : q ≤ p n then (exists_isLeadingEigenBasis (hSig_herm n) hqn).choose else 0
    have hUsig : ∀ᶠ n in Filter.atTop,
        IsLeadingEigenBasis (globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt)
          (Usig n) := (hp_top.eventually_ge_atTop q).mono fun n hqn ↦ by
      simp only [Usig, hqn, ↓reduceDIte]
      exact (exists_isLeadingEigenBasis (hSig_herm n) hqn).choose_spec
    obtain ⟨γ₀, hγ0, hgap_ev, _⟩ := globalSignal_eigengap_and_tail hθ hF1 hFLe_pd hFGt_pd hq
    have hDK : Filter.Tendsto (fun n ↦ Matrix.spectralNorm
        (Uhat n * (Uhat n)ᵀ - Usig n * (Usig n)ᵀ)) Filter.atTop (nhds 0) := by
      have hsub := tendsto_inv_mul_globalSignalMoment_sub hθ hF1 hF2 hF4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero, zero_div] using
          ((hsub.const_mul (Real.sqrt q)).const_mul 2).div_const γ₀)
        (Filter.Eventually.of_forall fun _ ↦ Matrix.spectralNorm_nonneg _) ?_
      filter_upwards [hgap_ev, hUsig, hUhat] with n ⟨hp, hqn, _, hgap⟩ hUs hUh
      have hpos : (0 : ℝ) < (p n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp)
      have hdk := dk_projection_spectralNorm_le hqn (isLeadingEigenBasis_smul_pos hpos hUs)
        (isLeadingEigenBasis_smul_pos hpos hUh) hγ0 hgap
      rwa [← smul_sub, Matrix.spectralNorm_smul, abs_of_nonneg hpos.le] at hdk
    set A_Xi := Matrix.fromBlocks SigmaFLe 0 0 (-SigmaFGt)
    set Xi : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ := fun n ↦
      regimeSignalMoment (LambdaLe n) SigmaFLe - regimeSignalMoment (LambdaGt n) SigmaFGt
    have hXi_proj : Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ *
        ‖(Uhat n * (Uhat n)ᵀ) * Xi n * (Uhat n * (Uhat n)ᵀ) - Xi n‖) Filter.atTop (nhds 0) := by
      have hperv := pervasive_projection_tendsto_zero hθ hF1 hFLe_pd hFGt_pd Usig hUsig A_Xi
      have ht_Xi_norm : Filter.Tendsto (fun n ↦ (Real.sqrt ((qLe + qGt : ℕ) : ℝ) *
          Matrix.spectralNorm A_Xi * ((p n : ℝ)⁻¹ *
            Matrix.spectralNorm (combinedLoading (LambdaLe n) (LambdaGt n)) ^ 2)) *
          Matrix.spectralNorm (Uhat n * (Uhat n)ᵀ - Usig n * (Usig n)ᵀ))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using
          (((tendsto_inv_mul_spectralNorm_combinedLoading_sq hF1).const_mul
            (Real.sqrt ((qLe + qGt : ℕ) : ℝ) * Matrix.spectralNorm A_Xi)).mul hDK)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero, add_zero] using (ht_Xi_norm.const_mul 2).add hperv)
        (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _)) ?_
      filter_upwards [hUhat, hUsig] with n hUh hUs
      set Ph := Uhat n * (Uhat n)ᵀ; set Ps := Usig n * (Usig n)ᵀ
      have hPh1 : Matrix.spectralNorm Ph ≤ 1 :=
        hUh.isOrthonormalCols.spectralNorm_mul_transpose_self_le_one
      have hPs1 : Matrix.spectralNorm Ps ≤ 1 :=
        hUs.isOrthonormalCols.spectralNorm_mul_transpose_self_le_one
      have h1 : ‖Ph * Xi n * Ph - Ps * Xi n * Ps‖ ≤
          2 * ‖Xi n‖ * Matrix.spectralNorm (Ph - Ps) := by
        rw [show Ph * Xi n * Ph - Ps * Xi n * Ps =
          (Ph - Ps) * Xi n * Ph + Ps * (Xi n * (Ph - Ps)) by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel]
        have ha : ‖(Ph - Ps) * Xi n * Ph‖ ≤ ‖Xi n‖ * Matrix.spectralNorm (Ph - Ps) :=
          ((Matrix.frobenius_norm_mul_le_mul_spectralNorm _ Ph).trans
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _)
              (Matrix.spectralNorm_nonneg _))).trans <| by
          calc Matrix.spectralNorm (Ph - Ps) * ‖Xi n‖ * Matrix.spectralNorm Ph
              ≤ Matrix.spectralNorm (Ph - Ps) * ‖Xi n‖ * 1 :=
                mul_le_mul_of_nonneg_left hPh1 (mul_nonneg (Matrix.spectralNorm_nonneg _)
                  (norm_nonneg _))
            _ = ‖Xi n‖ * Matrix.spectralNorm (Ph - Ps) := by ring
        have hb : ‖Ps * (Xi n * (Ph - Ps))‖ ≤ ‖Xi n‖ * Matrix.spectralNorm (Ph - Ps) :=
          ((Matrix.frobenius_norm_mul_le_spectralNorm_mul Ps _).trans
            (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _)
              (Matrix.spectralNorm_nonneg _))).trans <| by
          calc Matrix.spectralNorm Ps * (‖Xi n‖ * Matrix.spectralNorm (Ph - Ps))
              ≤ 1 * (‖Xi n‖ * Matrix.spectralNorm (Ph - Ps)) :=
                mul_le_mul_of_nonneg_right hPs1 (mul_nonneg (norm_nonneg _)
                  (Matrix.spectralNorm_nonneg _))
            _ = ‖Xi n‖ * Matrix.spectralNorm (Ph - Ps) := one_mul _
        linarith [norm_add_le ((Ph - Ps) * Xi n * Ph) (Ps * (Xi n * (Ph - Ps)))]
      have hXi_bd := frobenius_combinedLoading_quad_le (LambdaLe n) (LambdaGt n) A_Xi
      rw [← regimeSignalMoment_sub_eq_combinedLoading] at hXi_bd
      have htri : ‖Ph * Xi n * Ph - Xi n‖ ≤
          ‖Ph * Xi n * Ph - Ps * Xi n * Ps‖ + ‖Xi n - Ps * Xi n * Ps‖ := by
        simpa only [sub_add_sub_cancel, norm_sub_rev (Xi n) (Ps * Xi n * Ps)] using
          norm_add_le (Ph * Xi n * Ph - Ps * Xi n * Ps) (Ps * Xi n * Ps - Xi n)
      have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (Nat.cast_nonneg (p n)))
      rw [mul_add] at hmul
      have hsecond : ‖Xi n - Ps * Xi n * Ps‖ =
          ‖combinedLoading (LambdaLe n) (LambdaGt n) * A_Xi *
              (combinedLoading (LambdaLe n) (LambdaGt n))ᵀ -
            Ps * (combinedLoading (LambdaLe n) (LambdaGt n) * A_Xi *
              (combinedLoading (LambdaLe n) (LambdaGt n))ᵀ) * Ps‖ := by
        dsimp only [Xi, A_Xi]; rw [regimeSignalMoment_sub_eq_combinedLoading]
      rw [hsecond] at hmul
      have hfirst : (p n : ℝ)⁻¹ * ‖Ph * Xi n * Ph - Ps * Xi n * Ps‖ ≤
          2 * (Real.sqrt ((qLe + qGt : ℕ) : ℝ) * Matrix.spectralNorm A_Xi *
            ((p n : ℝ)⁻¹ * Matrix.spectralNorm (combinedLoading (LambdaLe n) (LambdaGt n)) ^ 2) *
            Matrix.spectralNorm (Ph - Ps)) := by
        have h1' := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg (p n)))
        have h2' := mul_le_mul_of_nonneg_left hXi_bd (inv_nonneg.mpr (Nat.cast_nonneg (p n)))
        have h3' := mul_le_mul_of_nonneg_right h2' (Matrix.spectralNorm_nonneg (Ph - Ps))
        linarith
      linarith
    have hlim : ∀ a₁ b₁ a₂ b₂ : ℝ, CrossRegimePairs θ a₁ b₁ a₂ b₂ → Filter.liminf (fun n ↦
        (‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ : EReal)) Filter.atTop =
        Filter.liminf (fun n ↦ ((p n : ℝ)⁻¹ * ‖Xi n‖ : EReal)) Filter.atTop := by
      intro a₁ b₁ a₂ b₂ hcr; obtain ⟨h1, h2⟩ := crossRegimePairs_iff.mp hcr
      have htL := tendsto_inv_mul_signal_sub_regime hF1 LambdaLe SigmaFLe
        (fun _ ↦ (spectralNorm_Lambda_sq_le _ _).1) (fun n ↦ empSecondMoment fLe n a₁ b₁)
        (hSLLN_L a₁ b₁ h1) (factorBlockMoment_signal_left LambdaLe LambdaGt fLe fGt h1)
      have htR := tendsto_inv_mul_signal_sub_regime hF1 LambdaGt SigmaFGt
        (fun _ ↦ (spectralNorm_Lambda_sq_le _ _).2) (fun n ↦ empSecondMoment fGt n a₂ b₂)
        (hSLLN_R a₂ b₂ h2) (factorBlockMoment_signal_right LambdaLe LambdaGt fLe fGt h2)
      have htS : Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ * Matrix.spectralNorm
          (factorBlockMoment s n a₁ b₁ - factorBlockMoment s n a₂ b₂ - Xi n))
          Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Matrix.spectralNorm_nonneg _)) (fun n ↦ ?_) (by simpa only [add_zero] using htL.add htR)
        rw [show factorBlockMoment s n a₁ b₁ - factorBlockMoment s n a₂ b₂ - Xi n =
          (factorBlockMoment s n a₁ b₁ - regimeSignalMoment (LambdaLe n) SigmaFLe) -
            (factorBlockMoment s n a₂ b₂ - regimeSignalMoment (LambdaGt n) SigmaFGt) by
          dsimp only [Xi]; abel]
        simpa only [mul_add] using mul_le_mul_of_nonneg_left (Matrix.spectralNorm_sub_le _ _)
          (inv_nonneg.mpr (Nat.cast_nonneg (p n)))
      have htA := tendsto_empSecondMoment_sub_approx hθ hF1 hF2 hF4 Uhat hUhat
        (hbounds (.inl h1)) (hbounds (.inr h2)) Xi htS
      refine ereal_liminf_eq_of_sub_tendsto_zero (tendsto_zero_iff_norm_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa only [add_zero] using htA.add hXi_proj)
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [hUhat] with n hUh
      have heq : ‖(p n : ℝ)⁻¹ • ((Uhat n)ᵀ * Xi n * Uhat n)‖ =
          (p n : ℝ)⁻¹ * ‖(Uhat n * (Uhat n)ᵀ) * Xi n * (Uhat n * (Uhat n)ᵀ)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
          proj_frobeniusNorm_eq_proj_projector hUh.isOrthonormalCols]
      rw [Real.norm_eq_abs]
      have htri1 := abs_norm_sub_norm_le (empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂)
        ((p n : ℝ)⁻¹ • ((Uhat n)ᵀ * Xi n * Uhat n))
      have htri2 := mul_le_mul_of_nonneg_left
        (abs_norm_sub_norm_le ((Uhat n * (Uhat n)ᵀ) * Xi n * (Uhat n * (Uhat n)ᵀ)) (Xi n))
        (inv_nonneg.mpr (Nat.cast_nonneg (p n)))
      rw [heq] at htri1
      have habs : |‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ -
            (p n : ℝ)⁻¹ * ‖Xi n‖| ≤
          |‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ -
            (p n : ℝ)⁻¹ * ‖(Uhat n * (Uhat n)ᵀ) * Xi n * (Uhat n * (Uhat n)ᵀ)‖| +
          |(p n : ℝ)⁻¹ * ‖(Uhat n * (Uhat n)ᵀ) * Xi n * (Uhat n * (Uhat n)ᵀ)‖ -
            (p n : ℝ)⁻¹ * ‖Xi n‖| := abs_sub_le _ _ _
      have h3 : |(p n : ℝ)⁻¹ * ‖(Uhat n * (Uhat n)ᵀ) * Xi n * (Uhat n * (Uhat n)ᵀ)‖ -
            (p n : ℝ)⁻¹ * ‖Xi n‖| =
          (p n : ℝ)⁻¹ * |‖(Uhat n * (Uhat n)ᵀ) * Xi n * (Uhat n * (Uhat n)ᵀ)‖ - ‖Xi n‖| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (p n)))]
      rw [h3] at habs; linarith
    exact le_antisymm ((betweenSeparation_le y (crossRegimePairs_endpoints hθ)).trans
      (hlim 0 θ θ 1 (crossRegimePairs_endpoints hθ)).le)
      (betweenSeparation_ge y fun a₁ b₁ a₂ b₂ hcr ↦ (hlim a₁ b₁ a₂ b₂ hcr).ge)
  refine ⟨hA1, hwithin, hbetween, fun ε hε ↦ ?_⟩
  rw [@hasAposterioriSignalSep_def q y ⟨hq.ne'⟩ θ ε, hwithin, mul_zero]
  exact EReal.mul_pos (EReal.mul_pos (EReal.coe_pos.mpr (sqrt_theta_one_sub_theta_pos hθ))
    (Right.add_pos_of_nonneg_of_pos (@spectralFloor_nonneg q y ⟨hq.ne'⟩ θ)
      (EReal.coe_pos.mpr hε))) (hbetween.symm ▸ hF3')

open scoped Matrix.Norms.Frobenius in
/-- Convenience variant of `prop_projected_slln_factor` with `[NeZero q]` in scope so callers can
use `HasAposterioriSignalSep y θ ε` directly. -/
theorem prop_projected_slln_factor' {p : ℕ → ℕ} {qLe qGt q : ℕ} [NeZero q]
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {fLe : ∀ n, Fin n → Fin qLe → ℝ} {fGt : ∀ n, Fin n → Fin qGt → ℝ}
    {e : ∀ n, Fin n → Fin (p n) → ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    {SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ} {SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q)
    (hF2 : HasFactorSLLN θ fLe fGt SigmaFLe SigmaFGt)
    (hF3 : HasFactorRegimeSep p LambdaLe LambdaGt SigmaFLe SigmaFGt)
    (hF4 : HasNegligibleFactorError p e)
    (Uhat : ∀ n, Matrix (Fin (p n)) (Fin q) ℝ)
    (hUhat : ∀ᶠ n in Filter.atTop,
      IsLeadingEigenBasis (TauCeti.sampleSecondMoment (factorObs θ LambdaLe LambdaGt fLe fGt e n))
        (Uhat n)) :
    let y := rescaledPcaSignal Uhat (factorObs θ LambdaLe LambdaGt fLe fGt e)
    HasBoundedSecondMoment y θ ∧
    withinSeparation y θ = 0 ∧
    betweenSeparation y θ = Filter.liminf (fun n ↦ ((p n : ℝ)⁻¹ *
      ‖regimeSignalMoment (LambdaLe n) SigmaFLe -
        regimeSignalMoment (LambdaGt n) SigmaFGt‖ : EReal)) Filter.atTop ∧
    (∀ ε : ℝ, 0 < ε → HasAposterioriSignalSep y θ ε) := by
  obtain ⟨h1, h2, h3, h4⟩ := prop_projected_slln_factor hθ hF1 hF2 hF3 hF4 Uhat hUhat
  exact ⟨h1, h2, h3, fun ε hε ↦ by
    simpa only [Subsingleton.elim (⟨(pervasive_rank_pos hF1 hF3).ne'⟩ : NeZero q) inferInstance]
      using h4 ε hε⟩

end Papers.arxiv_2609_12271
