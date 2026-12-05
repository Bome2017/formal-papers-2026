module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabir Burman, Xiucai Ding, Robert H.
   Shumway, "Phase transitions and approximations of mean squared error for state-space models
   with fractional differencing", arXiv:2609.06727, https://arxiv.org/abs/2609.06727. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2609_06727.FractionalComparison

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Papers.arxiv_2609_06727.RiemannAsymptotics
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Bounded-Variation Jordan Decomposition and Resolvent Trace Approximations

This module proves the bounded-variation Jordan decomposition on `[0, π]` and the uniform
(independent of both `n` and `ν > 0`) trace approximations for the quadratic resolvent form
`(I + ν Sᵀ S)⁻² R_n(g)` and the bias resolvent form `ν Sᵀ S (I + ν Sᵀ S)⁻²`, verified under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_06727.boundedVariation_jordan_antitone_decomp`: Jordan decomposition of
  a bounded-variation function on `[0, π]` into two bounded, nonnegative, antitone functions.
- `Papers.arxiv_2609_06727.thm_aux_trace_approx_quad`: uniform `O(1)` approximation of
  `tr((I + ν Sᵀ S)⁻² R_n(g))` by `∑_j g(x_j) (1 + ν s(x_j)^d)⁻²` for any `g` of bounded
  variation on `[0, π]`.
- `Papers.arxiv_2609_06727.thm_aux_trace_approx_bias`: uniform `O(1)` approximation of
  `tr(ν Sᵀ S (I + ν Sᵀ S)⁻²)` by `∑_j ν s(x_j)^d (1 + ν s(x_j)^d)⁻²`.

## Source correspondence

Corresponds to `manu.tex` (`arXiv:2609.06727v1`), Appendix B.1:
- Lemma B.4 (`\label{thm_aux_trace_approx}`, lines 1934--2086): Jordan BV decomposition
  (lines 1963--1975), quadratic trace approximation (`thm_aux_trace_approx_quad`), and bias
  trace approximation (`thm_aux_trace_approx_bias`, lines 2043--2086).

## Formalization Notes

See `README.md#formalization-notes` (Section 2) and `Errata.lean` for the repaired
exponent factor `s(p)^ℓ` used in the upper finite-rank comparison step.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06727

open Finset Matrix
open scoped InnerProductSpace MatrixOrder Real

/-! ### 1. Jordan Bounded-Variation Decomposition on `[0, π]` -/

/-- Jordan decomposition on `[0, π]`: every function `g : ℝ → ℝ` of bounded variation on
`[0, π]` decomposes on `[0, π]` as `g = g₁ - g₂`, where `g₁` and `g₂` are bounded in `[0, M]`
and antitone on `[0, π]`. -/
theorem boundedVariation_jordan_antitone_decomp {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Set.Icc 0 Real.pi)) :
    ∃ g₁ g₂ : ℝ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      (∀ u ∈ Set.Icc 0 Real.pi, g u = g₁ u - g₂ u) ∧
      (∀ u ∈ Set.Icc 0 Real.pi, 0 ≤ g₁ u ∧ g₁ u ≤ M) ∧
      (∀ u ∈ Set.Icc 0 Real.pi, 0 ≤ g₂ u ∧ g₂ u ≤ M) ∧
      AntitoneOn g₁ (Set.Icc 0 Real.pi) ∧
      AntitoneOn g₂ (Set.Icc 0 Real.pi) := by
  let V : ℝ → ℝ := fun u ↦ (eVariationOn g (Set.Icc 0 u)).toReal
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hV_fin : ∀ u ∈ Set.Icc 0 Real.pi, eVariationOn g (Set.Icc 0 u) ≠ ⊤ := fun u hu ↦
    ne_top_of_le_ne_top hg (eVariationOn.mono g (Set.Icc_subset_Icc_right hu.2))
  have hV_nonneg : ∀ u : ℝ, 0 ≤ V u := fun _ ↦ ENNReal.toReal_nonneg
  have hV_mono : MonotoneOn V (Set.Icc 0 Real.pi) := fun u hu v hv huv ↦
    ENNReal.toReal_mono (hV_fin v hv) (eVariationOn.mono g (Set.Icc_subset_Icc_right huv))
  have hV_diff : ∀ u ∈ Set.Icc 0 Real.pi, ∀ v ∈ Set.Icc 0 Real.pi, u ≤ v →
      |g v - g u| ≤ V v - V u := fun u hu v hv huv ↦ by
    have hadd : eVariationOn g (Set.Icc 0 u) + eVariationOn g (Set.Icc u v) =
        eVariationOn g (Set.Icc 0 v) := by
      have h1 := eVariationOn.Icc_add_Icc g (s := Set.Icc 0 Real.pi) hu.1 huv hu
      have hs1 : Set.Icc 0 Real.pi ∩ Set.Icc 0 u = Set.Icc 0 u :=
        Set.inter_eq_right.mpr (Set.Icc_subset_Icc_right hu.2)
      have hs2 : Set.Icc 0 Real.pi ∩ Set.Icc u v = Set.Icc u v :=
        Set.inter_eq_right.mpr (Set.Icc_subset_Icc hu.1 hv.2)
      have hs3 : Set.Icc 0 Real.pi ∩ Set.Icc 0 v = Set.Icc 0 v :=
        Set.inter_eq_right.mpr (Set.Icc_subset_Icc_right hv.2)
      rwa [hs1, hs2, hs3] at h1
    have huv_fin : eVariationOn g (Set.Icc u v) ≠ ⊤ :=
      ne_top_of_le_ne_top hg (eVariationOn.mono g (Set.Icc_subset_Icc hu.1 hv.2))
    have hVsub : V v - V u = (eVariationOn g (Set.Icc u v)).toReal := by
      dsimp [V]
      have hreal := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (hV_fin u hu) huv_fin] at hreal
      linarith
    rw [hVsub]
    have hbv_uv : BoundedVariationOn g (Set.Icc u v) := hg.mono (Set.Icc_subset_Icc hu.1 hv.2)
    simpa [Real.dist_eq] using
      hbv_uv.dist_le (Set.right_mem_Icc.mpr huv) (Set.left_mem_Icc.mpr huv)
  let M₀ : ℝ := |g 0| + V Real.pi
  have hM₀_nonneg : 0 ≤ M₀ := add_nonneg (abs_nonneg _) (hV_nonneg _)
  have hg_abs : ∀ u ∈ Set.Icc 0 Real.pi, |g u| ≤ M₀ := fun u hu ↦ by
    have hd := hV_diff 0 ⟨le_rfl, hpi⟩ u hu hu.1
    have hVu : V u ≤ V Real.pi := hV_mono hu ⟨hpi, le_rfl⟩ hu.2
    have hV0 : 0 ≤ V 0 := hV_nonneg 0
    have htri : |g u| ≤ |g u - g 0| + |g 0| := by
      calc |g u| = |(g u - g 0) + g 0| := by ring_nf
        _ ≤ |g u - g 0| + |g 0| := abs_add_le _ _
    linarith
  let g₂ : ℝ → ℝ := fun u ↦ V Real.pi - V u + M₀
  let g₁ : ℝ → ℝ := fun u ↦ g u + g₂ u
  refine ⟨g₁, g₂, V Real.pi + 2 * M₀, by linarith [hV_nonneg Real.pi], ?_, ?_, ?_, ?_, ?_⟩
  · intro u _; dsimp [g₁]; ring
  · intro u hu
    have hgu := abs_le.mp (hg_abs u hu)
    have hVu_le : V u ≤ V Real.pi := hV_mono hu ⟨hpi, le_rfl⟩ hu.2
    have hVu_ge : 0 ≤ V u := hV_nonneg u
    dsimp [g₁, g₂]; constructor <;> linarith
  · intro u hu
    have hVu_le : V u ≤ V Real.pi := hV_mono hu ⟨hpi, le_rfl⟩ hu.2
    have hVu_ge : 0 ≤ V u := hV_nonneg u
    dsimp [g₂]; constructor <;> linarith
  · intro u hu v hv huv
    have hd := (abs_le.mp (hV_diff u hu v hv huv)).2
    dsimp [g₁, g₂]; linarith
  · intro u hu v hv huv
    have hm := hV_mono hu hv huv
    dsimp [g₂]; linarith

/-! ### 2. DST-I Diagonalized Matrix Algebra and Eigenbasis Helpers -/

private noncomputable def dstDiag (n : ℕ) (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  dstOneMatrix n * Matrix.diagonal w * dstOneMatrix n

private lemma dstDiag_one (n : ℕ) : dstDiag n 1 = 1 := by
  simp [dstDiag, dstOneMatrix_mul_self]

private lemma dstDiag_add (n : ℕ) (v w : Fin n → ℝ) :
    dstDiag n v + dstDiag n w = dstDiag n (v + w) := by
  dsimp [dstDiag]
  have hd : Matrix.diagonal v + Matrix.diagonal w = Matrix.diagonal (v + w) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [← Matrix.add_mul, ← Matrix.mul_add, hd]

private lemma dstDiag_smul (n : ℕ) (c : ℝ) (w : Fin n → ℝ) :
    c • dstDiag n w = dstDiag n (c • w) := by
  dsimp [dstDiag]
  have hd : c • Matrix.diagonal w = Matrix.diagonal (c • w) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, hd]

private lemma dstDiag_mul (n : ℕ) (v w : Fin n → ℝ) :
    dstDiag n v * dstDiag n w = dstDiag n (v * w) := by
  dsimp [dstDiag]
  calc
    dstOneMatrix n * diagonal v * dstOneMatrix n *
        (dstOneMatrix n * diagonal w * dstOneMatrix n)
      = dstOneMatrix n * diagonal v * (dstOneMatrix n * dstOneMatrix n) *
          diagonal w * dstOneMatrix n := by simp only [Matrix.mul_assoc]
    _ = dstOneMatrix n * (diagonal v * diagonal w) * dstOneMatrix n := by
        rw [dstOneMatrix_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = dstOneMatrix n * diagonal (v * w) * dstOneMatrix n := by
        rw [Matrix.diagonal_mul_diagonal]; rfl

private lemma dstDiag_pow (n : ℕ) (w : Fin n → ℝ) (k : ℕ) :
    dstDiag n w ^ k = dstDiag n (w ^ k) := by
  induction k with
  | zero => simpa using (dstDiag_one n).symm
  | succ m ih => rw [pow_succ, ih, dstDiag_mul, pow_succ]

private lemma dstDiag_inv (n : ℕ) {w : Fin n → ℝ} (hw : ∀ t, w t ≠ 0) :
    (dstDiag n w)⁻¹ = dstDiag n (fun t ↦ (w t)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [dstDiag_mul]
  have hmul : w * (fun t ↦ (w t)⁻¹) = 1 := funext fun t ↦ mul_inv_cancel₀ (hw t)
  rw [hmul, dstDiag_one]

private lemma dstDiag_isHermitian (n : ℕ) (w : Fin n → ℝ) : (dstDiag n w).IsHermitian := by
  have h1 := Matrix.isHermitian_conjTranspose_mul_mul (dstOneMatrix n)
    (Matrix.isHermitian_diagonal w)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_dstOneMatrix n).eq] at h1
  exact h1

private lemma dstDiag_posSemidef (n : ℕ) {w : Fin n → ℝ} (hw : ∀ t, 0 ≤ w t) :
    (dstDiag n w).PosSemidef := by
  have h1 := (Matrix.PosSemidef.diagonal hw).conjTranspose_mul_mul_same (dstOneMatrix n)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_dstOneMatrix n).eq] at h1
  exact h1

private lemma dstDiag_posDef (n : ℕ) {w : Fin n → ℝ} (hw : ∀ t, 0 < w t) :
    (dstDiag n w).PosDef := by
  have hinj : Function.Injective (dstOneMatrix n).mulVec := fun x y hxy ↦ by
    have := congrArg (dstOneMatrix n).mulVec hxy
    simpa [Matrix.mulVec_mulVec, dstOneMatrix_mul_self] using this
  have h1 := (Matrix.PosDef.diagonal hw).conjTranspose_mul_mul_same hinj
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_dstOneMatrix n).eq] at h1
  exact h1

private lemma poissonTridiagEig_eq_symbolS_gridPoint_rev (n : ℕ) (t : Fin n) :
    poissonTridiagEig n t = symbolS (gridPoint n (Fin.rev t)) := by
  rw [poissonTridiagEig_eq_two_sub_two_cos, symbolS_def, gridPoint_rev]
  have harg : ((t.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
      Real.pi * ((t.1 : ℝ) + 1) / ((n : ℝ) + 1) := by ring
  rw [harg]; ring

private noncomputable def dstUnitary (n : ℕ) : Matrix.unitaryGroup (Fin n) ℝ :=
  ⟨dstOneMatrix n, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_dstOneMatrix n).eq,
      dstOneMatrix_mul_self]⟩

private noncomputable def dstBasis (n : ℕ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).map
    (Matrix.UnitaryGroup.toLinearIsometryEquiv (dstUnitary n))

private lemma toEuclideanLin_mul_apply_local {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  change (Matrix.toLpLin 2 2 (A * B)) v = (Matrix.toLpLin 2 2 A) ((Matrix.toLpLin 2 2 B) v)
  rw [Matrix.toLpLin_mul 2 2 2 A B, LinearMap.comp_apply]

private lemma ofLp_toEuclideanLin_local {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  rfl

private lemma dotProduct_mulVec_eq_inner_local {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    dotProduct v.ofLp (A *ᵥ v.ofLp) = ⟪v, A.toEuclideanLin v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toEuclideanLin_local,
    dotProduct_comm]

private lemma toEuclideanLin_dstDiag_dstBasis (n : ℕ) (w : Fin n → ℝ) (t : Fin n) :
    (dstDiag n w).toEuclideanLin (dstBasis n t) = w t • dstBasis n t := by
  have hbasis : dstBasis n t =
      (dstOneMatrix n).toEuclideanLin (EuclideanSpace.single t (1 : ℝ)) := by
    rw [dstBasis, OrthonormalBasis.map_apply]
    change (Matrix.UnitaryGroup.toLinearIsometryEquiv (dstUnitary n))
      (EuclideanSpace.basisFun (Fin n) ℝ t) = _
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, EuclideanSpace.basisFun_apply]
    rfl
  have hdiag : (Matrix.diagonal w).toEuclideanLin (EuclideanSpace.single t (1 : ℝ)) =
      w t • EuclideanSpace.single t (1 : ℝ) := by
    apply WithLp.ofLp_injective 2
    change (Matrix.diagonal w) *ᵥ (Pi.single t (1 : ℝ)) = w t • Pi.single t (1 : ℝ)
    ext i
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with hi
    · subst hi; simp
    · simp
  rw [hbasis]
  dsimp only [dstDiag]
  rw [toEuclideanLin_mul_apply_local, toEuclideanLin_mul_apply_local,
    ← toEuclideanLin_mul_apply_local (dstOneMatrix n) (dstOneMatrix n),
    dstOneMatrix_mul_self, Matrix.toLpLin_one, LinearMap.id_apply, hdiag, map_smul]

private lemma toEuclideanLin_dstDiag_mem_spanIndices {n : ℕ} (w : Fin n → ℝ)
    (s : Set (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (dstBasis n).spanIndices s) :
    (dstDiag n w).toEuclideanLin x ∈ (dstBasis n).spanIndices s := by
  rw [OrthonormalBasis.mem_spanIndices_iff] at hx ⊢
  intro i hi
  rw [OrthonormalBasis.repr_apply_apply]
  have hsym := (isSymmetric_toEuclideanLin_iff (A := dstDiag n w)).mpr (dstDiag_isHermitian n w)
  rw [← hsym (dstBasis n i) x, toEuclideanLin_dstDiag_dstBasis, inner_smul_left,
    conj_trivial, ← OrthonormalBasis.repr_apply_apply, hx i hi, mul_zero]

/-! ### 3. Spectral Positive-Part Bound, Eigenvalue Sums, and Subspace Intersections -/

private noncomputable def eigFin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin n) : ℝ :=
  hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

private lemma eigFin_eq_isSymmetric_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    eigFin hA i =
      (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin i := by
  dsimp [eigFin, Matrix.IsHermitian.eigenvalues₀]
  symm
  exact (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_cast
    finrank_euclideanSpace_fin finrank_euclideanSpace (Fintype.card_fin n).symm i

private lemma eigFin_nonneg_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (i : Fin n) :
    0 ≤ eigFin hA.isHermitian i :=
  hA.eigenvalues₀_nonneg _

private lemma trace_eq_sum_eigFin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    A.trace = ∑ i : Fin n, eigFin hA i := by
  rw [hA.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have h1 : (∑ i : Fin n, hA.eigenvalues i) =
      ∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i :=
    Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun i ↦ by
      simp [Matrix.IsHermitian.eigenvalues]
  rw [h1]
  exact Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_fin n)).toEquiv _ _ fun i ↦ by
    simp [eigFin]

private lemma eigFin_le_of_re_inner_le {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) {M : ℝ}
    (hM : ∀ z : EuclideanSpace ℝ (Fin n), ⟪z, H.toEuclideanLin z⟫_ℝ ≤ M * ‖z‖ ^ 2)
    (i : Fin n) :
    eigFin hH i ≤ M := by
  rw [eigFin_eq_isSymmetric_eigenvalues]
  have hH_sym := isSymmetric_toEuclideanLin_iff.mpr hH
  obtain ⟨V, hV_dim, hV_ge⟩ :=
    hH_sym.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace_fin i
  have hne_bot : V ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hV_dim
    omega
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let z : EuclideanSpace ℝ (Fin n) := (‖z₀‖)⁻¹ • z₀
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₀_ne)]
  have h1 : hH_sym.eigenvalues finrank_euclideanSpace_fin i ≤ ⟪z, H.toEuclideanLin z⟫_ℝ := by
    simpa only [real_inner_comm, RCLike.re_to_real] using hV_ge z (V.smul_mem _ hz₀_mem) hz_norm
  have h2 := hM z
  rw [hz_norm, one_pow, mul_one] at h2
  exact h1.trans h2

private lemma exists_posSemidef_ge_rank_le {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsHermitian) :
    ∃ Epos : Matrix (Fin n) (Fin n) ℝ, Epos.PosSemidef ∧ E ≤ Epos ∧ Epos.rank ≤ E.rank := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hE.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let dpos : Fin n → ℝ := fun i ↦ max (hE.eigenvalues i) 0
  let Epos : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal dpos * Uᴴ
  refine ⟨Epos, ?_, ?_, ?_⟩
  · have hdiag : (Matrix.diagonal dpos).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ le_max_right _ _
    have hc := hdiag.mul_mul_conjTranspose_same U
    simpa [Epos, Matrix.mul_assoc] using hc
  · have hspec : E = U * Matrix.diagonal hE.eigenvalues * Uᴴ := by
      have hs := hE.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
      simpa [U, Function.comp_def] using hs
    have hdiff : Epos - E = U * Matrix.diagonal (fun i ↦ dpos i - hE.eigenvalues i) * Uᴴ := by
      dsimp only [Epos]
      conv_lhs => rw [hspec]
      have hsub_d : Matrix.diagonal dpos - Matrix.diagonal hE.eigenvalues =
          Matrix.diagonal (fun i ↦ dpos i - hE.eigenvalues i) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, hsub_d]
    rw [Matrix.le_iff, hdiff]
    have hdiag : (Matrix.diagonal (fun i ↦ dpos i - hE.eigenvalues i)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (le_max_left _ _)
    simpa [Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same U
  · have hr1 : Epos.rank ≤ (Matrix.diagonal dpos).rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    rw [Matrix.rank_diagonal] at hr1
    rw [hE.rank_eq_card_non_zero_eigs]
    refine hr1.trans (Fintype.card_le_of_injective
      (fun p : {i : Fin n // dpos i ≠ 0} ↦ ⟨p.1, fun hz ↦ p.2 (by simp [dpos, hz])⟩)
      fun a b h ↦ Subtype.ext (congrArg (fun x : {i : Fin n // hE.eigenvalues i ≠ 0} ↦ x.1) h))

private lemma finrank_ker_toEuclideanLin_add_rank (n : ℕ) (E : Matrix (Fin n) (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.ker E.toEuclideanLin) + E.rank = n := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, add_comm]
  simpa [finrank_euclideanSpace_fin] using LinearMap.finrank_range_add_finrank_ker E.toEuclideanLin

private lemma exists_unit_mem_spanIndices_Iic_inter_comap_ker {n r : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {E H : Matrix (Fin n) (Fin n) ℝ} (hEr : E.rank ≤ r) (hH : H.IsHermitian)
    {k : Fin n} (hrk : r ≤ k.1) :
    ∃ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 1 ∧
      z ∈ (dstBasis n).spanIndices (Set.Iic k : Set (Fin n)) ∧
      L z ∈ LinearMap.ker E.toEuclideanLin ∧
      ⟪z, H.toEuclideanLin z⟫_ℝ ≤ eigFin hH ⟨k.1 - r, by omega⟩ := by
  let Uk : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (dstBasis n).spanIndices (Set.Iic k : Set (Fin n))
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (LinearMap.ker E.toEuclideanLin).comap L
  have hUk_dim : Module.finrank ℝ Uk = k.1 + 1 := by
    have hs : (Set.Iic k : Set (Fin n)) = ↑(Finset.Iic k) := by simp
    rw [show Uk = (dstBasis n).spanIndices ↑(Finset.Iic k) by rw [← hs],
      (dstBasis n).finrank_spanIndices, Fin.card_Iic]
  have hK_dim : n - r ≤ Module.finrank ℝ K := by
    have hcomap := Submodule.finrank_add_finrank_le_finrank_comap_add_finrank L
      (LinearMap.ker E.toEuclideanLin)
    rw [finrank_euclideanSpace_fin] at hcomap
    change n + Module.finrank ℝ ↥(LinearMap.ker E.toEuclideanLin) ≤
      Module.finrank ℝ ↥K + n at hcomap
    have hker := finrank_ker_toEuclideanLin_add_rank n E
    omega
  have hW_dim : (k.1 - r) + 1 ≤ Module.finrank ℝ ↥(Uk ⊓ K) := by
    have hlat := Submodule.finrank_sup_add_finrank_inf_eq Uk K
    have hsup : Module.finrank ℝ ↥(Uk ⊔ K) ≤ n := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (Uk ⊔ K)
    omega
  let kidx : Fin n := ⟨k.1 - r, by omega⟩
  have hH_sym := isSymmetric_toEuclideanLin_iff.mpr hH
  obtain ⟨z, hzW, hz_norm, hz_le⟩ :=
    hH_sym.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank finrank_euclideanSpace_fin
      kidx (Uk ⊓ K) hW_dim
  rw [Submodule.mem_inf] at hzW
  refine ⟨z, hz_norm, hzW.1, hzW.2, ?_⟩
  rw [eigFin_eq_isSymmetric_eigenvalues]
  simpa only [real_inner_comm, RCLike.re_to_real] using hz_le

private lemma toEuclideanLin_injective_of_posDef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) : Function.Injective X.toEuclideanLin := fun u v huv ↦ by
  have hsub : X.toEuclideanLin (u - v) = 0 := by rw [map_sub, huv, sub_self]
  by_contra hne
  have hne' : (u - v).ofLp ≠ 0 := fun h ↦
    sub_ne_zero.mpr hne (WithLp.ofLp_injective 2 (by simpa using h))
  have hpos := hX.re_dotProduct_pos hne'
  have hv : X *ᵥ (u - v).ofLp = 0 := by
    have h1 := congrArg (WithLp.ofLp (p := 2)) hsub
    rwa [ofLp_toEuclideanLin_local] at h1
  rw [hv, dotProduct_zero, map_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma exists_unit_mem_map_spanIndices_Ici_inter_ker {n r : ℕ}
    {X E H' : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) (hEr : E.rank ≤ r)
    (hH' : H'.IsHermitian) {k : Fin n} (hkr : k.1 + r < n) :
    ∃ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 1 ∧
      X⁻¹.toEuclideanLin z ∈ (dstBasis n).spanIndices (Set.Ici k : Set (Fin n)) ∧
      X⁻¹.toEuclideanLin z ∈ LinearMap.ker E.toEuclideanLin ∧
      eigFin hH' ⟨k.1 + r, hkr⟩ ≤ ⟪z, H'.toEuclideanLin z⟫_ℝ := by
  let k' : Fin n := ⟨k.1 + r, hkr⟩
  have hH'_sym := isSymmetric_toEuclideanLin_iff.mpr hH'
  obtain ⟨V, hV_dim, hV_ge⟩ :=
    hH'_sym.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace_fin k'
  let eT : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofInjectiveEndo X.toEuclideanLin (toEuclideanLin_injective_of_posDef hX)
  let U₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    ((dstBasis n).spanIndices (Set.Ici k : Set (Fin n))).map (eT : _ →ₗ[ℝ] _)
  let U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (LinearMap.ker E.toEuclideanLin).map (eT : _ →ₗ[ℝ] _)
  have hU₁_dim : Module.finrank ℝ U₁ = n - k.1 := by
    have hs : (Set.Ici k : Set (Fin n)) = ↑(Finset.Ici k) := by simp
    rw [show U₁ = ((dstBasis n).spanIndices ↑(Finset.Ici k)).map (eT : _ →ₗ[ℝ] _) by rw [← hs],
      LinearEquiv.finrank_map_eq, (dstBasis n).finrank_spanIndices, Fin.card_Ici]
  have hU₂_dim : n - r ≤ Module.finrank ℝ U₂ := by
    rw [show U₂ = (LinearMap.ker E.toEuclideanLin).map (eT : _ →ₗ[ℝ] _) from rfl,
      LinearEquiv.finrank_map_eq]
    have hker := finrank_ker_toEuclideanLin_add_rank n E
    omega
  have hsum : 2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) <
      Module.finrank ℝ V + Module.finrank ℝ U₁ + Module.finrank ℝ U₂ := by
    rw [finrank_euclideanSpace_fin, hV_dim, hU₁_dim]
    dsimp [k']; omega
  have hne_bot : V ⊓ U₁ ⊓ U₂ ≠ ⊥ := Submodule.inf_inf_ne_bot_of_finrank_lt hsum
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let z : EuclideanSpace ℝ (Fin n) := (‖z₀‖)⁻¹ • z₀
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₀_ne)]
  have hz_mem : z ∈ V ⊓ U₁ ⊓ U₂ := (V ⊓ U₁ ⊓ U₂).smul_mem _ hz₀_mem
  have hzV : z ∈ V := hz_mem.1.1
  have hzU₁ : z ∈ U₁ := hz_mem.1.2
  have hzU₂ : z ∈ U₂ := hz_mem.2
  have hXinv : ∀ u : EuclideanSpace ℝ (Fin n),
      X⁻¹.toEuclideanLin ((eT : _ →ₗ[ℝ] _) u) = u := fun u ↦ by
    have hmul : X⁻¹ * X = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit)
    change X⁻¹.toEuclideanLin (X.toEuclideanLin u) = u
    rw [← toEuclideanLin_mul_apply_local, hmul, Matrix.toLpLin_one, LinearMap.id_apply]
  rcases hzU₁ with ⟨u₁, hu₁, rfl_u₁⟩
  rcases hzU₂ with ⟨u₂, hu₂, rfl_u₂⟩
  refine ⟨z, hz_norm, ?_, ?_, ?_⟩
  · rw [← rfl_u₁, hXinv u₁]; exact hu₁
  · rw [← rfl_u₂, hXinv u₂]; exact hu₂
  · rw [eigFin_eq_isSymmetric_eigenvalues]
    simpa only [real_inner_comm, RCLike.re_to_real] using hV_ge z hzV hz_norm

private lemma norm_inv_one_add_mul_le {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hX1 : (1 : Matrix (Fin n) (Fin n) ℝ) ≤ X)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖X⁻¹.toEuclideanLin v‖ ≤ ‖v‖ := by
  let u := X⁻¹.toEuclideanLin v
  have hXu : X.toEuclideanLin u = v := by
    have hmul : X * X⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit)
    dsimp [u]
    rw [← toEuclideanLin_mul_apply_local, hmul, Matrix.toLpLin_one, LinearMap.id_apply]
  have hdiff : (X - 1).PosSemidef := Matrix.le_iff.mp hX1
  have hge : ‖u‖ ^ 2 ≤ ⟪u, v⟫_ℝ := by
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdiff).2 u.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec] at h0
    have hinner1 : dotProduct u.ofLp u.ofLp = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hinner2 : dotProduct u.ofLp (X *ᵥ u.ofLp) = ⟪u, v⟫_ℝ := by
      rw [← hXu, dotProduct_mulVec_eq_inner_local]
    linarith
  have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := (abs_real_inner_le_norm u v).trans' (le_abs_self _)
  by_cases hu0 : ‖u‖ = 0
  · change ‖u‖ ≤ ‖v‖; rw [hu0]; exact norm_nonneg v
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    change ‖u‖ ≤ ‖v‖; nlinarith

/-! ### 4. Algebraic Lower-Comparison Ratio Monotonicity and Resolvent Bounds -/

private lemma rpow_sub_alpha_ratio_mono {m : ℕ} (hm : 1 ≤ m) {α s₀ s₁ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hs₀ : 0 < s₀) (h01 : s₀ ≤ s₁) :
    let d : ℝ := (m : ℝ) - α
    let c₀ : ℝ := (1 - α) * s₀ ^ α
    let c₁ : ℝ := α * s₀ ^ (α - 1)
    0 < c₀ + c₁ * s₁ ∧ s₀ ^ d ≤ s₁ ^ m / (c₀ + c₁ * s₁) := by
  intro d c₀ c₁
  have hc₀_pos : 0 < c₀ := mul_pos (sub_pos.mpr hα1) (Real.rpow_pos_of_pos hs₀ α)
  have hc₁_nn : 0 ≤ c₁ := mul_nonneg hα0 (Real.rpow_pos_of_pos hs₀ (α - 1)).le
  have hs₁ : 0 < s₁ := hs₀.trans_le h01
  have hden0 : 0 < c₀ + c₁ * s₀ := add_pos_of_pos_of_nonneg hc₀_pos (mul_nonneg hc₁_nn hs₀.le)
  have hden1 : 0 < c₀ + c₁ * s₁ := add_pos_of_pos_of_nonneg hc₀_pos (mul_nonneg hc₁_nn hs₁.le)
  refine ⟨hden1, ?_⟩
  have hval0 : c₀ + c₁ * s₀ = s₀ ^ α := by
    have hpow : s₀ ^ (α - 1) * s₀ = s₀ ^ α := by
      rw [Real.rpow_sub hs₀, Real.rpow_one, div_mul_cancel₀ _ hs₀.ne']
    calc
      c₀ + c₁ * s₀ = (1 - α) * s₀ ^ α + α * (s₀ ^ (α - 1) * s₀) := by dsimp [c₀, c₁]; ring
      _ = s₀ ^ α := by rw [hpow]; ring
  have heq0 : s₀ ^ d = s₀ ^ m / (c₀ + c₁ * s₀) := by
    rw [hval0, eq_div_iff (Real.rpow_pos_of_pos hs₀ α).ne', ← Real.rpow_add hs₀,
      ← Real.rpow_natCast s₀ m]
    congr 1; dsimp [d]; ring
  rw [heq0]
  have hsplit : ∀ s : ℝ, s ^ m / (c₀ + c₁ * s) = s ^ (m - 1) * (s / (c₀ + c₁ * s)) := fun s ↦ by
    have hm1 : s ^ m = s ^ (m - 1) * s := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    rw [hm1, mul_div_assoc]
  rw [hsplit s₀, hsplit s₁]
  refine mul_le_mul (pow_le_pow_left₀ hs₀.le h01 _) ?_
    (div_nonneg hs₀.le hden0.le) (pow_nonneg hs₁.le _)
  rw [div_le_div_iff₀ hden0 hden1]
  nlinarith

private lemma norm_inv_mul_le_of_spanIndices_ker {n : ℕ} {d ν : ℝ} (hν : 0 < ν)
    {k : Fin n} {Mα E : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n → ℝ} (hw_pos : ∀ t, 0 < w t) (hMα_eq : Mα = dstDiag n w)
    (hcomp : poissonTridiag n ^ Nat.ceil d * Mα⁻¹ - E ≤ (Smat n d)ᵀ * Smat n d)
    (hratio : ∀ t : Fin n, k ≤ t →
      symbolS (gridPoint n (Fin.rev k)) ^ d ≤
        symbolS (gridPoint n (Fin.rev t)) ^ Nat.ceil d / w t)
    {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ = 1) :
    let X : Matrix (Fin n) (Fin n) ℝ := 1 + ν • ((Smat n d)ᵀ * Smat n d)
    let u : EuclideanSpace ℝ (Fin n) := X⁻¹.toEuclideanLin z
    u ∈ (dstBasis n).spanIndices (Set.Ici k : Set (Fin n)) →
    u ∈ LinearMap.ker E.toEuclideanLin →
    ‖u‖ ≤ (1 + ν * symbolS (gridPoint n (Fin.rev k)) ^ d)⁻¹ := by
  intro X u hu_span hu_ker
  have hX_pd : X.PosDef := posDef_one_add_smul_Smat_gram n hν.le d
  have hXu : X.toEuclideanLin u = z := by
    have hmul : X * X⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX_pd.isUnit)
    dsimp [u]
    rw [← toEuclideanLin_mul_apply_local, hmul, Matrix.toLpLin_one, LinearMap.id_apply]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hz0 : z = 0 := by rw [← hXu, h0, map_zero]
    rw [hz0, norm_zero] at hz; exact one_ne_zero hz.symm
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hE_inner : ⟪u, E.toEuclideanLin u⟫_ℝ = 0 := by
    rw [LinearMap.mem_ker.mp hu_ker, inner_zero_right]
  let m : ℕ := Nat.ceil d
  let PmM : Matrix (Fin n) (Fin n) ℝ := poissonTridiag n ^ m * Mα⁻¹
  have hPmM_eq : PmM = dstDiag n (fun t ↦ symbolS (gridPoint n (Fin.rev t)) ^ m / w t) := by
    have hP : poissonTridiag n = dstDiag n (fun t ↦ symbolS (gridPoint n (Fin.rev t))) := by
      rw [poissonTridiag_eq_dstOneMatrix_mul_diagonal]
      dsimp [dstDiag]
      have hfun : poissonTridiagEig n = fun t ↦ symbolS (gridPoint n (Fin.rev t)) :=
        funext (poissonTridiagEig_eq_symbolS_gridPoint_rev n)
      rw [hfun]
    dsimp [PmM]
    rw [hP, hMα_eq, dstDiag_pow, dstDiag_inv n (fun t ↦ (hw_pos t).ne'), dstDiag_mul]
    exact congrArg (dstDiag n) (funext fun t ↦ (div_eq_mul_inv _ _).symm)
  have hPmM_le : ⟪u, PmM.toEuclideanLin u⟫_ℝ ≤
      ⟪u, ((Smat n d)ᵀ * Smat n d).toEuclideanLin u⟫_ℝ := by
    have hdiff := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hcomp)).2 u.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hdiff
    have h1 := dotProduct_mulVec_eq_inner_local PmM u
    have h2 := dotProduct_mulVec_eq_inner_local ((Smat n d)ᵀ * Smat n d) u
    have h3 : dotProduct u.ofLp (E *ᵥ u.ofLp) = 0 := by
      rw [dotProduct_mulVec_eq_inner_local, hE_inner]
    linarith
  have hPmM_lb : symbolS (gridPoint n (Fin.rev k)) ^ d * ‖u‖ ^ 2 ≤
      ⟪u, PmM.toEuclideanLin u⟫_ℝ := by
    rw [hPmM_eq, real_inner_comm]
    simpa only [RCLike.re_to_real] using LinearMap.le_re_inner_of_eigenbasis
      (dstDiag n (fun t ↦ symbolS (gridPoint n (Fin.rev t)) ^ m / w t)).toEuclideanLin
      (dstBasis n) (fun t ↦ by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using
          toEuclideanLin_dstDiag_dstBasis n
            (fun t ↦ symbolS (gridPoint n (Fin.rev t)) ^ m / w t) t)
      (fun t ht ↦ hratio t ht) hu_span
  have hs_k_nn : 0 ≤ symbolS (gridPoint n (Fin.rev k)) := symbolS_nonneg _
  have hden_pos : 0 < 1 + ν * symbolS (gridPoint n (Fin.rev k)) ^ d := by
    have := mul_nonneg hν.le (Real.rpow_nonneg hs_k_nn d); linarith
  have hX_lb : (1 + ν * symbolS (gridPoint n (Fin.rev k)) ^ d) * ‖u‖ ^ 2 ≤ ‖u‖ := by
    have hXu_inner : ⟪u, X.toEuclideanLin u⟫_ℝ =
        ‖u‖ ^ 2 + ν * ⟪u, ((Smat n d)ᵀ * Smat n d).toEuclideanLin u⟫_ℝ := by
      dsimp [X]
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
        LinearMap.id_apply, inner_add_right, real_inner_self_eq_norm_sq, inner_smul_right]
    have hcs : ⟪u, X.toEuclideanLin u⟫_ℝ ≤ ‖u‖ := by
      rw [hXu]; simpa [hz] using (abs_real_inner_le_norm u z).trans' (le_abs_self _)
    nlinarith
  have hcancel : ‖u‖ * (1 + ν * symbolS (gridPoint n (Fin.rev k)) ^ d) ≤ 1 := by nlinarith
  rw [← one_div]
  exact (le_div_iff₀ hden_pos).mpr hcancel

/-! ### 5. Antitone Quadratic Trace Approximation and General BV Theorem -/

private lemma sum_ge_filter_le_trace_of_posSemidef {n r : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {f : Fin n → ℝ}
    (hge : ∀ t : Fin n, r ≤ t.1 → f t ≤ eigFin hH.isHermitian ⟨t.1 - r, by omega⟩) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ r ≤ t.1), f t ≤ H.trace := by
  let φ : Fin n → Fin n := fun t ↦ ⟨t.1 - r, by omega⟩
  rw [trace_eq_sum_eigFin hH.isHermitian]
  calc
    ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ r ≤ t.1), f t
      ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ r ≤ t.1),
          eigFin hH.isHermitian (φ t) :=
        Finset.sum_le_sum fun t ht ↦ hge t (Finset.mem_filter.mp ht).2
    _ = ∑ i ∈ (Finset.univ.filter (fun t : Fin n ↦ r ≤ t.1)).image φ,
          eigFin hH.isHermitian i := by
        symm; refine Finset.sum_image fun a ha b hb hab ↦ ?_
        have har := (Finset.mem_filter.mp ha).2
        have hbr := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by have := congrArg Fin.val hab; dsimp [φ] at this; omega)
    _ ≤ ∑ i : Fin n, eigFin hH.isHermitian i :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ eigFin_nonneg_of_posSemidef hH i

private lemma trace_le_sum_add_of_le_mul {n r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {H' : Matrix (Fin n) (Fin n) ℝ} (hH' : H'.IsHermitian) {f : Fin n → ℝ} (hf : ∀ t, 0 ≤ f t)
    (hMe : ∀ i : Fin n, eigFin hH' i ≤ M)
    (hle : ∀ k : Fin n, (hkr : k.1 + r < n) → eigFin hH' ⟨k.1 + r, hkr⟩ ≤ f k) :
    H'.trace ≤ (∑ k : Fin n, f k) + (r : ℝ) * M := by
  rw [trace_eq_sum_eigFin hH']
  have hsplit : ∑ i : Fin n, eigFin hH' i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < r), eigFin hH' i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1), eigFin hH' i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < r)]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i; simp [not_lt]
  have hlo_card : (Finset.univ.filter (fun i : Fin n ↦ i.1 < r)).card ≤ r := by
    have hinj := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun i : Fin n ↦ i.1 < r))
      (t := Finset.range r) (fun i : Fin n ↦ i.1)
      (fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
    simpa [Finset.card_range] using hinj
  have hlo : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < r), eigFin hH' i ≤
      (r : ℝ) * M := by
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < r), eigFin hH' i
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < r), M :=
          Finset.sum_le_sum fun i _ ↦ hMe i
      _ = ((Finset.univ.filter (fun i : Fin n ↦ i.1 < r)).card : ℝ) * M := by simp
      _ ≤ (r : ℝ) * M := by gcongr
  let ψ : Fin n → Fin n := fun i ↦ ⟨i.1 - r, by omega⟩
  have hhi : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1), eigFin hH' i ≤
      ∑ k : Fin n, f k := by
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1), eigFin hH' i
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1), f (ψ i) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hri := (Finset.mem_filter.mp hi).2
          have hkr : (ψ i).1 + r < n := by dsimp [ψ]; omega
          have heq : (⟨(ψ i).1 + r, hkr⟩ : Fin n) = i := Fin.ext (by dsimp [ψ]; omega)
          simpa only [heq] using hle (ψ i) hkr
      _ = ∑ k ∈ (Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1)).image ψ, f k := by
          symm; refine Finset.sum_image fun a ha b hb hab ↦ ?_
          have har := (Finset.mem_filter.mp ha).2
          have hbr := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by have := congrArg Fin.val hab; dsimp [ψ] at this; omega)
      _ ≤ ∑ k : Fin n, f k := Finset.sum_le_univ_sum_of_nonneg hf
  linarith

private lemma sum_filter_lt_le_mul {n r : ℕ} {M : ℝ} (hM : 0 ≤ M) {f : Fin n → ℝ}
    (hf : ∀ t : Fin n, f t ≤ M) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < r), f t ≤ (r : ℝ) * M := by
  have hcard : (Finset.univ.filter (fun t : Fin n ↦ t.1 < r)).card ≤ r := by
    have hinj := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun t : Fin n ↦ t.1 < r))
      (t := Finset.range r) (fun t : Fin n ↦ t.1)
      (fun t ht ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp ht).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
    simpa [Finset.card_range] using hinj
  calc
    ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < r), f t
      ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < r), M :=
        Finset.sum_le_sum fun t _ ↦ hf t
    _ = ((Finset.univ.filter (fun t : Fin n ↦ t.1 < r)).card : ℝ) * M := by simp
    _ ≤ (r : ℝ) * M := by gcongr

private lemma trace_approx_quad_antitone {d M : ℝ} (hd : 0 < d) (hM : 0 ≤ M) {h : ℝ → ℝ}
    (hh_bounds : ∀ u ∈ Set.Icc 0 Real.pi, 0 ≤ h u ∧ h u ≤ M)
    (hh_anti : AntitoneOn h (Set.Icc 0 Real.pi)) :
    ∃ C : ℕ, ∀ (n : ℕ) {ν : ℝ}, 0 < ν →
      |((((1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹) ^ 2) * sineQuadMatrix n h).trace -
          ∑ j : Fin n, h (gridPoint n j) / (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2| ≤
        (C : ℝ) * M := by
  let ℓ : ℕ := Nat.ceil d - 1
  let β : ℝ := d - (ℓ : ℝ)
  have hceil_pos : 1 ≤ Nat.ceil d := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hd).ne'
  have hβ0 : 0 < β := by
    dsimp [β, ℓ]
    rcases Nat.eq_or_lt_of_le hceil_pos with h1 | hgt
    · rw [← h1]; simp [hd]
    · exact sub_pos.mpr (Nat.lt_ceil.mp (by omega))
  have hβ1 : β ≤ 1 := by
    dsimp [β, ℓ]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]; linarith [Nat.le_ceil d]
  obtain ⟨r_up, hr_up⟩ := Smat_gram_upper_rank_le hd
  let m : ℕ := Nat.ceil d
  let α : ℝ := (m : ℝ) - d
  have hm_pos : 1 ≤ m := hceil_pos
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.le_ceil d)
  have hα1 : α < 1 := by
    dsimp [α]
    rcases Nat.eq_or_lt_of_le hm_pos with h1 | hgt
    · have hm1 : (m : ℝ) = 1 := by exact_mod_cast h1.symm
      linarith
    · have hlt := Nat.lt_ceil.mp (by omega : Nat.ceil d - 1 < Nat.ceil d)
      rw [Nat.cast_sub hceil_pos, Nat.cast_one] at hlt
      change (Nat.ceil d : ℝ) - d < 1
      linarith
  obtain ⟨r_lo, hr_lo⟩ := Smat_gram_lower_rank_le hd
  refine ⟨max r_up r_lo, fun n ν hν ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    simp only [Matrix.trace_eq_zero_of_isEmpty, Finset.univ_eq_empty, Finset.sum_empty, sub_self,
      abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hM
  let A : Matrix (Fin n) (Fin n) ℝ := (Smat n d)ᵀ * Smat n d
  let X : Matrix (Fin n) (Fin n) ℝ := 1 + ν • A
  have hX_pd : X.PosDef := posDef_one_add_smul_Smat_gram n hν.le d
  have hX_ge1 : (1 : Matrix (Fin n) (Fin n) ℝ) ≤ X := by
    rw [Matrix.le_iff]
    simpa [X, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (Smat n d)).smul hν.le
  let x : Fin n → ℝ := fun t ↦ gridPoint n (Fin.rev t)
  have hx_mem : ∀ t : Fin n, x t ∈ Set.Icc 0 Real.pi := fun t ↦
    ⟨(gridPoint_mem_Ioo (Fin.rev t)).1.le, (gridPoint_mem_Ioo (Fin.rev t)).2.le⟩
  have hx_Ioo : ∀ t : Fin n, x t ∈ Set.Ioo 0 Real.pi := fun t ↦ gridPoint_mem_Ioo (Fin.rev t)
  have hx_mono : Monotone x := fun a b hab ↦ by
    dsimp [x]; rw [gridPoint_rev, gridPoint_rev]
    have hab' : (a.1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hab
    gcongr
  let s : Fin n → ℝ := fun t ↦ symbolS (x t)
  have hs_pos : ∀ t : Fin n, 0 < s t := fun t ↦ symbolS_pos_of_mem_Ioo (hx_Ioo t)
  have hs_mono : Monotone s := fun a b hab ↦
    strictMonoOn_symbolS.monotoneOn (hx_mem a) (hx_mem b) (hx_mono hab)
  let ht : Fin n → ℝ := fun t ↦ h (x t)
  have ht_bounds : ∀ t : Fin n, 0 ≤ ht t ∧ ht t ≤ M := fun t ↦ hh_bounds (x t) (hx_mem t)
  have ht_anti : Antitone ht := fun a b hab ↦ hh_anti (hx_mem a) (hx_mem b) (hx_mono hab)
  let f : Fin n → ℝ := fun t ↦ ht t / (1 + ν * s t ^ d) ^ 2
  have hf_nn : ∀ t : Fin n, 0 ≤ f t := fun t ↦ div_nonneg (ht_bounds t).1 (sq_nonneg _)
  have hf_le : ∀ t : Fin n, f t ≤ M := fun t ↦ by
    have hden : 1 ≤ (1 + ν * s t ^ d) ^ 2 := by
      have := mul_nonneg hν.le (Real.rpow_nonneg (hs_pos t).le d); nlinarith
    exact (div_le_self (ht_bounds t).1 hden).trans (ht_bounds t).2
  let R : Matrix (Fin n) (Fin n) ℝ := sineQuadMatrix n h
  let G : Matrix (Fin n) (Fin n) ℝ := sineQuadMatrix n (Real.sqrt ∘ h)
  have hR_eq : R = dstDiag n ht := sineQuadMatrix_eq_dstOneMatrix_conj n h
  have hG_eq : G = dstDiag n (fun t ↦ Real.sqrt (ht t)) :=
    sineQuadMatrix_eq_dstOneMatrix_conj n (Real.sqrt ∘ h)
  have hGG : G * G = R := by
    rw [hG_eq, hR_eq, dstDiag_mul]
    congr 1; ext t; exact Real.mul_self_sqrt (ht_bounds t).1
  have hG_sym : G.IsHermitian := by rw [hG_eq]; exact dstDiag_isHermitian n _
  have hR_sym : R.IsHermitian := by rw [hR_eq]; exact dstDiag_isHermitian n _
  have hR_ps : R.PosSemidef := by rw [hR_eq]; exact dstDiag_posSemidef n fun t ↦ (ht_bounds t).1
  have hXinv_sym : X⁻¹.IsHermitian := hX_pd.inv.isHermitian
  have hsum_rev :
      ∑ j : Fin n, h (gridPoint n j) / (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2 =
        ∑ t : Fin n, f t :=
    (Fintype.sum_equiv (Fin.revPerm (n := n)) _ _ fun _ ↦ rfl).symm
  rw [hsum_rev]
  have hR_quad_le : ∀ v : EuclideanSpace ℝ (Fin n), ⟪v, R.toEuclideanLin v⟫_ℝ ≤ M * ‖v‖ ^ 2 :=
    fun v ↦ by
      have hv : v ∈ (dstBasis n).spanIndices Set.univ :=
        (dstBasis n).mem_spanIndices_iff.mpr fun _ hi ↦ (hi trivial).elim
      rw [hR_eq, real_inner_comm]
      simpa only [RCLike.re_to_real] using LinearMap.re_inner_le_of_eigenbasis
        (dstDiag n ht).toEuclideanLin (dstBasis n) (fun t ↦ by
          simpa only [RCLike.ofReal_real_eq_id, id_eq] using
            toEuclideanLin_dstDiag_dstBasis n ht t)
        (fun t _ ↦ (ht_bounds t).2) hv
  have htrace_lower : ∑ t : Fin n, f t ≤ ((X⁻¹ ^ 2) * R).trace + (r_up : ℝ) * M := by
    let H : Matrix (Fin n) (Fin n) ℝ := G * X⁻¹ ^ 2 * G
    have hH_ps : H.PosSemidef := by
      have hX2_ps : (X⁻¹ ^ 2).PosSemidef := by
        rw [sq]
        have hc := (Matrix.PosDef.one (n := Fin n) (R := ℝ)).posSemidef.conjTranspose_mul_mul_same
          X⁻¹
        have hXinv_tr : X⁻¹ᵀ = X⁻¹ := by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hXinv_sym
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hXinv_tr, Matrix.mul_one] at hc
        exact hc
      have hc := hX2_ps.conjTranspose_mul_mul_same G
      have hG_tr : Gᵀ = G := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hG_sym
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hG_tr] at hc
      exact hc
    have hH_trace : H.trace = (X⁻¹ ^ 2 * R).trace := by
      calc (G * X⁻¹ ^ 2 * G).trace = (G * (X⁻¹ ^ 2 * G)).trace := by simp [Matrix.mul_assoc]
        _ = (X⁻¹ ^ 2 * G * G).trace := Matrix.trace_mul_comm _ _
        _ = (X⁻¹ ^ 2 * R).trace := by rw [Matrix.mul_assoc, hGG]
    have hterm_ge : ∀ k : Fin n, r_up ≤ k.1 →
        f k ≤ eigFin hH_ps.isHermitian ⟨k.1 - r_up, by omega⟩ := by
      intro k hrk
      by_cases hk0 : ht k = 0
      · change ht k / (1 + ν * s k ^ d) ^ 2 ≤ _
        rw [hk0, zero_div]; exact eigFin_nonneg_of_posSemidef hH_ps _
      have hk_pos : 0 < ht k := lt_of_le_of_ne (ht_bounds k).1 (Ne.symm hk0)
      obtain ⟨E, hE_sym, hE_rk, hA_ub⟩ := hr_up n (hx_Ioo k).1 (hx_Ioo k).2
      obtain ⟨Epos, hEpos_ps, hEEpos, hEpos_rk⟩ := exists_posSemidef_ge_rank_le hE_sym
      let a : ℝ := (1 - β) * s k ^ β
      let b : ℝ := β * s k ^ (β - 1)
      let wUp : Fin n → ℝ := fun t ↦ 1 + ν * (a * s t ^ ℓ + b * s t ^ (ℓ + 1))
      have ha_nn : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hβ1) (Real.rpow_pos_of_pos (hs_pos k) _).le
      have hb_pos : 0 < b := mul_pos hβ0 (Real.rpow_pos_of_pos (hs_pos k) _)
      have hwUp_pos : ∀ t : Fin n, 0 < wUp t := fun t ↦ by
        dsimp [wUp]
        have h1 := mul_nonneg ha_nn (pow_nonneg (hs_pos t).le ℓ)
        have h2 := mul_pos hb_pos (pow_pos (hs_pos t) (ℓ + 1))
        nlinarith
      let Mup : Matrix (Fin n) (Fin n) ℝ := dstDiag n wUp
      have hMup_pd : Mup.PosDef := dstDiag_posDef n hwUp_pos
      have hMup_eq :
          Mup = 1 + ν • (a • poissonTridiag n ^ ℓ + b • poissonTridiag n ^ (ℓ + 1)) := by
        have hP : poissonTridiag n = dstDiag n s := by
          rw [poissonTridiag_eq_dstOneMatrix_mul_diagonal]
          dsimp [dstDiag]
          have hfun : poissonTridiagEig n = s :=
            funext (poissonTridiagEig_eq_symbolS_gridPoint_rev n)
          rw [hfun]
        rw [hP, dstDiag_pow, dstDiag_pow, dstDiag_smul, dstDiag_smul, dstDiag_add,
          dstDiag_smul, ← dstDiag_one n, dstDiag_add]
        rfl
      let Y : Matrix (Fin n) (Fin n) ℝ := Mup + ν • Epos
      have hXY : X ≤ Y := by
        have hps1 :
            (a • poissonTridiag n ^ ℓ + b • poissonTridiag n ^ (ℓ + 1) + Epos - A).PosSemidef :=
          Matrix.le_iff.mp (hA_ub.trans (add_le_add_right hEEpos _))
        have hsub_YX : Y - X =
            ν • (a • poissonTridiag n ^ ℓ + b • poissonTridiag n ^ (ℓ + 1) + Epos - A) := by
          dsimp [X, Y]; rw [hMup_eq]
          ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [Matrix.le_iff, hsub_YX]
        exact hps1.smul hν.le
      have hY_pd : Y.PosDef := hMup_pd.add_posSemidef (hEpos_ps.smul hν.le)
      have hYinv_le : Y⁻¹ ≤ X⁻¹ := hX_pd.inv_le_inv hXY
      obtain ⟨z, hz_norm, hz_span, hz_ker, hz_le⟩ :=
        exists_unit_mem_spanIndices_Iic_inter_comap_ker (Mup⁻¹ * G).toEuclideanLin
          (hEpos_rk.trans hE_rk) hH_ps.isHermitian hrk
      let y : EuclideanSpace ℝ (Fin n) := G.toEuclideanLin z
      have hy_R : ‖y‖ ^ 2 = ⟪R.toEuclideanLin z, z⟫_ℝ := by
        have hG_lsym := isSymmetric_toEuclideanLin_iff.mpr hG_sym
        dsimp [y]
        rw [← real_inner_self_eq_norm_sq, hG_lsym z (G.toEuclideanLin z), real_inner_comm,
          ← toEuclideanLin_mul_apply_local, hGG]
      have hy_sq : ht k ≤ ‖y‖ ^ 2 := by
        rw [hy_R]
        have hle := LinearMap.le_re_inner_of_eigenbasis R.toEuclideanLin (dstBasis n)
          (fun t ↦ by
            rw [hR_eq]; simpa only [RCLike.ofReal_real_eq_id, id_eq] using
              toEuclideanLin_dstDiag_dstBasis n ht t)
          (fun t ht_mem ↦ ht_anti ht_mem) hz_span
        simpa [hz_norm] using hle
      have hy_pos : 0 < ‖y‖ := by nlinarith [norm_nonneg y]
      have hYinv_y : Y⁻¹.toEuclideanLin y = Mup⁻¹.toEuclideanLin y := by
        have hE0 : Epos.toEuclideanLin (Mup⁻¹.toEuclideanLin y) = 0 := by
          rw [LinearMap.mem_ker, toEuclideanLin_mul_apply_local] at hz_ker
          exact hz_ker
        have hMup_y : Mup.toEuclideanLin (Mup⁻¹.toEuclideanLin y) = y := by
          have hmul : Mup * Mup⁻¹ = 1 :=
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMup_pd.isUnit)
          rw [← toEuclideanLin_mul_apply_local, hmul, Matrix.toLpLin_one, LinearMap.id_apply]
        have hYy : Y.toEuclideanLin (Mup⁻¹.toEuclideanLin y) = y := by
          dsimp [Y]
          rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hMup_y, hE0,
            smul_zero, add_zero]
        have hmulY : Y⁻¹ * Y = 1 :=
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hY_pd.isUnit)
        calc
          Y⁻¹.toEuclideanLin y
            = Y⁻¹.toEuclideanLin (Y.toEuclideanLin (Mup⁻¹.toEuclideanLin y)) := by rw [hYy]
          _ = (Y⁻¹ * Y).toEuclideanLin (Mup⁻¹.toEuclideanLin y) := by
              rw [← toEuclideanLin_mul_apply_local]
          _ = Mup⁻¹.toEuclideanLin y := by rw [hmulY, Matrix.toLpLin_one, LinearMap.id_apply]
      have hy_span : y ∈ (dstBasis n).spanIndices (Set.Iic k : Set (Fin n)) := by
        dsimp [y]; rw [hG_eq]
        exact toEuclideanLin_dstDiag_mem_spanIndices _ _ hz_span
      have hMup_inv_lb : (1 + ν * s k ^ d)⁻¹ * ‖y‖ ^ 2 ≤ ⟪y, Mup⁻¹.toEuclideanLin y⟫_ℝ := by
        have hMinv_eq : Mup⁻¹ = dstDiag n (fun t ↦ (wUp t)⁻¹) :=
          dstDiag_inv n fun t ↦ (hwUp_pos t).ne'
        have hsk_id : a * s k ^ ℓ + b * s k ^ (ℓ + 1) = s k ^ d := by
          have h1 : s k ^ β * s k ^ ℓ = s k ^ d := by
            rw [← Real.rpow_natCast (s k) ℓ, ← Real.rpow_add (hs_pos k)]
            congr 1; dsimp [β]; ring
          have h2 : s k ^ (β - 1) * s k ^ (ℓ + 1) = s k ^ d := by
            rw [← Real.rpow_natCast (s k) (ℓ + 1), ← Real.rpow_add (hs_pos k)]
            congr 1; dsimp [β]; push_cast; ring
          dsimp [a, b]
          calc
            (1 - β) * s k ^ β * s k ^ ℓ + β * s k ^ (β - 1) * s k ^ (ℓ + 1)
              = (1 - β) * (s k ^ β * s k ^ ℓ) + β * (s k ^ (β - 1) * s k ^ (ℓ + 1)) := by ring
            _ = s k ^ d := by rw [h1, h2]; ring
        have hw_le : ∀ t ∈ (Set.Iic k : Set (Fin n)), (1 + ν * s k ^ d)⁻¹ ≤ (wUp t)⁻¹ :=
          fun t ht_mem ↦ by
            have hst : s t ≤ s k := hs_mono ht_mem
            have hpoly : a * s t ^ ℓ + b * s t ^ (ℓ + 1) ≤ s k ^ d := by
              rw [← hsk_id]
              have h1 := pow_le_pow_left₀ (hs_pos t).le hst ℓ
              have h2 := pow_le_pow_left₀ (hs_pos t).le hst (ℓ + 1)
              nlinarith
            have hw_den : wUp t ≤ 1 + ν * s k ^ d := by dsimp [wUp]; nlinarith
            exact inv_anti₀ (hwUp_pos t) hw_den
        rw [hMinv_eq, real_inner_comm]
        simpa only [RCLike.re_to_real] using LinearMap.le_re_inner_of_eigenbasis
          (dstDiag n fun t ↦ (wUp t)⁻¹).toEuclideanLin (dstBasis n)
          (fun t ↦ by
            simpa only [RCLike.ofReal_real_eq_id, id_eq] using
              toEuclideanLin_dstDiag_dstBasis n (fun t ↦ (wUp t)⁻¹) t)
          hw_le hy_span
      have hXinv_lb : (1 + ν * s k ^ d)⁻¹ * ‖y‖ ^ 2 ≤ ⟪y, X⁻¹.toEuclideanLin y⟫_ℝ := by
        refine hMup_inv_lb.trans ?_
        rw [← hYinv_y]
        have hdiff := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hYinv_le)).2
          y.ofLp
        simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hdiff
        have h1 := dotProduct_mulVec_eq_inner_local Y⁻¹ y
        have h2 := dotProduct_mulVec_eq_inner_local X⁻¹ y
        linarith
      have hnorm_Xinv : ‖X⁻¹.toEuclideanLin y‖ ^ 2 = ⟪z, H.toEuclideanLin z⟫_ℝ := by
        have hX_lsym := isSymmetric_toEuclideanLin_iff.mpr hXinv_sym
        have hG_lsym := isSymmetric_toEuclideanLin_iff.mpr hG_sym
        rw [← real_inner_self_eq_norm_sq, hX_lsym y (X⁻¹.toEuclideanLin y),
          ← toEuclideanLin_mul_apply_local, ← sq]
        dsimp [y]
        rw [hG_lsym z ((X⁻¹ ^ 2).toEuclideanLin (G.toEuclideanLin z)),
          ← toEuclideanLin_mul_apply_local, ← toEuclideanLin_mul_apply_local]
      have hcs : (1 + ν * s k ^ d)⁻¹ * ‖y‖ ≤ ‖X⁻¹.toEuclideanLin y‖ := by
        have h1 := hXinv_lb.trans ((abs_real_inner_le_norm y _).trans' (le_abs_self _))
        nlinarith
      have hden_pos : 0 < 1 + ν * s k ^ d := by
        have := mul_nonneg hν.le (Real.rpow_nonneg (hs_pos k).le d); linarith
      have hsq : ((1 + ν * s k ^ d)⁻¹) ^ 2 * ‖y‖ ^ 2 ≤ ‖X⁻¹.toEuclideanLin y‖ ^ 2 := by
        nlinarith [mul_nonneg (inv_pos.mpr hden_pos).le hy_pos.le]
      rw [hnorm_Xinv] at hsq
      calc
        f k = ((1 + ν * s k ^ d)⁻¹) ^ 2 * ht k := by dsimp [f]; rw [inv_pow, div_eq_inv_mul]
        _ ≤ ((1 + ν * s k ^ d)⁻¹) ^ 2 * ‖y‖ ^ 2 := by gcongr
        _ ≤ ⟪z, H.toEuclideanLin z⟫_ℝ := hsq
        _ ≤ eigFin hH_ps.isHermitian ⟨k.1 - r_up, by omega⟩ := hz_le
    have hsplit : ∑ t : Fin n, f t =
        (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < r_up), f t) +
        (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ r_up ≤ t.1), f t) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin n ↦ t.1 < r_up)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext t; simp [not_lt]
    rw [hsplit, ← hH_trace]
    linarith [sum_filter_lt_le_mul (r := r_up) hM hf_le,
      sum_ge_filter_le_trace_of_posSemidef hH_ps hterm_ge]
  have htrace_upper : ((X⁻¹ ^ 2) * R).trace ≤ (∑ t : Fin n, f t) + (r_lo : ℝ) * M := by
    let H' : Matrix (Fin n) (Fin n) ℝ := X⁻¹ * R * X⁻¹
    have hH'_sym : H'.IsHermitian := by
      have h1 := Matrix.isHermitian_conjTranspose_mul_mul X⁻¹ hR_sym
      have hXinv_tr : X⁻¹ᵀ = X⁻¹ := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hXinv_sym
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hXinv_tr] at h1
      exact h1
    have hH'_trace : H'.trace = (X⁻¹ ^ 2 * R).trace := by
      calc (X⁻¹ * R * X⁻¹).trace = (X⁻¹ * (R * X⁻¹)).trace := by simp [Matrix.mul_assoc]
        _ = (R * X⁻¹ * X⁻¹).trace := Matrix.trace_mul_comm _ _
        _ = (R * X⁻¹ ^ 2).trace := by rw [Matrix.mul_assoc, ← sq]
        _ = (X⁻¹ ^ 2 * R).trace := Matrix.trace_mul_comm _ _
    have hH'_Me : ∀ i : Fin n, eigFin hH'_sym i ≤ M :=
      eigFin_le_of_re_inner_le hH'_sym fun z ↦ by
        have hX_lsym := isSymmetric_toEuclideanLin_iff.mpr hXinv_sym
        have hz_eq : ⟪z, H'.toEuclideanLin z⟫_ℝ =
            ⟪X⁻¹.toEuclideanLin z, R.toEuclideanLin (X⁻¹.toEuclideanLin z)⟫_ℝ := by
          dsimp [H']
          rw [toEuclideanLin_mul_apply_local, toEuclideanLin_mul_apply_local,
            ← hX_lsym z (R.toEuclideanLin (X⁻¹.toEuclideanLin z))]
        rw [hz_eq]
        refine (hR_quad_le _).trans ?_
        have hnorm := norm_inv_one_add_mul_le hX_pd hX_ge1 z
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hM
    have hterm_le : ∀ k : Fin n, (hkr : k.1 + r_lo < n) →
        eigFin hH'_sym ⟨k.1 + r_lo, hkr⟩ ≤ f k := by
      intro k hkr
      let Mα : Matrix (Fin n) (Fin n) ℝ :=
        ((1 - α) * s k ^ α) • 1 + (α * s k ^ (α - 1)) • poissonTridiag n
      obtain ⟨hMα_pd, E, hE_sym, hE_rk, hcomp⟩ := hr_lo n (hx_Ioo k).1 (hx_Ioo k).2
      let wLo : Fin n → ℝ := fun t ↦ (1 - α) * s k ^ α + α * s k ^ (α - 1) * s t
      have hwLo_pos : ∀ t : Fin n, 0 < wLo t := fun t ↦ by
        have hc₀ : 0 < (1 - α) * s k ^ α :=
          mul_pos (sub_pos.mpr hα1) (Real.rpow_pos_of_pos (hs_pos k) α)
        have hc₁ : 0 ≤ α * s k ^ (α - 1) * s t :=
          mul_nonneg (mul_nonneg hα0 (Real.rpow_pos_of_pos (hs_pos k) _).le) (hs_pos t).le
        dsimp [wLo]; linarith
      have hMα_eq : Mα = dstDiag n wLo := by
        have hP : poissonTridiag n = dstDiag n s := by
          rw [poissonTridiag_eq_dstOneMatrix_mul_diagonal]
          dsimp [dstDiag]
          have hfun : poissonTridiagEig n = s :=
            funext (poissonTridiagEig_eq_symbolS_gridPoint_rev n)
          rw [hfun]
        dsimp [Mα, wLo]
        rw [hP, dstDiag_smul, ← dstDiag_one n, dstDiag_smul, dstDiag_add]
        exact congrArg (dstDiag n) (funext fun t ↦ by simp [smul_eq_mul])
      have hratio : ∀ t : Fin n, k ≤ t → s k ^ d ≤ s t ^ m / wLo t := fun t ht_mem ↦ by
        have hd_eq : (m : ℝ) - α = d := by dsimp [α]; ring
        have hr := (rpow_sub_alpha_ratio_mono hm_pos hα0 hα1 (hs_pos k) (hs_mono ht_mem)).2
        rwa [hd_eq] at hr
      obtain ⟨z, hz_norm, hz_span, hz_ker, hz_ge⟩ :=
        exists_unit_mem_map_spanIndices_Ici_inter_ker hX_pd hE_rk hH'_sym hkr
      let u : EuclideanSpace ℝ (Fin n) := X⁻¹.toEuclideanLin z
      have hu_norm : ‖u‖ ≤ (1 + ν * s k ^ d)⁻¹ :=
        norm_inv_mul_le_of_spanIndices_ker hν hwLo_pos hMα_eq hcomp hratio hz_norm hz_span hz_ker
      have hz_inner : ⟪z, H'.toEuclideanLin z⟫_ℝ = ⟪u, R.toEuclideanLin u⟫_ℝ := by
        have hX_lsym := isSymmetric_toEuclideanLin_iff.mpr hXinv_sym
        dsimp [H', u]
        rw [toEuclideanLin_mul_apply_local, toEuclideanLin_mul_apply_local,
          ← hX_lsym z (R.toEuclideanLin (X⁻¹.toEuclideanLin z))]
      have hR_ub : ⟪u, R.toEuclideanLin u⟫_ℝ ≤ ht k * ‖u‖ ^ 2 := by
        rw [hR_eq, real_inner_comm]
        simpa only [RCLike.re_to_real] using LinearMap.re_inner_le_of_eigenbasis
          (dstDiag n ht).toEuclideanLin (dstBasis n) (fun t ↦ by
            simpa only [RCLike.ofReal_real_eq_id, id_eq] using
              toEuclideanLin_dstDiag_dstBasis n ht t)
          (fun t ht_mem ↦ ht_anti ht_mem) hz_span
      have hu_sq : ‖u‖ ^ 2 ≤ ((1 + ν * s k ^ d)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_norm 2
      calc
        eigFin hH'_sym ⟨k.1 + r_lo, hkr⟩
          ≤ ⟪z, H'.toEuclideanLin z⟫_ℝ := hz_ge
        _ = ⟪u, R.toEuclideanLin u⟫_ℝ := hz_inner
        _ ≤ ht k * ‖u‖ ^ 2 := hR_ub
        _ ≤ ht k * ((1 + ν * s k ^ d)⁻¹) ^ 2 := mul_le_mul_of_nonneg_left hu_sq (ht_bounds k).1
        _ = f k := by dsimp [f]; rw [inv_pow, div_eq_mul_inv]
    rw [← hH'_trace]
    exact trace_le_sum_add_of_le_mul hM hH'_sym hf_nn hH'_Me hterm_le
  have hmax_up : (r_up : ℝ) * M ≤ ((max r_up r_lo : ℕ) : ℝ) * M := by
    gcongr; exact le_max_left _ _
  have hmax_lo : (r_lo : ℝ) * M ≤ ((max r_up r_lo : ℕ) : ℝ) * M := by
    gcongr; exact le_max_right _ _
  change |(X⁻¹ ^ 2 * R).trace - ∑ t : Fin n, f t| ≤ ((max r_up r_lo : ℕ) : ℝ) * M
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform quadratic resolvent trace approximation (`Lemma B.4`, quadratic form):
for every `d > 0` and every `g : ℝ → ℝ` of bounded variation on `[0, π]`, there exists a constant
`C > 0` independent of `n` and `ν > 0` such that
`|tr((I + ν Sᵀ S)⁻² R_n(g)) - ∑_j g(x_j) (1 + ν s(x_j)^d)⁻²| ≤ C` for all `n` and `ν > 0`. -/
theorem thm_aux_trace_approx_quad {d : ℝ} (hd : 0 < d) {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Set.Icc 0 Real.pi)) :
    ∃ C > 0, ∀ (n : ℕ) {ν : ℝ}, 0 < ν →
      |((((1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹) ^ 2) * sineQuadMatrix n g).trace -
          ∑ j : Fin n, g (gridPoint n j) / (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2| ≤ C := by
  obtain ⟨g₁, g₂, M, hM, hdiff, hg₁, hg₂, ha₁, ha₂⟩ := boundedVariation_jordan_antitone_decomp hg
  obtain ⟨C₁, hC₁⟩ := trace_approx_quad_antitone hd hM hg₁ ha₁
  obtain ⟨C₂, hC₂⟩ := trace_approx_quad_antitone hd hM hg₂ ha₂
  refine ⟨((C₁ + C₂ : ℕ) : ℝ) * M + 1, by positivity, fun n ν hν ↦ ?_⟩
  let Xinv2 : Matrix (Fin n) (Fin n) ℝ := ((1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹) ^ 2
  have hR_sub : sineQuadMatrix n g = sineQuadMatrix n g₁ - sineQuadMatrix n g₂ := by
    rw [sineQuadMatrix_eq_dstOneMatrix_conj n g, sineQuadMatrix_eq_dstOneMatrix_conj n g₁,
      sineQuadMatrix_eq_dstOneMatrix_conj n g₂]
    have hdiag : Matrix.diagonal (fun t : Fin n ↦ g (gridPoint n (Fin.rev t))) =
        Matrix.diagonal (fun t : Fin n ↦ g₁ (gridPoint n (Fin.rev t))) -
        Matrix.diagonal (fun t : Fin n ↦ g₂ (gridPoint n (Fin.rev t))) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply]
        exact hdiff (gridPoint n (Fin.rev i))
          ⟨(gridPoint_mem_Ioo (Fin.rev i)).1.le, (gridPoint_mem_Ioo (Fin.rev i)).2.le⟩
      · simp [hij]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]
  let T₁ : ℝ := (Xinv2 * sineQuadMatrix n g₁).trace
  let T₂ : ℝ := (Xinv2 * sineQuadMatrix n g₂).trace
  let S₁ : ℝ := ∑ j : Fin n, g₁ (gridPoint n j) / (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2
  let S₂ : ℝ := ∑ j : Fin n, g₂ (gridPoint n j) / (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2
  have htr_sub : (Xinv2 * sineQuadMatrix n g).trace = T₁ - T₂ := by
    rw [hR_sub, Matrix.mul_sub, Matrix.trace_sub]
  have hsum_sub :
      (∑ j : Fin n, g (gridPoint n j) / (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2) = S₁ - S₂ := by
    dsimp only [S₁, S₂]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj := hdiff (gridPoint n j)
      ⟨(gridPoint_mem_Ioo j).1.le, (gridPoint_mem_Ioo j).2.le⟩
    rw [hgj, sub_div]
  change |(Xinv2 * sineQuadMatrix n g).trace -
      ∑ j : Fin n, g (gridPoint n j) / (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2| ≤
    ((C₁ + C₂ : ℕ) : ℝ) * M + 1
  rw [htr_sub, hsum_sub, show (T₁ - T₂) - (S₁ - S₂) = (T₁ - S₁) - (T₂ - S₂) by ring]
  have h1 : |T₁ - S₁| ≤ (C₁ : ℝ) * M := hC₁ n hν
  have h2 : |T₂ - S₂| ≤ (C₂ : ℝ) * M := hC₂ n hν
  have htri : |(T₁ - S₁) - (T₂ - S₂)| ≤ |T₁ - S₁| + |T₂ - S₂| := abs_sub _ _
  have hcast : (C₁ : ℝ) * M + (C₂ : ℝ) * M = ((C₁ + C₂ : ℕ) : ℝ) * M := by push_cast; ring
  linarith

/-! ### 6. First-Power Resolvent Trace Approximation and Bias Trace Theorem -/

private lemma trace_approx_inv_one {d : ℝ} (hd : 0 < d) :
    ∃ C : ℕ, ∀ (n : ℕ) {ν : ℝ}, 0 < ν →
      |((1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹).trace -
          ∑ j : Fin n, (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹| ≤ (C : ℝ) := by
  let ℓ : ℕ := Nat.ceil d - 1
  let β : ℝ := d - (ℓ : ℝ)
  have hceil_pos : 1 ≤ Nat.ceil d := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hd).ne'
  have hβ0 : 0 < β := by
    dsimp [β, ℓ]
    rcases Nat.eq_or_lt_of_le hceil_pos with h1 | hgt
    · rw [← h1]; simp [hd]
    · exact sub_pos.mpr (Nat.lt_ceil.mp (by omega))
  have hβ1 : β ≤ 1 := by
    dsimp [β, ℓ]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]; linarith [Nat.le_ceil d]
  obtain ⟨r_up, hr_up⟩ := Smat_gram_upper_rank_le hd
  let m : ℕ := Nat.ceil d
  let α : ℝ := (m : ℝ) - d
  have hm_pos : 1 ≤ m := hceil_pos
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.le_ceil d)
  have hα1 : α < 1 := by
    dsimp [α]
    rcases Nat.eq_or_lt_of_le hm_pos with h1 | hgt
    · have hm1 : (m : ℝ) = 1 := by exact_mod_cast h1.symm
      linarith
    · have hlt := Nat.lt_ceil.mp (by omega : Nat.ceil d - 1 < Nat.ceil d)
      rw [Nat.cast_sub hceil_pos, Nat.cast_one] at hlt
      change (Nat.ceil d : ℝ) - d < 1
      linarith
  obtain ⟨r_lo, hr_lo⟩ := Smat_gram_lower_rank_le hd
  refine ⟨max r_up r_lo, fun n ν hν ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn; simp
  let A : Matrix (Fin n) (Fin n) ℝ := (Smat n d)ᵀ * Smat n d
  let X : Matrix (Fin n) (Fin n) ℝ := 1 + ν • A
  have hX_pd : X.PosDef := posDef_one_add_smul_Smat_gram n hν.le d
  have hX_ge1 : (1 : Matrix (Fin n) (Fin n) ℝ) ≤ X := by
    rw [Matrix.le_iff]
    simpa [X, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (Smat n d)).smul hν.le
  have hXinv_pd : X⁻¹.PosDef := hX_pd.inv
  have hXinv_ps : X⁻¹.PosSemidef := hXinv_pd.posSemidef
  let x : Fin n → ℝ := fun t ↦ gridPoint n (Fin.rev t)
  have hx_mem : ∀ t : Fin n, x t ∈ Set.Icc 0 Real.pi := fun t ↦
    ⟨(gridPoint_mem_Ioo (Fin.rev t)).1.le, (gridPoint_mem_Ioo (Fin.rev t)).2.le⟩
  have hx_Ioo : ∀ t : Fin n, x t ∈ Set.Ioo 0 Real.pi := fun t ↦ gridPoint_mem_Ioo (Fin.rev t)
  have hx_mono : Monotone x := fun a b hab ↦ by
    dsimp [x]; rw [gridPoint_rev, gridPoint_rev]
    have hab' : (a.1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hab
    gcongr
  let s : Fin n → ℝ := fun t ↦ symbolS (x t)
  have hs_pos : ∀ t : Fin n, 0 < s t := fun t ↦ symbolS_pos_of_mem_Ioo (hx_Ioo t)
  have hs_mono : Monotone s := fun a b hab ↦
    strictMonoOn_symbolS.monotoneOn (hx_mem a) (hx_mem b) (hx_mono hab)
  let f : Fin n → ℝ := fun t ↦ (1 + ν * s t ^ d)⁻¹
  have hf_nn : ∀ t : Fin n, 0 ≤ f t := fun t ↦ by
    have := mul_nonneg hν.le (Real.rpow_nonneg (hs_pos t).le d); positivity
  have hf_le : ∀ t : Fin n, f t ≤ 1 := fun t ↦ by
    have h1 : 1 ≤ 1 + ν * s t ^ d := by
      have := mul_nonneg hν.le (Real.rpow_nonneg (hs_pos t).le d); linarith
    exact inv_le_one_of_one_le₀ h1
  have hsum_rev :
      ∑ j : Fin n, (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹ = ∑ t : Fin n, f t :=
    (Fintype.sum_equiv (Fin.revPerm (n := n)) _ _ fun _ ↦ rfl).symm
  rw [hsum_rev]
  have htrace_lower : ∑ t : Fin n, f t ≤ X⁻¹.trace + (r_up : ℝ) := by
    have hterm_ge : ∀ k : Fin n, r_up ≤ k.1 →
        f k ≤ eigFin hXinv_ps.isHermitian ⟨k.1 - r_up, by omega⟩ := by
      intro k hrk
      obtain ⟨E, hE_sym, hE_rk, hA_ub⟩ := hr_up n (hx_Ioo k).1 (hx_Ioo k).2
      obtain ⟨Epos, hEpos_ps, hEEpos, hEpos_rk⟩ := exists_posSemidef_ge_rank_le hE_sym
      let a : ℝ := (1 - β) * s k ^ β
      let b : ℝ := β * s k ^ (β - 1)
      let wUp : Fin n → ℝ := fun t ↦ 1 + ν * (a * s t ^ ℓ + b * s t ^ (ℓ + 1))
      have ha_nn : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hβ1) (Real.rpow_pos_of_pos (hs_pos k) _).le
      have hb_pos : 0 < b := mul_pos hβ0 (Real.rpow_pos_of_pos (hs_pos k) _)
      have hwUp_pos : ∀ t : Fin n, 0 < wUp t := fun t ↦ by
        dsimp [wUp]
        have h1 := mul_nonneg ha_nn (pow_nonneg (hs_pos t).le ℓ)
        have h2 := mul_pos hb_pos (pow_pos (hs_pos t) (ℓ + 1))
        nlinarith
      let Mup : Matrix (Fin n) (Fin n) ℝ := dstDiag n wUp
      have hMup_pd : Mup.PosDef := dstDiag_posDef n hwUp_pos
      have hMup_eq :
          Mup = 1 + ν • (a • poissonTridiag n ^ ℓ + b • poissonTridiag n ^ (ℓ + 1)) := by
        have hP : poissonTridiag n = dstDiag n s := by
          rw [poissonTridiag_eq_dstOneMatrix_mul_diagonal]
          dsimp [dstDiag]
          have hfun : poissonTridiagEig n = s :=
            funext (poissonTridiagEig_eq_symbolS_gridPoint_rev n)
          rw [hfun]
        rw [hP, dstDiag_pow, dstDiag_pow, dstDiag_smul, dstDiag_smul, dstDiag_add,
          dstDiag_smul, ← dstDiag_one n, dstDiag_add]
        rfl
      let Y : Matrix (Fin n) (Fin n) ℝ := Mup + ν • Epos
      have hXY : X ≤ Y := by
        have hps1 :
            (a • poissonTridiag n ^ ℓ + b • poissonTridiag n ^ (ℓ + 1) + Epos - A).PosSemidef :=
          Matrix.le_iff.mp (hA_ub.trans (add_le_add_right hEEpos _))
        have hsub_YX : Y - X =
            ν • (a • poissonTridiag n ^ ℓ + b • poissonTridiag n ^ (ℓ + 1) + Epos - A) := by
          dsimp [X, Y]; rw [hMup_eq]
          ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [Matrix.le_iff, hsub_YX]
        exact hps1.smul hν.le
      have hY_pd : Y.PosDef := hMup_pd.add_posSemidef (hEpos_ps.smul hν.le)
      have hYinv_le : Y⁻¹ ≤ X⁻¹ := hX_pd.inv_le_inv hXY
      obtain ⟨z, hz_norm, hz_span, hz_ker, hz_le⟩ :=
        exists_unit_mem_spanIndices_Iic_inter_comap_ker Mup⁻¹.toEuclideanLin
          (hEpos_rk.trans hE_rk) hXinv_ps.isHermitian hrk
      have hYinv_z : Y⁻¹.toEuclideanLin z = Mup⁻¹.toEuclideanLin z := by
        have hE0 : Epos.toEuclideanLin (Mup⁻¹.toEuclideanLin z) = 0 := hz_ker
        have hMup_z : Mup.toEuclideanLin (Mup⁻¹.toEuclideanLin z) = z := by
          have hmul : Mup * Mup⁻¹ = 1 :=
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMup_pd.isUnit)
          rw [← toEuclideanLin_mul_apply_local, hmul, Matrix.toLpLin_one, LinearMap.id_apply]
        have hYz : Y.toEuclideanLin (Mup⁻¹.toEuclideanLin z) = z := by
          dsimp [Y]
          rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hMup_z, hE0,
            smul_zero, add_zero]
        have hmulY : Y⁻¹ * Y = 1 :=
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hY_pd.isUnit)
        calc
          Y⁻¹.toEuclideanLin z
            = Y⁻¹.toEuclideanLin (Y.toEuclideanLin (Mup⁻¹.toEuclideanLin z)) := by rw [hYz]
          _ = (Y⁻¹ * Y).toEuclideanLin (Mup⁻¹.toEuclideanLin z) := by
              rw [← toEuclideanLin_mul_apply_local]
          _ = Mup⁻¹.toEuclideanLin z := by rw [hmulY, Matrix.toLpLin_one, LinearMap.id_apply]
      have hMup_inv_lb : (1 + ν * s k ^ d)⁻¹ ≤ ⟪z, Mup⁻¹.toEuclideanLin z⟫_ℝ := by
        have hMinv_eq : Mup⁻¹ = dstDiag n (fun t ↦ (wUp t)⁻¹) :=
          dstDiag_inv n fun t ↦ (hwUp_pos t).ne'
        have hsk_id : a * s k ^ ℓ + b * s k ^ (ℓ + 1) = s k ^ d := by
          have h1 : s k ^ β * s k ^ ℓ = s k ^ d := by
            rw [← Real.rpow_natCast (s k) ℓ, ← Real.rpow_add (hs_pos k)]
            congr 1; dsimp [β]; ring
          have h2 : s k ^ (β - 1) * s k ^ (ℓ + 1) = s k ^ d := by
            rw [← Real.rpow_natCast (s k) (ℓ + 1), ← Real.rpow_add (hs_pos k)]
            congr 1; dsimp [β]; push_cast; ring
          dsimp [a, b]
          calc
            (1 - β) * s k ^ β * s k ^ ℓ + β * s k ^ (β - 1) * s k ^ (ℓ + 1)
              = (1 - β) * (s k ^ β * s k ^ ℓ) + β * (s k ^ (β - 1) * s k ^ (ℓ + 1)) := by ring
            _ = s k ^ d := by rw [h1, h2]; ring
        have hw_le : ∀ t ∈ (Set.Iic k : Set (Fin n)), (1 + ν * s k ^ d)⁻¹ ≤ (wUp t)⁻¹ :=
          fun t ht_mem ↦ by
            have hst : s t ≤ s k := hs_mono ht_mem
            have hpoly : a * s t ^ ℓ + b * s t ^ (ℓ + 1) ≤ s k ^ d := by
              rw [← hsk_id]
              have h1 := pow_le_pow_left₀ (hs_pos t).le hst ℓ
              have h2 := pow_le_pow_left₀ (hs_pos t).le hst (ℓ + 1)
              nlinarith
            have hw_den : wUp t ≤ 1 + ν * s k ^ d := by dsimp [wUp]; nlinarith
            exact inv_anti₀ (hwUp_pos t) hw_den
        rw [hMinv_eq, real_inner_comm]
        have hlb := LinearMap.le_re_inner_of_eigenbasis
          (dstDiag n fun t ↦ (wUp t)⁻¹).toEuclideanLin (dstBasis n)
          (fun t ↦ by
            simpa only [RCLike.ofReal_real_eq_id, id_eq] using
              toEuclideanLin_dstDiag_dstBasis n (fun t ↦ (wUp t)⁻¹) t)
          hw_le hz_span
        simpa [hz_norm] using hlb
      have hXinv_lb : (1 + ν * s k ^ d)⁻¹ ≤ ⟪z, X⁻¹.toEuclideanLin z⟫_ℝ := by
        refine hMup_inv_lb.trans ?_
        rw [← hYinv_z]
        have hdiff := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hYinv_le)).2
          z.ofLp
        simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hdiff
        have h1 := dotProduct_mulVec_eq_inner_local Y⁻¹ z
        have h2 := dotProduct_mulVec_eq_inner_local X⁻¹ z
        linarith
      exact hXinv_lb.trans hz_le
    have hsplit : ∑ t : Fin n, f t =
        (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < r_up), f t) +
        (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ r_up ≤ t.1), f t) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin n ↦ t.1 < r_up)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext t; simp [not_lt]
    rw [hsplit]
    have h1 := sum_filter_lt_le_mul (r := r_up) zero_le_one hf_le
    have h2 := sum_ge_filter_le_trace_of_posSemidef hXinv_ps hterm_ge
    linarith
  have htrace_upper : X⁻¹.trace ≤ (∑ t : Fin n, f t) + (r_lo : ℝ) := by
    have hXinv_Me : ∀ i : Fin n, eigFin hXinv_ps.isHermitian i ≤ 1 :=
      eigFin_le_of_re_inner_le hXinv_ps.isHermitian fun z ↦ by
        have h1 := (abs_real_inner_le_norm z (X⁻¹.toEuclideanLin z)).trans' (le_abs_self _)
        have h2 := norm_inv_one_add_mul_le hX_pd hX_ge1 z
        nlinarith [norm_nonneg z]
    have hterm_le : ∀ k : Fin n, (hkr : k.1 + r_lo < n) →
        eigFin hXinv_ps.isHermitian ⟨k.1 + r_lo, hkr⟩ ≤ f k := by
      intro k hkr
      let Mα : Matrix (Fin n) (Fin n) ℝ :=
        ((1 - α) * s k ^ α) • 1 + (α * s k ^ (α - 1)) • poissonTridiag n
      obtain ⟨hMα_pd, E, hE_sym, hE_rk, hcomp⟩ := hr_lo n (hx_Ioo k).1 (hx_Ioo k).2
      let wLo : Fin n → ℝ := fun t ↦ (1 - α) * s k ^ α + α * s k ^ (α - 1) * s t
      have hwLo_pos : ∀ t : Fin n, 0 < wLo t := fun t ↦ by
        have hc₀ : 0 < (1 - α) * s k ^ α :=
          mul_pos (sub_pos.mpr hα1) (Real.rpow_pos_of_pos (hs_pos k) α)
        have hc₁ : 0 ≤ α * s k ^ (α - 1) * s t :=
          mul_nonneg (mul_nonneg hα0 (Real.rpow_pos_of_pos (hs_pos k) _).le) (hs_pos t).le
        dsimp [wLo]; linarith
      have hMα_eq : Mα = dstDiag n wLo := by
        have hP : poissonTridiag n = dstDiag n s := by
          rw [poissonTridiag_eq_dstOneMatrix_mul_diagonal]
          dsimp [dstDiag]
          have hfun : poissonTridiagEig n = s :=
            funext (poissonTridiagEig_eq_symbolS_gridPoint_rev n)
          rw [hfun]
        dsimp [Mα, wLo]
        rw [hP, dstDiag_smul, ← dstDiag_one n, dstDiag_smul, dstDiag_add]
        exact congrArg (dstDiag n) (funext fun t ↦ by simp [smul_eq_mul])
      have hratio : ∀ t : Fin n, k ≤ t → s k ^ d ≤ s t ^ m / wLo t := fun t ht_mem ↦ by
        have hd_eq : (m : ℝ) - α = d := by dsimp [α]; ring
        have hr := (rpow_sub_alpha_ratio_mono hm_pos hα0 hα1 (hs_pos k) (hs_mono ht_mem)).2
        rwa [hd_eq] at hr
      obtain ⟨z, hz_norm, hz_span, hz_ker, hz_ge⟩ :=
        exists_unit_mem_map_spanIndices_Ici_inter_ker hX_pd hE_rk hXinv_ps.isHermitian hkr
      have hu_norm : ‖X⁻¹.toEuclideanLin z‖ ≤ (1 + ν * s k ^ d)⁻¹ :=
        norm_inv_mul_le_of_spanIndices_ker hν hwLo_pos hMα_eq hcomp hratio hz_norm hz_span hz_ker
      have hcs : ⟪z, X⁻¹.toEuclideanLin z⟫_ℝ ≤ ‖X⁻¹.toEuclideanLin z‖ := by
        simpa [hz_norm] using (abs_real_inner_le_norm z (X⁻¹.toEuclideanLin z)).trans'
          (le_abs_self _)
      exact hz_ge.trans (hcs.trans hu_norm)
    simpa only [mul_one] using
      trace_le_sum_add_of_le_mul zero_le_one hXinv_ps.isHermitian hf_nn hXinv_Me hterm_le
  have hmax_up : (r_up : ℝ) ≤ (max r_up r_lo : ℕ) := by exact_mod_cast le_max_left r_up r_lo
  have hmax_lo : (r_lo : ℝ) ≤ (max r_up r_lo : ℕ) := by exact_mod_cast le_max_right r_up r_lo
  change |X⁻¹.trace - ∑ t : Fin n, f t| ≤ (max r_up r_lo : ℕ)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform bias resolvent trace approximation (`Lemma B.4`, bias form):
for every `d > 0`, there exists a constant `C > 0` independent of `n` and `ν > 0` such that
`|tr(ν Sᵀ S (I + ν Sᵀ S)⁻²) - ∑_j ν s(x_j)^d (1 + ν s(x_j)^d)⁻²| ≤ C` for all `n` and `ν > 0`.
-/
theorem thm_aux_trace_approx_bias {d : ℝ} (hd : 0 < d) :
    ∃ C > 0, ∀ (n : ℕ) {ν : ℝ}, 0 < ν →
      |(((1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹ ^ 2) *
            (ν • ((Smat n d)ᵀ * Smat n d))).trace -
          ∑ j : Fin n, (ν * symbolS (gridPoint n j) ^ d) /
            (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := trace_approx_inv_one hd
  have hbv1 : BoundedVariationOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 Real.pi) :=
    (monotoneOn_const (c := (1 : ℝ)) (s := Set.Icc 0 Real.pi)).boundedVariationOn
      (C := 1) fun _ _ ↦ by norm_num
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := thm_aux_trace_approx_quad hd hbv1
  refine ⟨(C₁ : ℝ) + C₂, by positivity, fun n ν hν ↦ ?_⟩
  let A : Matrix (Fin n) (Fin n) ℝ := ν • ((Smat n d)ᵀ * Smat n d)
  let X : Matrix (Fin n) (Fin n) ℝ := 1 + A
  have hX_pd : X.PosDef := posDef_one_add_smul_Smat_gram n hν.le d
  have hmul : X⁻¹ * X = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hX_pd.isUnit)
  have hXA : X⁻¹ * A = 1 - X⁻¹ := by
    dsimp [X] at hmul
    rw [Matrix.mul_add, Matrix.mul_one] at hmul
    ext i j
    have := congr_fun (congr_fun hmul i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at this ⊢
    linarith
  have hid : (X⁻¹ ^ 2) * A = X⁻¹ - X⁻¹ ^ 2 := by
    rw [sq, Matrix.mul_assoc, hXA, Matrix.mul_sub, Matrix.mul_one]
  have htr_eq : (X⁻¹ ^ 2 * A).trace = X⁻¹.trace - (X⁻¹ ^ 2 * sineQuadMatrix n (fun _ ↦ 1)).trace :=
    by rw [hid, Matrix.trace_sub, sineQuadMatrix_one, Matrix.mul_one]
  have hsum_eq :
      (∑ j : Fin n, (ν * symbolS (gridPoint n j) ^ d) /
          (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2) =
        (∑ j : Fin n, (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹) -
        (∑ j : Fin n, (1 : ℝ) / (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hden : 0 < 1 + ν * symbolS (gridPoint n j) ^ d := by
      have := mul_nonneg hν.le (Real.rpow_nonneg (symbolS_nonneg (gridPoint n j)) d)
      linarith
    field_simp [hden.ne']; ring
  rw [show ((1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹ ^ 2 * (ν • ((Smat n d)ᵀ * Smat n d))).trace =
      (X⁻¹ ^ 2 * A).trace from rfl, htr_eq, hsum_eq]
  have htri := abs_sub
    (X⁻¹.trace - ∑ j : Fin n, (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹)
    ((X⁻¹ ^ 2 * sineQuadMatrix n (fun _ ↦ 1)).trace -
      ∑ j : Fin n, (1 : ℝ) / (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2)
  have hrewrite :
      (X⁻¹.trace - (X⁻¹ ^ 2 * sineQuadMatrix n (fun _ ↦ 1)).trace) -
          ((∑ j : Fin n, (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹) -
           ∑ j : Fin n, (1 : ℝ) / (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2) =
        (X⁻¹.trace - ∑ j : Fin n, (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹) -
          ((X⁻¹ ^ 2 * sineQuadMatrix n (fun _ ↦ 1)).trace -
           ∑ j : Fin n, (1 : ℝ) / (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2) := by ring
  rw [hrewrite]
  exact htri.trans (add_le_add (hC₁ n hν) (hC₂ n hν))

end Papers.arxiv_2609_06727

end

end
