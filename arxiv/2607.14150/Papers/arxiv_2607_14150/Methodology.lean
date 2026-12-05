module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nahid Binandeh Dehaghani, Rafal Wisniewski,
   A. Pedro Aguiar, "Tensor Network Methods for Advection-Diffusion-Reaction Systems Using
   Quantum-Inspired Representations", arXiv:2607.14150, https://arxiv.org/abs/2607.14150v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nahid Binandeh Dehaghani, Rafal Wisniewski,
and A. Pedro Aguiar, "Tensor Network Methods for Advection-Diffusion-Reaction Systems Using
Quantum-Inspired Representations", arXiv:2607.14150 (v1), https://arxiv.org/abs/2607.14150v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY 4.0,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_14150/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.NumericalAnalysis.TimeIntegration.ProjectedStep
public import Papers.arxiv_2607_14150.Background

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Tensor-Network Explicit Euler Methodology, SVD Manifold Compression, and Truncation Error Bounds

Tensor-network explicit Euler time integration, admissible bounded-rank MPS sets, mixed-canonical
singular-value truncation, constructive bipartite SVD-truncated MPS compression, and global
propagation of truncation errors for discretized advection–diffusion–reaction (ADR) equations.

## Main declarations

* `admissibleMPSGridSet`, `admissibleMPSKetSet`: admissible MPS sets with `maxBondDim ≤ χ_max`.
* `svdTruncateCenter`, `rank_svdTruncateCenter_le`, `frobNorm_sub_truncSvdTol_le`,
  `sum_sq_mixedCanonical_svdTruncateCenter_eq`: mixed-canonical center SVD truncation and bounds.
* `bipartiteMatrixMPS`, `bipartiteSVDCompressMPS`, `bipartiteSVDProject`,
  `bipartiteSVDProject_mem_admissibleMPSGridSet`, `norm_bipartiteSVDProject_sub_le`,
  `exists_ne_zero_bipartiteSVDProject_eq_zero`: genuine bipartite SVD-truncated MPS compressor.
* `mpoExplicitEulerStep`, `adrExplicitEulerMap`, `qtnProjectedTrajectory`,
  `qtnUntruncatedTrajectory`, `qtnTruncationError`, `mpsProjectedRollout`: QTN and pure MPS Euler.
* `norm_qtnTruncationError_succ_le`, `norm_qtnTruncationError_le_of_eq_one`,
  `norm_qtnTruncationError_le_of_lt_one`, `norm_qtnTruncationError_piecewise_le`,
  `norm_qtnTruncationError_contractive_adr_le`, `norm_mpsProjectedRollout_sub_untruncated_le`:
  global propagation of truncation errors in neutral, contractive, and dissipative ADR regimes.

## Source correspondence

Corresponds to `Final.tex` (`arXiv:2607.14150v1`):
* Section `\label{sec:QTN}` (lines 307–317) and Section `\label{sec:method}` (lines 341–383):
  `admissibleMPSGridSet`, `admissibleMPSKetSet`, `image_tensorizeEquiv_admissibleMPSGridSet`,
  `svdTruncateCenter`, `rank_svdTruncateCenter_le`, `frobNorm_sub_truncSvdTol_le`,
  `sum_sq_mixedCanonical_svdTruncateCenter_eq`, `bipartiteMatrixMPS`, `bipartiteSVDCompressMPS`,
  `bipartiteSVDProject`, `bipartiteSVDProject_mem_admissibleMPSGridSet`,
  `norm_bipartiteSVDProject_sub_le`, `exists_ne_zero_bipartiteSVDProject_eq_zero`,
  `mpoExplicitEulerStep`, `adrExplicitEulerMap`, `toGrid_mpoExplicitEulerStep`,
  `toKet_mpoExplicitEulerStep`, `qtnProjectedTrajectory`, `qtnUntruncatedTrajectory`,
  `qtnTruncationError`, `mpsProjectedRollout`, `maxBondDim_mpsProjectedRollout_succ_le`,
  `toGrid_mpsProjectedRollout`.
* Section `\label{sec:method}`, Proposition 1 (Propagation of truncation errors, lines 384–505):
  `norm_qtnTruncationError_succ_le`, `norm_qtnTruncationError_le_sum`,
  `norm_qtnTruncationError_le_of_eq_one`, `norm_qtnTruncationError_le_of_lt_one`,
  `norm_qtnTruncationError_piecewise_le`, `norm_qtnTruncationError_contractive_adr_le`,
  `exists_uniform_bound_qtnTruncationError_contractive_adr`,
  `norm_mpsProjectedRollout_sub_untruncated_le`, `exists_contractive_adr_methodology_witness`.

## Formalization Notes
None.
-/
@[expose] public section
open scoped Matrix TensorProduct
open PaperLib
namespace Papers.arxiv_2607_14150

/-! ### 1. Admissible MPS manifold and mixed-canonical center-matrix SVD truncation -/
section AdmissibleManifold
/-- Admissible bounded-bond-dimension MPS subset of `EuclideanSpace ℝ (Fin (d ^ L))`. -/
def admissibleMPSGridSet (d L χ_max : ℕ) : Set (EuclideanSpace ℝ (Fin (d ^ L))) :=
  {u | ∃ ψ : MPSState d L, ψ.maxBondDim ≤ χ_max ∧ ψ.toGrid = u}
theorem admissibleMPSGridSet_def (d L χ_max : ℕ) : admissibleMPSGridSet d L χ_max =
    {u | ∃ ψ : MPSState d L, ψ.maxBondDim ≤ χ_max ∧ ψ.toGrid = u} := rfl
@[simp, grind =] theorem mem_admissibleMPSGridSet_iff {d L χ_max : ℕ}
    {u : EuclideanSpace ℝ (Fin (d ^ L))} :
    u ∈ admissibleMPSGridSet d L χ_max ↔
      ∃ ψ : MPSState d L, ψ.maxBondDim ≤ χ_max ∧ ψ.toGrid = u := Iff.rfl
/-- Admissible bounded-bond-dimension MPS subset of `⨂[ℝ] (_ : Fin L), (Fin d → ℝ)`. -/
def admissibleMPSKetSet (d L χ_max : ℕ) : Set (⨂[ℝ] (_ : Fin L), (Fin d → ℝ)) :=
  {Ψ | ∃ ψ : MPSState d L, ψ.maxBondDim ≤ χ_max ∧ ψ.toKet = Ψ}
theorem admissibleMPSKetSet_def (d L χ_max : ℕ) : admissibleMPSKetSet d L χ_max =
    {Ψ | ∃ ψ : MPSState d L, ψ.maxBondDim ≤ χ_max ∧ ψ.toKet = Ψ} := rfl
@[simp, grind =] theorem mem_admissibleMPSKetSet_iff {d L χ_max : ℕ}
    {Ψ : ⨂[ℝ] (_ : Fin L), (Fin d → ℝ)} :
    Ψ ∈ admissibleMPSKetSet d L χ_max ↔
      ∃ ψ : MPSState d L, ψ.maxBondDim ≤ χ_max ∧ ψ.toKet = Ψ := Iff.rfl
/-- Decoding any `ψ : MPSState d L` with `ψ.maxBondDim ≤ χ_max` lands in `admissibleMPSGridSet`. -/
theorem toGrid_mem_admissibleMPSGridSet {d L χ_max : ℕ} (ψ : MPSState d L)
    (hχ : ψ.maxBondDim ≤ χ_max) : ψ.toGrid ∈ admissibleMPSGridSet d L χ_max := ⟨ψ, hχ, rfl⟩
/-- Encoding any `ψ : MPSState d L` with `ψ.maxBondDim ≤ χ_max` lands in `admissibleMPSKetSet`. -/
theorem toKet_mem_admissibleMPSKetSet {d L χ_max : ℕ} (ψ : MPSState d L)
    (hχ : ψ.maxBondDim ≤ χ_max) : ψ.toKet ∈ admissibleMPSKetSet d L χ_max := ⟨ψ, hχ, rfl⟩
/-- For `0 < L` and `1 ≤ χ_max`, `0` belongs to `admissibleMPSGridSet d L χ_max`. -/
theorem zero_mem_admissibleMPSGridSet {d L χ_max : ℕ} (hL : 0 < L) (hχ : 1 ≤ χ_max) :
    (0 : EuclideanSpace ℝ (Fin (d ^ L))) ∈ admissibleMPSGridSet d L χ_max :=
  ⟨MPSState.constState d L 0, (MPSState.maxBondDim_constState d L 0).trans_le hχ,
    MPSState.toGrid_constState_zero d L hL⟩
/-- For `0 < L`, `admissibleMPSGridSet d L χ_max` is closed under real scalar multiplication. -/
theorem smul_mem_admissibleMPSGridSet {d L χ_max : ℕ} (hL : 0 < L) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin (d ^ L))} (hu : u ∈ admissibleMPSGridSet d L χ_max) :
    c • u ∈ admissibleMPSGridSet d L χ_max := by
  rcases hu with ⟨ψ, hχ, rfl⟩
  exact ⟨ψ.smul c, (MPSState.maxBondDim_smul c ψ).trans_le hχ, MPSState.toGrid_smul c ψ hL⟩
/-- Enlarging the bond-dimension cap `χ₁ ≤ χ₂` enlarges `admissibleMPSGridSet`. -/
theorem admissibleMPSGridSet_mono {d L χ₁ χ₂ : ℕ} (hχ : χ₁ ≤ χ₂) :
    admissibleMPSGridSet d L χ₁ ⊆ admissibleMPSGridSet d L χ₂ := by
  rintro u ⟨ψ, hψ, rfl⟩; exact ⟨ψ, hψ.trans hχ, rfl⟩
/-- `tensorizeEquiv d L` maps `admissibleMPSGridSet d L χ_max` onto `admissibleMPSKetSet d L χ_max`.
-/
theorem image_tensorizeEquiv_admissibleMPSGridSet (d L χ_max : ℕ) :
    tensorizeEquiv d L '' admissibleMPSGridSet d L χ_max = admissibleMPSKetSet d L χ_max := by
  ext Ψ; simp only [Set.mem_image, mem_admissibleMPSGridSet_iff, mem_admissibleMPSKetSet_iff]
  exact ⟨fun ⟨_, ⟨ψ, hχ, hgrid⟩, hmap⟩ ↦
      ⟨ψ, hχ, (MPSState.toKet_def ψ).trans ((congr_arg _ hgrid).trans hmap)⟩,
    fun ⟨ψ, hχ, hket⟩ ↦ ⟨ψ.toGrid, ⟨ψ, hχ, rfl⟩, (MPSState.toKet_def ψ).symm.trans hket⟩⟩
end AdmissibleManifold

section CenterSVDTruncation
/-- Mixed-canonical center-matrix SVD truncation discarding singular values `< ε_SVD` and capping
retained rank at `χ_max`. -/
noncomputable def svdTruncateCenter {rL rR : ℕ} (C : Matrix (Fin rL) (Fin rR) ℝ)
    (χ_max : ℕ) (ε_SVD : ℝ) : Matrix (Fin rL) (Fin rR) ℝ :=
  (C.truncSvdTol ε_SVD).truncatedSVD χ_max
theorem svdTruncateCenter_def {rL rR : ℕ} (C : Matrix (Fin rL) (Fin rR) ℝ)
    (χ_max : ℕ) (ε_SVD : ℝ) :
    svdTruncateCenter C χ_max ε_SVD = (C.truncSvdTol ε_SVD).truncatedSVD χ_max := rfl
@[simp, grind =] theorem svdTruncateCenter_zero_rank {rL rR : ℕ}
    (C : Matrix (Fin rL) (Fin rR) ℝ) (ε_SVD : ℝ) : svdTruncateCenter C 0 ε_SVD = 0 := by
  rw [svdTruncateCenter_def, Matrix.truncatedSVD_zero]
/-- The matrix rank of `svdTruncateCenter C χ_max ε_SVD` never exceeds `χ_max`. -/
theorem rank_svdTruncateCenter_le {rL rR : ℕ} (C : Matrix (Fin rL) (Fin rR) ℝ)
    (χ_max : ℕ) (ε_SVD : ℝ) : (svdTruncateCenter C χ_max ε_SVD).rank ≤ χ_max := by
  rw [svdTruncateCenter_def]; exact (C.truncSvdTol ε_SVD).rank_truncatedSVD_le χ_max
private lemma truncatedSVD_eq_self_of_rank_le {rL rR χ_max : ℕ}
    (A : Matrix (Fin rL) (Fin rR) ℝ) (hrank : A.rank ≤ χ_max) : A.truncatedSVD χ_max = A := by
  have hsv : (Matrix.toEuclideanLin A).singularValues χ_max = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]; exact hrank
  have hmax : Matrix.maxSingularValue (A - A.truncatedSVD χ_max) = 0 := by
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.maxSingularValue_eq_l2OpNorm, Matrix.l2_opNorm_sub_truncatedSVD, hsv]
  exact (sub_eq_zero.mp (by_contra fun hne ↦
    lt_irrefl 0 (hmax ▸ (Matrix.maxSingularValue_pos_iff _).mpr hne))).symm
@[simp, grind =] theorem svdTruncateCenter_zero_matrix {rL rR : ℕ} (χ_max : ℕ) (ε_SVD : ℝ) :
    svdTruncateCenter (0 : Matrix (Fin rL) (Fin rR) ℝ) χ_max ε_SVD = 0 := by
  rw [svdTruncateCenter_def, Matrix.truncSvdTol_zero]
  exact truncatedSVD_eq_self_of_rank_le 0 (by simp)
/-- Whenever `(C.truncSvdTol ε_SVD).rank ≤ χ_max`, `svdTruncateCenter` equals `C.truncSvdTol ε_SVD`.
-/
theorem svdTruncateCenter_eq_truncSvdTol_of_rank_le {rL rR : ℕ}
    (C : Matrix (Fin rL) (Fin rR) ℝ) {χ_max : ℕ} (ε_SVD : ℝ)
    (hrank : (C.truncSvdTol ε_SVD).rank ≤ χ_max) :
    svdTruncateCenter C χ_max ε_SVD = C.truncSvdTol ε_SVD := by
  rw [svdTruncateCenter_def]; exact truncatedSVD_eq_self_of_rank_le _ hrank
/-- Whenever `rR ≤ χ_max`, `svdTruncateCenter C χ_max ε_SVD = C.truncSvdTol ε_SVD`. -/
theorem svdTruncateCenter_eq_truncSvdTol_of_width_le {rL rR : ℕ}
    (C : Matrix (Fin rL) (Fin rR) ℝ) {χ_max : ℕ} (ε_SVD : ℝ) (hrR : rR ≤ χ_max) :
    svdTruncateCenter C χ_max ε_SVD = C.truncSvdTol ε_SVD :=
  svdTruncateCenter_eq_truncSvdTol_of_rank_le C ε_SVD
    (((C.truncSvdTol ε_SVD).rank_le_card_width).trans (by simpa using hrR))
/-- Frobenius-norm error bound `Matrix.frobNorm (C - C.truncSvdTol ε_SVD) ≤ √rL * max ε_SVD 0`. -/
theorem frobNorm_sub_truncSvdTol_le {rL rR : ℕ} (C : Matrix (Fin rL) (Fin rR) ℝ) (ε_SVD : ℝ) :
    Matrix.frobNorm (C - C.truncSvdTol ε_SVD) ≤ Real.sqrt (rL : ℝ) * max ε_SVD 0 := by
  open scoped Matrix.Norms.L2Operator in
  calc Matrix.frobNorm (C - C.truncSvdTol ε_SVD)
      ≤ Real.sqrt (Fintype.card (Fin rL) : ℝ) *
          Matrix.maxSingularValue (C - C.truncSvdTol ε_SVD) :=
        Matrix.frobNorm_le_sqrt_card_left_mul_maxSingularValue (C - C.truncSvdTol ε_SVD)
    _ = Real.sqrt (rL : ℝ) * ‖C - C.truncSvdTol ε_SVD‖ := by
        rw [Fintype.card_fin, Matrix.maxSingularValue_eq_l2OpNorm]
    _ ≤ Real.sqrt (rL : ℝ) * max ε_SVD 0 :=
        mul_le_mul_of_nonneg_left (C.l2_opNorm_sub_truncSvdTol_le ε_SVD) (Real.sqrt_nonneg _)
/-- Mixed-canonical global-to-center Frobenius error identity for `svdTruncateCenter`. -/
theorem sum_sq_mixedCanonical_svdTruncateCenter_eq {d L : ℕ} (ψ : MPSState d L)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ L) (hk₂ : k₂ ≤ L)
    (hL : ∀ i : Fin L, i.1 < k₁ → ψ.IsLeftCanonicalAt i)
    (hR : ∀ i : Fin L, k₂ ≤ i.1 → ψ.IsRightCanonicalAt i)
    (C : Matrix (Fin (ψ.bondDim ⟨k₁, Nat.lt_succ_of_le hk₁⟩))
      (Fin (ψ.bondDim ⟨k₂, Nat.lt_succ_of_le hk₂⟩)) ℝ) (χ_max : ℕ) (ε_SVD : ℝ) :
    ∑ u, ∑ v, ((ψ.leftBlockMat k₁ hk₁ * C * ψ.rightBlockMat k₂ hk₂ -
        ψ.leftBlockMat k₁ hk₁ * svdTruncateCenter C χ_max ε_SVD *
          ψ.rightBlockMat k₂ hk₂) u v) ^ 2 =
      (Matrix.frobNorm (C - svdTruncateCenter C χ_max ε_SVD)) ^ 2 :=
  (ψ.sum_sq_mixedCanonical_sub_eq hk₁ hk₂ hL hR C (svdTruncateCenter C χ_max ε_SVD)).trans
    (Matrix.frobNorm_sq_eq_sum_sq (C - svdTruncateCenter C χ_max ε_SVD)).symm
end CenterSVDTruncation

/-! ### 2. Concrete genuine bipartite SVD-truncated MPS compressor -/
section BipartiteSVDCompressor
private lemma sum_ite_val_eq {n v : ℕ} (hv : v < n) (f : Fin n → ℝ) :
    (∑ x : Fin n, if x.1 = v then f x else 0) = f ⟨v, hv⟩ := by
  rw [Finset.sum_eq_single ⟨v, hv⟩ (fun x _ hx ↦ ite_eq_right fun h ↦ hx (Fin.ext h))
    (fun h ↦ False.elim (h (Finset.mem_univ _))), ite_eq_left rfl]
private lemma suffix_induction {L : ℕ} (Q : (k : ℕ) → k ≤ L → Prop) (hL : Q L le_rfl)
    (hstep : ∀ k (hk : k < L), Q (k + 1) hk → Q k hk.le) (k : ℕ) (hk : k ≤ L) : Q k hk := by
  generalize hm : L - k = m; induction m generalizing k with
  | zero => exact (by omega : k = L) ▸ hL
  | succ _ ih => exact hstep k (by omega) (ih (k + 1) (by omega) (by omega))
/-- Canonical bipartite index equivalence `Fin (d ^ (L / 2)) × Fin (d ^ (L - L / 2)) ≃ Fin (d ^ L)`
induced by `rowMajorEquiv d (L / 2) (L - L / 2)` across `L / 2 + (L - L / 2) = L`. -/
def bipartiteGridEquiv (d L : ℕ) : Fin (d ^ (L / 2)) × Fin (d ^ (L - L / 2)) ≃ Fin (d ^ L) :=
  (rowMajorEquiv d (L / 2) (L - L / 2)).trans
    (finCongr (congr_arg (d ^ ·) (Nat.add_sub_of_le (Nat.div_le_self L 2))))
@[simp, grind =] theorem bipartiteGridEquiv_apply_val (d L : ℕ)
    (ℓL : Fin (d ^ (L / 2))) (ℓR : Fin (d ^ (L - L / 2))) :
    (bipartiteGridEquiv d L (ℓL, ℓR)).1 = ℓL.1 + d ^ (L / 2) * ℓR.1 := rfl
private lemma bipartiteGridEquiv_baseDigitEquiv (d L : ℕ) (s : Fin L → Fin d) :
    bipartiteGridEquiv d L
      (baseDigitEquiv d (L / 2)
        (fun q : Fin (L / 2) ↦ s ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.div_le_self L 2)⟩),
       baseDigitEquiv d (L - L / 2) (fun q : Fin (L - L / 2) ↦ s ⟨L / 2 + q.1, by omega⟩)) =
      baseDigitEquiv d L s := by
  ext; rw [bipartiteGridEquiv_apply_val, baseDigitEquiv_apply_val, baseDigitEquiv_apply_val,
    baseDigitEquiv_apply_val]
  let e : Fin (L / 2 + (L - L / 2)) ≃ Fin L := finCongr (Nat.add_sub_of_le (Nat.div_le_self L 2))
  rw [← e.sum_comp, Fin.sum_univ_add, Finset.mul_sum]
  refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
  · rw [show e (Fin.castAdd (L - L / 2) i) =
      ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.div_le_self L 2)⟩ from Fin.ext rfl]
  · rw [show e (Fin.natAdd (L / 2) j) = ⟨L / 2 + j.1, by omega⟩ from Fin.ext (by simp [e]),
      show (⟨L / 2 + j.1, by omega⟩ : Fin L).1 = L / 2 + j.1 from rfl, pow_add]; ring
/-- Midpoint `d ^ (L / 2) × d ^ (L - L / 2)` matricization of `v : EuclideanSpace ℝ (Fin (d ^ L))`.
-/
def bipartiteUnfolding (d L : ℕ) (v : EuclideanSpace ℝ (Fin (d ^ L))) :
    Matrix (Fin (d ^ (L / 2))) (Fin (d ^ (L - L / 2))) ℝ :=
  Matrix.of fun ℓL ℓR ↦ v (bipartiteGridEquiv d L (ℓL, ℓR))
theorem bipartiteUnfolding_def (d L : ℕ) (v : EuclideanSpace ℝ (Fin (d ^ L))) :
    bipartiteUnfolding d L v = Matrix.of fun ℓL ℓR ↦ v (bipartiteGridEquiv d L (ℓL, ℓR)) := rfl
@[simp, grind =] theorem bipartiteUnfolding_apply (d L : ℕ) (v : EuclideanSpace ℝ (Fin (d ^ L)))
    (ℓL : Fin (d ^ (L / 2))) (ℓR : Fin (d ^ (L - L / 2))) :
    bipartiteUnfolding d L v ℓL ℓR = v (bipartiteGridEquiv d L (ℓL, ℓR)) := rfl
/-- Reshaping `v` into `bipartiteUnfolding d L v` preserves the exact Euclidean / Frobenius norm. -/
theorem frobNorm_bipartiteUnfolding (d L : ℕ) (v : EuclideanSpace ℝ (Fin (d ^ L))) :
    Matrix.frobNorm (bipartiteUnfolding d L v) = ‖v‖ := by
  have hsq : Matrix.frobNorm (bipartiteUnfolding d L v) ^ 2 = ‖v‖ ^ 2 := by
    rw [Matrix.frobNorm_sq_eq_sum_sq, PiLp.norm_sq_eq_of_L2,
      ← (bipartiteGridEquiv d L).sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun ℓL _ ↦ Finset.sum_congr rfl fun ℓR _ ↦ by
      rw [bipartiteUnfolding_apply, Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (Matrix.frobNorm_nonneg _) (norm_nonneg v)).mp hsq
/-- Virtual bond-dimension profile `D_k = if k ≤ L / 2 then d ^ k else d ^ (L - k)`. -/
def bipartiteBondDim (d L : ℕ) (k : Fin (L + 1)) : ℕ :=
  if k.1 ≤ L / 2 then d ^ k.1 else d ^ (L - k.1)
theorem bipartiteBondDim_def (d L : ℕ) (k : Fin (L + 1)) :
    bipartiteBondDim d L k = if k.1 ≤ L / 2 then d ^ k.1 else d ^ (L - k.1) := rfl
@[simp, grind =] theorem bipartiteBondDim_zero (d L : ℕ) : bipartiteBondDim d L 0 = 1 := by
  simp [bipartiteBondDim]
/-- Right boundary condition `bipartiteBondDim d L (Fin.last L) = 1` for `0 < L`. -/
theorem bipartiteBondDim_last (d : ℕ) {L : ℕ} (hL : 0 < L) :
    bipartiteBondDim d L (Fin.last L) = 1 := by
  rw [bipartiteBondDim_def, ite_eq_right (by dsimp [Fin.last]; omega), Fin.val_last, Nat.sub_self,
    pow_zero]
private lemma bipartiteBondDim_le_pow_div (d : ℕ) (hd : 0 < d) (L : ℕ) (k : Fin (L + 1)) :
    bipartiteBondDim d L k ≤ d ^ (L / 2) := by
  rw [bipartiteBondDim_def]; split_ifs with hk
  · exact Nat.pow_le_pow_right hd hk
  · exact Nat.pow_le_pow_right hd (by omega)
/-- Explicit mixed-canonical `MPSState d L` realizing any midpoint matrix
`M : Matrix (Fin (d ^ (L / 2))) (Fin (d ^ (L - L / 2))) ℝ` with left-canonical prefix cores
(`i < L / 2`), center core `M` (`i = L / 2`), and right-canonical suffix cores (`L / 2 < i`). -/
def bipartiteMatrixMPS {d L : ℕ} (hL : 0 < L)
    (M : Matrix (Fin (d ^ (L / 2))) (Fin (d ^ (L - L / 2))) ℝ) : MPSState d L where
  bondDim := bipartiteBondDim d L
  bondDim_zero := bipartiteBondDim_zero d L
  bondDim_last := bipartiteBondDim_last d hL
  tt :=
    { cores i α s β :=
        if _hi : i.1 < L / 2 then if β.1 = α.1 + d ^ i.1 * s.1 then 1 else 0
        else if hm : i.1 = L / 2 then
          M ⟨α.1, α.2.trans_eq (by rw [bipartiteBondDim_def, Fin.val_castSucc, hm,
              ite_eq_left le_rfl])⟩
            ⟨s.1 + d * β.1, by
              have hβ : β.1 < d ^ (L - (L / 2 + 1)) := β.2.trans_eq (by
                rw [bipartiteBondDim_def, Fin.val_succ, hm, ite_eq_right (by omega)])
              calc s.1 + d * β.1 < d + d * β.1 := Nat.add_lt_add_right s.2 _
                _ = d * (β.1 + 1) := by ring
                _ ≤ d * d ^ (L - (L / 2 + 1)) := Nat.mul_le_mul_left d hβ
                _ = d ^ (L - L / 2) := by
                    rw [← pow_succ', show L - (L / 2 + 1) + 1 = L - L / 2 by omega]⟩
        else if α.1 = s.1 + d * β.1 then 1 else 0 }

section MatrixRealization
variable {d L : ℕ} (hL : 0 < L) (M : Matrix (Fin (d ^ (L / 2))) (Fin (d ^ (L - L / 2))) ℝ)
private lemma coreMat_bipartiteMatrixMPS_of_lt {i : Fin L} (hi : i.1 < L / 2) (s : Fin d)
    (α : Fin ((bipartiteMatrixMPS hL M).bondDim ⟨i.1, Nat.lt_succ_of_le i.2.le⟩))
    (β : Fin ((bipartiteMatrixMPS hL M).bondDim ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) :
    (bipartiteMatrixMPS hL M).coreMat i s α β = if β.1 = α.1 + d ^ i.1 * s.1 then 1 else 0 := by
  rw [MPSState.coreMat_apply]; exact dite_eq_left hi
private lemma coreMat_bipartiteMatrixMPS_of_gt {i : Fin L} (hi : L / 2 < i.1) (s : Fin d)
    (α : Fin ((bipartiteMatrixMPS hL M).bondDim ⟨i.1, Nat.lt_succ_of_le i.2.le⟩))
    (β : Fin ((bipartiteMatrixMPS hL M).bondDim ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) :
    (bipartiteMatrixMPS hL M).coreMat i s α β = if α.1 = s.1 + d * β.1 then 1 else 0 := by
  rw [MPSState.coreMat_apply]
  change (if _ : i.1 < L / 2 then _ else if hm : i.1 = L / 2 then _ else _) = _
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
private lemma isLeftCanonicalAt_bipartiteMatrixMPS (hd : 0 < d) (i : Fin L) (hi : i.1 < L / 2) :
    (bipartiteMatrixMPS hL M).IsLeftCanonicalAt i := by
  rw [MPSState.isLeftCanonicalAt_iff]
  have hL_dim : (bipartiteMatrixMPS hL M).bondDim ⟨i.1, Nat.lt_succ_of_le i.2.le⟩ = d ^ i.1 := by
    change bipartiteBondDim d L _ = _; rw [bipartiteBondDim_def, ite_eq_left hi.le]
  have hR_dim : (bipartiteMatrixMPS hL M).bondDim ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ =
      d ^ (i.1 + 1) := by
    change bipartiteBondDim d L _ = _; rw [bipartiteBondDim_def, ite_eq_left (by dsimp; omega)]
  have hpow_pos : 0 < d ^ i.1 := pow_pos hd i.1
  ext β₁ β₂; rw [Matrix.sum_apply]
  have hβ₁ : β₁.1 < d ^ i.1 * d := by rw [← pow_succ, ← hR_dim]; exact β₁.2
  have hs₀ : β₁.1 / d ^ i.1 < d := (Nat.div_lt_iff_lt_mul hpow_pos).mpr (by linarith)
  have hα₀ : β₁.1 % d ^ i.1 <
      (bipartiteMatrixMPS hL M).bondDim ⟨i.1, Nat.lt_succ_of_le i.2.le⟩ := by
    rw [hL_dim]; exact Nat.mod_lt β₁.1 hpow_pos
  refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans
    ((sum_ite_val_eq hs₀ (fun _ ↦ if β₂.1 = β₁.1 then 1 else 0)).trans ?_)
  · rw [Matrix.mul_apply]
    refine (Finset.sum_congr rfl fun α _ ↦ ?_).trans (sum_ite_val_eq hα₀
      (fun _ ↦ if s.1 = β₁.1 / d ^ i.1 then (if β₂.1 = β₁.1 then 1 else 0) else 0))
    have hα_lt : α.1 < d ^ i.1 := by rw [← hL_dim]; exact α.2
    rw [Matrix.transpose_apply, coreMat_bipartiteMatrixMPS_of_lt hL M hi,
      coreMat_bipartiteMatrixMPS_of_lt hL M hi]
    by_cases h1 : β₁.1 = α.1 + d ^ i.1 * s.1
    · have hmod : α.1 = β₁.1 % d ^ i.1 := by
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hα_lt]
      have hdiv : s.1 = β₁.1 / d ^ i.1 := by
        rw [h1, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hα_lt, zero_add]
      rw [ite_eq_left h1, one_mul, ite_eq_left hmod, ite_eq_left hdiv, ← h1]
    · rw [ite_eq_right h1, zero_mul]; split_ifs with hm hd'
      · exfalso; apply h1; rw [hm, hd']; exact (Nat.mod_add_div β₁.1 (d ^ i.1)).symm
      all_goals rfl
  · rw [Matrix.one_apply]
    by_cases h12 : β₁ = β₂
    · subst h12; simp
    · rw [ite_eq_right (fun hv ↦ h12 (Fin.ext hv.symm)), ite_eq_right h12]
private lemma isRightCanonicalAt_bipartiteMatrixMPS (hd : 0 < d) (i : Fin L) (hi : L / 2 < i.1) :
    (bipartiteMatrixMPS hL M).IsRightCanonicalAt i := by
  rw [MPSState.isRightCanonicalAt_iff]
  have hL_dim : (bipartiteMatrixMPS hL M).bondDim ⟨i.1, Nat.lt_succ_of_le i.2.le⟩ =
      d ^ (L - i.1) := by
    change bipartiteBondDim d L _ = _; rw [bipartiteBondDim_def, ite_eq_right (by dsimp; omega)]
  have hR_dim : (bipartiteMatrixMPS hL M).bondDim ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ =
      d ^ (L - (i.1 + 1)) := by
    change bipartiteBondDim d L _ = _; rw [bipartiteBondDim_def, ite_eq_right (by dsimp; omega)]
  ext α₁ α₂; rw [Matrix.sum_apply]
  have hα₁ : α₁.1 < d * d ^ (L - (i.1 + 1)) := by
    rw [← pow_succ', show L - (i.1 + 1) + 1 = L - i.1 by omega, ← hL_dim]; exact α₁.2
  have hs₀ : α₁.1 % d < d := Nat.mod_lt _ hd
  have hβ₀ : α₁.1 / d <
      (bipartiteMatrixMPS hL M).bondDim ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
    rw [hR_dim]; exact (Nat.div_lt_iff_lt_mul hd).mpr (by linarith)
  refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans
    ((sum_ite_val_eq hs₀ (fun _ ↦ if α₂.1 = α₁.1 then 1 else 0)).trans ?_)
  · rw [Matrix.mul_apply]
    refine (Finset.sum_congr rfl fun β _ ↦ ?_).trans (sum_ite_val_eq hβ₀
      (fun _ ↦ if s.1 = α₁.1 % d then (if α₂.1 = α₁.1 then 1 else 0) else 0))
    rw [Matrix.transpose_apply, coreMat_bipartiteMatrixMPS_of_gt hL M hi,
      coreMat_bipartiteMatrixMPS_of_gt hL M hi]
    by_cases h1 : α₁.1 = s.1 + d * β.1
    · have hmod : s.1 = α₁.1 % d := by rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
      have hdiv : β.1 = α₁.1 / d := by
        rw [h1, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt s.2, zero_add]
      rw [ite_eq_left h1, one_mul, ite_eq_left hdiv, ite_eq_left hmod, ← h1]
    · rw [ite_eq_right h1, zero_mul]; split_ifs with hd' hm
      · exfalso; apply h1; rw [hm, hd']; exact (Nat.mod_add_div α₁.1 d).symm
      all_goals rfl
  · rw [Matrix.one_apply]
    by_cases h12 : α₁ = α₂
    · subst h12; simp
    · rw [ite_eq_right (fun hv ↦ h12 (Fin.ext hv.symm)), ite_eq_right h12]
private lemma prefixMat_bipartiteMatrixMPS (k : ℕ) (hk_div : k ≤ L / 2) (hk : k ≤ L)
    (s : Fin L → Fin d) (α : Fin ((bipartiteMatrixMPS hL M).bondDim ⟨k, Nat.lt_succ_of_le hk⟩)) :
    (bipartiteMatrixMPS hL M).tt.prefixMat k hk s
        ⟨0, NeZero.pos ((bipartiteMatrixMPS hL M).bondDim 0)⟩ α =
      if α.1 = ∑ q : Fin k, (s ⟨q.1, by omega⟩).1 * d ^ q.1 then 1 else 0 := by
  induction k with
  | zero =>
    rw [TensorTrain.TTDecomposition.prefixMat_zero]
    have hα0 : α.1 = 0 := Nat.lt_one_iff.mp (α.2.trans_eq (bipartiteBondDim_zero d L))
    rw [show α = ⟨0, NeZero.pos ((bipartiteMatrixMPS hL M).bondDim 0)⟩ from Fin.ext hα0,
      Matrix.one_apply_eq]; simp
  | succ k ih =>
    have hk_lt_div : k < L / 2 := Nat.lt_of_succ_le hk_div
    have hk_le : k ≤ L := Nat.le_of_succ_le hk
    rw [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    let val_k : ℕ := ∑ q : Fin k, (s ⟨q.1, by omega⟩).1 * d ^ q.1
    have hval_lt : val_k < (bipartiteMatrixMPS hL M).bondDim ⟨k, Nat.lt_succ_of_le hk_le⟩ := by
      change val_k < bipartiteBondDim d L _
      rw [bipartiteBondDim_def, ite_eq_left hk_lt_div.le,
        show val_k = (baseDigitEquiv d k (fun q ↦ s ⟨q.1, by omega⟩)).1 from
          (baseDigitEquiv_apply_val d k _).symm]
      exact (baseDigitEquiv d k _).2
    refine (Finset.sum_congr rfl fun γ _ ↦ ?_).trans ((sum_ite_val_eq hval_lt
      (fun γ ↦ if α.1 = γ.1 + d ^ k * (s ⟨k, hk⟩).1 then 1 else 0)).trans ?_)
    · rw [ih hk_lt_div.le hk_le γ, ← MPSState.coreMat_def,
        coreMat_bipartiteMatrixMPS_of_lt hL M hk_lt_div]; split_ifs <;> simp
    · rw [show (∑ q : Fin (k + 1), (s ⟨q.1, by omega⟩).1 * d ^ q.1) =
        val_k + d ^ k * (s ⟨k, hk⟩).1 by rw [Fin.sum_univ_castSucc]; dsimp [val_k]; ring]
private lemma suffix_sum_step {k : ℕ} (hk : k < L) (s : Fin L → Fin d) :
    (∑ q : Fin (L - k), (s ⟨k + q.1, by omega⟩).1 * d ^ q.1) =
      (s ⟨k, hk⟩).1 + d * ∑ q : Fin (L - (k + 1)), (s ⟨k + 1 + q.1, by omega⟩).1 * d ^ q.1 := by
  let e : Fin ((L - (k + 1)) + 1) ≃ Fin (L - k) := finCongr (by omega)
  rw [← e.sum_comp, Fin.sum_univ_succ, Finset.mul_sum,
    show (⟨k + (e 0).1, by omega⟩ : Fin L) = ⟨k, hk⟩ from Fin.ext (by simp [e]),
    show (e 0).1 = 0 from rfl, pow_zero, mul_one]
  refine congr_arg ((s ⟨k, hk⟩).1 + ·) (Finset.sum_congr rfl fun q _ ↦ ?_)
  rw [show (⟨k + (e q.succ).1, by omega⟩ : Fin L) = ⟨k + 1 + q.1, by omega⟩ from
      Fin.ext (by simp [e]; omega), show (e q.succ).1 = q.1 + 1 by simp [e], pow_succ']; ring
private lemma suffixMat_bipartiteMatrixMPS (k : ℕ) (hk_gt : L / 2 < k) (hk : k ≤ L)
    (s : Fin L → Fin d) (α : Fin ((bipartiteMatrixMPS hL M).bondDim ⟨k, Nat.lt_succ_of_le hk⟩)) :
    (bipartiteMatrixMPS hL M).tt.suffixMat k hk s α
        ⟨0, NeZero.pos ((bipartiteMatrixMPS hL M).bondDim (Fin.last L))⟩ =
      if α.1 = ∑ q : Fin (L - k), (s ⟨k + q.1, by omega⟩).1 * d ^ q.1 then 1 else 0 := by
  refine suffix_induction (fun k hk ↦ L / 2 < k →
    ∀ α : Fin ((bipartiteMatrixMPS hL M).bondDim ⟨k, Nat.lt_succ_of_le hk⟩),
      (bipartiteMatrixMPS hL M).tt.suffixMat k hk s α
        ⟨0, NeZero.pos ((bipartiteMatrixMPS hL M).bondDim (Fin.last L))⟩ =
      if α.1 = ∑ q : Fin (L - k), (s ⟨k + q.1, by omega⟩).1 * d ^ q.1 then 1 else 0)
    (fun _ α ↦ ?_) (fun k hlt ih hk_gt' α ↦ ?_) k hk hk_gt α
  · rw [TensorTrain.TTDecomposition.suffixMat_last]
    have hα0 : α.1 = 0 := Nat.lt_one_iff.mp (α.2.trans_eq (bipartiteBondDim_last d hL))
    rw [show α = ⟨0, NeZero.pos ((bipartiteMatrixMPS hL M).bondDim (Fin.last L))⟩ from Fin.ext hα0,
      Matrix.one_apply_eq]; simp
  · rw [(bipartiteMatrixMPS hL M).tt.suffixMat_eq_slice_mul k hlt s, Matrix.mul_apply]
    let val_next : ℕ := ∑ q : Fin (L - (k + 1)), (s ⟨k + 1 + q.1, by omega⟩).1 * d ^ q.1
    have hval_lt : val_next < (bipartiteMatrixMPS hL M).bondDim ⟨k + 1, Nat.succ_lt_succ hlt⟩ := by
      change val_next < bipartiteBondDim d L _
      rw [bipartiteBondDim_def, ite_eq_right (by dsimp; omega),
        show val_next = (baseDigitEquiv d (L - (k + 1)) (fun q ↦ s ⟨k + 1 + q.1, by omega⟩)).1 from
          (baseDigitEquiv_apply_val _ _ _).symm]
      exact (baseDigitEquiv d (L - (k + 1)) _).2
    refine (Finset.sum_congr rfl fun β _ ↦ ?_).trans ((sum_ite_val_eq hval_lt
      (fun β ↦ if α.1 = (s ⟨k, hlt⟩).1 + d * β.1 then 1 else 0)).trans ?_)
    · rw [ih (by omega) β, ← MPSState.coreMat_def, coreMat_bipartiteMatrixMPS_of_gt hL M hk_gt']
      split_ifs <;> simp
    · rw [suffix_sum_step hlt s]
private lemma amplitude_bipartiteMatrixMPS (s : Fin L → Fin d) :
    (bipartiteMatrixMPS hL M).amplitude s =
      M (baseDigitEquiv d (L / 2)
          (fun q : Fin (L / 2) ↦ s ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.div_le_self L 2)⟩))
        (baseDigitEquiv d (L - L / 2)
          (fun q : Fin (L - L / 2) ↦ s ⟨L / 2 + q.1, by omega⟩)) := by
  have hm_lt : L / 2 < L := Nat.div_lt_self hL (by omega)
  rw [MPSState.amplitude_def,
    (bipartiteMatrixMPS hL M).tt.eval_eq_sum_prefix_slice_suffix ⟨L / 2, hm_lt⟩ s]
  let val_L : ℕ := ∑ q : Fin (L / 2), (s ⟨q.1, by omega⟩).1 * d ^ q.1
  have hvalL_lt :
      val_L < (bipartiteMatrixMPS hL M).bondDim ⟨L / 2, Nat.lt_succ_of_le hm_lt.le⟩ := by
    change val_L < bipartiteBondDim d L _
    rw [bipartiteBondDim_def, ite_eq_left le_rfl,
      show val_L = (baseDigitEquiv d (L / 2) (fun q ↦ s ⟨q.1, by omega⟩)).1 from
        (baseDigitEquiv_apply_val _ _ _).symm]
    exact (baseDigitEquiv d (L / 2) _).2
  let val_R : ℕ := ∑ q : Fin (L - (L / 2 + 1)), (s ⟨L / 2 + 1 + q.1, by omega⟩).1 * d ^ q.1
  have hvalR_lt :
      val_R < (bipartiteMatrixMPS hL M).bondDim ⟨L / 2 + 1, Nat.succ_lt_succ hm_lt⟩ := by
    change val_R < bipartiteBondDim d L _
    rw [bipartiteBondDim_def, ite_eq_right (by dsimp; omega),
      show val_R = (baseDigitEquiv d (L - (L / 2 + 1))
        (fun q ↦ s ⟨L / 2 + 1 + q.1, by omega⟩)).1 from (baseDigitEquiv_apply_val _ _ _).symm]
    exact (baseDigitEquiv d (L - (L / 2 + 1)) _).2
  refine (Finset.sum_congr rfl fun α _ ↦ ?_).trans ((sum_ite_val_eq hvalL_lt
    (fun α ↦ (bipartiteMatrixMPS hL M).tt.cores ⟨L / 2, hm_lt⟩ α (s ⟨L / 2, hm_lt⟩)
      ⟨val_R, hvalR_lt⟩)).trans ?_)
  · refine (Finset.sum_congr rfl fun β _ ↦ ?_).trans (sum_ite_val_eq hvalR_lt
      (fun β ↦ if α.1 = val_L then
        (bipartiteMatrixMPS hL M).tt.cores ⟨L / 2, hm_lt⟩ α (s ⟨L / 2, hm_lt⟩) β else 0))
    rw [prefixMat_bipartiteMatrixMPS hL M (L / 2) le_rfl hm_lt.le s α,
      suffixMat_bipartiteMatrixMPS hL M (L / 2 + 1) (Nat.lt_succ_self _) hm_lt s β]
    split_ifs <;> simp
  · change (if _ : L / 2 < L / 2 then _ else if hm : L / 2 = L / 2 then _ else _) = _
    rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]; congr 1
    · ext; rw [baseDigitEquiv_apply_val]
    · ext; rw [baseDigitEquiv_apply_val, suffix_sum_step hm_lt s]
private lemma toGrid_bipartiteMatrixMPS_bipartiteGridEquiv
    (ℓL : Fin (d ^ (L / 2))) (ℓR : Fin (d ^ (L - L / 2))) :
    (bipartiteMatrixMPS hL M).toGrid (bipartiteGridEquiv d L (ℓL, ℓR)) = M ℓL ℓR := by
  let s := (baseDigitEquiv d L).symm (bipartiteGridEquiv d L (ℓL, ℓR))
  have hs : bipartiteGridEquiv d L
      (baseDigitEquiv d (L / 2)
        (fun q : Fin (L / 2) ↦ s ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.div_le_self L 2)⟩),
       baseDigitEquiv d (L - L / 2)
        (fun q : Fin (L - L / 2) ↦ s ⟨L / 2 + q.1, by omega⟩)) =
      bipartiteGridEquiv d L (ℓL, ℓR) := by
    rw [bipartiteGridEquiv_baseDigitEquiv, Equiv.apply_symm_apply]
  have hpair := Prod.mk.inj ((bipartiteGridEquiv d L).injective hs)
  rw [MPSState.toGrid_apply, amplitude_bipartiteMatrixMPS hL M s, hpair.1, hpair.2]
end MatrixRealization

/-- Constructive bipartite SVD-truncated MPS compressor: reshapes any grid state `v` into
`bipartiteUnfolding d L v`, applies tolerance-truncated SVD at `ε_SVD / √(d ^ (L / 2))`, and
realizes the truncated matrix via `bipartiteMatrixMPS`. -/
noncomputable def bipartiteSVDCompressMPS (d : ℕ) (_hd : 0 < d) (L : ℕ) (hL : 0 < L)
    (ε_SVD : ℝ) (v : EuclideanSpace ℝ (Fin (d ^ L))) : MPSState d L :=
  bipartiteMatrixMPS hL
    ((bipartiteUnfolding d L v).truncSvdTol (ε_SVD / Real.sqrt ((d ^ (L / 2) : ℕ) : ℝ)))

section BipartiteSVDAPI
variable (d : ℕ) (hd : 0 < d) (L : ℕ) (hL : 0 < L)
@[simp, grind =] theorem bondDim_bipartiteSVDCompressMPS (ε_SVD : ℝ)
    (v : EuclideanSpace ℝ (Fin (d ^ L))) :
    (bipartiteSVDCompressMPS d hd L hL ε_SVD v).bondDim = bipartiteBondDim d L := rfl
/-- Prefix cores `i < L / 2` of `bipartiteSVDCompressMPS` are left-canonical. -/
theorem isLeftCanonicalAt_bipartiteSVDCompressMPS (ε_SVD : ℝ)
    (v : EuclideanSpace ℝ (Fin (d ^ L))) (i : Fin L) (hi : i.1 < L / 2) :
    (bipartiteSVDCompressMPS d hd L hL ε_SVD v).IsLeftCanonicalAt i :=
  isLeftCanonicalAt_bipartiteMatrixMPS hL _ hd i hi
/-- Suffix cores `L / 2 < i` of `bipartiteSVDCompressMPS` are right-canonical. -/
theorem isRightCanonicalAt_bipartiteSVDCompressMPS (ε_SVD : ℝ)
    (v : EuclideanSpace ℝ (Fin (d ^ L))) (i : Fin L) (hi : L / 2 < i.1) :
    (bipartiteSVDCompressMPS d hd L hL ε_SVD v).IsRightCanonicalAt i :=
  isRightCanonicalAt_bipartiteMatrixMPS hL _ hd i hi
/-- `(bipartiteSVDCompressMPS d hd L hL ε_SVD v).maxBondDim` never exceeds `d ^ (L / 2)`. -/
theorem maxBondDim_bipartiteSVDCompressMPS_le (ε_SVD : ℝ) (v : EuclideanSpace ℝ (Fin (d ^ L))) :
    (bipartiteSVDCompressMPS d hd L hL ε_SVD v).maxBondDim ≤ d ^ (L / 2) :=
  MPSState.maxBondDim_le_iff.mpr (bipartiteBondDim_le_pow_div d hd L)
/-- Physical-grid projection induced by `bipartiteSVDCompressMPS` onto the admissible MPS set. -/
noncomputable def bipartiteSVDProject (ε_SVD : ℝ) (v : EuclideanSpace ℝ (Fin (d ^ L))) :
    EuclideanSpace ℝ (Fin (d ^ L)) := (bipartiteSVDCompressMPS d hd L hL ε_SVD v).toGrid
theorem bipartiteSVDProject_def (ε_SVD : ℝ) (v : EuclideanSpace ℝ (Fin (d ^ L))) :
    bipartiteSVDProject d hd L hL ε_SVD v =
      (bipartiteSVDCompressMPS d hd L hL ε_SVD v).toGrid := rfl
@[simp, grind =] theorem bipartiteSVDProject_bipartiteGridEquiv (ε_SVD : ℝ)
    (v : EuclideanSpace ℝ (Fin (d ^ L))) (ℓL : Fin (d ^ (L / 2))) (ℓR : Fin (d ^ (L - L / 2))) :
    bipartiteSVDProject d hd L hL ε_SVD v (bipartiteGridEquiv d L (ℓL, ℓR)) =
      (bipartiteUnfolding d L v).truncSvdTol (ε_SVD / Real.sqrt ((d ^ (L / 2) : ℕ) : ℝ)) ℓL ℓR :=
  toGrid_bipartiteMatrixMPS_bipartiteGridEquiv hL _ ℓL ℓR
/-- Whenever `d ^ (L / 2) ≤ χ_max`, `bipartiteSVDProject` lands in `admissibleMPSGridSet d L χ_max`.
-/
theorem bipartiteSVDProject_mem_admissibleMPSGridSet {χ_max : ℕ} (hχ : d ^ (L / 2) ≤ χ_max)
    (ε_SVD : ℝ) (v : EuclideanSpace ℝ (Fin (d ^ L))) :
    bipartiteSVDProject d hd L hL ε_SVD v ∈ admissibleMPSGridSet d L χ_max :=
  ⟨bipartiteSVDCompressMPS d hd L hL ε_SVD v,
    (maxBondDim_bipartiteSVDCompressMPS_le d hd L hL ε_SVD v).trans hχ, rfl⟩
/-- Exact Euclidean-to-Frobenius error identity for `bipartiteSVDProject`. -/
theorem norm_bipartiteSVDProject_sub_eq_frobNorm (ε_SVD : ℝ) (v : EuclideanSpace ℝ (Fin (d ^ L))) :
    ‖bipartiteSVDProject d hd L hL ε_SVD v - v‖ =
      Matrix.frobNorm (bipartiteUnfolding d L v -
        (bipartiteUnfolding d L v).truncSvdTol (ε_SVD / Real.sqrt ((d ^ (L / 2) : ℕ) : ℝ))) := by
  let U := bipartiteUnfolding d L v
  let tol := ε_SVD / Real.sqrt ((d ^ (L / 2) : ℕ) : ℝ)
  have hsq : ‖bipartiteSVDProject d hd L hL ε_SVD v - v‖ ^ 2 =
      Matrix.frobNorm (U - U.truncSvdTol tol) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Matrix.frobNorm_sq_eq_sum_sq,
      ← (bipartiteGridEquiv d L).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ℓL _ ↦ Finset.sum_congr rfl fun ℓR _ ↦ ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.sub_apply,
      bipartiteSVDProject_bipartiteGridEquiv]
    dsimp only [U, tol]; rw [bipartiteUnfolding_apply]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (Matrix.frobNorm_nonneg _)).mp hsq
/-- Uniform Euclidean tolerance bound `‖bipartiteSVDProject d hd L hL ε_SVD v - v‖ ≤ ε_SVD`. -/
theorem norm_bipartiteSVDProject_sub_le {ε_SVD : ℝ} (hε : 0 ≤ ε_SVD)
    (v : EuclideanSpace ℝ (Fin (d ^ L))) : ‖bipartiteSVDProject d hd L hL ε_SVD v - v‖ ≤ ε_SVD := by
  let s := Real.sqrt ((d ^ (L / 2) : ℕ) : ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (pow_pos hd (L / 2)))
  calc ‖bipartiteSVDProject d hd L hL ε_SVD v - v‖
      = Matrix.frobNorm (bipartiteUnfolding d L v -
          (bipartiteUnfolding d L v).truncSvdTol (ε_SVD / s)) :=
        norm_bipartiteSVDProject_sub_eq_frobNorm d hd L hL ε_SVD v
    _ ≤ s * max (ε_SVD / s) 0 := frobNorm_sub_truncSvdTol_le (bipartiteUnfolding d L v) _
    _ = s * (ε_SVD / s) := by rw [max_eq_left (div_nonneg hε hs.le)]
    _ = ε_SVD := mul_div_cancel₀ ε_SVD hs.ne'
/-- At any nonpositive tolerance `ε_SVD ≤ 0`, `bipartiteSVDProject` reconstructs `v` exactly. -/
theorem bipartiteSVDProject_of_nonpos {ε_SVD : ℝ} (hε : ε_SVD ≤ 0)
    (v : EuclideanSpace ℝ (Fin (d ^ L))) : bipartiteSVDProject d hd L hL ε_SVD v = v := by
  have htol : ε_SVD / Real.sqrt ((d ^ (L / 2) : ℕ) : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hε (Real.sqrt_nonneg _)
  rw [← sub_eq_zero, ← norm_eq_zero, norm_bipartiteSVDProject_sub_eq_frobNorm,
    Matrix.truncSvdTol_eq_self_of_nonpos _ htol, sub_self]
  simp [Matrix.frobNorm_def]
private lemma bipartiteSVDProject_eq_zero_of_norm_lt {ε_SVD : ℝ}
    {v : EuclideanSpace ℝ (Fin (d ^ L))} (hv : ‖v‖ < ε_SVD / Real.sqrt ((d ^ (L / 2) : ℕ) : ℝ)) :
    bipartiteSVDProject d hd L hL ε_SVD v = 0 := by
  let U := bipartiteUnfolding d L v
  have htrunc : U.truncSvdTol (ε_SVD / Real.sqrt ((d ^ (L / 2) : ℕ) : ℝ)) = 0 := by
    refine Matrix.truncSvdTol_eq_zero_of_forall_lt fun s hs ↦ ?_
    obtain ⟨_, i, rfl⟩ := Matrix.mem_posSingularValueSet_iff.mp hs
    calc (Matrix.toEuclideanLin U).singularValues i
        ≤ (Matrix.toEuclideanLin U).singularValues 0 :=
          (Matrix.toEuclideanLin U).singularValues_antitone (Nat.zero_le i)
      _ = Matrix.maxSingularValue U := (Matrix.maxSingularValue_def U).symm
      _ ≤ Matrix.frobNorm U := Matrix.maxSingularValue_le_frobNorm U
      _ = ‖v‖ := frobNorm_bipartiteUnfolding d L v
      _ < _ := hv
  ext idx; obtain ⟨⟨ℓL, ℓR⟩, rfl⟩ := (bipartiteGridEquiv d L).surjective idx
  rw [bipartiteSVDProject_bipartiteGridEquiv, htrunc, Matrix.zero_apply, PiLp.zero_apply]
/-- Non-triviality (non-identity) of `bipartiteSVDProject`: for `0 < ε_SVD`, there exists `v ≠ 0`
such that `bipartiteSVDProject d hd L hL ε_SVD v = 0` (hence `≠ v`). -/
theorem exists_ne_zero_bipartiteSVDProject_eq_zero {ε_SVD : ℝ} (hε : 0 < ε_SVD) :
    ∃ v : EuclideanSpace ℝ (Fin (d ^ L)), v ≠ 0 ∧ bipartiteSVDProject d hd L hL ε_SVD v = 0 ∧
      bipartiteSVDProject d hd L hL ε_SVD v ≠ v := by
  let rt := Real.sqrt ((d ^ (L / 2) : ℕ) : ℝ)
  have hrt : 0 < rt := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (pow_pos hd (L / 2)))
  let δ : ℝ := ε_SVD / (2 * rt)
  have hδ_pos : 0 < δ := div_pos hε (mul_pos two_pos hrt)
  let i₀ : Fin (d ^ L) := ⟨0, pow_pos hd L⟩
  let v : EuclideanSpace ℝ (Fin (d ^ L)) := EuclideanSpace.single i₀ δ
  have hv_ne : v ≠ 0 := fun h0 ↦
    hδ_pos.ne' (by simpa [v] using congr_arg (fun u : EuclideanSpace ℝ (Fin (d ^ L)) ↦ u i₀) h0)
  have hv_norm : ‖v‖ < ε_SVD / rt := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hδ_pos]; dsimp [δ]
    have hdiv_pos : 0 < ε_SVD / rt := div_pos hε hrt
    rw [show ε_SVD / (2 * rt) = (ε_SVD / rt) / 2 by ring]; linarith
  have hproj := bipartiteSVDProject_eq_zero_of_norm_lt d hd L hL hv_norm
  exact ⟨v, hv_ne, hproj, fun heq ↦ hv_ne (hproj ▸ heq.symm)⟩
end BipartiteSVDAPI
end BipartiteSVDCompressor

/-! ### 3. Explicit Euler MPO–MPS step, QTN trajectories, and pure MPS rollout -/
section TimeStepping
variable {d L : ℕ}

section EulerStep
variable (L_ADR : MPOOperator d L) (Δt : ℝ)
/-- Untruncated tensor-network explicit Euler step `|Ψ̃_{k+1}⟩ = |Ψ_k⟩ + Δt ℒ_ADR |Ψ_k⟩`. -/
def mpoExplicitEulerStep (ψ : MPSState d L) : MPSState d L := ψ.add ((L_ADR.applyMPS ψ).smul Δt)
theorem mpoExplicitEulerStep_def (ψ : MPSState d L) :
    mpoExplicitEulerStep L_ADR Δt ψ = ψ.add ((L_ADR.applyMPS ψ).smul Δt) := rfl
/-- Intermediate virtual bond-dimension bound `(1 + B) χ` prior to SVD compression. -/
theorem maxBondDim_mpoExplicitEulerStep_le (ψ : MPSState d L) :
    (mpoExplicitEulerStep L_ADR Δt ψ).maxBondDim ≤
      ψ.maxBondDim + L_ADR.maxBondDim * ψ.maxBondDim := by
  rw [mpoExplicitEulerStep_def]
  calc (ψ.add ((L_ADR.applyMPS ψ).smul Δt)).maxBondDim
      ≤ ψ.maxBondDim + ((L_ADR.applyMPS ψ).smul Δt).maxBondDim := ψ.maxBondDim_add_le _
    _ = ψ.maxBondDim + (L_ADR.applyMPS ψ).maxBondDim := by rw [MPSState.maxBondDim_smul]
    _ ≤ ψ.maxBondDim + L_ADR.maxBondDim * ψ.maxBondDim :=
        Nat.add_le_add_left (L_ADR.maxBondDim_applyMPS_le ψ) _
/-- Linear one-step explicit Euler operator `F(Ψ) = Ψ + Δt • L_ADR.toGridLinearMap Ψ`. -/
def adrExplicitEulerMap : EuclideanSpace ℝ (Fin (d ^ L)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d ^ L)) :=
  NumericalAnalysis.explicitEulerLinear L_ADR.toGridLinearMap Δt
theorem adrExplicitEulerMap_def :
    adrExplicitEulerMap L_ADR Δt =
      NumericalAnalysis.explicitEulerLinear L_ADR.toGridLinearMap Δt := rfl
@[simp, grind =] theorem adrExplicitEulerMap_apply (Ψ : EuclideanSpace ℝ (Fin (d ^ L))) :
    adrExplicitEulerMap L_ADR Δt Ψ = Ψ + Δt • L_ADR.toGridLinearMap Ψ := by
  rw [adrExplicitEulerMap_def, NumericalAnalysis.explicitEulerLinear_apply]
/-- For `0 < L`, decoding `mpoExplicitEulerStep` coincides with `adrExplicitEulerMap` on `ψ.toGrid`.
-/
theorem toGrid_mpoExplicitEulerStep (ψ : MPSState d L) (hL : 0 < L) :
    (mpoExplicitEulerStep L_ADR Δt ψ).toGrid = adrExplicitEulerMap L_ADR Δt ψ.toGrid := by
  rw [mpoExplicitEulerStep_def, MPSState.toGrid_add _ _ hL, MPSState.toGrid_smul _ _ hL,
    MPOOperator.toGrid_applyMPS, adrExplicitEulerMap_apply]
/-- For `0 < L`, `(mpoExplicitEulerStep L_ADR Δt ψ).toKet` equals
`ψ.toKet + Δt • L_ADR.toKetLinearMap ψ.toKet`. -/
theorem toKet_mpoExplicitEulerStep (ψ : MPSState d L) (hL : 0 < L) :
    (mpoExplicitEulerStep L_ADR Δt ψ).toKet = ψ.toKet + Δt • L_ADR.toKetLinearMap ψ.toKet := by
  rw [MPSState.toKet_def, toGrid_mpoExplicitEulerStep L_ADR Δt ψ hL, adrExplicitEulerMap_apply,
    map_add, map_smul, ← MPSState.toKet_def, ← MPOOperator.toKetLinearMap_tensorizeEquiv,
    ← MPSState.toKet_def]
end EulerStep

section QTNProjected
variable (P : EuclideanSpace ℝ (Fin (d ^ L)) → EuclideanSpace ℝ (Fin (d ^ L)))
  (L_ADR : MPOOperator d L) (Δt : ℝ)
/-- Projected QTN explicit Euler trajectory `Ψ_0 = Ψ₀`, `Ψ_{k+1} = P (F(Ψ_k))`. -/
def qtnProjectedTrajectory (Ψ₀ : EuclideanSpace ℝ (Fin (d ^ L))) :
    ℕ → EuclideanSpace ℝ (Fin (d ^ L)) :=
  NumericalAnalysis.projectedRollout P (adrExplicitEulerMap L_ADR Δt) Ψ₀
theorem qtnProjectedTrajectory_def (Ψ₀ : EuclideanSpace ℝ (Fin (d ^ L))) :
    qtnProjectedTrajectory P L_ADR Δt Ψ₀ =
      NumericalAnalysis.projectedRollout P (adrExplicitEulerMap L_ADR Δt) Ψ₀ := rfl
@[simp, grind =] theorem qtnProjectedTrajectory_zero (Ψ₀ : EuclideanSpace ℝ (Fin (d ^ L))) :
    qtnProjectedTrajectory P L_ADR Δt Ψ₀ 0 = Ψ₀ := rfl
@[simp, grind =] theorem qtnProjectedTrajectory_succ (Ψ₀ : EuclideanSpace ℝ (Fin (d ^ L))) (k : ℕ) :
    qtnProjectedTrajectory P L_ADR Δt Ψ₀ (k + 1) =
      P (adrExplicitEulerMap L_ADR Δt (qtnProjectedTrajectory P L_ADR Δt Ψ₀ k)) := rfl
end QTNProjected

/-- Post-projection iterates land in `admissibleMPSGridSet` whenever `P` does. -/
theorem qtnProjectedTrajectory_succ_mem_admissibleMPSGridSet {χ_max : ℕ}
    {P : EuclideanSpace ℝ (Fin (d ^ L)) → EuclideanSpace ℝ (Fin (d ^ L))}
    (hP : ∀ v, P v ∈ admissibleMPSGridSet d L χ_max)
    (L_ADR : MPOOperator d L) (Δt : ℝ) (Ψ₀ : EuclideanSpace ℝ (Fin (d ^ L))) (k : ℕ) :
    qtnProjectedTrajectory P L_ADR Δt Ψ₀ (k + 1) ∈ admissibleMPSGridSet d L χ_max := by
  rw [qtnProjectedTrajectory_succ]; exact hP _

section QTNUntruncated
variable (L_ADR : MPOOperator d L) (Δt : ℝ) (Ψ₀ : EuclideanSpace ℝ (Fin (d ^ L)))
/-- Untruncated reference explicit Euler trajectory `Ψ̂_0 = Ψ₀`, `Ψ̂_{k+1} = F(Ψ̂_k)`. -/
def qtnUntruncatedTrajectory : ℕ → EuclideanSpace ℝ (Fin (d ^ L)) :=
  NumericalAnalysis.untruncatedRollout (adrExplicitEulerMap L_ADR Δt) Ψ₀
theorem qtnUntruncatedTrajectory_def : qtnUntruncatedTrajectory L_ADR Δt Ψ₀ =
    NumericalAnalysis.untruncatedRollout (adrExplicitEulerMap L_ADR Δt) Ψ₀ := rfl
@[simp, grind =] theorem qtnUntruncatedTrajectory_zero :
    qtnUntruncatedTrajectory L_ADR Δt Ψ₀ 0 = Ψ₀ := rfl
@[simp, grind =] theorem qtnUntruncatedTrajectory_succ (k : ℕ) :
    qtnUntruncatedTrajectory L_ADR Δt Ψ₀ (k + 1) =
      adrExplicitEulerMap L_ADR Δt (qtnUntruncatedTrajectory L_ADR Δt Ψ₀ k) := rfl
end QTNUntruncated

section QTNError
variable (P : EuclideanSpace ℝ (Fin (d ^ L)) → EuclideanSpace ℝ (Fin (d ^ L)))
  (L_ADR : MPOOperator d L) (Δt : ℝ)
/-- Global truncation error `e_k = Ψ_k - Ψ̂_k` between projected and untruncated trajectories. -/
def qtnTruncationError (Ψ₀ Ψ₀' : EuclideanSpace ℝ (Fin (d ^ L))) (k : ℕ) :
    EuclideanSpace ℝ (Fin (d ^ L)) :=
  NumericalAnalysis.projectedTruncationError P (adrExplicitEulerMap L_ADR Δt) Ψ₀ Ψ₀' k
theorem qtnTruncationError_def (Ψ₀ Ψ₀' : EuclideanSpace ℝ (Fin (d ^ L))) (k : ℕ) :
    qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' k =
      NumericalAnalysis.projectedTruncationError P (adrExplicitEulerMap L_ADR Δt) Ψ₀ Ψ₀' k := rfl
/-- Difference representation `qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' k = Ψ_k - Ψ̂_k`. -/
theorem qtnTruncationError_eq_sub (Ψ₀ Ψ₀' : EuclideanSpace ℝ (Fin (d ^ L))) (k : ℕ) :
    qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' k =
      qtnProjectedTrajectory P L_ADR Δt Ψ₀ k - qtnUntruncatedTrajectory L_ADR Δt Ψ₀' k := by
  rw [qtnTruncationError_def, qtnProjectedTrajectory_def, qtnUntruncatedTrajectory_def,
    NumericalAnalysis.projectedTruncationError_def]
@[simp, grind =] theorem qtnTruncationError_zero (Ψ₀ Ψ₀' : EuclideanSpace ℝ (Fin (d ^ L))) :
    qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' 0 = Ψ₀ - Ψ₀' := rfl
@[simp high, grind =] theorem qtnTruncationError_zero_same (Ψ₀ : EuclideanSpace ℝ (Fin (d ^ L))) :
    qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀ 0 = 0 := sub_self Ψ₀
/-- Exact one-step telescoping decomposition of `qtnTruncationError`. -/
theorem qtnTruncationError_succ_eq (Ψ₀ Ψ₀' : EuclideanSpace ℝ (Fin (d ^ L))) (k : ℕ) :
    qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' (k + 1) =
      (P (adrExplicitEulerMap L_ADR Δt (qtnProjectedTrajectory P L_ADR Δt Ψ₀ k)) -
          adrExplicitEulerMap L_ADR Δt (qtnProjectedTrajectory P L_ADR Δt Ψ₀ k)) +
        (adrExplicitEulerMap L_ADR Δt (qtnProjectedTrajectory P L_ADR Δt Ψ₀ k) -
          adrExplicitEulerMap L_ADR Δt (qtnUntruncatedTrajectory L_ADR Δt Ψ₀' k)) := by
  rw [qtnTruncationError_def, qtnProjectedTrajectory_def, qtnUntruncatedTrajectory_def,
    NumericalAnalysis.projectedTruncationError_succ_eq]
end QTNError

section MPSRollout
variable (compressMPS : MPSState d L → MPSState d L) (L_ADR : MPOOperator d L) (Δt : ℝ)
  (ψ₀ : MPSState d L)
/-- Pure MPS-level sequential rollout performing every explicit Euler update and rank compression
directly on `MPSState d L`. -/
def mpsProjectedRollout : ℕ → MPSState d L
  | 0 => ψ₀
  | k + 1 => compressMPS (mpoExplicitEulerStep L_ADR Δt
      (mpsProjectedRollout k))
@[simp, grind =] theorem mpsProjectedRollout_zero :
    mpsProjectedRollout compressMPS L_ADR Δt ψ₀ 0 = ψ₀ := rfl
@[simp, grind =] theorem mpsProjectedRollout_succ (k : ℕ) :
    mpsProjectedRollout compressMPS L_ADR Δt ψ₀ (k + 1) =
      compressMPS (mpoExplicitEulerStep L_ADR Δt
        (mpsProjectedRollout compressMPS L_ADR Δt ψ₀ k)) := rfl
end MPSRollout

/-- Every post-compression MPS iterate satisfies `maxBondDim ≤ χ_max` when `compressMPS` does. -/
theorem maxBondDim_mpsProjectedRollout_succ_le {compressMPS : MPSState d L → MPSState d L}
    {χ_max : ℕ} (hC : ∀ ψ : MPSState d L, (compressMPS ψ).maxBondDim ≤ χ_max)
    (L_ADR : MPOOperator d L) (Δt : ℝ) (ψ₀ : MPSState d L) (k : ℕ) :
    (mpsProjectedRollout compressMPS L_ADR Δt ψ₀ (k + 1)).maxBondDim ≤ χ_max := by
  rw [mpsProjectedRollout_succ]; exact hC _
/-- Uniform bond-dimension bound across all steps `k : ℕ` when `ψ₀.maxBondDim ≤ χ_max`. -/
theorem maxBondDim_mpsProjectedRollout_le {compressMPS : MPSState d L → MPSState d L}
    {χ_max : ℕ} {ψ₀ : MPSState d L} (h₀ : ψ₀.maxBondDim ≤ χ_max)
    (hC : ∀ ψ : MPSState d L, (compressMPS ψ).maxBondDim ≤ χ_max)
    (L_ADR : MPOOperator d L) (Δt : ℝ) (k : ℕ) :
    (mpsProjectedRollout compressMPS L_ADR Δt ψ₀ k).maxBondDim ≤ χ_max := by
  cases k with
  | zero => exact h₀
  | succ k => exact maxBondDim_mpsProjectedRollout_succ_le hC L_ADR Δt ψ₀ k
/-- Grid-decoding intertwining (`decode(|Ψ_k⟩) = Ψ_k`) when `0 < L` and `compressMPS` intertwines
with `P` on physical grid states. -/
theorem toGrid_mpsProjectedRollout {compressMPS : MPSState d L → MPSState d L}
    {P : EuclideanSpace ℝ (Fin (d ^ L)) → EuclideanSpace ℝ (Fin (d ^ L))}
    (hL : 0 < L) (hinter : ∀ ψ : MPSState d L, (compressMPS ψ).toGrid = P ψ.toGrid)
    (L_ADR : MPOOperator d L) (Δt : ℝ) (ψ₀ : MPSState d L) (k : ℕ) :
    (mpsProjectedRollout compressMPS L_ADR Δt ψ₀ k).toGrid =
      qtnProjectedTrajectory P L_ADR Δt ψ₀.toGrid k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mpsProjectedRollout_succ, hinter, toGrid_mpoExplicitEulerStep L_ADR Δt _ hL, ih,
      qtnProjectedTrajectory_succ]
end TimeStepping

/-! ### 4. Propagation of truncation errors in QTN and pure MPS rollouts -/
private lemma nontrivial_euclideanSpace_fin_pow {d : ℕ} (hd : 0 < d) (L : ℕ) :
    Nontrivial (EuclideanSpace ℝ (Fin (d ^ L))) := by
  let i₀ : Fin (d ^ L) := ⟨0, pow_pos hd L⟩
  refine ⟨0, EuclideanSpace.single i₀ (1 : ℝ), fun h ↦ ?_⟩
  have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin (d ^ L)) ↦ v i₀) h; simp at hval

section GridErrorPropagation
variable {d L : ℕ} {P : EuclideanSpace ℝ (Fin (d ^ L)) → EuclideanSpace ℝ (Fin (d ^ L))}
  {L_ADR : MPOOperator d L} {Δt : ℝ}

section GeneralInitial
variable {Ψ₀ Ψ₀' : EuclideanSpace ℝ (Fin (d ^ L))}
/-- One-step affine norm recurrence `‖e_{k+1}‖ ≤ q * ‖e_k‖ + ε_SVD` for `qtnTruncationError`. -/
theorem norm_qtnTruncationError_succ_le {q ε_SVD : ℝ} (hP : ∀ v, ‖P v - v‖ ≤ ε_SVD)
    (hF : ∀ u v, ‖adrExplicitEulerMap L_ADR Δt u - adrExplicitEulerMap L_ADR Δt v‖ ≤ q * ‖u - v‖)
    (k : ℕ) : ‖qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' (k + 1)‖ ≤
      q * ‖qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' k‖ + ε_SVD := by
  rw [qtnTruncationError_def, qtnTruncationError_def]
  exact NumericalAnalysis.norm_projectedTruncationError_succ_le Ψ₀ Ψ₀' hP hF k
/-- Finite geometric-series truncation error bound `‖e_k‖ ≤ (∑_{j=0}^{k-1} q ^ j) * ε_SVD`. -/
theorem norm_qtnTruncationError_le_sum {q ε_SVD : ℝ}
    (he0 : qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' 0 = 0) (hq : 0 ≤ q) (hP : ∀ v, ‖P v - v‖ ≤ ε_SVD)
    (hF : ∀ u v, ‖adrExplicitEulerMap L_ADR Δt u - adrExplicitEulerMap L_ADR Δt v‖ ≤ q * ‖u - v‖)
    (k : ℕ) : ‖qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' k‖ ≤ (∑ j ∈ Finset.range k, q ^ j) * ε_SVD := by
  rw [qtnTruncationError_def] at he0 ⊢
  exact NumericalAnalysis.norm_projectedTruncationError_le_sum_of_zero he0 hq hP hF k
/-- Neutral Lipschitz regime (`q = 1`) linear truncation error bound `‖e_k‖ ≤ k * ε_SVD`. -/
theorem norm_qtnTruncationError_le_of_eq_one {q ε_SVD : ℝ}
    (he0 : qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' 0 = 0) (hq : q = 1) (hP : ∀ v, ‖P v - v‖ ≤ ε_SVD)
    (hF : ∀ u v, ‖adrExplicitEulerMap L_ADR Δt u - adrExplicitEulerMap L_ADR Δt v‖ ≤ q * ‖u - v‖)
    (k : ℕ) : ‖qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' k‖ ≤ (k : ℝ) * ε_SVD := by
  rw [qtnTruncationError_def] at he0 ⊢
  exact NumericalAnalysis.norm_projectedTruncationError_le_mul_of_eq_one_of_zero he0 hq hP hF k
/-- Contractive Lipschitz regime (`0 ≤ q < 1`) geometric truncation error bound when `e_0 = 0`. -/
theorem norm_qtnTruncationError_le_of_lt_one {q ε_SVD : ℝ}
    (he0 : qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' 0 = 0) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hP : ∀ v, ‖P v - v‖ ≤ ε_SVD)
    (hF : ∀ u v, ‖adrExplicitEulerMap L_ADR Δt u - adrExplicitEulerMap L_ADR Δt v‖ ≤ q * ‖u - v‖)
    (k : ℕ) : ‖qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' k‖ ≤ ((1 - q ^ k) / (1 - q)) * ε_SVD := by
  rw [qtnTruncationError_def] at he0 ⊢
  exact NumericalAnalysis.norm_projectedTruncationError_le_of_lt_one_of_zero he0 hq0 hq1 hP hF k
/-- Combined piecewise closed-form truncation error bound across `q = 1` and `0 ≤ q < 1`. -/
theorem norm_qtnTruncationError_piecewise_le {q ε_SVD : ℝ}
    (he0 : qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' 0 = 0) (hq : q = 1 ∨ (0 ≤ q ∧ q < 1))
    (hP : ∀ v, ‖P v - v‖ ≤ ε_SVD)
    (hF : ∀ u v, ‖adrExplicitEulerMap L_ADR Δt u - adrExplicitEulerMap L_ADR Δt v‖ ≤ q * ‖u - v‖)
    (k : ℕ) : ‖qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' k‖ ≤
      if q = 1 then (k : ℝ) * ε_SVD else ((1 - q ^ k) / (1 - q)) * ε_SVD := by
  rcases hq with hq1 | ⟨hq0, hqlt⟩
  · rw [ite_eq_left hq1]; exact norm_qtnTruncationError_le_of_eq_one he0 hq1 hP hF k
  · rw [ite_eq_right hqlt.ne]; exact norm_qtnTruncationError_le_of_lt_one he0 hq0 hqlt hP hF k
/-- Contractive ADR explicit Euler truncation error bound when `e_0 = 0` (`0 < d, Δt, γ`). -/
theorem norm_qtnTruncationError_contractive_adr_le (hd : 0 < d) {γ ε_SVD : ℝ}
    (hΔt : 0 < Δt) (hγ : 0 < γ) (he0 : qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' 0 = 0)
    (hP : ∀ v, ‖P v - v‖ ≤ ε_SVD)
    (hF : ∀ u v, ‖adrExplicitEulerMap L_ADR Δt u - adrExplicitEulerMap L_ADR Δt v‖ ≤
      (1 - γ * Δt) * ‖u - v‖) (k : ℕ) :
    ‖qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' k‖ ≤
        ((1 - (1 - γ * Δt) ^ k) / (γ * Δt)) * ε_SVD ∧
      ((1 - (1 - γ * Δt) ^ k) / (γ * Δt)) * ε_SVD ≤ ε_SVD / (γ * Δt) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (d ^ L))) := nontrivial_euclideanSpace_fin_pow hd L
  rw [qtnTruncationError_def] at he0 ⊢
  exact NumericalAnalysis.norm_projectedTruncationError_contractive_euler_le_of_zero
    he0 hΔt hγ hP hF k
/-- Uniform-in-time boundedness of truncation errors in dissipative ADR regimes. -/
theorem exists_uniform_bound_qtnTruncationError_contractive_adr (hd : 0 < d) {γ ε_SVD : ℝ}
    (hΔt : 0 < Δt) (hγ : 0 < γ) (he0 : qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' 0 = 0)
    (hP : ∀ v, ‖P v - v‖ ≤ ε_SVD)
    (hF : ∀ u v, ‖adrExplicitEulerMap L_ADR Δt u - adrExplicitEulerMap L_ADR Δt v‖ ≤
      (1 - γ * Δt) * ‖u - v‖) :
    ∃ B : ℝ, ∀ k : ℕ, ‖qtnTruncationError P L_ADR Δt Ψ₀ Ψ₀' k‖ ≤ B :=
  ⟨ε_SVD / (γ * Δt), fun k ↦
    let h := norm_qtnTruncationError_contractive_adr_le hd hΔt hγ he0 hP hF k; h.1.trans h.2⟩
end GeneralInitial
end GridErrorPropagation

section MPSRolloutErrorPropagation
/-- Pure MPS-rollout truncation error bound in contractive ADR regimes for any MPS-level
compressor `compressMPS : MPSState d L → MPSState d L` satisfying
`∀ ψ, ‖(compressMPS ψ).toGrid - ψ.toGrid‖ ≤ ε_SVD`. -/
theorem norm_mpsProjectedRollout_sub_untruncated_le {d L : ℕ} (hd : 0 < d) (hL : 0 < L)
    {compressMPS : MPSState d L → MPSState d L}
    {L_ADR : MPOOperator d L} {Δt γ ε_SVD : ℝ} (ψ₀ : MPSState d L)
    (hΔt : 0 < Δt) (hγ : 0 < γ)
    (hC : ∀ ψ : MPSState d L, ‖(compressMPS ψ).toGrid - ψ.toGrid‖ ≤ ε_SVD)
    (hF : ∀ u v, ‖adrExplicitEulerMap L_ADR Δt u - adrExplicitEulerMap L_ADR Δt v‖ ≤
      (1 - γ * Δt) * ‖u - v‖) (k : ℕ) :
    ‖(mpsProjectedRollout compressMPS L_ADR Δt ψ₀ k).toGrid -
        qtnUntruncatedTrajectory L_ADR Δt ψ₀.toGrid k‖ ≤
        ((1 - (1 - γ * Δt) ^ k) / (γ * Δt)) * ε_SVD ∧
      ((1 - (1 - γ * Δt) ^ k) / (γ * Δt)) * ε_SVD ≤ ε_SVD / (γ * Δt) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (d ^ L))) := nontrivial_euclideanSpace_fin_pow hd L
  have hq0 : 0 ≤ 1 - γ * Δt := NumericalAnalysis.lipschitzConst_nonneg_of_nontrivial hF
  have hq1 : 1 - γ * Δt < 1 := sub_lt_self 1 (mul_pos hγ hΔt)
  have hε : 0 ≤ ε_SVD := (norm_nonneg _).trans (hC (MPSState.constState d L 0))
  have hsum : ∀ n : ℕ,
      ‖(mpsProjectedRollout compressMPS L_ADR Δt ψ₀ n).toGrid -
          qtnUntruncatedTrajectory L_ADR Δt ψ₀.toGrid n‖ ≤
        (∑ j ∈ Finset.range n, (1 - γ * Δt) ^ j) * ε_SVD := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      let ψn := mpsProjectedRollout compressMPS L_ADR Δt ψ₀ n
      let ψstep := mpoExplicitEulerStep L_ADR Δt ψn
      let yn := qtnUntruncatedTrajectory L_ADR Δt ψ₀.toGrid n
      let d₁ := (compressMPS ψstep).toGrid - ψstep.toGrid
      let d₂ := adrExplicitEulerMap L_ADR Δt ψn.toGrid - adrExplicitEulerMap L_ADR Δt yn
      have hsplit : (mpsProjectedRollout compressMPS L_ADR Δt ψ₀ (n + 1)).toGrid -
          qtnUntruncatedTrajectory L_ADR Δt ψ₀.toGrid (n + 1) = d₁ + d₂ := by
        rw [mpsProjectedRollout_succ, qtnUntruncatedTrajectory_succ]
        dsimp [d₁, d₂, ψstep, ψn, yn]; rw [toGrid_mpoExplicitEulerStep L_ADR Δt _ hL]; abel
      have hstep : ‖d₁ + d₂‖ ≤ (1 - γ * Δt) * ‖ψn.toGrid - yn‖ + ε_SVD :=
        (norm_add_le d₁ d₂).trans
          ((add_le_add (hC ψstep) (hF ψn.toGrid yn)).trans_eq (add_comm _ _))
      have hmul := mul_le_mul_of_nonneg_left ih hq0
      have hgeom : (∑ j ∈ Finset.range (n + 1), (1 - γ * Δt) ^ j) =
          (1 - γ * Δt) * (∑ j ∈ Finset.range n, (1 - γ * Δt) ^ j) + 1 := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        exact congr_arg (· + 1) (Finset.sum_congr rfl fun j _ ↦ pow_succ' _ j)
      rw [hsplit]
      calc ‖d₁ + d₂‖ ≤ (1 - γ * Δt) * ‖ψn.toGrid - yn‖ + ε_SVD := hstep
        _ ≤ (1 - γ * Δt) * ((∑ j ∈ Finset.range n, (1 - γ * Δt) ^ j) * ε_SVD) + ε_SVD := by
            linarith
        _ = (∑ j ∈ Finset.range (n + 1), (1 - γ * Δt) ^ j) * ε_SVD := by rw [hgeom]; ring
  have hclosed : (∑ j ∈ Finset.range k, (1 - γ * Δt) ^ j) =
      (1 - (1 - γ * Δt) ^ k) / (γ * Δt) := by
    rw [geom_sum_eq hq1.ne, show (1 - γ * Δt) ^ k - 1 = -(1 - (1 - γ * Δt) ^ k) by ring,
      show 1 - γ * Δt - 1 = -(γ * Δt) by ring, neg_div_neg_eq]
  refine ⟨hclosed ▸ hsum k, ?_⟩
  simpa only [sub_sub_cancel] using NumericalAnalysis.div_one_sub_pow_mul_le hq0 hq1 hε k
/-- Intended-domain dissipative ADR benchmark across `0 < d`, `0 < L`, `d ^ (L / 2) ≤ χ_max`
(in particular `d = 2, L = 9, χ_max = 60` where `2 ^ 4 = 16 ≤ 60`), `0 < γ`, `0 < Δt`, `γ * Δt ≤ 1`,
and `0 < ε_SVD`: `bipartiteSVDCompressMPS` and `MPOOperator.reactionOp d L (-γ)` jointly inhabit
admissible-set membership, non-identity SVD truncation, bounded pure-MPS rollout rank, grid
intertwining, and uniform-in-time contractive error control. -/
theorem exists_contractive_adr_methodology_witness {d L χ_max : ℕ} (hd : 0 < d) (hL : 0 < L)
    (hχ : d ^ (L / 2) ≤ χ_max) {γ Δt ε_SVD : ℝ} (hγ : 0 < γ) (hΔt : 0 < Δt)
    (hcfl : γ * Δt ≤ 1) (hε : 0 < ε_SVD) :
    ∃ (compressMPS : MPSState d L → MPSState d L)
      (P : EuclideanSpace ℝ (Fin (d ^ L)) → EuclideanSpace ℝ (Fin (d ^ L)))
      (L_ADR : MPOOperator d L) (ψ₀ : MPSState d L),
      ψ₀.toGrid ≠ 0 ∧ (∀ v, P v ∈ admissibleMPSGridSet d L χ_max) ∧
      (∀ v, ‖P v - v‖ ≤ ε_SVD) ∧ (∃ v ≠ 0, P v = 0) ∧
      (∀ k, (mpsProjectedRollout compressMPS L_ADR Δt ψ₀ k).maxBondDim ≤ χ_max) ∧
      (∀ k, (mpsProjectedRollout compressMPS L_ADR Δt ψ₀ k).toGrid =
        qtnProjectedTrajectory P L_ADR Δt ψ₀.toGrid k) ∧
      (∀ k, ‖qtnTruncationError P L_ADR Δt ψ₀.toGrid ψ₀.toGrid k‖ ≤ ε_SVD / (γ * Δt)) := by
  let compressMPS : MPSState d L → MPSState d L :=
    fun ψ ↦ bipartiteSVDCompressMPS d hd L hL ε_SVD ψ.toGrid
  let P := bipartiteSVDProject d hd L hL ε_SVD
  let L_ADR := MPOOperator.reactionOp d L (-γ)
  let ψ₀ := MPSState.constState d L 1
  have h1_le_χ : 1 ≤ χ_max := (Nat.one_le_pow (L / 2) d hd).trans hχ
  have hψ₀_ne : ψ₀.toGrid ≠ 0 := fun h0 ↦ by
    have hval := congr_arg (fun u : EuclideanSpace ℝ (Fin (d ^ L)) ↦ u ⟨0, pow_pos hd L⟩) h0
    rw [MPSState.toGrid_apply, MPSState.amplitude_constState d L 1 hL, PiLp.zero_apply] at hval
    exact one_ne_zero hval
  have hF : ∀ u v : EuclideanSpace ℝ (Fin (d ^ L)),
      ‖adrExplicitEulerMap L_ADR Δt u - adrExplicitEulerMap L_ADR Δt v‖ ≤
        (1 - γ * Δt) * ‖u - v‖ := fun u v ↦ by
    have heuler : ∀ w : EuclideanSpace ℝ (Fin (d ^ L)),
        adrExplicitEulerMap L_ADR Δt w = (1 - γ * Δt) • w := fun w ↦ by
      rw [adrExplicitEulerMap_apply, MPOOperator.toGridLinearMap_reactionOp d L (-γ) hL,
        LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [heuler u, heuler v, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hcfl)]
  obtain ⟨v₀, hv₀_ne, hv₀_zero, _⟩ := exists_ne_zero_bipartiteSVDProject_eq_zero d hd L hL hε
  refine ⟨compressMPS, P, L_ADR, ψ₀, hψ₀_ne,
    bipartiteSVDProject_mem_admissibleMPSGridSet d hd L hL hχ ε_SVD,
    norm_bipartiteSVDProject_sub_le d hd L hL hε.le, ⟨v₀, hv₀_ne, hv₀_zero⟩,
    maxBondDim_mpsProjectedRollout_le
      ((MPSState.maxBondDim_constState d L 1).trans_le h1_le_χ)
      (fun ψ ↦ (maxBondDim_bipartiteSVDCompressMPS_le d hd L hL ε_SVD ψ.toGrid).trans hχ) L_ADR Δt,
    toGrid_mpsProjectedRollout hL (fun _ ↦ rfl) L_ADR Δt ψ₀, fun k ↦ ?_⟩
  have hbound := norm_qtnTruncationError_contractive_adr_le hd hΔt hγ
    (qtnTruncationError_zero_same P L_ADR Δt ψ₀.toGrid)
    (norm_bipartiteSVDProject_sub_le d hd L hL hε.le) hF k
  exact hbound.1.trans hbound.2
end MPSRolloutErrorPropagation

end Papers.arxiv_2607_14150
