module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafid Umayer Murshed, Shahab Hamidi-Rad,
   Elahe Soltanaghai, Akshay Malhotra, "GCNO: Gramian Chebyshev Neural Operator for
   Physics-Based Compression of Wireless Channels", arXiv:2608.18522 (v1),
   https://arxiv.org/abs/2608.18522v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18522.BilateralFilter
public import Papers.arxiv_2608_18522.ChannelModel
public import Papers.arxiv_2608_18522.Defs
public import Papers.arxiv_2608_18522.SpectralStability

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Subspace Action, SVD Diagonalization, and Orthonormal Pathwise Transfer of the GCNO Core

Multi-channel receive and transmit subspace invariance, Gramian range-kernel duality, compact and
rectangular singular value diagonalization, orthonormal rank-one mode-energy spectral action,
physical matched-filter footprint subspace and pathwise transfer formulas, and a two-path
geometric MIMO channel witness from `arXiv:2608.18522v1`.

## Main declarations

- Subspaces and Gramian duality: `jointColRange`, `jointRowRange`, `gcnoJointReceiveSubspace`,
  `gcnoJointTransmitSubspace`, `ker_channelLeftGram_eq_jointColRange_orthogonal`,
  `range_channelLeftGram_eq_jointColRange`, `ker_channelRightGram_eq_jointRowRange_orthogonal`,
  `range_channelRightGram_eq_jointRowRange`, `proposition_B2_subspace_inclusion`,
  `proposition_B2_evidence_subspace_inclusion`, `proposition_B2_evidence_rank_le`.
- SVD and orthonormal pathwise transfer: `leftModeEnergy`, `rightModeEnergy`, `totalModeEnergy`,
  `bilateralChebyshevFilter_orthonormal_rankOne`, `bilateralChebyshevFilter_orthonormal_dyads`,
  `bilateralChebyshevFilter_compactSVD`, `proposition_B2_compact_svd_action`,
  `bilateralChebyshevFilter_fullSVD`, `proposition_B2_svd_action`, `normalizedReceiveFootprint`,
  `normalizedTransmitFootprint`, `proposition_B2_evidence_orthonormal_pathwise_action`,
  `two_path_orthonormal_footprint_witness`.

## Source correspondence

Formalizes Subsection B.3 and Proposition B.2 of `arXiv:2608.18522v1`
(`Sections/Appendix_B.tex`, lines 336–502, together with Lemma B.1, lines 65–127).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix InnerProductSpace
open WithLp

namespace Papers.arxiv_2608_18522
open Matrix

/-! ### 1. Joint Column and Row Subspaces and Gramian Range-Kernel Duality -/

section JointSubspaces
variable {𝕜 m n ι : Type*} [RCLike 𝕜]

/-- Joint column subspace `⨆ c, range(X_c)` inside `EuclideanSpace 𝕜 m`. -/
def jointColRange [Fintype n] [DecidableEq n] (X : ι → Matrix m n 𝕜) :
    Submodule 𝕜 (EuclideanSpace 𝕜 m) := ⨆ c, LinearMap.range (X c).toEuclideanLin
/-- Definitional equation for `jointColRange`. -/
theorem jointColRange_def [Fintype n] [DecidableEq n] (X : ι → Matrix m n 𝕜) :
    jointColRange X = ⨆ c, LinearMap.range (X c).toEuclideanLin := by rfl

/-- Joint row subspace `⨆ c, range(X_c^H)` inside `EuclideanSpace 𝕜 n`. -/
def jointRowRange [Fintype m] [DecidableEq m] (X : ι → Matrix m n 𝕜) :
    Submodule 𝕜 (EuclideanSpace 𝕜 n) := ⨆ c, LinearMap.range (X c)ᴴ.toEuclideanLin
/-- Definitional equation for `jointRowRange`. -/
theorem jointRowRange_def [Fintype m] [DecidableEq m] (X : ι → Matrix m n 𝕜) :
    jointRowRange X = ⨆ c, LinearMap.range (X c)ᴴ.toEuclideanLin := by rfl

/-- Orthogonal complement characterization `(jointColRange X)ᗮ = ⋂ c, ker(X_c^H)`. -/
theorem mem_jointColRange_orthogonal_iff [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : ι → Matrix m n 𝕜) (u : EuclideanSpace 𝕜 m) :
    u ∈ (jointColRange X)ᗮ ↔ ∀ c, (X c)ᴴ.toEuclideanLin u = 0 := by
  rw [jointColRange_def, Submodule.mem_orthogonal]; constructor
  · intro h c; refine ext_inner_left 𝕜 fun v ↦ ?_
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      h ((X c).toEuclideanLin v) (Submodule.mem_iSup_of_mem c (LinearMap.mem_range_self _ v)),
      inner_zero_right]
  · intro h w hw
    refine Submodule.iSup_induction (p := fun c ↦ LinearMap.range (X c).toEuclideanLin)
      (motive := fun z ↦ ⟪z, u⟫_𝕜 = 0) hw ?_ (inner_zero_left u)
      (fun x y hx hy ↦ by simp [inner_add_left, hx, hy])
    rintro c _ ⟨v, rfl⟩
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      h c, inner_zero_right]
/-- Orthogonal complement characterization `(jointRowRange X)ᗮ = ⋂ c, ker(X_c)`. -/
theorem mem_jointRowRange_orthogonal_iff [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : ι → Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) :
    v ∈ (jointRowRange X)ᗮ ↔ ∀ c, (X c).toEuclideanLin v = 0 := by
  rw [jointRowRange_def, ← jointColRange_def, mem_jointColRange_orthogonal_iff]
  simp only [conjTranspose_conjTranspose]

/-- Kernel of the left multi-channel Gramian equals `(jointColRange X)ᗮ`. -/
theorem ker_channelLeftGram_eq_jointColRange_orthogonal
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι] (X : ι → Matrix m n 𝕜) :
    LinearMap.ker (channelLeftGram X).toEuclideanLin = (jointColRange X)ᗮ := by
  ext u; rw [LinearMap.mem_ker, mem_jointColRange_orthogonal_iff]
  have hlin : (channelLeftGram X).toEuclideanLin u =
      ∑ c, (X c).toEuclideanLin ((X c)ᴴ.toEuclideanLin u) :=
    PiLp.ext fun i ↦ by simp [channelLeftGram_def, Matrix.mulVec_mulVec]
  constructor
  · intro hu c
    have hinner : RCLike.re (⟪u, (channelLeftGram X).toEuclideanLin u⟫_𝕜) = 0 := by simp [hu]
    rw [hlin, inner_sum, map_sum] at hinner
    have hterm : ∀ c', RCLike.re (⟪u, (X c').toEuclideanLin ((X c')ᴴ.toEuclideanLin u)⟫_𝕜) =
        ‖(X c')ᴴ.toEuclideanLin u‖ ^ 2 := fun c' ↦ by
      simp [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.adjoint_inner_left,
        inner_self_eq_norm_sq_to_K]
    simp_rw [hterm] at hinner
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hinner c (Finset.mem_univ c)))
  · intro hu; rw [hlin]; exact Finset.sum_eq_zero fun c _ ↦ by rw [hu c, map_zero]
/-- Range of the left multi-channel Gramian equals `jointColRange X`. -/
theorem range_channelLeftGram_eq_jointColRange
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι] (X : ι → Matrix m n 𝕜) :
    LinearMap.range (channelLeftGram X).toEuclideanLin = jointColRange X := by
  let f := (channelLeftGram X).toEuclideanLin
  have hadj : f.adjoint = f :=
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_channelLeftGram X)).adjoint_eq
  have hker : (LinearMap.range f)ᗮ = LinearMap.ker f := by
    ext u; rw [Submodule.mem_orthogonal, LinearMap.mem_ker]; constructor
    · intro h; refine ext_inner_left 𝕜 fun v ↦ ?_
      rw [← hadj, LinearMap.adjoint_inner_right, h (f v) (LinearMap.mem_range_self f v),
        inner_zero_right]
    · rintro h w ⟨v, rfl⟩; rw [← LinearMap.adjoint_inner_right, hadj, h, inner_zero_right]
  rw [← (LinearMap.range f).orthogonal_orthogonal, hker,
    ker_channelLeftGram_eq_jointColRange_orthogonal, Submodule.orthogonal_orthogonal]
/-- Kernel of the right multi-channel Gramian equals `(jointRowRange X)ᗮ`. -/
theorem ker_channelRightGram_eq_jointRowRange_orthogonal
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι] (X : ι → Matrix m n 𝕜) :
    LinearMap.ker (channelRightGram X).toEuclideanLin = (jointRowRange X)ᗮ := by
  rw [← channelLeftGram_conjTranspose X, jointRowRange_def, ← jointColRange_def]
  exact ker_channelLeftGram_eq_jointColRange_orthogonal _
/-- Range of the right multi-channel Gramian equals `jointRowRange X`. -/
theorem range_channelRightGram_eq_jointRowRange
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι] (X : ι → Matrix m n 𝕜) :
    LinearMap.range (channelRightGram X).toEuclideanLin = jointRowRange X := by
  rw [← channelLeftGram_conjTranspose X, jointRowRange_def, ← jointColRange_def]
  exact range_channelLeftGram_eq_jointColRange _
end JointSubspaces

/-! ### 2. Multi-Channel Subspace Invariance and Evidence-Map Subspace Action
(`\label{eq:app_joint_subspaces}`, Proposition B.2) -/

section SubspaceInvariance
variable {𝕜 m n ι ι' : Type*} [RCLike 𝕜]

private theorem re_trace_hermitian_eq_trace [Fintype m] {H : Matrix m m 𝕜} (hH : H.IsHermitian) :
    ((RCLike.re H.trace : ℝ) : 𝕜) = H.trace := by
  classical rw [hH.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum, RCLike.ofReal_re]
private theorem chebyshevEval_toEuclideanLin_mem_of_mem [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (S : Submodule 𝕜 (EuclideanSpace 𝕜 m))
    (hA : ∀ u ∈ S, A.toEuclideanLin u ∈ S) (p : ℕ) {u : EuclideanSpace 𝕜 m} (hu : u ∈ S) :
    (chebyshevEval A p).toEuclideanLin u ∈ S := by
  induction p using Nat.twoStepInduction generalizing u with
  | zero => simpa [toLpLin_apply, Matrix.one_mulVec] using hu
  | one => simpa using hA u hu
  | more p ih1 ih2 =>
    have hmul : (2 * A * chebyshevEval A (p + 1)).toEuclideanLin u =
        (2 : 𝕜) • A.toEuclideanLin ((chebyshevEval A (p + 1)).toEuclideanLin u) :=
      PiLp.ext fun i ↦ by simp [toLpLin_apply, mul_assoc, Matrix.mulVec_mulVec]
    rw [chebyshevEval_succ_succ, map_sub, LinearMap.sub_apply, hmul]
    exact S.sub_mem (S.smul_mem 2 (hA _ (ih2 hu))) (ih1 hu)
private theorem shiftedGramOp_toEuclideanLin_apply [Fintype m] [DecidableEq m]
    {G : Matrix m m 𝕜} (hG : G.IsHermitian) (ε : ℝ) (u : EuclideanSpace 𝕜 m) :
    let τ := RCLike.re ((G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).trace)
    (shiftedGramOp G ε).toEuclideanLin u =
      ((2 * τ⁻¹ : ℝ) : 𝕜) • G.toEuclideanLin u + ((2 * τ⁻¹ * ε - 1 : ℝ) : 𝕜) • u := by
  have hH : (G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).IsHermitian :=
    hG.add (isHermitian_one.smul (isSelfAdjoint_iff.mpr (RCLike.conj_ofReal ε)))
  have htr : ((G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).trace)⁻¹ =
      (((RCLike.re ((G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).trace))⁻¹ : ℝ) : 𝕜) := by
    rw [← re_trace_hermitian_eq_trace hH, ← RCLike.ofReal_inv, RCLike.ofReal_re]
  apply PiLp.ext fun i ↦ ?_
  simp only [toLpLin_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [shiftedGramOp_def, traceNormOp_def, htr, sub_mulVec, smul_mulVec, smul_mulVec, add_mulVec,
    smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [RCLike.ofReal_sub, RCLike.ofReal_mul, RCLike.ofReal_ofNat, RCLike.ofReal_one]; ring
private theorem chebyshevEval_shiftedGramOp_left_mem_jointColRange
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι]
    (X : ι → Matrix m n 𝕜) (ε : ℝ) (p : ℕ) {u : EuclideanSpace 𝕜 m} (hu : u ∈ jointColRange X) :
    (chebyshevEval (shiftedGramOp (channelLeftGram X) ε) p).toEuclideanLin u ∈ jointColRange X := by
  refine chebyshevEval_toEuclideanLin_mem_of_mem (jointColRange X) (fun w hw ↦ ?_) p hu
  rw [shiftedGramOp_toEuclideanLin_apply (isHermitian_channelLeftGram X) ε w]
  refine (jointColRange X).add_mem ((jointColRange X).smul_mem _ ?_)
    ((jointColRange X).smul_mem _ hw)
  rw [← range_channelLeftGram_eq_jointColRange X]; exact LinearMap.mem_range_self _ w
private theorem chebyshevEval_shiftedGramOp_right_mem_orthogonal
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι]
    (X : ι → Matrix m n 𝕜) (ε : ℝ) (q : ℕ) {v : EuclideanSpace 𝕜 n}
    (hv : v ∈ (jointRowRange X)ᗮ) :
    (chebyshevEval (shiftedGramOp (channelRightGram X) ε) q).toEuclideanLin v ∈
      (jointRowRange X)ᗮ := by
  refine chebyshevEval_toEuclideanLin_mem_of_mem (jointRowRange X)ᗮ (fun w hw ↦ ?_) q hv
  rw [shiftedGramOp_toEuclideanLin_apply (isHermitian_channelRightGram X) ε w,
    (ker_channelRightGram_eq_jointRowRange_orthogonal X).ge hw, smul_zero, zero_add]
  exact (jointRowRange X)ᗮ.smul_mem _ hw

private theorem bilateralChebyshevFilter_toEuclideanLin_apply
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι] {Q : ℕ}
    (Θ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜) (ε : ℝ) (X : ι → Matrix m n 𝕜)
    (o : ι') (v : EuclideanSpace 𝕜 n) :
    (bilateralChebyshevFilter Θ ε X o).toEuclideanLin v =
      ∑ c : ι, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
        Θ o c p q • (chebyshevEval (shiftedGramOp (channelLeftGram X) ε) p).toEuclideanLin
          ((X c).toEuclideanLin
            ((chebyshevEval (shiftedGramOp (channelRightGram X) ε) q).toEuclideanLin v)) := by
  have hmul : bilateralChebyshevFilter Θ ε X o *ᵥ v.ofLp =
      ∑ c : ι, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
        Θ o c p q • (chebyshevEval (shiftedGramOp (channelLeftGram X) ε) p *ᵥ
          (X c *ᵥ (chebyshevEval (shiftedGramOp (channelRightGram X) ε) q *ᵥ v.ofLp))) := by
    simp only [bilateralChebyshevFilter_def, sum_mulVec, smul_mulVec, ← Matrix.mulVec_mulVec]
  exact PiLp.ext fun i ↦ by
    simpa [toLpLin_apply, map_sum, Finset.sum_apply] using congrArg (fun z : m → 𝕜 ↦ z i) hmul

/-- Each output channel of `bilateralChebyshevFilter` maps into `jointColRange X`. -/
theorem range_bilateralChebyshevFilter_le
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι] {Q : ℕ}
    (Θ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜) (ε : ℝ) (X : ι → Matrix m n 𝕜) (o : ι') :
    LinearMap.range (bilateralChebyshevFilter Θ ε X o).toEuclideanLin ≤ jointColRange X := by
  rintro _ ⟨v, rfl⟩; rw [bilateralChebyshevFilter_toEuclideanLin_apply]
  refine Submodule.sum_mem _ fun c _ ↦ Submodule.sum_mem _ fun p _ ↦
    Submodule.sum_mem _ fun q _ ↦ (jointColRange X).smul_mem _ ?_
  refine chebyshevEval_shiftedGramOp_left_mem_jointColRange X ε p ?_
  rw [jointColRange_def]; exact Submodule.mem_iSup_of_mem c (LinearMap.mem_range_self _ _)

/-- Joint column subspace inclusion for `bilateralChebyshevFilter`. -/
theorem jointColRange_bilateralChebyshevFilter_le
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι] {Q : ℕ}
    (Θ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜) (ε : ℝ) (X : ι → Matrix m n 𝕜) :
    jointColRange (bilateralChebyshevFilter Θ ε X) ≤ jointColRange X := by
  rw [jointColRange_def]; exact iSup_le fun o ↦ range_bilateralChebyshevFilter_le Θ ε X o

private theorem conjTranspose_bilateralChebyshevFilter
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι] {Q : ℕ}
    (Θ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜) (ε : ℝ) (X : ι → Matrix m n 𝕜) (o : ι') :
    (bilateralChebyshevFilter Θ ε X o)ᴴ =
      bilateralChebyshevFilter (fun o' c q p ↦ star (Θ o' c p q)) ε (fun c ↦ (X c)ᴴ) o := by
  simp only [bilateralChebyshevFilter_def, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul]
  rw [channelLeftGram_conjTranspose, channelRightGram_conjTranspose]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [(isHermitian_chebyshevEval
      (isHermitian_shiftedGramOp (isHermitian_channelLeftGram X) ε) p).eq,
    (isHermitian_chebyshevEval
      (isHermitian_shiftedGramOp (isHermitian_channelRightGram X) ε) q).eq, ← Matrix.mul_assoc]

/-- Joint row subspace inclusion for `bilateralChebyshevFilter`. -/
theorem jointRowRange_bilateralChebyshevFilter_le
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι] {Q : ℕ}
    (Θ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜) (ε : ℝ) (X : ι → Matrix m n 𝕜) :
    jointRowRange (bilateralChebyshevFilter Θ ε X) ≤ jointRowRange X := by
  have h : (fun o ↦ (bilateralChebyshevFilter Θ ε X o)ᴴ) =
      bilateralChebyshevFilter (fun o' c q p ↦ star (Θ o' c p q)) ε (fun c ↦ (X c)ᴴ) := by
    ext o i j; rw [conjTranspose_bilateralChebyshevFilter]
  rw [jointRowRange_def, jointRowRange_def, ← jointColRange_def, ← jointColRange_def, h]
  exact jointColRange_bilateralChebyshevFilter_le _ ε (fun c ↦ (X c)ᴴ)

/-- Kernel inclusion `(jointRowRange X)ᗮ ≤ ker(bilateralChebyshevFilter Θ ε X o)`. -/
theorem ker_bilateralChebyshevFilter_ge
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι] {Q : ℕ}
    (Θ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜) (ε : ℝ) (X : ι → Matrix m n 𝕜) (o : ι') :
    (jointRowRange X)ᗮ ≤ LinearMap.ker (bilateralChebyshevFilter Θ ε X o).toEuclideanLin := by
  intro v hv; rw [LinearMap.mem_ker, bilateralChebyshevFilter_toEuclideanLin_apply]
  refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun p _ ↦
    Finset.sum_eq_zero fun q _ ↦ ?_
  rw [(mem_jointRowRange_orthogonal_iff X _).mp
    (chebyshevEval_shiftedGramOp_right_mem_orthogonal X ε q hv) c, map_zero, smul_zero]

/-- Joint active receive subspace `U_ℓ = ⨆ c, range(X_c)` inside `EuclideanSpace ℂ (Fin N_r)`. -/
noncomputable def gcnoJointReceiveSubspace {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) : Submodule ℂ (EuclideanSpace ℂ (Fin N_r)) :=
  jointColRange X
/-- Definitional equation for `gcnoJointReceiveSubspace`. -/
theorem gcnoJointReceiveSubspace_def {N_r N_t C : ℕ} (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) :
    gcnoJointReceiveSubspace X = jointColRange X := by rfl

/-- Joint active transmit subspace `V_ℓ = ⨆ c, range(X_c^H)` inside `EuclideanSpace ℂ (Fin N_t)`. -/
noncomputable def gcnoJointTransmitSubspace {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) : Submodule ℂ (EuclideanSpace ℂ (Fin N_t)) :=
  jointRowRange X
/-- Definitional equation for `gcnoJointTransmitSubspace`. -/
theorem gcnoJointTransmitSubspace_def {N_r N_t C : ℕ} (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) :
    gcnoJointTransmitSubspace X = jointRowRange X := by rfl

/-- Multi-channel joint receive and transmit subspace invariance and orthogonal-complement kernel
inclusion for `gcnoLinearCore`. -/
theorem proposition_B2_subspace_inclusion {N_r N_t C_in C_out Q : ℕ}
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (ε : ℝ) (X : Fin C_in → Matrix (Fin N_r) (Fin N_t) ℂ) :
    gcnoJointReceiveSubspace (gcnoLinearCore Θ ε X) ≤ gcnoJointReceiveSubspace X ∧
      gcnoJointTransmitSubspace (gcnoLinearCore Θ ε X) ≤ gcnoJointTransmitSubspace X ∧
      ∀ o : Fin C_out,
        (gcnoJointTransmitSubspace X)ᗮ ≤ LinearMap.ker (gcnoLinearCore Θ ε X o).toEuclideanLin := by
  have hcore : gcnoLinearCore Θ ε X = bilateralChebyshevFilter Θ ε X := by
    ext o i j; rw [gcnoLinearCore_def]
  refine ⟨?_, ?_, fun o ↦ ?_⟩
  · rw [gcnoJointReceiveSubspace_def, gcnoJointReceiveSubspace_def, hcore]
    exact jointColRange_bilateralChebyshevFilter_le Θ ε X
  · rw [gcnoJointTransmitSubspace_def, gcnoJointTransmitSubspace_def, hcore]
    exact jointRowRange_bilateralChebyshevFilter_le Θ ε X
  · rw [gcnoJointTransmitSubspace_def, gcnoLinearCore_def]
    exact ker_bilateralChebyshevFilter_ge Θ ε X o

/-- Per-channel receive and transmit output range inclusions for `gcnoLinearCore`. -/
theorem range_gcnoLinearCore_le_jointSubspaces {N_r N_t C_in C_out Q : ℕ}
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (ε : ℝ) (X : Fin C_in → Matrix (Fin N_r) (Fin N_t) ℂ) (o : Fin C_out) :
    LinearMap.range (gcnoLinearCore Θ ε X o).toEuclideanLin ≤ gcnoJointReceiveSubspace X ∧
      LinearMap.range (gcnoLinearCore Θ ε X o)ᴴ.toEuclideanLin ≤ gcnoJointTransmitSubspace X := by
  have hsub := proposition_B2_subspace_inclusion Θ ε X
  refine ⟨(le_iSup (fun o' ↦ LinearMap.range (gcnoLinearCore Θ ε X o').toEuclideanLin) o).trans ?_,
    (le_iSup (fun o' ↦ LinearMap.range (gcnoLinearCore Θ ε X o')ᴴ.toEuclideanLin) o).trans ?_⟩
  · rw [← jointColRange_def, ← gcnoJointReceiveSubspace_def]; exact hsub.1
  · rw [← jointRowRange_def, ← gcnoJointTransmitSubspace_def]; exact hsub.2.1

private theorem range_mulVecLin_gcnoLinearCore_single_le {N_r N_t C_out Q : ℕ}
    (Θ : Fin C_out → Fin 1 → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (ε : ℝ) (M : Matrix (Fin N_r) (Fin N_t) ℂ) (o : Fin C_out) :
    LinearMap.range (gcnoLinearCore Θ ε (fun _ : Fin 1 ↦ M) o).mulVecLin ≤
      LinearMap.range M.mulVecLin := by
  rintro _ ⟨v, rfl⟩
  have hle : LinearMap.range (gcnoLinearCore Θ ε (fun _ : Fin 1 ↦ M) o).toEuclideanLin ≤
      LinearMap.range M.toEuclideanLin := by
    refine ((range_gcnoLinearCore_le_jointSubspaces Θ ε (fun _ : Fin 1 ↦ M) o).1).trans ?_
    rw [gcnoJointReceiveSubspace_def, jointColRange_def]; exact iSup_le fun _ ↦ le_rfl
  rcases hle (LinearMap.mem_range_self _ (WithLp.toLp 2 v)) with ⟨w, hw⟩
  exact ⟨w.ofLp, funext fun i ↦ by
    simpa [toLpLin_apply] using congrArg (fun z : EuclideanSpace ℂ (Fin N_r) ↦ z i) hw⟩

/-- Physical evidence-map subspace inclusion into the column spaces of `B_r` and `B_t`. -/
theorem proposition_B2_evidence_subspace_inclusion {N_r N_t R_r R_t K C_out Q : ℕ}
    (grid : DirectionGrid R_r R_t) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ)
    (Θ : Fin C_out → Fin 1 → Fin (Q + 1) → Fin (Q + 1) → ℂ) (ε : ℝ) (o : Fin C_out) :
    let C := evidenceMap N_r N_t R_r R_t grid (multipathChannel N_r N_t K g u_r u_t)
    let B_r := footprintMatrixR N_r R_r K grid.rxGrid u_r
    let B_t := footprintMatrixT N_t R_t K grid.txGrid u_t
    LinearMap.range (gcnoLinearCore Θ ε (fun _ : Fin 1 ↦ C) o).mulVecLin ≤
        LinearMap.range B_r.mulVecLin ∧
      LinearMap.range (gcnoLinearCore Θ ε (fun _ : Fin 1 ↦ C) o)ᴴ.mulVecLin ≤
        LinearMap.range B_t.mulVecLin := by
  intro C B_r B_t
  have hconj : (gcnoLinearCore Θ ε (fun _ : Fin 1 ↦ C) o)ᴴ =
      gcnoLinearCore (fun o' c q p ↦ star (Θ o' c p q)) ε (fun _ : Fin 1 ↦ Cᴴ) o := by
    rw [gcnoLinearCore_def, gcnoLinearCore_def]
    exact conjTranspose_bilateralChebyshevFilter Θ ε (fun _ : Fin 1 ↦ C) o
  refine ⟨(range_mulVecLin_gcnoLinearCore_single_le Θ ε C o).trans
    (lemma_B1_range_mulVecLin N_r N_t R_r R_t K grid g u_r u_t), ?_⟩
  rw [hconj]; exact (range_mulVecLin_gcnoLinearCore_single_le _ ε Cᴴ o).trans
    (lemma_B1_conjTranspose_range_mulVecLin N_r N_t R_r R_t K grid g u_r u_t)

/-- Rank bound `rank(gcnoLinearCore Θ ε (fun _ ↦ C) o) ≤ K` on a `K`-path evidence map. -/
theorem proposition_B2_evidence_rank_le {N_r N_t R_r R_t K C_out Q : ℕ}
    (grid : DirectionGrid R_r R_t) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ)
    (Θ : Fin C_out → Fin 1 → Fin (Q + 1) → Fin (Q + 1) → ℂ) (ε : ℝ) (o : Fin C_out) :
    (gcnoLinearCore Θ ε
      (fun _ : Fin 1 ↦ evidenceMap N_r N_t R_r R_t grid (multipathChannel N_r N_t K g u_r u_t))
      o).rank ≤ K := by
  have hrange :=
    (proposition_B2_evidence_subspace_inclusion (N_r := N_r) (N_t := N_t) grid g u_r u_t Θ ε o).1
  have hB : (footprintMatrixR N_r R_r K grid.rxGrid u_r).rank ≤ K := by
    rw [Matrix.rank]; exact (LinearMap.finrank_range_le _).trans_eq (Module.finrank_fin_fun ℂ)
  exact (Submodule.finrank_mono hrange).trans hB

end SubspaceInvariance

/-! ### 3. Orthonormal Rank-One Mode Energies and Pathwise Bivariate Chebyshev Transfer -/

section OrthonormalRankOne
variable {𝕜 k l m n ι ι' : Type*} [RCLike 𝕜]

private theorem vecMulVec_mul_vecMulVec_eq [Fintype n]
    (u₁ : m → 𝕜) (v₁ : n → 𝕜) (u₂ : n → 𝕜) (v₂ : l → 𝕜) :
    vecMulVec u₁ v₁ * vecMulVec u₂ v₂ = (v₁ ⬝ᵥ u₂) • vecMulVec u₁ v₂ := by
  ext i j; simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem mulVec_vecMulVec_eq [Fintype n] (u : m → 𝕜) (v x : n → 𝕜) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i; simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem mul_vecMulVec_mul [Fintype m] [Fintype n]
    (B : Matrix l m 𝕜) (u : m → 𝕜) (v : n → 𝕜) (C : Matrix n k 𝕜) :
    B * vecMulVec u v * C = vecMulVec (B *ᵥ u) (v ᵥ* C) := by
  ext i j; simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, vecMul, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem star_dotProduct_orthonormal [Fintype m] {α : Type*}
    {u : α → EuclideanSpace 𝕜 m} (hu : Orthonormal 𝕜 u) [DecidableEq α] (x y : α) :
    star (u x).ofLp ⬝ᵥ (u y).ofLp = if x = y then 1 else 0 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  exact orthonormal_iff_ite.mp hu x y
private theorem trace_vecMulVec_star [Fintype m] (u : EuclideanSpace 𝕜 m) :
    (vecMulVec u.ofLp (star u.ofLp)).trace = (‖u‖ ^ 2 : 𝕜) := by
  rw [trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
private theorem rankOne_mul_conjTranspose_self [Fintype n]
    (w : 𝕜) (u : EuclideanSpace 𝕜 m) {v : EuclideanSpace 𝕜 n} (hv : star v.ofLp ⬝ᵥ v.ofLp = 1) :
    (w • vecMulVec u.ofLp (star v.ofLp)) * (w • vecMulVec u.ofLp (star v.ofLp))ᴴ =
      ((‖w‖ ^ 2 : ℝ) : 𝕜) • vecMulVec u.ofLp (star u.ofLp) := by
  rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star, Matrix.smul_mul, Matrix.mul_smul,
    vecMulVec_mul_vecMulVec_eq, hv, one_smul, smul_smul, ← starRingEnd_apply, RCLike.mul_conj,
    ← RCLike.ofReal_pow]

/-- Left mode energy `∑_{c : a c = x} ‖w c‖^2` accumulated on left mode `x`. -/
def leftModeEnergy {α : Type*} [Fintype ι] [DecidableEq α] (a : ι → α) (w : ι → 𝕜) (x : α) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c ↦ a c = x), ‖w c‖ ^ 2
/-- Definitional equation for `leftModeEnergy`. -/
theorem leftModeEnergy_def {α : Type*} [Fintype ι] [DecidableEq α]
    (a : ι → α) (w : ι → 𝕜) (x : α) :
    leftModeEnergy a w x = ∑ c ∈ Finset.univ.filter (fun c ↦ a c = x), ‖w c‖ ^ 2 := by rfl

/-- Right mode energy `∑_{c : b c = y} ‖w c‖^2` accumulated on right mode `y`. -/
def rightModeEnergy {β : Type*} [Fintype ι] [DecidableEq β] (b : ι → β) (w : ι → 𝕜) (y : β) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c ↦ b c = y), ‖w c‖ ^ 2
/-- Definitional equation for `rightModeEnergy`. -/
theorem rightModeEnergy_def {β : Type*} [Fintype ι] [DecidableEq β]
    (b : ι → β) (w : ι → 𝕜) (y : β) :
    rightModeEnergy b w y = ∑ c ∈ Finset.univ.filter (fun c ↦ b c = y), ‖w c‖ ^ 2 := by rfl

/-- Total mode energy `∑ c, ‖w c‖^2` of a rank-one channel family. -/
def totalModeEnergy [Fintype ι] (w : ι → 𝕜) : ℝ := ∑ c : ι, ‖w c‖ ^ 2
/-- Definitional equation for `totalModeEnergy`. -/
theorem totalModeEnergy_def [Fintype ι] (w : ι → 𝕜) :
    totalModeEnergy w = ∑ c : ι, ‖w c‖ ^ 2 := by rfl

private theorem trace_channelLeftGram_orthonormal_rankOne {α β : Type*}
    [Fintype m] [Fintype n] [Fintype ι]
    {u : α → EuclideanSpace 𝕜 m} (hu : Orthonormal 𝕜 u)
    {v : β → EuclideanSpace 𝕜 n} (hv : Orthonormal 𝕜 v) (a : ι → α) (b : ι → β) (w : ι → 𝕜) :
    (channelLeftGram (fun c ↦ w c • vecMulVec (u (a c)).ofLp (star (v (b c)).ofLp))).trace =
      (totalModeEnergy w : 𝕜) := by
  classical
  rw [channelLeftGram_def, trace_sum]
  have hterm : ∀ c : ι,
      ((w c • vecMulVec (u (a c)).ofLp (star (v (b c)).ofLp)) *
        (w c • vecMulVec (u (a c)).ofLp (star (v (b c)).ofLp))ᴴ).trace =
      ((‖w c‖ ^ 2 : ℝ) : 𝕜) := fun c ↦ by
    rw [rankOne_mul_conjTranspose_self (w c) (u (a c)) (by simp [star_dotProduct_orthonormal hv]),
      trace_smul, trace_vecMulVec_star]; simp [hu.1 (a c)]
  simp_rw [hterm, ← RCLike.ofReal_sum, totalModeEnergy_def]
private theorem trace_channelRightGram_orthonormal_rankOne {α β : Type*}
    [Fintype m] [Fintype n] [Fintype ι]
    {u : α → EuclideanSpace 𝕜 m} (hu : Orthonormal 𝕜 u)
    {v : β → EuclideanSpace 𝕜 n} (hv : Orthonormal 𝕜 v) (a : ι → α) (b : ι → β) (w : ι → 𝕜) :
    (channelRightGram (fun c ↦ w c • vecMulVec (u (a c)).ofLp (star (v (b c)).ofLp))).trace =
      (totalModeEnergy w : 𝕜) := by
  rw [← trace_channelLeftGram_eq_trace_channelRightGram]
  exact trace_channelLeftGram_orthonormal_rankOne hu hv a b w
private theorem channelLeftGram_mulVec_orthonormal_rankOne {α β : Type*}
    [Fintype m] [Fintype n] [Fintype ι] [DecidableEq α]
    {u : α → EuclideanSpace 𝕜 m} (hu : Orthonormal 𝕜 u)
    {v : β → EuclideanSpace 𝕜 n} (hv : Orthonormal 𝕜 v)
    (a : ι → α) (b : ι → β) (w : ι → 𝕜) (x : α) :
    channelLeftGram (fun c ↦ w c • vecMulVec (u (a c)).ofLp (star (v (b c)).ofLp)) *ᵥ (u x).ofLp =
      (leftModeEnergy a w x : 𝕜) • (u x).ofLp := by
  classical
  rw [channelLeftGram_def, sum_mulVec]
  have hterm : ∀ c : ι,
      ((w c • vecMulVec (u (a c)).ofLp (star (v (b c)).ofLp)) *
        (w c • vecMulVec (u (a c)).ofLp (star (v (b c)).ofLp))ᴴ) *ᵥ (u x).ofLp =
      if a c = x then ((‖w c‖ ^ 2 : ℝ) : 𝕜) • (u x).ofLp else 0 := fun c ↦ by
    rw [rankOne_mul_conjTranspose_self (w c) (u (a c)) (by simp [star_dotProduct_orthonormal hv]),
      smul_mulVec, mulVec_vecMulVec_eq, star_dotProduct_orthonormal hu (a c) x]
    split_ifs with hax; · rw [hax, one_smul]
    · simp
  simp_rw [hterm, ← Finset.sum_filter, ← Finset.sum_smul, leftModeEnergy_def, RCLike.ofReal_sum]
private theorem channelRightGram_mulVec_orthonormal_rankOne {α β : Type*}
    [Fintype m] [Fintype n] [Fintype ι] [DecidableEq β]
    {u : α → EuclideanSpace 𝕜 m} (hu : Orthonormal 𝕜 u)
    {v : β → EuclideanSpace 𝕜 n} (hv : Orthonormal 𝕜 v)
    (a : ι → α) (b : ι → β) (w : ι → 𝕜) (y : β) :
    channelRightGram (fun c ↦ w c • vecMulVec (u (a c)).ofLp (star (v (b c)).ofLp)) *ᵥ (v y).ofLp =
      (rightModeEnergy b w y : 𝕜) • (v y).ofLp := by
  have hconj : (fun c ↦ (w c • vecMulVec (u (a c)).ofLp (star (v (b c)).ofLp))ᴴ) =
      fun c ↦ star (w c) • vecMulVec (v (b c)).ofLp (star (u (a c)).ofLp) := by
    ext c i j; rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star]
  rw [← channelLeftGram_conjTranspose, hconj]
  simpa [rightModeEnergy_def, leftModeEnergy_def] using
    channelLeftGram_mulVec_orthonormal_rankOne hv hu b a (fun c ↦ star (w c)) y
private theorem shiftedGramOp_mulVec_of_gram_eigenvector [Fintype m] [DecidableEq m]
    {G : Matrix m m 𝕜} {vec : m → 𝕜} {energy tot : ℝ} (ε : ℝ)
    (hG : G *ᵥ vec = (energy : 𝕜) • vec) (htr : G.trace = (tot : 𝕜)) :
    shiftedGramOp G ε *ᵥ vec =
      ((2 * (tot + Fintype.card m * ε)⁻¹ * (energy + ε) - 1 : ℝ) : 𝕜) • vec := by
  have htr' : (G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).trace =
      ((tot + Fintype.card m * ε : ℝ) : 𝕜) := by
    rw [trace_add, trace_smul, trace_one, smul_eq_mul, htr]; push_cast; ring
  ext i; have hGi := congrArg (fun z : m → 𝕜 ↦ z i) hG
  simp only [shiftedGramOp_def, traceNormOp_def, htr', sub_mulVec, smul_mulVec, add_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hGi ⊢
  rw [hGi]; push_cast; ring

/-- Exact bivariate Chebyshev transfer formula for `bilateralChebyshevFilter` on an orthonormal
rank-one multi-channel family. -/
theorem bilateralChebyshevFilter_orthonormal_rankOne {α β : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι]
    [DecidableEq α] [DecidableEq β]
    {u : α → EuclideanSpace 𝕜 m} (hu : Orthonormal 𝕜 u)
    {v : β → EuclideanSpace 𝕜 n} (hv : Orthonormal 𝕜 v)
    (a : ι → α) (b : ι → β) (w : ι → 𝕜)
    {Q : ℕ} (Θ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜) (ε : ℝ) (o : ι') :
    let X := fun c ↦ w c • vecMulVec (u (a c)).ofLp (star (v (b c)).ofLp)
    let lamL := fun x ↦
      2 * (totalModeEnergy w + Fintype.card m * ε)⁻¹ * (leftModeEnergy a w x + ε) - 1
    let lamR := fun y ↦
      2 * (totalModeEnergy w + Fintype.card n * ε)⁻¹ * (rightModeEnergy b w y + ε) - 1
    bilateralChebyshevFilter Θ ε X o =
      ∑ c : ι, bivariateChebyshevResponse (Θ o c) (lamL (a c)) (lamR (b c)) • X c := by
  intro X lamL lamR
  have hterm : ∀ c p q, chebyshevEval (shiftedGramOp (channelLeftGram X) ε) p * X c *
        chebyshevEval (shiftedGramOp (channelRightGram X) ε) q =
      ((RCLike.ofReal ((Polynomial.Chebyshev.T ℝ p).eval (lamL (a c))) : 𝕜) *
        (RCLike.ofReal ((Polynomial.Chebyshev.T ℝ q).eval (lamR (b c))) : 𝕜)) • X c := by
    intro c p q
    have hL := chebyshevEval_mulVec_of_eigenvector (shiftedGramOp_mulVec_of_gram_eigenvector ε
      (channelLeftGram_mulVec_orthonormal_rankOne hu hv a b w (a c))
      (trace_channelLeftGram_orthonormal_rankOne hu hv a b w)) p
    have hR_vec := chebyshevEval_mulVec_of_eigenvector (shiftedGramOp_mulVec_of_gram_eigenvector ε
      (channelRightGram_mulVec_orthonormal_rankOne hu hv a b w (b c))
      (trace_channelRightGram_orthonormal_rankOne hu hv a b w)) q
    have hR : star (v (b c)).ofLp ᵥ* chebyshevEval (shiftedGramOp (channelRightGram X) ε) q =
        (RCLike.ofReal ((Polynomial.Chebyshev.T ℝ q).eval (lamR (b c))) : 𝕜) •
          star (v (b c)).ofLp := by
      rw [← (isHermitian_chebyshevEval
          (isHermitian_shiftedGramOp (isHermitian_channelRightGram X) ε) q).eq,
        ← Matrix.star_mulVec, hR_vec, star_smul, RCLike.star_def, RCLike.conj_ofReal]
    have hmul : chebyshevEval (shiftedGramOp (channelLeftGram X) ε) p * X c *
        chebyshevEval (shiftedGramOp (channelRightGram X) ε) q =
        w c • vecMulVec (chebyshevEval (shiftedGramOp (channelLeftGram X) ε) p *ᵥ (u (a c)).ofLp)
          (star (v (b c)).ofLp ᵥ* chebyshevEval (shiftedGramOp (channelRightGram X) ε) q) := by
      simp only [X, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_mul]
    rw [hmul, hL, hR]
    ext i j; simp only [X, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [bilateralChebyshevFilter_def]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp_rw [hterm c, smul_smul, ← Finset.sum_smul]
  congr 1; rw [bivariateChebyshevResponse_eq_algebraMap]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp_rw [← RCLike.algebraMap_eq_ofReal, ← map_mul]

/-- Diagonal orthonormal dyad specialization (`a = b = id`) of `bilateralChebyshevFilter`. -/
theorem bilateralChebyshevFilter_orthonormal_dyads
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι]
    {u : ι → EuclideanSpace 𝕜 m} (hu : Orthonormal 𝕜 u)
    {v : ι → EuclideanSpace 𝕜 n} (hv : Orthonormal 𝕜 v) (w : ι → 𝕜)
    {Q : ℕ} (Θ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜) (ε : ℝ) (o : ι') :
    let X := fun c ↦ w c • vecMulVec (u c).ofLp (star (v c).ofLp)
    let lamL := fun c ↦ 2 * (totalModeEnergy w + Fintype.card m * ε)⁻¹ * (‖w c‖ ^ 2 + ε) - 1
    let lamR := fun c ↦ 2 * (totalModeEnergy w + Fintype.card n * ε)⁻¹ * (‖w c‖ ^ 2 + ε) - 1
    bilateralChebyshevFilter Θ ε X o =
      ∑ c : ι, bivariateChebyshevResponse (Θ o c) (lamL c) (lamR c) • X c := by
  classical
  intro X lamL lamR
  have hEL : ∀ c : ι, leftModeEnergy id w c = ‖w c‖ ^ 2 := fun c ↦ by
    rw [leftModeEnergy_def, Finset.sum_filter]
    simp only [id_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hER : ∀ c : ι, rightModeEnergy id w c = ‖w c‖ ^ 2 := fun c ↦ by
    rw [rightModeEnergy_def, Finset.sum_filter]
    simp only [id_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simpa only [id_eq, hEL, hER] using
    bilateralChebyshevFilter_orthonormal_rankOne hu hv id id w Θ ε o

private theorem channelLeftGram_single_orthonormal_dyads [Fintype n] [Fintype ι]
    {u : ι → EuclideanSpace 𝕜 m} {v : ι → EuclideanSpace 𝕜 n} (hv : Orthonormal 𝕜 v) (w : ι → 𝕜) :
    let Y : ι → Matrix m n 𝕜 := fun k ↦ w k • vecMulVec (u k).ofLp (star (v k).ofLp)
    channelLeftGram (fun _ : Unit ↦ ∑ k : ι, Y k) = channelLeftGram Y := by
  classical
  intro Y
  rw [channelLeftGram_def, Fintype.sum_unique, conjTranspose_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum]; rw [channelLeftGram_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_eq_single k (fun l _ hkl ↦ ?_)
    (fun h ↦ False.elim (h (Finset.mem_univ k)))
  dsimp only [Y]
  rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star, Matrix.smul_mul, Matrix.mul_smul,
    vecMulVec_mul_vecMulVec_eq, star_dotProduct_orthonormal hv k l,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hkl h.symm)), zero_smul, smul_zero, smul_zero]
private theorem channelRightGram_single_orthonormal_dyads [Fintype m] [Fintype ι]
    {u : ι → EuclideanSpace 𝕜 m} (hu : Orthonormal 𝕜 u) {v : ι → EuclideanSpace 𝕜 n} (w : ι → 𝕜) :
    let Y : ι → Matrix m n 𝕜 := fun k ↦ w k • vecMulVec (u k).ofLp (star (v k).ofLp)
    channelRightGram (fun _ : Unit ↦ ∑ k : ι, Y k) = channelRightGram Y := by
  intro Y
  have hYconj : ∀ k : ι, (Y k)ᴴ = star (w k) • vecMulVec (v k).ofLp (star (u k).ofLp) := fun k ↦ by
    dsimp only [Y]; rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star]
  have hconj : (fun _ : Unit ↦ (∑ k : ι, Y k)ᴴ) =
      fun _ : Unit ↦ ∑ k : ι, star (w k) • vecMulVec (v k).ofLp (star (u k).ofLp) :=
    funext fun _ ↦ by rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun k _ ↦ hYconj k
  rw [← channelLeftGram_conjTranspose, hconj,
    channelLeftGram_single_orthonormal_dyads hu (fun k ↦ star (w k)),
    ← funext hYconj, channelLeftGram_conjTranspose]

/-- Squared Frobenius norm of a sum of mutually bi-orthonormal rank-one dyads. -/
theorem matrixFrobNorm_sq_eq_sum_norm_sq_of_orthonormal [Fintype m] [Fintype n] [Fintype ι]
    {u : ι → EuclideanSpace 𝕜 m} (hu : Orthonormal 𝕜 u)
    {v : ι → EuclideanSpace 𝕜 n} (hv : Orthonormal 𝕜 v) (w : ι → 𝕜) :
    matrixFrobNorm (∑ c : ι, w c • vecMulVec (u c).ofLp (star (v c).ofLp)) ^ 2 =
      ∑ c : ι, ‖w c‖ ^ 2 := by
  let Y : ι → Matrix m n 𝕜 := fun c ↦ w c • vecMulVec (u c).ofLp (star (v c).ofLp)
  have hCR : (∑ c, Y c)ᴴ * (∑ c, Y c) = channelRightGram Y := by
    have h := channelRightGram_single_orthonormal_dyads (v := v) hu w
    dsimp only at h; rwa [channelRightGram_def, Fintype.sum_unique] at h
  have htr : (channelRightGram Y).trace = (totalModeEnergy w : 𝕜) :=
    trace_channelRightGram_orthonormal_rankOne hu hv id id w
  rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
  change RCLike.re ((∑ c, Y c)ᴴ * (∑ c, Y c)).trace = _
  rw [hCR, htr, RCLike.ofReal_re, totalModeEnergy_def]

/-- Action of `bilateralChebyshevFilter` on a single matrix of bi-orthonormal rank-one dyads. -/
theorem bilateralChebyshevFilter_single_orthonormal_dyads
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι]
    {u : ι → EuclideanSpace 𝕜 m} (hu : Orthonormal 𝕜 u)
    {v : ι → EuclideanSpace 𝕜 n} (hv : Orthonormal 𝕜 v)
    (w : ι → 𝕜) {Q : ℕ} (Θ : ι' → Unit → Fin (Q + 1) → Fin (Q + 1) → 𝕜) (ε : ℝ) (o : ι') :
    let X : Matrix m n 𝕜 := ∑ k : ι, w k • vecMulVec (u k).ofLp (star (v k).ofLp)
    let xiL : ι → ℝ := fun k ↦
      2 * (matrixFrobNorm X ^ 2 + Fintype.card m * ε)⁻¹ * (‖w k‖ ^ 2 + ε) - 1
    let xiR : ι → ℝ := fun k ↦
      2 * (matrixFrobNorm X ^ 2 + Fintype.card n * ε)⁻¹ * (‖w k‖ ^ 2 + ε) - 1
    bilateralChebyshevFilter Θ ε (fun _ : Unit ↦ X) o =
      ∑ k : ι, (w k * bivariateChebyshevResponse (Θ o ()) (xiL k) (xiR k)) •
        vecMulVec (u k).ofLp (star (v k).ofLp) := by
  intro X xiL xiR
  let Y : ι → Matrix m n 𝕜 := fun k ↦ w k • vecMulVec (u k).ofLp (star (v k).ofLp)
  have hGL : channelLeftGram (fun _ : Unit ↦ X) = channelLeftGram Y :=
    channelLeftGram_single_orthonormal_dyads hv w
  have hGR : channelRightGram (fun _ : Unit ↦ X) = channelRightGram Y :=
    channelRightGram_single_orthonormal_dyads hu w
  have hF : bilateralChebyshevFilter Θ ε (fun _ : Unit ↦ X) o =
      bilateralChebyshevFilter (fun o' (_ : ι) ↦ Θ o' ()) ε Y o := by
    rw [bilateralChebyshevFilter_def, bilateralChebyshevFilter_def, Fintype.sum_unique, hGL, hGR]
    have hinner : ∀ p : Fin (Q + 1),
        (∑ q : Fin (Q + 1), Θ o default p q •
            (chebyshevEval (shiftedGramOp (channelLeftGram Y) ε) p * (∑ k : ι, Y k) *
              chebyshevEval (shiftedGramOp (channelRightGram Y) ε) q)) =
        ∑ k : ι, ∑ q : Fin (Q + 1), Θ o () p q •
            (chebyshevEval (shiftedGramOp (channelLeftGram Y) ε) p * Y k *
              chebyshevEval (shiftedGramOp (channelRightGram Y) ε) q) := fun p ↦ by
      rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [PUnit.default_eq_unit, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    exact (Finset.sum_congr rfl fun p _ ↦ hinner p).trans Finset.sum_comm
  have hEtot : totalModeEnergy w = matrixFrobNorm X ^ 2 := by
    rw [totalModeEnergy_def]; exact (matrixFrobNorm_sq_eq_sum_norm_sq_of_orthonormal hu hv w).symm
  rw [hF, bilateralChebyshevFilter_orthonormal_dyads hu hv w (fun o' (_ : ι) ↦ Θ o' ()) ε o]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Y, xiL, xiR]; rw [hEtot, smul_smul, mul_comm _ (w k)]

end OrthonormalRankOne

/-! ### 4. Compact and Rectangular SVD Diagonalization Actions
(`\label{eq:app_svd_action}`, Proposition B.2) -/

section SVDAction
variable {𝕜 m n ι' : Type*} [RCLike 𝕜]

private theorem rclike_ofReal_complex (r : ℝ) :
    (@RCLike.ofReal ℂ Complex.instRCLike r) = (r : ℂ) := by simp
private theorem two_mul_inv_mul_sub_one_mem_Icc {num den : ℝ}
    (hnum : 0 ≤ num) (hle : num ≤ den) : 2 * den⁻¹ * num - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases eq_or_lt_of_le (hnum.trans hle) with rfl | hpos
  · simp
  · have h0 : 0 ≤ den⁻¹ * num := mul_nonneg (inv_nonneg.mpr hpos.le) hnum
    have h1 : den⁻¹ * num ≤ 1 := by rw [inv_mul_le_iff₀ hpos, mul_one]; exact hle
    constructor <;> linarith
private theorem one_le_nat_of_norm_eq_one {d : ℕ} {x : EuclideanSpace ℂ (Fin d)}
    (hx : ‖x‖ = 1) : (1 : ℝ) ≤ (d : ℝ) := by
  have hd : 1 ≤ d := by
    by_contra h0; have hd0 : d = 0 := by omega
    subst hd0; rw [Subsingleton.elim x 0, norm_zero] at hx; norm_num at hx
  exact_mod_cast hd
private theorem bilateralChebyshevFilter_finOne_eq_unit {M N C_out Q : ℕ}
    (Θ : Fin C_out → Fin 1 → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (ε : ℝ) (X : Matrix (Fin M) (Fin N) ℂ) (o : Fin C_out) :
    bilateralChebyshevFilter Θ ε (fun _ : Fin 1 ↦ X) o =
      bilateralChebyshevFilter (fun o' (_ : Unit) ↦ Θ o' 0) ε (fun _ : Unit ↦ X) o := by
  have hGL : channelLeftGram (fun _ : Fin 1 ↦ X) = channelLeftGram (fun _ : Unit ↦ X) := by
    simp [channelLeftGram_def]
  have hGR : channelRightGram (fun _ : Fin 1 ↦ X) = channelRightGram (fun _ : Unit ↦ X) := by
    simp [channelRightGram_def]
  simp only [bilateralChebyshevFilter_def, hGL, hGR, Finset.univ_unique,
    Fin.default_eq_zero, PUnit.default_eq_unit, Finset.sum_singleton]

/-- Squared Frobenius norm of a compact singular value expansion equals `∑ k, σ_k^2`. -/
theorem matrixFrobNorm_sq_eq_sum_sq_of_svd [Fintype m] [Fintype n] {r : ℕ}
    {u : Fin r → EuclideanSpace 𝕜 m} (hu : Orthonormal 𝕜 u)
    {v : Fin r → EuclideanSpace 𝕜 n} (hv : Orthonormal 𝕜 v) (σ : Fin r → ℝ) :
    matrixFrobNorm (∑ k : Fin r, (σ k : 𝕜) • vecMulVec (u k).ofLp (star (v k).ofLp)) ^ 2 =
      ∑ k : Fin r, σ k ^ 2 := by
  rw [matrixFrobNorm_sq_eq_sum_norm_sq_of_orthonormal hu hv (fun k ↦ (σ k : 𝕜))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [RCLike.norm_ofReal, sq_abs]

/-- Compact SVD diagonalization action for `bilateralChebyshevFilter`. -/
theorem bilateralChebyshevFilter_compactSVD
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {r : ℕ}
    {u : Fin r → EuclideanSpace 𝕜 m} (hu : Orthonormal 𝕜 u)
    {v : Fin r → EuclideanSpace 𝕜 n} (hv : Orthonormal 𝕜 v)
    (σ : Fin r → ℝ) {Q : ℕ} (Θ : ι' → Unit → Fin (Q + 1) → Fin (Q + 1) → 𝕜) (ε : ℝ) (o : ι') :
    let X : Matrix m n 𝕜 := ∑ k : Fin r, (σ k : 𝕜) • vecMulVec (u k).ofLp (star (v k).ofLp)
    let alphaL : Fin r → ℝ := fun k ↦
      2 * (matrixFrobNorm X ^ 2 + Fintype.card m * ε)⁻¹ * (σ k ^ 2 + ε) - 1
    let alphaR : Fin r → ℝ := fun k ↦
      2 * (matrixFrobNorm X ^ 2 + Fintype.card n * ε)⁻¹ * (σ k ^ 2 + ε) - 1
    bilateralChebyshevFilter Θ ε (fun _ : Unit ↦ X) o =
      ∑ k : Fin r, ((σ k : 𝕜) * bivariateChebyshevResponse (Θ o ()) (alphaL k) (alphaR k)) •
        vecMulVec (u k).ofLp (star (v k).ofLp) := by
  intro X alphaL alphaR
  have hnorm : ∀ k : Fin r, ‖(σ k : 𝕜)‖ ^ 2 = σ k ^ 2 := fun k ↦ by rw [RCLike.norm_ofReal, sq_abs]
  simpa only [X, alphaL, alphaR, hnorm] using
    bilateralChebyshevFilter_single_orthonormal_dyads hu hv (fun k ↦ (σ k : 𝕜)) Θ ε o

/-- Single-channel compact SVD diagonalization action for `gcnoLinearCore`, with normalized
Gramian eigenvalues enclosed in `[-1, 1]` when `0 ≤ ε`. -/
theorem proposition_B2_compact_svd_action {M N r C_out Q : ℕ}
    {u : Fin r → EuclideanSpace ℂ (Fin M)} (hu : Orthonormal ℂ u)
    {v : Fin r → EuclideanSpace ℂ (Fin N)} (hv : Orthonormal ℂ v)
    (σ : Fin r → ℝ) (Θ : Fin C_out → Fin 1 → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (o : Fin C_out) :
    let X : Matrix (Fin M) (Fin N) ℂ :=
      ∑ k : Fin r, (σ k : ℂ) • vecMulVec (u k).ofLp (star (v k).ofLp)
    let alphaL : Fin r → ℝ := fun k ↦ 2 * (channelScale X ^ 2 + M * ε)⁻¹ * (σ k ^ 2 + ε) - 1
    let alphaR : Fin r → ℝ := fun k ↦ 2 * (channelScale X ^ 2 + N * ε)⁻¹ * (σ k ^ 2 + ε) - 1
    gcnoLinearCore Θ ε (fun _ : Fin 1 ↦ X) o =
        ∑ k : Fin r, ((σ k : ℂ) * bivariateChebyshevResponse (Θ o 0) (alphaL k) (alphaR k)) •
          vecMulVec (u k).ofLp (star (v k).ofLp) ∧
      ∀ k : Fin r, alphaL k ∈ Set.Icc (-1 : ℝ) 1 ∧ alphaR k ∈ Set.Icc (-1 : ℝ) 1 := by
  intro X alphaL alphaR
  have hcore : gcnoLinearCore Θ ε (fun _ : Fin 1 ↦ X) o =
      ∑ k : Fin r, ((σ k : ℂ) * bivariateChebyshevResponse (Θ o 0) (alphaL k) (alphaR k)) •
        vecMulVec (u k).ofLp (star (v k).ofLp) := by
    rw [gcnoLinearCore_def, bilateralChebyshevFilter_finOne_eq_unit]
    have hsvd := bilateralChebyshevFilter_compactSVD hu hv σ (fun o' (_ : Unit) ↦ Θ o' 0) ε o
    dsimp only at hsvd
    simpa only [X, alphaL, alphaR, rclike_ofReal_complex, matrixFrobNorm_eq_channelScale,
      Fintype.card_fin] using hsvd
  refine ⟨hcore, fun k ↦ ?_⟩
  have hXsq : channelScale X ^ 2 = ∑ j : Fin r, σ j ^ 2 := by
    rw [← matrixFrobNorm_eq_channelScale]
    simpa only [rclike_ofReal_complex] using matrixFrobNorm_sq_eq_sum_sq_of_svd hu hv σ
  have hσ_le : σ k ^ 2 ≤ channelScale X ^ 2 := by
    rw [hXsq]; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (σ j)) (Finset.mem_univ k)
  have hM : (1 : ℝ) ≤ (M : ℝ) := one_le_nat_of_norm_eq_one (hu.1 k)
  have hN : (1 : ℝ) ≤ (N : ℝ) := one_le_nat_of_norm_eq_one (hv.1 k)
  exact ⟨two_mul_inv_mul_sub_one_mem_Icc (add_nonneg (sq_nonneg _) hε) (by nlinarith),
    two_mul_inv_mul_sub_one_mem_Icc (add_nonneg (sq_nonneg _) hε) (by nlinarith)⟩

private theorem orthonormal_unitary_cols_emb [Fintype m] [DecidableEq m] {r : ℕ}
    (f : Fin r ↪ m) {U : Matrix m m 𝕜} (hU : U ∈ unitaryGroup m 𝕜) :
    Orthonormal 𝕜
      (fun k : Fin r ↦ (WithLp.toLp 2 (fun i : m ↦ U i (f k)) : EuclideanSpace 𝕜 m)) := by
  rw [orthonormal_iff_ite]; intro k l; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hdot : (star (fun i : m ↦ U i (f k)) ⬝ᵥ fun i : m ↦ U i (f l)) = (Uᴴ * U) (f k) (f l) := by
    simp [dotProduct, Matrix.mul_apply]
  have hUU : Uᴴ * U = 1 := by
    simpa [← star_eq_conjTranspose] using Unitary.coe_star_mul_self ⟨U, hU⟩
  change (star (fun i : m ↦ U i (f k)) ⬝ᵥ fun i : m ↦ U i (f l)) = if k = l then 1 else 0
  rw [hdot, hUU, Matrix.one_apply]; simp [f.injective.eq_iff]
private theorem unitary_mul_emb_diag_mul_conjTranspose [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {r : ℕ} (f : Fin r ↪ m) (g : Fin r ↪ n) (d : Fin r → 𝕜)
    (U : Matrix m m 𝕜) (V : Matrix n n 𝕜) :
    U * (∑ k : Fin r, d k • vecMulVec (fun i ↦ if i = f k then (1 : 𝕜) else 0)
        (fun j ↦ if j = g k then (1 : 𝕜) else 0)) * Vᴴ =
      ∑ k : Fin r, d k • vecMulVec (fun i ↦ U i (f k)) (fun j ↦ star (V j (g k))) := by
  rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1; ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.conjTranspose_apply]; simp
private theorem matrix_of_eq_sum_emb_diag [DecidableEq m] [DecidableEq n] {r : ℕ}
    (f : Fin r ↪ m) (g : Fin r ↪ n) (d : m → n → 𝕜)
    (hd : ∀ a b, (∀ k : Fin r, ¬(f k = a ∧ g k = b)) → d a b = 0) :
    Matrix.of d = ∑ k : Fin r, d (f k) (g k) • vecMulVec (fun i ↦ if i = f k then (1 : 𝕜) else 0)
        (fun j ↦ if j = g k then (1 : 𝕜) else 0) := by
  ext a b
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  by_cases h : ∃ k : Fin r, f k = a ∧ g k = b
  · rcases h with ⟨k₀, hfk, hgk⟩
    rw [Finset.sum_eq_single k₀
      (fun k _ hk ↦ by simp [Ne.symm (fun h' ↦ hk (f.injective (h'.trans hfk.symm)))])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ k₀)))]; simp [hfk, hgk]
  · push Not at h; rw [hd a b fun k ⟨ha, hb⟩ ↦ h k ha hb]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    by_cases ha : f k = a <;> [simp [Ne.symm (h k ha)]; simp [Ne.symm ha]]
private theorem fullSVD_eq_sum_dyads {M N : ℕ}
    (U : Matrix (Fin M) (Fin M) 𝕜) (V : Matrix (Fin N) (Fin N) 𝕜)
    (Sigma : Matrix (Fin M) (Fin N) ℝ)
    (hSigma : ∀ (a : Fin M) (b : Fin N), a.1 ≠ b.1 → Sigma a b = 0) :
    let f : Fin (min M N) ↪ Fin M := Fin.castLEEmb (min_le_left M N)
    let g : Fin (min M N) ↪ Fin N := Fin.castLEEmb (min_le_right M N)
    U * Sigma.map RCLike.ofReal * Vᴴ =
      ∑ k : Fin (min M N), (Sigma (f k) (g k) : 𝕜) • vecMulVec
        (WithLp.toLp 2 (fun i ↦ U i (f k))).ofLp
        (star (WithLp.toLp 2 (fun j ↦ V j (g k))).ofLp) := by
  intro f g
  have hSigma_map : Sigma.map RCLike.ofReal =
      ∑ k : Fin (min M N), (Sigma (f k) (g k) : 𝕜) •
        vecMulVec (fun i ↦ if i = f k then (1 : 𝕜) else 0)
          (fun j ↦ if j = g k then (1 : 𝕜) else 0) := by
    refine matrix_of_eq_sum_emb_diag f g (fun a b ↦ (Sigma a b : 𝕜)) fun a b h ↦ ?_
    by_cases hab : a.1 = b.1
    · exact False.elim (h ⟨a.1, lt_min a.2 (hab ▸ b.2)⟩ ⟨Fin.ext rfl, Fin.ext hab⟩)
    · simp [hSigma a b hab]
  rw [hSigma_map, unitary_mul_emb_diag_mul_conjTranspose f g _ U V]; rfl

/-- Full rectangular SVD diagonalization action on `Matrix (Fin M) (Fin N) 𝕜`. -/
theorem bilateralChebyshevFilter_fullSVD {M N : ℕ}
    (U : unitaryGroup (Fin M) 𝕜) (V : unitaryGroup (Fin N) 𝕜) (Sigma : Matrix (Fin M) (Fin N) ℝ)
    (hSigma : ∀ (a : Fin M) (b : Fin N), a.1 ≠ b.1 → Sigma a b = 0)
    {Q : ℕ} (Θ : ι' → Unit → Fin (Q + 1) → Fin (Q + 1) → 𝕜) (ε : ℝ) (o : ι') :
    let X : Matrix (Fin M) (Fin N) 𝕜 :=
      (U : Matrix (Fin M) (Fin M) 𝕜) * Sigma.map RCLike.ofReal * (V : Matrix (Fin N) (Fin N) 𝕜)ᴴ
    let SigmaTilde : Matrix (Fin M) (Fin N) 𝕜 := Matrix.of fun a b ↦
      if a.1 = b.1 then
        (Sigma a b : 𝕜) * bivariateChebyshevResponse (Θ o ())
          (2 * (matrixFrobNorm X ^ 2 + M * ε)⁻¹ * (Sigma a b ^ 2 + ε) - 1)
          (2 * (matrixFrobNorm X ^ 2 + N * ε)⁻¹ * (Sigma a b ^ 2 + ε) - 1)
      else 0
    bilateralChebyshevFilter Θ ε (fun _ : Unit ↦ X) o =
      (U : Matrix (Fin M) (Fin M) 𝕜) * SigmaTilde * (V : Matrix (Fin N) (Fin N) 𝕜)ᴴ := by
  intro X SigmaTilde
  let f : Fin (min M N) ↪ Fin M := Fin.castLEEmb (min_le_left M N)
  let g : Fin (min M N) ↪ Fin N := Fin.castLEEmb (min_le_right M N)
  have hX_svd : X = ∑ k : Fin (min M N), (Sigma (f k) (g k) : 𝕜) • vecMulVec
      (WithLp.toLp 2 (fun i ↦ (U : Matrix (Fin M) (Fin M) 𝕜) i (f k))).ofLp
      (star (WithLp.toLp 2 (fun j ↦ (V : Matrix (Fin N) (Fin N) 𝕜) j (g k))).ofLp) :=
    fullSVD_eq_sum_dyads _ _ Sigma hSigma
  have hSigmaTilde : SigmaTilde =
      ∑ k : Fin (min M N), ((Sigma (f k) (g k) : 𝕜) * bivariateChebyshevResponse (Θ o ())
          (2 * (matrixFrobNorm X ^ 2 + M * ε)⁻¹ * (Sigma (f k) (g k) ^ 2 + ε) - 1)
          (2 * (matrixFrobNorm X ^ 2 + N * ε)⁻¹ * (Sigma (f k) (g k) ^ 2 + ε) - 1)) •
        vecMulVec (fun i ↦ if i = f k then (1 : 𝕜) else 0)
          (fun j ↦ if j = g k then (1 : 𝕜) else 0) := by
    dsimp only [SigmaTilde]; rw [matrix_of_eq_sum_emb_diag f g _ fun a b h ↦ ?_]
    · exact Finset.sum_congr rfl fun k _ ↦ by simp [f, g]
    · by_cases hab : a.1 = b.1
      · exact False.elim (h ⟨a.1, lt_min a.2 (hab ▸ b.2)⟩ ⟨Fin.ext rfl, Fin.ext hab⟩)
      · simp [hab]
  have hsvd := bilateralChebyshevFilter_compactSVD
    (orthonormal_unitary_cols_emb f U.prop) (orthonormal_unitary_cols_emb g V.prop)
    (fun k ↦ Sigma (f k) (g k)) Θ ε o
  dsimp only at hsvd; rw [← hX_svd] at hsvd
  rw [hsvd, hSigmaTilde, unitary_mul_emb_diag_mul_conjTranspose f g _
    (U : Matrix (Fin M) (Fin M) 𝕜) (V : Matrix (Fin N) (Fin N) 𝕜)]
  simp only [Fintype.card_fin]; rfl

/-- Rectangular SVD diagonalization action of `gcnoLinearCore` on `X = U * Sigma * V^H`, with
normalized Gramian eigenvalues in `[-1, 1]` whenever `a.1 = b.1` and `0 ≤ ε`. -/
theorem proposition_B2_svd_action {M N C_out Q : ℕ}
    (U : Matrix.unitaryGroup (Fin M) ℂ) (V : Matrix.unitaryGroup (Fin N) ℂ)
    (Sigma : Matrix (Fin M) (Fin N) ℝ)
    (hSigma : ∀ (a : Fin M) (b : Fin N), a.1 ≠ b.1 → Sigma a b = 0)
    (Θ : Fin C_out → Fin 1 → Fin (Q + 1) → Fin (Q + 1) → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (o : Fin C_out) :
    let X : Matrix (Fin M) (Fin N) ℂ :=
      (U : Matrix (Fin M) (Fin M) ℂ) * Sigma.map Complex.ofReal * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ
    let alphaL : Fin M → Fin N → ℝ := fun a b ↦
      2 * (channelScale X ^ 2 + M * ε)⁻¹ * (Sigma a b ^ 2 + ε) - 1
    let alphaR : Fin M → Fin N → ℝ := fun a b ↦
      2 * (channelScale X ^ 2 + N * ε)⁻¹ * (Sigma a b ^ 2 + ε) - 1
    let SigmaTilde : Matrix (Fin M) (Fin N) ℂ := Matrix.of fun a b ↦
      if a.1 = b.1 then
        (Sigma a b : ℂ) * bivariateChebyshevResponse (Θ o 0) (alphaL a b) (alphaR a b)
      else 0
    gcnoLinearCore Θ ε (fun _ : Fin 1 ↦ X) o =
        (U : Matrix (Fin M) (Fin M) ℂ) * SigmaTilde * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ ∧
      ∀ (a : Fin M) (b : Fin N), a.1 = b.1 →
        alphaL a b ∈ Set.Icc (-1 : ℝ) 1 ∧ alphaR a b ∈ Set.Icc (-1 : ℝ) 1 := by
  intro X alphaL alphaR SigmaTilde
  have hmap : Sigma.map (RCLike.ofReal (K := ℂ)) = Sigma.map Complex.ofReal := by ext a b; simp
  have hsvd := bilateralChebyshevFilter_fullSVD U V Sigma hSigma (fun o' (_ : Unit) ↦ Θ o' 0) ε o
  have hcore : gcnoLinearCore Θ ε (fun _ : Fin 1 ↦ X) o =
      (U : Matrix (Fin M) (Fin M) ℂ) * SigmaTilde * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    rw [gcnoLinearCore_def, bilateralChebyshevFilter_finOne_eq_unit]
    dsimp only at hsvd; rw [hmap] at hsvd
    simpa only [X, SigmaTilde, alphaL, alphaR, rclike_ofReal_complex,
      matrixFrobNorm_eq_channelScale] using hsvd
  let f : Fin (min M N) ↪ Fin M := Fin.castLEEmb (min_le_left M N)
  let g : Fin (min M N) ↪ Fin N := Fin.castLEEmb (min_le_right M N)
  have hXsq : channelScale X ^ 2 = ∑ j : Fin (min M N), Sigma (f j) (g j) ^ 2 := by
    have hX_sum := fullSVD_eq_sum_dyads (𝕜 := ℂ)
      (U : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin N) (Fin N) ℂ) Sigma hSigma
    dsimp only at hX_sum; rw [hmap] at hX_sum
    rw [← matrixFrobNorm_eq_channelScale]; dsimp only [X]; rw [hX_sum]
    exact matrixFrobNorm_sq_eq_sum_sq_of_svd
      (orthonormal_unitary_cols_emb f U.prop) (orthonormal_unitary_cols_emb g V.prop)
      (fun j ↦ Sigma (f j) (g j))
  refine ⟨hcore, fun a b hab ↦ ?_⟩
  let k : Fin (min M N) := ⟨a.1, lt_min a.2 (hab ▸ b.2)⟩
  have hσ_le : Sigma a b ^ 2 ≤ channelScale X ^ 2 := by
    rw [hXsq, ← show f k = a from Fin.ext rfl, ← show g k = b from Fin.ext hab]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (Sigma (f j) (g j))) (Finset.mem_univ k)
  have hM : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_of_lt a.2)
  have hN : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_of_lt b.2)
  exact ⟨two_mul_inv_mul_sub_one_mem_Icc (add_nonneg (sq_nonneg _) hε) (by nlinarith),
    two_mul_inv_mul_sub_one_mem_Icc (add_nonneg (sq_nonneg _) hε) (by nlinarith)⟩

end SVDAction

/-! ### 5. Orthonormal Physical Footprints and Pathwise Evidence-Map Core Action
(`\label{eq:app_pathwise_action}`, Proposition B.2) -/

section OrthonormalFootprints

/-- Unit-normalized receive matched-filter footprint vector in `EuclideanSpace ℂ (Fin R_r)`. -/
noncomputable def normalizedReceiveFootprint (N_r R_r : ℕ) (rxGrid : Fin R_r → ℝ) (u_r : ℝ) :
    EuclideanSpace ℂ (Fin R_r) :=
  (‖WithLp.toLp 2 (receiveFootprint N_r R_r rxGrid u_r)‖⁻¹ : ℂ) •
    WithLp.toLp 2 (receiveFootprint N_r R_r rxGrid u_r)
/-- Definitional equation for `normalizedReceiveFootprint`. -/
theorem normalizedReceiveFootprint_def (N_r R_r : ℕ) (rxGrid : Fin R_r → ℝ) (u_r : ℝ) :
    normalizedReceiveFootprint N_r R_r rxGrid u_r =
      (‖WithLp.toLp 2 (receiveFootprint N_r R_r rxGrid u_r)‖⁻¹ : ℂ) •
        WithLp.toLp 2 (receiveFootprint N_r R_r rxGrid u_r) := by rfl
/-- Entrywise formula for `normalizedReceiveFootprint`. -/
@[simp, grind =] theorem normalizedReceiveFootprint_apply (N_r R_r : ℕ) (rxGrid : Fin R_r → ℝ)
    (u_r : ℝ) (i : Fin R_r) : (normalizedReceiveFootprint N_r R_r rxGrid u_r).ofLp i =
      (‖WithLp.toLp 2 (receiveFootprint N_r R_r rxGrid u_r)‖⁻¹ : ℂ) *
        receiveFootprint N_r R_r rxGrid u_r i := by rfl

/-- Unit-normalized transmit matched-filter footprint vector in `EuclideanSpace ℂ (Fin R_t)`. -/
noncomputable def normalizedTransmitFootprint (N_t R_t : ℕ) (txGrid : Fin R_t → ℝ) (u_t : ℝ) :
    EuclideanSpace ℂ (Fin R_t) :=
  (‖WithLp.toLp 2 (transmitFootprint N_t R_t txGrid u_t)‖⁻¹ : ℂ) •
    WithLp.toLp 2 (transmitFootprint N_t R_t txGrid u_t)
/-- Definitional equation for `normalizedTransmitFootprint`. -/
theorem normalizedTransmitFootprint_def (N_t R_t : ℕ) (txGrid : Fin R_t → ℝ) (u_t : ℝ) :
    normalizedTransmitFootprint N_t R_t txGrid u_t =
      (‖WithLp.toLp 2 (transmitFootprint N_t R_t txGrid u_t)‖⁻¹ : ℂ) •
        WithLp.toLp 2 (transmitFootprint N_t R_t txGrid u_t) := by rfl
/-- Entrywise formula for `normalizedTransmitFootprint`. -/
@[simp, grind =] theorem normalizedTransmitFootprint_apply (N_t R_t : ℕ) (txGrid : Fin R_t → ℝ)
    (u_t : ℝ) (j : Fin R_t) : (normalizedTransmitFootprint N_t R_t txGrid u_t).ofLp j =
      (‖WithLp.toLp 2 (transmitFootprint N_t R_t txGrid u_t)‖⁻¹ : ℂ) *
        transmitFootprint N_t R_t txGrid u_t j := by rfl

private theorem eq_norm_smul_of_norm_inv_smul_eq_one {d : ℕ} (v : Fin d → ℂ)
    (h1 : ‖(‖WithLp.toLp 2 v‖⁻¹ : ℂ) • WithLp.toLp 2 v‖ = 1) :
    v = (‖WithLp.toLp 2 v‖ : ℂ) • ((‖WithLp.toLp 2 v‖⁻¹ : ℂ) • WithLp.toLp 2 v).ofLp := by
  have hne : (‖WithLp.toLp 2 v‖ : ℂ) ≠ 0 := fun h0 ↦ by simp [h0] at h1
  ext i; change v i = (‖WithLp.toLp 2 v‖ : ℂ) * ((‖WithLp.toLp 2 v‖ : ℂ)⁻¹ * v i)
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Separated-path bivariate Chebyshev transfer for the evidence-map GCNO core under orthonormal
receive and transmit path footprints, with `xiR k, xiT k ∈ [-1, 1]` when `0 ≤ ε`. -/
theorem proposition_B2_evidence_orthonormal_pathwise_action {N_r N_t R_r R_t K C_out Q : ℕ}
    (grid : DirectionGrid R_r R_t) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ)
    (hu : Orthonormal ℂ (fun k : Fin K ↦
      (‖WithLp.toLp 2 (receiveFootprint N_r R_r grid.rxGrid (u_r k))‖⁻¹ : ℂ) •
        WithLp.toLp 2 (receiveFootprint N_r R_r grid.rxGrid (u_r k))))
    (hv : Orthonormal ℂ (fun k : Fin K ↦
      (‖WithLp.toLp 2 (transmitFootprint N_t R_t grid.txGrid (u_t k))‖⁻¹ : ℂ) •
        WithLp.toLp 2 (transmitFootprint N_t R_t grid.txGrid (u_t k))))
    (Θ : Fin C_out → Fin 1 → Fin (Q + 1) → Fin (Q + 1) → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (o : Fin C_out) :
    let H := multipathChannel N_r N_t K g u_r u_t
    let C := evidenceMap N_r N_t R_r R_t grid H
    let bTildeR : Fin K → EuclideanSpace ℂ (Fin R_r) := fun k ↦
      (‖WithLp.toLp 2 (receiveFootprint N_r R_r grid.rxGrid (u_r k))‖⁻¹ : ℂ) •
        WithLp.toLp 2 (receiveFootprint N_r R_r grid.rxGrid (u_r k))
    let bTildeT : Fin K → EuclideanSpace ℂ (Fin R_t) := fun k ↦
      (‖WithLp.toLp 2 (transmitFootprint N_t R_t grid.txGrid (u_t k))‖⁻¹ : ℂ) •
        WithLp.toLp 2 (transmitFootprint N_t R_t grid.txGrid (u_t k))
    let gTilde : Fin K → ℂ := fun k ↦
      g k * (‖WithLp.toLp 2 (receiveFootprint N_r R_r grid.rxGrid (u_r k))‖ : ℂ) *
        (‖WithLp.toLp 2 (transmitFootprint N_t R_t grid.txGrid (u_t k))‖ : ℂ)
    let xiR : Fin K → ℝ := fun k ↦ 2 * (channelScale C ^ 2 + R_r * ε)⁻¹ * (‖gTilde k‖ ^ 2 + ε) - 1
    let xiT : Fin K → ℝ := fun k ↦ 2 * (channelScale C ^ 2 + R_t * ε)⁻¹ * (‖gTilde k‖ ^ 2 + ε) - 1
    gcnoLinearCore Θ ε (fun _ : Fin 1 ↦ C) o =
        ∑ k : Fin K, (gTilde k * bivariateChebyshevResponse (Θ o 0) (xiR k) (xiT k)) •
          Matrix.vecMulVec (bTildeR k).ofLp (star (bTildeT k).ofLp) ∧
      (∀ k : Fin K, xiR k ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ k : Fin K, xiT k ∈ Set.Icc (-1 : ℝ) 1) := by
  intro H C bTildeR bTildeT gTilde xiR xiT
  have hC_sum : C = ∑ k : Fin K,
      gTilde k • Matrix.vecMulVec (bTildeR k).ofLp (star (bTildeT k).ofLp) := by
    dsimp only [C, H]; rw [evidenceMap_multipathChannel]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext i j; rw [eq_norm_smul_of_norm_inv_smul_eq_one _ (hu.1 k),
      eq_norm_smul_of_norm_inv_smul_eq_one _ (hv.1 k)]
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, gTilde, bTildeR, bTildeT]; ring
  have hcore : gcnoLinearCore Θ ε (fun _ : Fin 1 ↦ C) o =
      ∑ k : Fin K, (gTilde k * bivariateChebyshevResponse (Θ o 0) (xiR k) (xiT k)) •
        Matrix.vecMulVec (bTildeR k).ofLp (star (bTildeT k).ofLp) := by
    rw [gcnoLinearCore_def, bilateralChebyshevFilter_finOne_eq_unit]
    have hdyad := bilateralChebyshevFilter_single_orthonormal_dyads hu hv gTilde
      (fun o' (_ : Unit) ↦ Θ o' 0) ε o
    dsimp only at hdyad; rw [← hC_sum] at hdyad
    simpa only [xiR, xiT, matrixFrobNorm_eq_channelScale, Fintype.card_fin] using hdyad
  have hg_le : ∀ k : Fin K, ‖gTilde k‖ ^ 2 ≤ channelScale C ^ 2 := fun k ↦ by
    rw [← matrixFrobNorm_eq_channelScale, hC_sum,
      matrixFrobNorm_sq_eq_sum_norm_sq_of_orthonormal hu hv gTilde]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖gTilde j‖) (Finset.mem_univ k)
  refine ⟨hcore, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hR := one_le_nat_of_norm_eq_one (hu.1 k); have hgk := hg_le k
    exact two_mul_inv_mul_sub_one_mem_Icc (add_nonneg (sq_nonneg _) hε) (by nlinarith)
  · have hT := one_le_nat_of_norm_eq_one (hv.1 k); have hgk := hg_le k
    exact two_mul_inv_mul_sub_one_mem_Icc (add_nonneg (sq_nonneg _) hε) (by nlinarith)

end OrthonormalFootprints

/-! ### 6. Intended-Domain Two-Path MIMO Orthonormal Footprint Witness -/

section Witnesses

/-- Concrete two-path `4 × 4` geometric MIMO channel witness on a `2 × 2` direction grid where
`bTildeR` and `bTildeT` are `Orthonormal ℂ`, `C ≠ 0`, and `gcnoLinearCore` acts pathwise. -/
theorem two_path_orthonormal_footprint_witness :
    let grid : DirectionGrid 2 2 := ⟨![0, 1 / 2], ![0, 1 / 2]⟩
    let u_r : Fin 2 → ℝ := ![0, 1 / 2]
    let u_t : Fin 2 → ℝ := ![0, 1 / 2]
    let g : Fin 2 → ℂ := ![1, 2 * Complex.I]
    let H := multipathChannel 4 4 2 g u_r u_t
    let C := evidenceMap 4 4 2 2 grid H
    let bTildeR : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦
      (‖WithLp.toLp 2 (receiveFootprint 4 2 grid.rxGrid (u_r k))‖⁻¹ : ℂ) •
        WithLp.toLp 2 (receiveFootprint 4 2 grid.rxGrid (u_r k))
    let bTildeT : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦
      (‖WithLp.toLp 2 (transmitFootprint 4 2 grid.txGrid (u_t k))‖⁻¹ : ℂ) •
        WithLp.toLp 2 (transmitFootprint 4 2 grid.txGrid (u_t k))
    let Θ : Fin 1 → Fin 1 → Fin 2 → Fin 2 → ℂ := fun _ _ p q ↦ if p = 1 ∧ q = 0 then 1 else 0
    dirichletKernel 4 0 = 1 ∧ dirichletKernel 4 (1 / 2) = 0 ∧ dirichletKernel 4 (-1 / 2) = 0 ∧
      Orthonormal ℂ bTildeR ∧ Orthonormal ℂ bTildeT ∧ C ≠ 0 ∧
      gcnoLinearCore Θ 1 (fun _ : Fin 1 ↦ C) 0 =
        ((-3 / 7 : ℂ) • Matrix.vecMulVec (bTildeR 0).ofLp (star (bTildeT 0).ofLp) +
          ((6 / 7 : ℂ) * Complex.I) •
            Matrix.vecMulVec (bTildeR 1).ofLp (star (bTildeT 1).ofLp)) := by
  intro grid u_r u_t g H C bTildeR bTildeT Θ
  have hd0 : dirichletKernel 4 0 = 1 := dirichletKernel_zero (by decide)
  have hd_half : dirichletKernel 4 (1 / 2) = 0 := by
    have hsin_ne : Real.sin (Real.pi * (1 / 2) / 2) ≠ 0 := by
      rw [show Real.pi * (1 / 2) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]; positivity
    rw [dirichletKernel_of_sin_ne_zero hsin_ne,
      show ((4 : ℕ) : ℝ) * Real.pi * (1 / 2) / 2 = Real.pi by push_cast; ring, Real.sin_pi,
      zero_div]
  have hd_neg_half : dirichletKernel 4 (-1 / 2) = 0 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, dirichletKernel_neg, hd_half]
  have hd_inv : dirichletKernel 4 (2 : ℝ)⁻¹ = 0 := by rw [← one_div]; exact hd_half
  have hd_neg_inv : dirichletKernel 4 (-(2 : ℝ)⁻¹) = 0 := by rw [dirichletKernel_neg]; exact hd_inv
  have hrf : ∀ k i : Fin 2, receiveFootprint 4 2 grid.rxGrid (u_r k) i = if i = k then 1 else 0 :=
    fun k i ↦ by
      rw [receiveFootprint_eq_dirichletKernel (by decide)]
      fin_cases k <;> fin_cases i <;> simp [grid, u_r, hd0, hd_inv, hd_neg_inv]
  have htf : ∀ k j : Fin 2, transmitFootprint 4 2 grid.txGrid (u_t k) j = if j = k then 1 else 0 :=
    fun k j ↦ by
      rw [transmitFootprint_eq_dirichletKernel (by decide)]
      fin_cases k <;> fin_cases j <;> simp [grid, u_t, hd0, hd_inv, hd_neg_inv]
  have hnormR : ∀ k : Fin 2, ‖WithLp.toLp 2 (receiveFootprint 4 2 grid.rxGrid (u_r k))‖ = 1 :=
    fun k ↦ by rw [PiLp.norm_eq_of_L2]; simp only [Fin.sum_univ_two, hrf]; fin_cases k <;> simp
  have hnormT : ∀ k : Fin 2, ‖WithLp.toLp 2 (transmitFootprint 4 2 grid.txGrid (u_t k))‖ = 1 :=
    fun k ↦ by rw [PiLp.norm_eq_of_L2]; simp only [Fin.sum_univ_two, htf]; fin_cases k <;> simp
  have hbR : ∀ k i : Fin 2, (bTildeR k).ofLp i = if i = k then 1 else 0 := fun k i ↦ by
    change (‖WithLp.toLp 2 (receiveFootprint 4 2 grid.rxGrid (u_r k))‖ : ℂ)⁻¹ *
      receiveFootprint 4 2 grid.rxGrid (u_r k) i = _; rw [hnormR k, hrf k i]; simp
  have hbT_eq : bTildeT = bTildeR := funext fun k ↦ PiLp.ext fun j ↦ by
    change (‖WithLp.toLp 2 (transmitFootprint 4 2 grid.txGrid (u_t k))‖ : ℂ)⁻¹ *
      transmitFootprint 4 2 grid.txGrid (u_t k) j = (bTildeR k).ofLp j
    rw [hnormT k, htf k j, hbR k j]; simp
  have hu : Orthonormal ℂ bTildeR := by
    rw [orthonormal_iff_ite]; intro k l; rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases k <;> fin_cases l <;> simp [dotProduct, hbR]
  have hv : Orthonormal ℂ bTildeT := hbT_eq ▸ hu
  have hC_entry : ∀ i j : Fin 2,
      C i j = if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 * Complex.I else 0 := by
    intro i j; dsimp only [C, H]; rw [evidenceMap_multipathChannel]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, Fin.sum_univ_two, hrf, htf]; fin_cases i <;> fin_cases j <;> simp [g]
  have hC_ne : C ≠ 0 := fun h0 ↦ by have h00 := hC_entry 0 0; rw [h0] at h00; norm_num at h00
  have hC_scale : channelScale C ^ 2 = 5 := by
    rw [channelScale_sq, frobeniusNormSq_def]; simp [Fin.sum_univ_two, hC_entry]; norm_num
  let gT : Fin 2 → ℂ := fun k ↦ g k *
    (‖WithLp.toLp 2 (receiveFootprint 4 2 grid.rxGrid (u_r k))‖ : ℂ) *
    (‖WithLp.toLp 2 (transmitFootprint 4 2 grid.txGrid (u_t k))‖ : ℂ)
  let xi := fun k ↦ 2 * (channelScale C ^ 2 + (2 : ℕ) * (1 : ℝ))⁻¹ * (‖gT k‖ ^ 2 + 1) - 1
  have hact : gcnoLinearCore Θ 1 (fun _ : Fin 1 ↦ C) 0 =
      ∑ k : Fin 2, (gT k * bivariateChebyshevResponse (Θ 0 0) (xi k) (xi k)) •
        Matrix.vecMulVec (bTildeR k).ofLp (star (bTildeT k).ofLp) :=
    (proposition_B2_evidence_orthonormal_pathwise_action grid g u_r u_t hu hv Θ zero_le_one 0).1
  have hgT0 : gT 0 = 1 := by simp [gT, g, hnormR 0, hnormT 0]
  have hgT1 : gT 1 = 2 * Complex.I := by simp [gT, g, hnormR 1, hnormT 1]
  have hxi0 : xi 0 = -3 / 7 := by dsimp only [xi]; rw [hC_scale, hgT0]; norm_num
  have hxi1 : xi 1 = 3 / 7 := by
    dsimp only [xi]; rw [hC_scale, hgT1, norm_mul, Complex.norm_ofNat, Complex.norm_I]; norm_num
  have hresp : ∀ x : ℝ, bivariateChebyshevResponse (Θ 0 0) x x = (x : ℂ) := fun x ↦ by
    simp [bivariateChebyshevResponse_def, Θ, Fin.sum_univ_two]
  have hcore : gcnoLinearCore Θ 1 (fun _ : Fin 1 ↦ C) 0 =
      ((-3 / 7 : ℂ) • Matrix.vecMulVec (bTildeR 0).ofLp (star (bTildeT 0).ofLp) +
        ((6 / 7 : ℂ) * Complex.I) •
          Matrix.vecMulVec (bTildeR 1).ofLp (star (bTildeT 1).ofLp)) := by
    rw [hact, Fin.sum_univ_two, hresp, hresp, hgT0, hgT1, hxi0, hxi1]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  exact ⟨hd0, hd_half, hd_neg_half, hu, hv, hC_ne, hcore⟩

end Witnesses

end Papers.arxiv_2608_18522
