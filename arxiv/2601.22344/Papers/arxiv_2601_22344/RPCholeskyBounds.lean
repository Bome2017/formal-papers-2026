module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marc Aurèle Gilles and Heather Wilber, "Low-Rank Approximation by Randomly Pivoted LU",
arXiv:2601.22344, https://arxiv.org/abs/2601.22344. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_22344.EckartYoung
public import Papers.arxiv_2601_22344.RPCholesky

import PaperLib.Analysis.InnerProductSpace.RayleighTrace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# RPCholesky Doubling Bound (Lemma 2), Matrix Jensen Chains, and Oversampled Bound (Theorem 3)

This module formalizes the remaining RPCholesky and matrix-Jensen results of Gilles and Wilber,
*Low-Rank Approximation by Randomly Pivoted LU* (`arXiv:2601.22344v1`), proved unconditionally
under standard Lean axioms:

1. **Lemma 2** (`\label{lem:rchol_doubling}`, `paper.tex:295–303`): one-step trace Ky Fan
   descent `one_step_tailTrace_le`, multi-step doubling `integral_rpcholResidualPMF_trace_le` and
   `integral_rpcholApproxPMF_trace_sub_le`, and nuclear-norm corollary
   `integral_rpcholApproxPMF_schattenNorm_one_sub_le`.
2. **Loewner concavity & Jensen chains** (`\cite[Lemma 5.3]{rpchol}`, `paper.tex:454–483`):
`phiMap_smul_real`,
   `phiMap_smul_nonneg`, `sum_smul_phiMap_le_phiMap_sum`, `integral_phiMap_le_phiMap_integral`,
   `phiMap_superadditive`, `phiMap_mono_posSemidef`, `integral_rpcholResidualPMF_le_phiMap_iter`,
   `integral_rpluResidualPMF_gram_le_two_pow_phiMap_iter`.
3. **Theorem 3** (`\label{theorem:rpchol_bound}`, `paper.tex:308–322`): exact rank-`≤ k` recovery
   `integral_rpcholApproxPMF_trace_sub_eq_zero_of_rank_le`, Lyapunov dynamical bound
   `trace_phiMap_iter_le`, oversampled trace bound
   `integral_rpcholApproxPMF_trace_sub_le_oversampled`,
   and nuclear-norm corollary `integral_rpcholApproxPMF_schattenNorm_one_sub_le_oversampled`.
4. **Concrete `Fin 3` witness**: `rpchol_bounds_witness_fin_three` on `Matrix.diagonal ![4, 2, 1]`.

## Formalization Notes
None.
-/

public section

noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix MatrixOrder
  Matrix.Norms.Frobenius

namespace Papers.arxiv_2601_22344

private lemma re_inner_le_of_matrix_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℂ} (hXY : X ≤ Y) (x : EuclideanSpace ℂ n) :
    RCLike.re ⟪x, X.toEuclideanLin x⟫_ℂ ≤ RCLike.re ⟪x, Y.toEuclideanLin x⟫_ℂ := by
  have hnn := (Matrix.le_iff.mp hXY).re_dotProduct_nonneg x.ofLp
  have hid : star x.ofLp ⬝ᵥ ((Y - X) *ᵥ x.ofLp) =
      ⟪x, Y.toEuclideanLin x⟫_ℂ - ⟪x, X.toEuclideanLin x⟫_ℂ := by
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_comm (star x.ofLp),
      dotProduct_comm (star x.ofLp), ← EuclideanSpace.inner_eq_star_dotProduct,
      ← EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  rwa [hid, map_sub, sub_nonneg] at hnn

private lemma re_trace_le_of_matrix_le {n : Type*} [Fintype n]
    {X Y : Matrix n n ℂ} (hXY : X ≤ Y) : (X.trace).re ≤ (Y.trace).re := by
  have htr := (Matrix.le_iff.mp hXY).trace_nonneg
  rw [Complex.nonneg_iff] at htr
  simpa [Matrix.trace_sub, Complex.sub_re, sub_nonneg] using htr.1

private lemma re_inner_toEuclideanLin_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (x : EuclideanSpace ℂ n) :
    0 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_ℂ := by
  have hid : star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = ⟪x, A.toEuclideanLin x⟫_ℂ := by
    rw [dotProduct_comm (star x.ofLp), ← EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  simpa only [hid] using hA.re_dotProduct_nonneg x.ofLp

private lemma matrix_real_smul_eq {n : Type*} (r : ℝ) (M : Matrix n n ℂ) :
    r • M = (r : ℂ) • M :=
  (RCLike.real_smul_eq_coe_smul (K := ℂ) r M).symm

/-! ### 1. Lemma 2: RPCholesky `2^k` error doubling -/

section Lemma2Doubling

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a positive semidefinite matrix `C` with `C.rank ≤ k`, `tailTrace C k = 0`. -/
theorem tailTrace_eq_zero_of_rank_le {C : Matrix n n ℂ} (hC : C.PosSemidef) {k : ℕ}
    (hk : C.rank ≤ k) : tailTrace C k = 0 := by
  rw [tailTrace_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Matrix.singularValues_toEuclideanLin_of_posSemidef hC j]
  exact hC.eigenvalues₀_eq_zero_of_rank_le hk j (Finset.mem_filter.mp hj).2

/-- Lower Ky Fan variational bound for `tailTrace`: for any PSD matrix `B` and orthonormal family
`u : ι → EuclideanSpace ℂ n` with `Fintype.card n - m ≤ Fintype.card ι`,
`tailTrace B m ≤ ∑ a, re ⟪u a, B (u a)⟫`. -/
theorem tailTrace_le_sum_re_inner_apply_self {ι : Type*} [Fintype ι] {B : Matrix n n ℂ}
    (hB : B.PosSemidef) (m : ℕ) {u : ι → EuclideanSpace ℂ n} (hu : Orthonormal ℂ u)
    (hcard : Fintype.card n - m ≤ Fintype.card ι) :
    tailTrace B m ≤ ∑ a : ι, RCLike.re ⟪u a, B.toEuclideanLin (u a)⟫_ℂ := by
  have hN : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
  let w := B.toEuclideanLin.rightSingularBasis.reindex (finCongr hN)
  have hanti : Antitone fun i : Fin (Fintype.card n) ↦ B.toEuclideanLin.singularValues i :=
    fun _ _ hij ↦ B.toEuclideanLin.singularValues_antitone hij
  have hw (i : Fin (Fintype.card n)) :
      B.toEuclideanLin (w i) = (B.toEuclideanLin.singularValues i : ℂ) • w i := by
    simpa [w] using toEuclideanLin_apply_rightSingularBasis_of_posSemidef hB ((finCongr hN).symm i)
  have heig : hsym.eigenvalues hN =
      fun (i : Fin (Fintype.card n)) ↦ B.toEuclideanLin.singularValues i :=
    hsym.eigenvalues_eq_of_eigenbasis hN w hanti hw
  have htail_eq :
      tailTrace B m =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < Fintype.card n - m),
          hsym.eigenvaluesAsc hN j := by
    rw [tailTrace_def]
    symm
    refine Finset.sum_bij (fun j _ ↦ j.rev) ?_ (fun _ _ _ _ h ↦ Fin.rev_inj.mp h) ?_ fun j _ ↦ ?_
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
      omega
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      refine ⟨i.rev, ?_, Fin.rev_rev i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
      omega
    · rw [hsym.eigenvaluesAsc_def, heig]
  have hsub :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < Fintype.card n - m),
          hsym.eigenvaluesAsc hN j ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < Fintype.card ι),
          hsym.eigenvaluesAsc hN j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ ?_
    · rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, lt_of_lt_of_le hj.2 hcard⟩
    · rw [hsym.eigenvaluesAsc_def, heig]
      exact B.toEuclideanLin.singularValues_nonneg _
  have hky := hsym.sum_eigenvaluesAsc_le_sum_re_inner_apply_self hN hu
  have hinner :
      ∑ a : ι, RCLike.re ⟪B.toEuclideanLin (u a), u a⟫_ℂ =
        ∑ a : ι, RCLike.re ⟪u a, B.toEuclideanLin (u a)⟫_ℂ :=
    Finset.sum_congr rfl fun a _ ↦ by rw [hsym (u a) (u a)]
  exact htail_eq.trans_le ((hsub.trans hky).trans_eq hinner)

private lemma re_inner_luStep_diag_eq {C : Matrix n n ℂ} (hC : C.PosSemidef) (i : n)
    (x : EuclideanSpace ℂ n) :
    RCLike.re ⟪x, (luStep C i i).toEuclideanLin x⟫_ℂ =
      RCLike.re ⟪x, C.toEuclideanLin x⟫_ℂ -
        (C i i).re⁻¹ * Complex.normSq ⟪x, C.toEuclideanLin (EuclideanSpace.single i 1)⟫_ℂ := by
  have hCe (r : n) : C.toEuclideanLin (EuclideanSpace.single i 1) r = C r i := by
    simp [Matrix.toLpLin_apply, EuclideanSpace.single]
  have hxi : ⟪x, C.toEuclideanLin (EuclideanSpace.single i 1)⟫_ℂ = ∑ r : n, star (x r) * C r i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hCe r, mul_comm]; rfl
  have hstar : star ⟪x, C.toEuclideanLin (EuclideanSpace.single i 1)⟫_ℂ = ∑ c : n, C i c * x c := by
    rw [hxi, star_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [star_mul, star_star, ← hC.isHermitian.apply i c, RCLike.star_def, mul_comm]
  have hrk :
      ⟪x, (rankOneUpdate C i i).toEuclideanLin x⟫_ℂ =
        (((C i i).re⁻¹ *
          Complex.normSq ⟪x, C.toEuclideanLin (EuclideanSpace.single i 1)⟫_ℂ : ℝ) : ℂ) := by
    have hdot :
        ⟪x, (rankOneUpdate C i i).toEuclideanLin x⟫_ℂ =
          (C i i)⁻¹ *
            ((∑ r : n, star (x r) * C r i) * (∑ c : n, C i c * x c)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, Matrix.toLpLin_apply, Matrix.mulVec,
        rankOneUpdate_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hdot, ← hxi, ← hstar, RCLike.star_def, Complex.mul_conj,
      ← diag_eq_ofReal_re_of_isHermitian hC.isHermitian i]
    push_cast
    rfl
  rw [luStep_def, map_sub, LinearMap.sub_apply, inner_sub_right, map_sub, hrk]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]

private lemma inner_toEuclideanLin_span_orth {C : Matrix n n ℂ} (hC : C.PosSemidef) (k : ℕ)
    {x y : EuclideanSpace ℂ n}
    (hx : x ∈ C.toEuclideanLin.rightSingularBasis.spanIndices {j | (j : ℕ) < k})
    (hy : y ∈ (C.toEuclideanLin.rightSingularBasis.spanIndices {j | (j : ℕ) < k})ᗮ) :
    ⟪x, C.toEuclideanLin y⟫_ℂ = 0 := by
  classical
  let v := C.toEuclideanLin.rightSingularBasis
  have hy' : y ∈ v.spanIndices {j | k ≤ (j : ℕ)} :=
    v.spanIndices_mono (fun j hj ↦ by simpa using hj) ((v.orthogonal_spanIndices _).le hy)
  have hCy :
      C.toEuclideanLin y = ∑ j, ⟪v j, y⟫_ℂ • ((C.toEuclideanLin.singularValues j : ℂ) • v j) := by
    conv_lhs => rw [← v.sum_repr' y]
    dsimp only [v]
    simp only [map_sum, map_smul, toEuclideanLin_apply_rightSingularBasis_of_posSemidef hC]
  rw [hCy, inner_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [inner_smul_right, inner_smul_right]
  by_cases hj : (j : ℕ) < k
  · have h0 := v.repr_eq_zero_of_mem_spanIndices hy' (i := j) (by simpa using hj)
    rw [show ⟪v j, y⟫_ℂ = 0 by simpa [OrthonormalBasis.repr_apply_apply] using h0, zero_mul]
  · have h0 := v.repr_eq_zero_of_mem_spanIndices hx (i := j) (by simp [hj])
    have hxv : ⟪x, v j⟫_ℂ = 0 := by
      rw [← inner_conj_symm]
      simpa [OrthonormalBasis.repr_apply_apply] using congrArg star h0
    rw [hxv, mul_zero, mul_zero]

private lemma re_inner_le_singularValues_zero_mul_norm_sq {C : Matrix n n ℂ} (_hC : C.PosSemidef)
    (z : EuclideanSpace ℂ n) :
    RCLike.re ⟪z, C.toEuclideanLin z⟫_ℂ ≤ C.toEuclideanLin.singularValues 0 * ‖z‖ ^ 2 := by
  have hcs : RCLike.re ⟪z, C.toEuclideanLin z⟫_ℂ ≤ ‖⟪z, C.toEuclideanLin z⟫_ℂ‖ :=
    RCLike.re_le_norm _
  have hbd : ‖C.toEuclideanLin z‖ ≤ C.toEuclideanLin.singularValues 0 * ‖z‖ :=
    C.toEuclideanLin.norm_apply_le_singularValues_mul_norm (n := 0) (by simp)
  calc RCLike.re ⟪z, C.toEuclideanLin z⟫_ℂ ≤ ‖⟪z, C.toEuclideanLin z⟫_ℂ‖ := hcs
    _ ≤ ‖z‖ * ‖C.toEuclideanLin z‖ := norm_inner_le_norm _ _
    _ ≤ ‖z‖ * (C.toEuclideanLin.singularValues 0 * ‖z‖) :=
        mul_le_mul_of_nonneg_left hbd (norm_nonneg z)
    _ = C.toEuclideanLin.singularValues 0 * ‖z‖ ^ 2 := by ring

private lemma singularValues_zero_le_re_trace {C : Matrix n n ℂ} (hC : C.PosSemidef)
    [Nonempty n] : C.toEuclideanLin.singularValues 0 ≤ (C.trace).re := by
  rw [re_trace_eq_sum_singularValues_of_posSemidef hC]
  exact Finset.single_le_sum
    (fun (j : Fin (Fintype.card n)) _ ↦ C.toEuclideanLin.singularValues_nonneg j)
    (Finset.mem_univ (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)))

private lemma one_step_tailTrace_le_zero {C : Matrix n n ℂ} (hC : C.PosSemidef) :
    ∫ B, tailTrace B 0 ∂(rpcholStepPMF C).toMeasure ≤ 2 * tailTrace C 0 := by
  by_cases h0 : C = 0
  · subst h0
    rw [integral_rpcholStepPMF_zero, tailTrace_zero_matrix, mul_zero]
  · have hsum :
        ∫ B, tailTrace B 0 ∂(rpcholStepPMF C).toMeasure =
          ((∫ B, B ∂(rpcholStepPMF C).toMeasure).trace).re := by
      rw [integral_rpcholStepPMF hC h0, integral_rpcholStepPMF hC h0]
      simp only [Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [tailTrace_zero_of_posSemidef (posSemidef_luStep_diag hC i)]
    rw [hsum, integral_rpcholStepPMF_id hC, tailTrace_zero_of_posSemidef hC]
    have htr := re_trace_le_of_matrix_le (phiMap_le_self hC)
    linarith [re_trace_nonneg_of_posSemidef hC]

private lemma one_step_tailTrace_le_of_rank_le {C : Matrix n n ℂ} (hC : C.PosSemidef) {k : ℕ}
    (hrank : C.rank ≤ k) :
    ∫ B, tailTrace B (k - 1) ∂(rpcholStepPMF C).toMeasure ≤ 2 * tailTrace C k := by
  rw [tailTrace_eq_zero_of_rank_le hC hrank, mul_zero]
  by_cases h0 : C = 0
  · subst h0
    rw [integral_rpcholStepPMF_zero, tailTrace_zero_matrix]
  · rw [integral_rpcholStepPMF hC h0]
    refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_)
    by_cases hii : C i i = 0
    · simp [hii]
    · have hB : (luStep C i i).rank ≤ k - 1 :=
        (rank_luStep_le_sub_one hii).trans (Nat.sub_le_sub_right hrank 1)
      rw [tailTrace_eq_zero_of_rank_le (posSemidef_luStep_diag hC i) hB, smul_zero]

/-- **One-step Ky Fan trace descent for RPCholesky**: for any PSD matrix `C` and `k : ℕ`,
`𝔼[tailTrace B (k - 1)] ≤ 2 * tailTrace C k`. -/
theorem one_step_tailTrace_le {C : Matrix n n ℂ} (hC : C.PosSemidef) (k : ℕ) :
    ∫ B, tailTrace B (k - 1) ∂(rpcholStepPMF C).toMeasure ≤ 2 * tailTrace C k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simpa using one_step_tailTrace_le_zero hC
  by_cases h0 : C = 0
  · subst h0
    rw [integral_rpcholStepPMF_zero, tailTrace_zero_matrix, tailTrace_zero_matrix, mul_zero]
  by_cases hkN : Fintype.card n ≤ k
  · exact one_step_tailTrace_le_of_rank_le hC (C.rank_le_card_width.trans hkN)
  have hk_lt : k < Fintype.card n := Nat.lt_of_not_ge hkN
  have hN : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  have : Nonempty n := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le k) hk_lt)
  let v := C.toEuclideanLin.rightSingularBasis
  let V := v.spanIndices {j | (j : ℕ) < k}
  let P := V.starProjection
  let Pperp := Vᗮ.starProjection
  let e : n → EuclideanSpace ℂ n := fun i ↦ EuclideanSpace.single i 1
  let idx₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) := ⟨0, hN ▸ hk1.trans hk_lt⟩
  let g : n → EuclideanSpace ℂ n := fun i ↦
    if P (e i) = 0 then v idx₀ else ‖P (e i)‖⁻¹ • P (e i)
  have hg_mem (i : n) : g i ∈ V := by
    dsimp only [g]
    split_ifs with hP
    · exact v.mem_spanIndices_of_mem (i := idx₀) (by simpa [idx₀] using hk1)
    · rw [show ‖P (e i)‖⁻¹ • P (e i) = ((‖P (e i)‖⁻¹ : ℝ) : ℂ) • P (e i) from
        (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm]
      exact V.smul_mem _ (V.starProjection_apply_mem (e i))
  have hg_norm (i : n) : ‖g i‖ = 1 := by
    dsimp only [g]
    split_ifs with hP
    · exact v.orthonormal.1 idx₀
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hP)]
  let TailIdx := {j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) // k ≤ (j : ℕ)}
  let u (i : n) : Unit ⊕ TailIdx → EuclideanSpace ℂ n := Sum.elim (fun _ ↦ g i) (fun j ↦ v j.1)
  have hu_orth (i : n) : Orthonormal ℂ (u i) := by
    rw [orthonormal_iff_ite]
    intro a b
    rcases a with ⟨⟩ | j <;> rcases b with ⟨⟩ | l
    · simp [u, inner_self_eq_norm_sq_to_K, hg_norm i]
    · have hl_orth : v l.1 ∈ Vᗮ := by
        rw [v.orthogonal_spanIndices]
        exact v.mem_spanIndices_of_mem (by simpa using l.2)
      simp [u, (Submodule.mem_orthogonal V (v l.1)).mp hl_orth (g i) (hg_mem i)]
    · have hj_orth : v j.1 ∈ Vᗮ := by
        rw [v.orthogonal_spanIndices]
        exact v.mem_spanIndices_of_mem (by simpa using j.2)
      have hzero : ⟪v j.1, g i⟫_ℂ = 0 := by
        rw [← inner_conj_symm, (Submodule.mem_orthogonal V (v j.1)).mp hj_orth (g i) (hg_mem i),
          map_zero]
      simp [u, hzero]
    · simp only [u, Sum.elim_inr]
      by_cases hjl : j = l
      · subst hjl; simp
      · have hne : j.1 ≠ l.1 := fun h ↦ hjl (Subtype.ext h)
        simp [hjl, orthonormal_iff_ite.mp v.orthonormal j.1 l.1, hne]
  have hTail_card : Fintype.card TailIdx = Fintype.card n - k := by
    rw [Fintype.card_subtype]
    have hcomp :
        Finset.univ.filter (fun j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) ↦ k ≤ (j : ℕ)) =
          Finset.univ \ Finset.univ.filter
            (fun j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) ↦ (j : ℕ) < k) := by
      ext j; simp [not_lt]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      Fintype.card_fin, Fin.card_filter_val_lt, hN, min_eq_right hk_lt.le]
  have hu_card : Fintype.card (Unit ⊕ TailIdx) = Fintype.card n - (k - 1) := by
    rw [Fintype.card_sum, Fintype.card_unit, hTail_card]
    omega
  have hky (i : n) :
      tailTrace (luStep C i i) (k - 1) ≤
        RCLike.re ⟪g i, (luStep C i i).toEuclideanLin (g i)⟫_ℂ +
          ∑ j : TailIdx, RCLike.re ⟪v j.1, (luStep C i i).toEuclideanLin (v j.1)⟫_ℂ := by
    simpa [u, Fintype.sum_sum_type] using
      tailTrace_le_sum_re_inner_apply_self (posSemidef_luStep_diag hC i) (k - 1) (hu_orth i)
        hu_card.ge
  have hstep1 :
      ∫ B, tailTrace B (k - 1) ∂(rpcholStepPMF C).toMeasure ≤
        (∑ i : n, ((C i i).re / (C.trace).re) *
            RCLike.re ⟪g i, (luStep C i i).toEuclideanLin (g i)⟫_ℂ) +
          ∑ j : TailIdx, ∑ i : n, ((C i i).re / (C.trace).re) *
            RCLike.re ⟪v j.1, (luStep C i i).toEuclideanLin (v j.1)⟫_ℂ := by
    rw [integral_rpcholStepPMF hC h0]
    have htr_pos := re_trace_pos_of_posSemidef hC h0
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hky i) (div_nonneg (re_diag_nonneg_of_posSemidef hC i) htr_pos.le)
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hsum_le
    refine hsum_le.trans_eq ?_
    congr 1
    exact Finset.sum_comm
  have htr_pos := re_trace_pos_of_posSemidef hC h0
  have hCsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hC.isHermitian
  have hparseval :
      ∑ i : n, RCLike.re ⟪Pperp (e i), C.toEuclideanLin (Pperp (e i))⟫_ℂ = tailTrace C k := by
    let M : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n :=
      Pperp.toLinearMap ∘ₗ C.toEuclideanLin ∘ₗ Pperp.toLinearMap
    have hM (z : EuclideanSpace ℂ n) :
        ⟪z, M z⟫_ℂ = ⟪Pperp z, C.toEuclideanLin (Pperp z)⟫_ℂ := by
      dsimp only [M, LinearMap.comp_apply]
      exact (Vᗮ.inner_starProjection_left_eq_right z (C.toEuclideanLin (Pperp z))).symm
    have htr_e :
        LinearMap.trace ℂ (EuclideanSpace ℂ n) M =
          ∑ i : n, ⟪Pperp (e i), C.toEuclideanLin (Pperp (e i))⟫_ℂ := by
      rw [LinearMap.trace_eq_sum_inner M (EuclideanSpace.basisFun n ℂ)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [EuclideanSpace.basisFun_apply]
        exact hM (e i)
    have htr_v :
        LinearMap.trace ℂ (EuclideanSpace ℂ n) M =
          ∑ j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)),
            ⟪Pperp (v j), C.toEuclideanLin (Pperp (v j))⟫_ℂ := by
      rw [LinearMap.trace_eq_sum_inner M v]
      exact Finset.sum_congr rfl fun j _ ↦ hM (v j)
    have hre_eq :
        ∑ i : n, RCLike.re ⟪Pperp (e i), C.toEuclideanLin (Pperp (e i))⟫_ℂ =
          ∑ j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)),
            RCLike.re ⟪Pperp (v j), C.toEuclideanLin (Pperp (v j))⟫_ℂ := by
      simpa only [map_sum] using congrArg RCLike.re (htr_e.symm.trans htr_v)
    rw [hre_eq, tailTrace_def]
    have hterm (j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n))) :
        RCLike.re ⟪Pperp (v j), C.toEuclideanLin (Pperp (v j))⟫_ℂ =
          if k ≤ (j : ℕ) then C.toEuclideanLin.singularValues j else 0 := by
      split_ifs with hj
      · have hvj_mem : v j ∈ Vᗮ := by
          rw [v.orthogonal_spanIndices]; exact v.mem_spanIndices_of_mem (by simp [hj])
        rw [Submodule.starProjection_eq_self_iff.mpr hvj_mem,
          toEuclideanLin_apply_rightSingularBasis_of_posSemidef hC j, inner_smul_right,
          inner_self_eq_norm_sq_to_K, v.orthonormal.1 j]
        simp
      · have hvj_orth : v j ∈ Vᗮᗮ := by
          rw [Submodule.orthogonal_orthogonal]
          exact v.mem_spanIndices_of_mem (by simp [not_le.mp hj])
        rw [(Submodule.starProjection_apply_eq_zero_iff Vᗮ).mpr hvj_orth, map_zero, inner_zero_left,
          map_zero]
    simp_rw [hterm, Finset.sum_filter]
    exact Finset.sum_bij (fun j _ ↦ Fin.cast hN j)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.cast_injective hN h)
      (fun j _ ↦ ⟨Fin.cast hN.symm j, Finset.mem_univ _, by ext; rfl⟩)
      fun j _ ↦ by simp only [Fin.val_cast]
  have hg_term_le (i : n) :
      ((C i i).re / (C.trace).re) * RCLike.re ⟪g i, (luStep C i i).toEuclideanLin (g i)⟫_ℂ ≤
        RCLike.re ⟪Pperp (e i), C.toEuclideanLin (Pperp (e i))⟫_ℂ := by
    let a := RCLike.re ⟪P (e i), C.toEuclideanLin (P (e i))⟫_ℂ
    let b := RCLike.re ⟪Pperp (e i), C.toEuclideanLin (Pperp (e i))⟫_ℂ
    have ha_nn : 0 ≤ a := re_inner_toEuclideanLin_nonneg hC (P (e i))
    have hb_nn : 0 ≤ b := re_inner_toEuclideanLin_nonneg hC (Pperp (e i))
    have he_decomp : e i = P (e i) + Pperp (e i) := by
      rw [show Pperp (e i) = e i - P (e i) from V.starProjection_orthogonal_val (e i),
        add_sub_cancel]
    have hCii_inner : (C i i).re = RCLike.re ⟪e i, C.toEuclideanLin (e i)⟫_ℂ := by
      have hid : ⟪e i, C.toEuclideanLin (e i)⟫_ℂ = C i i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [e, Matrix.toLpLin_apply, dotProduct, EuclideanSpace.single, Pi.single_apply]
      rw [hid, RCLike.re_to_complex]
    have horth1 : ⟪P (e i), C.toEuclideanLin (Pperp (e i))⟫_ℂ = 0 :=
      inner_toEuclideanLin_span_orth hC k (V.starProjection_apply_mem (e i))
        (Vᗮ.starProjection_apply_mem (e i))
    have horth2 : ⟪Pperp (e i), C.toEuclideanLin (P (e i))⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hCsym, horth1, map_zero]
    have hCii_eq : (C i i).re = a + b := by
      rw [hCii_inner]
      conv_lhs => rw [he_decomp]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, horth1, horth2, add_zero,
        zero_add, map_add]
    have hσ_le_tr : C.toEuclideanLin.singularValues 0 / (C.trace).re ≤ 1 :=
      (div_le_one htr_pos).mpr (singularValues_zero_le_re_trace hC)
    by_cases hP : P (e i) = 0
    · have hPperp : Pperp (e i) = e i := by
        simp [Pperp, P, V.starProjection_orthogonal_val, hP]
      have hb_eq : b = (C i i).re := by simp [b, hPperp, hCii_inner]
      have hg_eq : g i = v idx₀ := by simp [g, hP]
      have hre_le : RCLike.re ⟪g i, (luStep C i i).toEuclideanLin (g i)⟫_ℂ ≤
          C.toEuclideanLin.singularValues 0 := by
        rw [re_inner_luStep_diag_eq hC i (g i), hg_eq]
        have hsub_nn : 0 ≤ (C i i).re⁻¹ *
            Complex.normSq ⟪v idx₀, C.toEuclideanLin (e i)⟫_ℂ :=
          mul_nonneg (inv_nonneg.mpr (re_diag_nonneg_of_posSemidef hC i))
            (Complex.normSq_nonneg _)
        have hvv : RCLike.re ⟪v idx₀, C.toEuclideanLin (v idx₀)⟫_ℂ =
            C.toEuclideanLin.singularValues 0 := by
          rw [toEuclideanLin_apply_rightSingularBasis_of_posSemidef hC idx₀, inner_smul_right,
            inner_self_eq_norm_sq_to_K, v.orthonormal.1 idx₀]
          simp [idx₀]
        linarith
      calc ((C i i).re / (C.trace).re) *
              RCLike.re ⟪g i, (luStep C i i).toEuclideanLin (g i)⟫_ℂ
          ≤ ((C i i).re / (C.trace).re) * C.toEuclideanLin.singularValues 0 :=
            mul_le_mul_of_nonneg_left hre_le
              (div_nonneg (re_diag_nonneg_of_posSemidef hC i) htr_pos.le)
        _ = (C.toEuclideanLin.singularValues 0 / (C.trace).re) * (C i i).re := by ring
        _ ≤ 1 * (C i i).re :=
            mul_le_mul_of_nonneg_right hσ_le_tr (re_diag_nonneg_of_posSemidef hC i)
        _ = b := by rw [one_mul, hb_eq]
    · by_cases hCii : (C i i).re = 0
      · rw [hCii, zero_div, zero_mul]
        exact hb_nn
      · have hCii_pos : 0 < (C i i).re :=
          lt_of_le_of_ne (re_diag_nonneg_of_posSemidef hC i) (Ne.symm hCii)
        have hP_pos : 0 < ‖P (e i)‖ := norm_pos_iff.mpr hP
        have hg_eq : g i = ((‖P (e i)‖⁻¹ : ℝ) : ℂ) • P (e i) := by
          dsimp only [g]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP]
          exact RCLike.real_smul_eq_coe_smul (K := ℂ) ‖P (e i)‖⁻¹ (P (e i))
        have him : (⟪P (e i), C.toEuclideanLin (P (e i))⟫_ℂ).im = 0 := by
          apply Complex.conj_eq_iff_im.mp
          simpa only [RCLike.star_def, inner_conj_symm] using hCsym (P (e i)) (P (e i))
        have hP_real : ⟪P (e i), C.toEuclideanLin (P (e i))⟫_ℂ = (a : ℂ) :=
          Complex.ext rfl him
        have hPei : ⟪P (e i), C.toEuclideanLin (e i)⟫_ℂ = (a : ℂ) := by
          calc ⟪P (e i), C.toEuclideanLin (e i)⟫_ℂ
              = ⟪P (e i), C.toEuclideanLin (P (e i) + Pperp (e i))⟫_ℂ := by rw [← he_decomp]
            _ = (a : ℂ) := by rw [map_add, inner_add_right, horth1, add_zero, hP_real]
        have hgei : ⟪g i, C.toEuclideanLin (e i)⟫_ℂ = ((‖P (e i)‖⁻¹ * a : ℝ) : ℂ) := by
          rw [hg_eq, inner_smul_left, hPei]
          push_cast
          simp
        have hgCg : RCLike.re ⟪g i, C.toEuclideanLin (g i)⟫_ℂ = a / ‖P (e i)‖ ^ 2 := by
          rw [hg_eq, map_smul, inner_smul_left, inner_smul_right, hP_real]
          simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, RCLike.re_to_complex,
            Complex.ofReal_re]
          field_simp [hP_pos.ne']
        have hlu_eq :
            RCLike.re ⟪g i, (luStep C i i).toEuclideanLin (g i)⟫_ℂ =
              (a / ‖P (e i)‖ ^ 2) * (b / (a + b)) := by
          rw [re_inner_luStep_diag_eq hC i (g i), hgCg, hgei, Complex.normSq_ofReal, hCii_eq]
          field_simp [hP_pos.ne', (hCii_eq ▸ hCii_pos).ne']
          ring
        have ha_bd : a / ‖P (e i)‖ ^ 2 ≤ C.toEuclideanLin.singularValues 0 := by
          rw [div_le_iff₀ (sq_pos_of_pos hP_pos)]
          exact re_inner_le_singularValues_zero_mul_norm_sq hC (P (e i))
        calc ((C i i).re / (C.trace).re) *
                RCLike.re ⟪g i, (luStep C i i).toEuclideanLin (g i)⟫_ℂ
            = ((a + b) / (C.trace).re) * ((a / ‖P (e i)‖ ^ 2) * (b / (a + b))) := by
              rw [hCii_eq, hlu_eq]
          _ = ((a / ‖P (e i)‖ ^ 2) / (C.trace).re) * b := by
              field_simp [htr_pos.ne', (hCii_eq ▸ hCii_pos).ne']
          _ ≤ (C.toEuclideanLin.singularValues 0 / (C.trace).re) * b := by
              gcongr
          _ ≤ 1 * b := mul_le_mul_of_nonneg_right hσ_le_tr hb_nn
          _ = b := one_mul b
  have hg_sum_le :
      ∑ i : n, ((C i i).re / (C.trace).re) *
          RCLike.re ⟪g i, (luStep C i i).toEuclideanLin (g i)⟫_ℂ ≤ tailTrace C k :=
    (Finset.sum_le_sum fun i _ ↦ hg_term_le i).trans_eq hparseval
  have htail_sum_le :
      ∑ j : TailIdx, ∑ i : n, ((C i i).re / (C.trace).re) *
          RCLike.re ⟪v j.1, (luStep C i i).toEuclideanLin (v j.1)⟫_ℂ ≤ tailTrace C k := by
    have hper (j : TailIdx) :
        ∑ i : n, ((C i i).re / (C.trace).re) *
            RCLike.re ⟪v j.1, (luStep C i i).toEuclideanLin (v j.1)⟫_ℂ ≤
          C.toEuclideanLin.singularValues j.1 := by
      have hrew :
          ∑ i : n, ((C i i).re / (C.trace).re) *
              RCLike.re ⟪v j.1, (luStep C i i).toEuclideanLin (v j.1)⟫_ℂ =
            RCLike.re ⟪v j.1, (∫ B, B ∂(rpcholStepPMF C).toMeasure).toEuclideanLin (v j.1)⟫_ℂ := by
        rw [integral_rpcholStepPMF hC h0]
        simp_rw [matrix_real_smul_eq, map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, inner_sum, inner_smul_right, map_sum, ← Complex.coe_algebraMap,
          RCLike.re_ofReal_mul]
      rw [hrew, integral_rpcholStepPMF_id hC]
      refine (re_inner_le_of_matrix_le (phiMap_le_self hC) (v j.1)).trans_eq ?_
      rw [toEuclideanLin_apply_rightSingularBasis_of_posSemidef hC j.1, inner_smul_right,
        inner_self_eq_norm_sq_to_K, v.orthonormal.1 j.1]
      simp
    calc ∑ j : TailIdx, ∑ i : n, ((C i i).re / (C.trace).re) *
            RCLike.re ⟪v j.1, (luStep C i i).toEuclideanLin (v j.1)⟫_ℂ
        ≤ ∑ j : TailIdx, C.toEuclideanLin.singularValues j.1 := Finset.sum_le_sum fun j _ ↦ hper j
      _ = tailTrace C k := by
          rw [tailTrace_def]
          have hsub :
              ∑ j : TailIdx, C.toEuclideanLin.singularValues j.1 =
                ∑ j ∈ Finset.univ.filter
                    (fun j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) ↦ k ≤ (j : ℕ)),
                  C.toEuclideanLin.singularValues j := by
            exact (Finset.sum_subtype
              (Finset.univ.filter
                (fun j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) ↦ k ≤ (j : ℕ)))
              (fun _ ↦ by simp)
              (fun j ↦ C.toEuclideanLin.singularValues j)).symm
          rw [hsub]
          refine Finset.sum_bij (fun j _ ↦ Fin.cast hN j) ?_
            (fun _ _ _ _ h ↦ Fin.cast_injective hN h) ?_ fun j _ ↦ by simp only [Fin.val_cast]
          · intro j hj
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] using hj
          · intro i hi
            refine ⟨Fin.cast hN.symm i, ?_, by ext; rfl⟩
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] using hi
  linarith [hstep1, hg_sum_le, htail_sum_le]

/-- **Lemma 2 (residual doubling bound)**: after `k` steps of
RPCholesky on a PSD matrix `A`, `𝔼[tr(A^{(k)})] ≤ 2^k · tailTrace A k`. -/
theorem integral_rpcholResidualPMF_trace_le {A : Matrix n n ℂ} (hA : A.PosSemidef) (k : ℕ) :
    ∫ R, (R.trace).re ∂(rpcholResidualPMF A k).toMeasure ≤ 2 ^ k * tailTrace A k := by
  induction k generalizing A with
  | zero =>
    rw [rpcholResidualPMF_zero, pow_zero, one_mul, tailTrace_zero_of_posSemidef hA]
    have hpure : ∫ R, (R.trace).re ∂(PMF.pure A).toMeasure = (A.trace).re := by
      rw [PMF.integral_eq_tsum (PMF.pure A) (fun R ↦ (R.trace).re)
          (integrable_of_finite_support_pmf (PMF.pure A)
            (by rw [PMF.support_pure]; exact Set.finite_singleton _) _),
        tsum_eq_single A (fun B hB ↦ by simp [PMF.pure_apply_of_ne A B hB])]
      simp
    exact hpure.le
  | succ k ih =>
    rw [integral_rpcholResidualPMF_succ_eq_step]
    by_cases h0 : A = 0
    · subst h0
      rw [integral_rpcholStepPMF_zero]
      simpa [tailTrace_zero_matrix] using ih Matrix.PosSemidef.zero
    · rw [integral_rpcholStepPMF hA h0]
      have hsum_le :
          ∑ i : n, ((A i i).re / (A.trace).re) *
              ∫ R, (R.trace).re ∂(rpcholResidualPMF (luStep A i i) k).toMeasure ≤
            ∑ i : n, ((A i i).re / (A.trace).re) * (2 ^ k * tailTrace (luStep A i i) k) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (ih (posSemidef_luStep_diag hA i))
          (div_nonneg (re_diag_nonneg_of_posSemidef hA i) (re_trace_nonneg_of_posSemidef hA))
      have hfactor :
          ∑ i : n, ((A i i).re / (A.trace).re) * (2 ^ k * tailTrace (luStep A i i) k) =
            2 ^ k * ∫ B, tailTrace B k ∂(rpcholStepPMF A).toMeasure := by
        rw [integral_rpcholStepPMF hA h0, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [smul_eq_mul]; ring
      have hone := one_step_tailTrace_le hA (k + 1)
      simp only [Nat.add_sub_cancel] at hone
      calc ∑ i : n, ((A i i).re / (A.trace).re) •
              ∫ R, (R.trace).re ∂(rpcholResidualPMF (luStep A i i) k).toMeasure
          ≤ 2 ^ k * ∫ B, tailTrace B k ∂(rpcholStepPMF A).toMeasure :=
            hsum_le.trans_eq hfactor
        _ ≤ 2 ^ k * (2 * tailTrace A (k + 1)) := mul_le_mul_of_nonneg_left hone (by positivity)
        _ = 2 ^ (k + 1) * tailTrace A (k + 1) := by ring

/-- **Lemma 2 (approximant doubling bound, trace form)**:
`𝔼[tr(A - Ahat^{(k)})] ≤ 2^k · tr(A - [[A]]_k)`. -/
theorem integral_rpcholApproxPMF_trace_sub_le {A : Matrix n n ℂ} (hA : A.PosSemidef) (k : ℕ) :
    ∫ Ahat, ((A - Ahat).trace).re ∂(rpcholApproxPMF A k).toMeasure ≤
      2 ^ k * ((A - A.truncatedSVD k).trace).re := by
  rw [integral_rpcholApproxPMF_trace_sub, re_trace_sub_truncatedSVD_of_posSemidef hA k]
  exact integral_rpcholResidualPMF_trace_le hA k

/-- **Lemma 2 (approximant doubling bound, nuclear norm form)**:
`𝔼[‖A - Ahat^{(k)}‖_1] ≤ 2^k · ‖A - [[A]]_k‖_1`. -/
theorem integral_rpcholApproxPMF_schattenNorm_one_sub_le {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (k : ℕ) :
    ∫ Ahat, (A - Ahat).schattenNorm 1 ∂(rpcholApproxPMF A k).toMeasure ≤
      2 ^ k * (A - A.truncatedSVD k).schattenNorm 1 := by
  have hLHS :
      ∫ Ahat, (A - Ahat).schattenNorm 1 ∂(rpcholApproxPMF A k).toMeasure =
        ∫ Ahat, ((A - Ahat).trace).re ∂(rpcholApproxPMF A k).toMeasure := by
    rw [PMF.integral_eq_tsum _ _
        (integrable_of_finite_support_pmf _ (finite_support_rpcholApproxPMF A k) _),
      PMF.integral_eq_tsum _ _
        (integrable_of_finite_support_pmf _ (finite_support_rpcholApproxPMF A k) _)]
    refine tsum_congr fun Ahat ↦ ?_
    by_cases hmem : Ahat ∈ (rpcholApproxPMF A k).support
    · rw [rpcholApproxPMF_def, PMF.mem_support_map_iff] at hmem
      obtain ⟨s, hs, rfl⟩ := hmem
      obtain ⟨hadd, _, hpsd⟩ := mem_support_rpcholStatePMF A k s hs
      have hsub : (A - s.1).PosSemidef := by
        rw [sub_eq_of_eq_add' hadd.symm]
        exact hpsd hA
      rw [re_trace_eq_schattenNorm_one_of_posSemidef hsub]
    · rw [((rpcholApproxPMF A k).apply_eq_zero_iff Ahat).mpr hmem, ENNReal.toReal_zero,
        zero_smul, zero_smul]
  rw [hLHS, ← re_trace_eq_schattenNorm_one_of_posSemidef
    (posSemidef_sub_truncatedSVD_of_posSemidef hA k)]
  exact integral_rpcholApproxPMF_trace_sub_le hA k

end Lemma2Doubling

/-! ### 2. Loewner concavity of `phiMap` and Jensen chains (Equations (12)–(13)) -/

section LoewnerConcavity

variable {n : Type*} [Fintype n]

/-- Real positive homogeneity (and unrestricted real scaling) of `phiMap`:
`phiMap (c • C) = c • phiMap C`. -/
theorem phiMap_smul_real (c : ℝ) (C : Matrix n n ℂ) :
    phiMap (c • C) = c • phiMap C := by
  by_cases hc : c = 0
  · subst hc; simp
  by_cases htr : C.trace = 0
  · have htr' : (c • C).trace = 0 := by rw [Matrix.trace_smul, htr, smul_zero]
    rw [phiMap_eq_zero_of_trace_eq_zero htr', phiMap_eq_zero_of_trace_eq_zero htr, smul_zero]
  · have htr' : (c • C).trace ≠ 0 := by
      rw [Matrix.trace_smul, Complex.real_smul]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) htr
    rw [phiMap_eq_sub htr', phiMap_eq_sub htr]
    ext r s
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.trace_smul, Complex.real_smul,
      smul_eq_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    field_simp [hc_c, htr]
    push_cast
    ring

/-- Nonnegative homogeneity of `phiMap`: for `c : NNReal`,
`phiMap ((c : ℝ) • C) = (c : ℝ) • phiMap C`. -/
theorem phiMap_smul_nonneg (c : NNReal) (C : Matrix n n ℂ) :
    phiMap ((c : ℝ) • C) = (c : ℝ) • phiMap C :=
  phiMap_smul_real c C

private lemma sum_sq_le_weighted_sum_sq {ι : Type*} (s : Finset ι) (w t f : ι → ℝ)
    (hw : ∀ a ∈ s, 0 < w a) (ht : ∀ a ∈ s, 0 < t a) :
    (∑ a ∈ s, w a * f a) ^ 2 ≤
      (∑ a ∈ s, w a * t a) * ∑ a ∈ s, (w a / t a) * f a ^ 2 := by
  have hid :
      ∑ a ∈ s, ∑ b ∈ s, (w a * w b / (t a * t b)) * (t b * f a - t a * f b) ^ 2 =
        2 * ((∑ a ∈ s, w a * t a) * (∑ b ∈ s, (w b / t b) * f b ^ 2) -
          (∑ a ∈ s, w a * f a) ^ 2) := by
    have hterm : ∀ a ∈ s, ∀ b ∈ s,
        (w a * w b / (t a * t b)) * (t b * f a - t a * f b) ^ 2 =
          ((w a / t a) * f a ^ 2) * (w b * t b) - 2 * (w a * f a) * (w b * f b) +
            (w a * t a) * ((w b / t b) * f b ^ 2) := by
      intro a ha b hb
      field_simp [(ht a ha).ne', (ht b hb).ne']
      ring
    calc ∑ a ∈ s, ∑ b ∈ s, (w a * w b / (t a * t b)) * (t b * f a - t a * f b) ^ 2
        = ∑ a ∈ s, ∑ b ∈ s, (((w a / t a) * f a ^ 2) * (w b * t b) -
            2 * (w a * f a) * (w b * f b) + (w a * t a) * ((w b / t b) * f b ^ 2)) :=
          Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hterm a ha b hb
      _ = 2 * ((∑ a ∈ s, w a * t a) * (∑ b ∈ s, (w b / t b) * f b ^ 2) -
            (∑ a ∈ s, w a * f a) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, ← Finset.mul_sum]
          ring
  have hnn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (w a * w b / (t a * t b)) * (t b * f a - t a * f b) ^ 2 :=
    Finset.sum_nonneg fun a ha ↦ Finset.sum_nonneg fun b hb ↦
      mul_nonneg (div_nonneg (mul_nonneg (hw a ha).le (hw b hb).le)
        (mul_nonneg (ht a ha).le (ht b hb).le)) (sq_nonneg _)
  linarith

/-- **Matrix Jensen inequality / Loewner concavity of `phiMap`** (`\cite[Lemma 5.3]{rpchol}`):
for nonnegative weights `w` and PSD matrices `C a`,
`∑ a ∈ s, w a • phiMap (C a) ≤ phiMap (∑ a ∈ s, w a • C a)`. -/
theorem sum_smul_phiMap_le_phiMap_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (C : ι → Matrix n n ℂ) (hC : ∀ a ∈ s, (C a).PosSemidef) :
    ∑ a ∈ s, w a • phiMap (C a) ≤ phiMap (∑ a ∈ s, w a • C a) := by
  classical
  let s' := s.filter (fun a ↦ 0 < w a ∧ C a ≠ 0)
  have hsub1 : ∑ a ∈ s, w a • phiMap (C a) = ∑ a ∈ s', w a • phiMap (C a) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot ↦ ?_
    simp only [s', Finset.mem_filter, not_and, not_not] at hnot
    by_cases hwa : 0 < w a
    · simp [hnot ha hwa]
    · simp [le_antisymm (not_lt.mp hwa) (hw a ha)]
  have hsub2 : ∑ a ∈ s, w a • C a = ∑ a ∈ s', w a • C a := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot ↦ ?_
    simp only [s', Finset.mem_filter, not_and, not_not] at hnot
    by_cases hwa : 0 < w a
    · simp [hnot ha hwa]
    · simp [le_antisymm (not_lt.mp hwa) (hw a ha)]
  rw [hsub1, hsub2]
  rcases s'.eq_empty_or_nonempty with hs' | hs'
  · simp [hs']
  let M : Matrix n n ℂ := ∑ a ∈ s', w a • C a
  have hC' (a : ι) (ha : a ∈ s') : (C a).PosSemidef := hC a (Finset.mem_filter.mp ha).1
  have hw' (a : ι) (ha : a ∈ s') : 0 < w a := (Finset.mem_filter.mp ha).2.1
  have hne' (a : ι) (ha : a ∈ s') : C a ≠ 0 := (Finset.mem_filter.mp ha).2.2
  let t (a : ι) : ℝ := ((C a).trace).re
  have ht_pos (a : ι) (ha : a ∈ s') : 0 < t a := re_trace_pos_of_posSemidef (hC' a ha) (hne' a ha)
  have htr_a (a : ι) (ha : a ∈ s') : (C a).trace = (t a : ℂ) :=
    (trace_eq_ofReal_re_of_isHermitian (hC' a ha).isHermitian).symm
  have htr_a_ne (a : ι) (ha : a ∈ s') : (C a).trace ≠ 0 :=
    (htr_a a ha).symm ▸ Complex.ofReal_ne_zero.mpr (ht_pos a ha).ne'
  have hM_psd : M.PosSemidef :=
    Matrix.posSemidef_sum s' fun a ha ↦ (hC' a ha).smul (hw' a ha).le
  let T : ℝ := (M.trace).re
  have hT_eq : T = ∑ a ∈ s', w a * t a := by
    simp [T, M, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.real_smul, t]
  have hT_pos : 0 < T := by
    rw [hT_eq]
    exact Finset.sum_pos (fun a ha ↦ mul_pos (hw' a ha) (ht_pos a ha)) hs'
  have hM_tr : M.trace = (T : ℂ) :=
    (trace_eq_ofReal_re_of_isHermitian hM_psd.isHermitian).symm
  have hM_tr_ne : M.trace ≠ 0 := hM_tr.symm ▸ Complex.ofReal_ne_zero.mpr hT_pos.ne'
  let D : Matrix n n ℂ :=
    (∑ a ∈ s', (w a / t a) • (C a * C a)) - T⁻¹ • (M * M)
  have hD_eq : phiMap M - ∑ a ∈ s', w a • phiMap (C a) = D := by
    rw [phiMap_eq_sub hM_tr_ne, hM_tr]
    have hsum_phi :
        ∑ a ∈ s', w a • phiMap (C a) =
          M - ∑ a ∈ s', (w a / t a) • (C a * C a) := by
      have hterm (a : ι) (ha : a ∈ s') :
          w a • phiMap (C a) = w a • C a - (w a / t a) • (C a * C a) := by
        rw [phiMap_eq_sub (htr_a_ne a ha), htr_a a ha, smul_sub,
          matrix_real_smul_eq (w a) ((t a : ℂ)⁻¹ • (C a * C a)), smul_smul,
          ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← div_eq_mul_inv,
          ← matrix_real_smul_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    rw [hsum_phi, sub_sub_sub_cancel_left]
    dsimp only [D]
    rw [← Complex.ofReal_inv, ← matrix_real_smul_eq T⁻¹ (M * M)]
  rw [Matrix.le_iff, hD_eq]
  have hD_herm : D.IsHermitian := by
    have h1 : (∑ a ∈ s', (w a / t a) • (C a * C a)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [matrix_real_smul_eq, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_mul, (hC' a ha).isHermitian.eq]
    have h2 : (T⁻¹ • (M * M)).IsHermitian := by
      rw [Matrix.IsHermitian, matrix_real_smul_eq, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.conjTranspose_mul, hM_psd.isHermitian.eq]
    exact h1.sub h2
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hD_herm, fun x ↦ ?_⟩
  have hXX (X : Matrix n n ℂ) (hX : X.IsHermitian) :
      star x ⬝ᵥ ((X * X) *ᵥ x) = ∑ k : n, ((Complex.normSq ((X *ᵥ x) k) : ℝ) : ℂ) := by
    have hst : star x ᵥ* X = star (X *ᵥ x) := by
      ext k
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, star_sum, star_mul', Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hX.apply i k, mul_comm]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hst]
    simp only [dotProduct, Pi.star_apply, Complex.normSq_eq_conj_mul_self, RCLike.star_def]
  have hMx (k : n) : (M *ᵥ x) k = ∑ a ∈ s', (w a : ℂ) * (C a *ᵥ x) k := by
    simp [M, Matrix.sum_mulVec, Matrix.smul_mulVec, Complex.real_smul]
  have hdot :
      star x ⬝ᵥ (D *ᵥ x) =
        ((∑ k : n, ((∑ a ∈ s', (w a / t a) * Complex.normSq ((C a *ᵥ x) k)) -
          T⁻¹ * Complex.normSq (∑ a ∈ s', (w a : ℂ) * (C a *ᵥ x) k)) : ℝ) : ℂ) := by
    simp only [D, Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec,
      Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, Complex.real_smul,
      hXX M hM_psd.isHermitian, hMx]
    have hCa :
        ∑ a ∈ s', ((w a / t a : ℝ) : ℂ) * (star x ⬝ᵥ ((C a * C a) *ᵥ x)) =
          ∑ a ∈ s', ((w a / t a : ℝ) : ℂ) *
            ∑ k : n, ((Complex.normSq ((C a *ᵥ x) k) : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun a ha ↦ by rw [hXX (C a) (hC' a ha).isHermitian]
    rw [hCa]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    push_cast
    rw [← Finset.sum_sub_distrib]
  rw [hdot, Complex.nonneg_iff]
  refine ⟨?_, (Complex.ofReal_im _).symm⟩
  rw [Complex.ofReal_re]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  let z : ι → ℂ := fun a ↦ (C a *ᵥ x) k
  have hre := sum_sq_le_weighted_sum_sq s' w t (fun a ↦ (z a).re) hw' ht_pos
  have him := sum_sq_le_weighted_sum_sq s' w t (fun a ↦ (z a).im) hw' ht_pos
  have hsum_re : (∑ a ∈ s', (w a : ℂ) * z a).re = ∑ a ∈ s', w a * (z a).re := by
    simp [Complex.re_sum]
  have hsum_im : (∑ a ∈ s', (w a : ℂ) * z a).im = ∑ a ∈ s', w a * (z a).im := by
    simp [Complex.im_sum]
  have hnsq_sum :
      Complex.normSq (∑ a ∈ s', (w a : ℂ) * z a) ≤
        T * ∑ a ∈ s', (w a / t a) * Complex.normSq (z a) := by
    rw [← hT_eq] at hre him
    rw [Complex.normSq_apply, ← sq, ← sq, hsum_re, hsum_im]
    calc (∑ a ∈ s', w a * (z a).re) ^ 2 + (∑ a ∈ s', w a * (z a).im) ^ 2
        ≤ T * (∑ a ∈ s', (w a / t a) * (z a).re ^ 2) +
            T * (∑ a ∈ s', (w a / t a) * (z a).im ^ 2) := add_le_add hre him
      _ = T * ∑ a ∈ s', (w a / t a) * ((z a).re ^ 2 + (z a).im ^ 2) := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = T * ∑ a ∈ s', (w a / t a) * Complex.normSq (z a) := by
          congr 1
          exact Finset.sum_congr rfl fun a _ ↦ by rw [Complex.normSq_apply, sq, sq]
  exact sub_nonneg.mpr (by rwa [inv_mul_le_iff₀ hT_pos])

private lemma integral_pmf_eq_sum_toFinset {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PMF α) (hp : p.support.Finite) (f : α → E) :
    ∫ a, f a ∂p.toMeasure = ∑ a ∈ hp.toFinset, (p a).toReal • f a := by
  rw [PMF.integral_eq_tsum _ f (integrable_of_finite_support_pmf p hp f),
    tsum_eq_sum (s := hp.toFinset) fun a ha ↦ by
      rw [(p.apply_eq_zero_iff a).mpr (by simpa using ha), ENNReal.toReal_zero, zero_smul]]

/-- **Jensen inequality for `phiMap` on finite-support `PMF`s**:
`∫ a, phiMap (C a) ∂p ≤ phiMap (∫ a, C a ∂p)`. -/
theorem integral_phiMap_le_phiMap_integral {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (hp : p.support.Finite) (C : α → Matrix n n ℂ)
    (hC : ∀ a ∈ p.support, (C a).PosSemidef) :
    ∫ a, phiMap (C a) ∂p.toMeasure ≤ phiMap (∫ a, C a ∂p.toMeasure) := by
  rw [integral_pmf_eq_sum_toFinset p hp (fun a ↦ phiMap (C a)), integral_pmf_eq_sum_toFinset p hp C]
  exact sum_smul_phiMap_le_phiMap_sum hp.toFinset (fun a ↦ (p a).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) C fun a ha ↦ hC a (hp.mem_toFinset.mp ha)

/-- **Superadditivity of `phiMap` on PSD matrices**:
`phiMap A + phiMap B ≤ phiMap (A + B)`. -/
theorem phiMap_superadditive {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    phiMap A + phiMap B ≤ phiMap (A + B) := by
  have hsum := sum_smul_phiMap_le_phiMap_sum (Finset.univ : Finset Bool) (fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) (fun b ↦ if b then A else B) fun b _ ↦ by cases b <;> assumption
  simpa [Fintype.sum_bool, add_comm] using hsum

/-- **Loewner monotonicity of `phiMap` on PSD matrices**: if `0 ≤ A ≤ B`, then
`phiMap A ≤ phiMap B`. -/
theorem phiMap_mono_posSemidef {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hAB : A ≤ B) :
    phiMap A ≤ phiMap B := by
  have hsub : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hsup := phiMap_superadditive hA hsub
  rw [add_sub_cancel] at hsup
  have hsplit : phiMap B - phiMap A =
      (phiMap B - (phiMap A + phiMap (B - A))) + phiMap (B - A) := by abel
  rw [Matrix.le_iff, hsplit]
  exact (Matrix.le_iff.mp hsup).add (phiMap_posSemidef hsub)

/-- Any finite-support `PMF` integral of PSD matrices is PSD. -/
theorem posSemidef_integral_pmf {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (hp : p.support.Finite) (C : α → Matrix n n ℂ)
    (hC : ∀ a ∈ p.support, (C a).PosSemidef) :
    (∫ a, C a ∂p.toMeasure).PosSemidef := by
  rw [integral_pmf_eq_sum_toFinset p hp C]
  exact Matrix.posSemidef_sum hp.toFinset fun a ha ↦
    (hC a (hp.mem_toFinset.mp ha)).smul ENNReal.toReal_nonneg

private lemma integral_pmf_le_of_forall_le {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (hp : p.support.Finite) (f g : α → Matrix n n ℂ)
    (hfg : ∀ a ∈ p.support, f a ≤ g a) :
    ∫ a, f a ∂p.toMeasure ≤ ∫ a, g a ∂p.toMeasure := by
  rw [integral_pmf_eq_sum_toFinset p hp f, integral_pmf_eq_sum_toFinset p hp g, Matrix.le_iff,
    ← Finset.sum_sub_distrib]
  refine Matrix.posSemidef_sum hp.toFinset fun a ha ↦ ?_
  rw [← smul_sub]
  exact (Matrix.le_iff.mp (hfg a (hp.mem_toFinset.mp ha))).smul ENNReal.toReal_nonneg

/-- **Equation (12)** (`\label{eq:jensen_chain}`, `paper.tex:463–471`): for any PSD matrix `A`
and `k : ℕ`, `𝔼[A^{(k)}] ≤ phiMap^[k] A` in the Loewner order. -/
theorem integral_rpcholResidualPMF_le_phiMap_iter {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (k : ℕ) :
    ∫ R, R ∂(rpcholResidualPMF A k).toMeasure ≤ phiMap^[k] A := by
  induction k with
  | zero =>
    rw [rpcholResidualPMF_zero, Function.iterate_zero_apply]
    have hpure : ∫ R, R ∂(PMF.pure A).toMeasure = A := by
      rw [PMF.integral_eq_tsum (PMF.pure A) (fun R ↦ R)
          (integrable_of_finite_support_pmf (PMF.pure A)
            (by rw [PMF.support_pure]; exact Set.finite_singleton _) _),
        tsum_eq_single A (fun B hB ↦ by simp [PMF.pure_apply_of_ne A B hB])]
      simp
    exact hpure.le
  | succ k ih =>
    rw [integral_rpcholResidualPMF_succ_eq_bind]
    have hstep_eq :
        ∫ R, (∫ B, B ∂(rpcholStepPMF R).toMeasure) ∂(rpcholResidualPMF A k).toMeasure =
          ∫ R, phiMap R ∂(rpcholResidualPMF A k).toMeasure := by
      rw [integral_pmf_eq_sum_toFinset _ (finite_support_rpcholResidualPMF A k),
        integral_pmf_eq_sum_toFinset _ (finite_support_rpcholResidualPMF A k)]
      refine Finset.sum_congr rfl fun R hR ↦ ?_
      have hR_psd := posSemidef_of_mem_support_rpcholResidualPMF hA k
        ((finite_support_rpcholResidualPMF A k).mem_toFinset.mp hR)
      rw [integral_rpcholStepPMF_id hR_psd]
    have hjen := integral_phiMap_le_phiMap_integral (rpcholResidualPMF A k)
      (finite_support_rpcholResidualPMF A k) id
      fun R hR ↦ posSemidef_of_mem_support_rpcholResidualPMF hA k hR
    have hint_psd : (∫ R, R ∂(rpcholResidualPMF A k).toMeasure).PosSemidef :=
      posSemidef_integral_pmf (rpcholResidualPMF A k) (finite_support_rpcholResidualPMF A k) id
        fun R hR ↦ posSemidef_of_mem_support_rpcholResidualPMF hA k hR
    have hmono := phiMap_mono_posSemidef hint_psd ih
    rw [Function.iterate_succ_apply']
    exact hstep_eq.le.trans (hjen.trans hmono)

/-- **Equation (13)** (`\label{eq:jensen_chain_rplu}`, `paper.tex:475–483`): for any matrix
`A : Matrix m n ℂ` and `k : ℕ`, `𝔼[A^{(k)*} A^{(k)}] ≤ 2^k • phiMap^[k] (Aᴴ * A)`. -/
theorem integral_rpluResidualPMF_gram_le_two_pow_phiMap_iter {m : Type*} [Fintype m]
    (A : Matrix m n ℂ) (k : ℕ) :
    ∫ R, Rᴴ * R ∂(rpluResidualPMF A k).toMeasure ≤ (2 ^ k : ℝ) • phiMap^[k] (Aᴴ * A) := by
  induction k with
  | zero =>
    rw [rpluResidualPMF_zero, pow_zero, one_smul, Function.iterate_zero_apply]
    have hpure : ∫ R, Rᴴ * R ∂(PMF.pure A).toMeasure = Aᴴ * A := by
      rw [PMF.integral_eq_tsum (PMF.pure A) (fun R ↦ Rᴴ * R)
          (integrable_of_finite_support_pmf (PMF.pure A)
            (by rw [PMF.support_pure]; exact Set.finite_singleton _) _),
        tsum_eq_single A (fun B hB ↦ by simp [PMF.pure_apply_of_ne A B hB])]
      simp
    exact hpure.le
  | succ k ih =>
    rw [integral_rpluResidualPMF_succ_eq_bind]
    have h1 :
        ∫ R, (∫ B, Bᴴ * B ∂(rpluStepPMF R).toMeasure) ∂(rpluResidualPMF A k).toMeasure ≤
          ∫ R, (2 : ℝ) • phiMap (Rᴴ * R) ∂(rpluResidualPMF A k).toMeasure :=
      integral_pmf_le_of_forall_le (rpluResidualPMF A k) (finite_support_rpluResidualPMF A k)
        _ _ fun R _ ↦ integral_rpluStepPMF_gram_le_two_phiMap R
    have h2 :
        ∫ R, (2 : ℝ) • phiMap (Rᴴ * R) ∂(rpluResidualPMF A k).toMeasure =
          (2 : ℝ) • ∫ R, phiMap (Rᴴ * R) ∂(rpluResidualPMF A k).toMeasure :=
      MeasureTheory.integral_smul (2 : ℝ) (fun R ↦ phiMap (Rᴴ * R))
    have hjen :
        ∫ R, phiMap (Rᴴ * R) ∂(rpluResidualPMF A k).toMeasure ≤
          phiMap (∫ R, Rᴴ * R ∂(rpluResidualPMF A k).toMeasure) :=
      integral_phiMap_le_phiMap_integral (rpluResidualPMF A k) (finite_support_rpluResidualPMF A k)
        (fun R ↦ Rᴴ * R) fun R _ ↦ Matrix.posSemidef_conjTranspose_mul_self R
    have hint_psd : (∫ R, Rᴴ * R ∂(rpluResidualPMF A k).toMeasure).PosSemidef :=
      posSemidef_integral_pmf (rpluResidualPMF A k) (finite_support_rpluResidualPMF A k)
        (fun R ↦ Rᴴ * R) fun R _ ↦ Matrix.posSemidef_conjTranspose_mul_self R
    have hmono := phiMap_mono_posSemidef hint_psd ih
    have hscaled :
        (2 : ℝ) • ∫ R, phiMap (Rᴴ * R) ∂(rpluResidualPMF A k).toMeasure ≤
          (2 : ℝ) • phiMap ((2 ^ k : ℝ) • phiMap^[k] (Aᴴ * A)) :=
      smul_le_smul_of_nonneg_left (hjen.trans hmono) (by norm_num)
    have hrew :
        (2 : ℝ) • phiMap ((2 ^ k : ℝ) • phiMap^[k] (Aᴴ * A)) =
          (2 ^ (k + 1) : ℝ) • phiMap^[k + 1] (Aᴴ * A) := by
      rw [phiMap_smul_real, smul_smul, pow_succ', Function.iterate_succ_apply']
    exact h1.trans ((h2 ▸ hscaled).trans_eq hrew)

end LoewnerConcavity

/-! ### 3. Theorem 3: Oversampled RPCholesky bound and rank-`≤ k` recovery -/

section Theorem3Oversampled

variable {n : Type*} [Fintype n]

/-- Every residual matrix `R` in the support of `rpcholResidualPMF A k` has rank at most
`A.rank - k` and trace at most `(A.trace).re`. -/
theorem rpcholResidualPMF_trace_le_self {A : Matrix n n ℂ} (hA : A.PosSemidef) (k : ℕ)
    {R : Matrix n n ℂ} (hR : R ∈ (rpcholResidualPMF A k).support) :
    R.rank ≤ A.rank - k ∧ (R.trace).re ≤ (A.trace).re := by
  induction k generalizing R with
  | zero =>
    rw [rpcholResidualPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hR
    subst hR
    simp
  | succ k ih =>
    rw [rpcholResidualPMF_succ_eq_bind, PMF.mem_support_bind_iff] at hR
    obtain ⟨B, hB, hBR⟩ := hR
    have hB_psd := posSemidef_of_mem_support_rpcholResidualPMF hA k hB
    obtain ⟨hB_rank, hB_tr⟩ := ih hB
    by_cases hB0 : B = 0
    · subst hB0
      rw [rpcholStepPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hBR
      subst hBR
      simpa using hB_tr
    · rw [rpcholStepPMF_of_posSemidef_ne_zero hB_psd hB0, PMF.mem_support_map_iff] at hBR
      obtain ⟨i, hi, rfl⟩ := hBR
      have hBii : B i i ≠ 0 := (mem_support_rpcholPivotPMF_iff B hB_psd hB0 i).mp hi
      have hrank : (luStep B i i).rank ≤ A.rank - (k + 1) :=
        (rank_luStep_le_sub_one hBii).trans (by omega)
      have htr : ((luStep B i i).trace).re ≤ (A.trace).re :=
        (re_trace_le_of_matrix_le (luStep_diag_le_self hB_psd i)).trans hB_tr
      exact ⟨hrank, htr⟩

/-- **Exact rank-`≤ k` recovery**: if `A` is PSD and `A.rank ≤ k`, then
`𝔼[tr(A - Ahat^{(k)})] = 0`. -/
theorem integral_rpcholApproxPMF_trace_sub_eq_zero_of_rank_le {A : Matrix n n ℂ}
    (hA : A.PosSemidef) {k : ℕ} (hrank : A.rank ≤ k) :
    ∫ Ahat, ((A - Ahat).trace).re ∂(rpcholApproxPMF A k).toMeasure = 0 := by
  rw [integral_rpcholApproxPMF_trace_sub,
    integral_pmf_eq_sum_toFinset _ (finite_support_rpcholResidualPMF A k)]
  refine Finset.sum_eq_zero fun R hR ↦ ?_
  have hR_supp := (finite_support_rpcholResidualPMF A k).mem_toFinset.mp hR
  have hR_rank := (rpcholResidualPMF_trace_le_self hA k hR_supp).1
  have hR_zero : R = 0 := by
    obtain ⟨L, R', hLR⟩ := (Matrix.rank_le_iff_exists_eq_mul R 0).mp (by omega)
    ext i j; simp [hLR]
  simp [hR_zero]

private lemma diagPhiStep_le_self_of_nonneg {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) (i : ι) : diagPhiStep d i ≤ d i := by
  rw [diagPhiStep_apply]
  split_ifs with hsum
  · exact hd i
  · have hsum_pos : 0 < ∑ j, d j :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hd j) (Ne.symm hsum)
    linarith [div_nonneg (sq_nonneg (d i)) hsum_pos.le]

private lemma diagPhiStep_pos_of_two_pos {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (h1 : 0 < d i₁) (h2 : 0 < d i₂)
    {i : ι} (hi : 0 < d i) : 0 < diagPhiStep d i := by
  have hex : ∃ j : ι, j ≠ i ∧ 0 < d j := by
    by_cases h : i = i₁
    · exact ⟨i₂, fun h' ↦ hne (h' ▸ h).symm, h2⟩
    · exact ⟨i₁, fun h' ↦ h h'.symm, h1⟩
  obtain ⟨j, hji, hj⟩ := hex
  have hlt : d i < ∑ l, d l :=
    Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j) hj fun l _ _ ↦ hd l
  have hsum_pos : 0 < ∑ l, d l := hi.trans hlt
  rw [diagPhiStep_apply_of_sum_ne_zero hsum_pos.ne', sub_pos, div_lt_iff₀ hsum_pos]
  nlinarith

private lemma diagPhiStep_iter_pos_of_two_pos {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (h1 : 0 < d i₁) (h2 : 0 < d i₂)
    (k : ℕ) : (0 < diagPhiStep^[k] d i₁ ∧ 0 < diagPhiStep^[k] d i₂) ∧
      ∀ i, 0 < d i → 0 < diagPhiStep^[k] d i := by
  induction k with
  | zero => exact ⟨⟨h1, h2⟩, fun _ hi ↦ hi⟩
  | succ k ih =>
    rcases ih with ⟨⟨hk1, hk2⟩, ihall⟩
    have hnn := diagPhiStep_iter_nonneg hd k
    refine ⟨⟨?_, ?_⟩, fun i hi ↦ ?_⟩
    · rw [Function.iterate_succ_apply']
      exact diagPhiStep_pos_of_two_pos hnn hne hk1 hk2 hk1
    · rw [Function.iterate_succ_apply']
      exact diagPhiStep_pos_of_two_pos hnn hne hk1 hk2 hk2
    · rw [Function.iterate_succ_apply']
      exact diagPhiStep_pos_of_two_pos hnn hne hk1 hk2 (ihall i hi)

private lemma diagPhiStep_equiv_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (d : ι₂ → ℝ) (k : ℕ) (i : ι₁) :
    diagPhiStep^[k] (d ∘ e) i = diagPhiStep^[k] d (e i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have hfun : diagPhiStep^[k] (d ∘ e) = (diagPhiStep^[k] d) ∘ e := funext ih
    have hsum : ∑ j : ι₁, diagPhiStep^[k] (d ∘ e) j = ∑ j : ι₂, diagPhiStep^[k] d j := by
      rw [hfun]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', diagPhiStep_apply,
      diagPhiStep_apply, hsum, ih]

private lemma lyapunov_step_ge_one {r : ℝ} (hr : 1 ≤ r) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y')
    (hstep : y' ≤ y - y ^ 2 / (r * (y + 1))) :
    1 ≤ r * ((Real.log y - 1 / y) - (Real.log y' - 1 / y')) := by
  let δ : ℝ := y ^ 2 / (r * (y + 1))
  let y_s : ℝ := y - δ
  have hden_pos : 0 < r * (y + 1) := mul_pos (by linarith) (by linarith)
  have hδ_pos : 0 < δ := div_pos (sq_pos_of_pos hy) hden_pos
  have hδ_lt : δ < y := by
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have hys_pos : 0 < y_s := sub_pos.mpr hδ_lt
  have hg_mono : Real.log y' - 1 / y' ≤ Real.log y_s - 1 / y_s :=
    sub_le_sub (Real.log_le_log hy' hstep) (one_div_le_one_div_of_le hy' hstep)
  have hlog : δ / y ≤ Real.log y - Real.log y_s := by
    have hle := Real.log_le_sub_one_of_pos (div_pos hys_pos hy)
    rw [Real.log_div hys_pos.ne' hy.ne'] at hle
    have heq : 1 - y_s / y = δ / y := by
      dsimp only [y_s]
      field_simp [hy.ne']
      ring
    linarith
  have hrec : 1 / y_s - 1 / y = δ / (y * y_s) := by
    dsimp only [y_s]
    field_simp [hy.ne', hys_pos.ne']
    ring
  have hdiff_ge :
      (δ / y) * (1 + 1 / y_s) ≤ (Real.log y - 1 / y) - (Real.log y_s - 1 / y_s) := by
    have heq : (δ / y) * (1 + 1 / y_s) = δ / y + δ / (y * y_s) := by
      field_simp [hy.ne', hys_pos.ne']
    linarith
  have hprod : 1 / r ≤ (δ / y) * (1 + 1 / y_s) := by
    have hcomb : (δ / y) * (1 + 1 / y_s) =
        (1 / r) * ((y * (y_s + 1)) / ((y + 1) * y_s)) := by
      dsimp only [δ]
      field_simp [(by linarith : r ≠ 0), hy.ne', (by linarith : y + 1 ≠ 0), hys_pos.ne']
    have hge1 : 1 ≤ (y * (y_s + 1)) / ((y + 1) * y_s) := by
      rw [one_le_div (mul_pos (by linarith) hys_pos)]
      dsimp only [y_s]
      linarith
    rw [hcomb]
    calc 1 / r = (1 / r) * 1 := (mul_one _).symm
      _ ≤ (1 / r) * ((y * (y_s + 1)) / ((y + 1) * y_s)) :=
          mul_le_mul_of_nonneg_left hge1 (div_nonneg zero_le_one (by linarith))
  have hr_ge : 1 ≤ r * ((Real.log y - 1 / y) - (Real.log y_s - 1 / y_s)) := by
    calc 1 = r * (1 / r) := by field_simp [(by linarith : r ≠ 0)]
      _ ≤ r * ((Real.log y - 1 / y) - (Real.log y_s - 1 / y_s)) :=
          mul_le_mul_of_nonneg_left (hprod.trans hdiff_ge) (by linarith)
  exact hr_ge.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hg_mono _) (by linarith))

/-- **Theorem 3 dynamical bound**: for a PSD matrix `A` with `0 < tailTrace A r` and `ε > 0`,
`((phiMap^[k] A).trace).re ≤ (1 + ε) * tailTrace A r` whenever
`k ≥ r / ε + r * Real.log (1 / (ε * (tailTrace A r / (A.trace).re)))`. -/
theorem trace_phiMap_iter_le [DecidableEq n] {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {r k : ℕ} {ε : ℝ} (hε : 0 < ε) (hτ : 0 < tailTrace A r)
    (hk : (r : ℝ) / ε + (r : ℝ) * Real.log (1 / (ε * (tailTrace A r / (A.trace).re))) ≤ k) :
    ((phiMap^[k] A).trace).re ≤ (1 + ε) * tailTrace A r := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · have htr_le : ∀ j : ℕ, ((phiMap^[j] A).trace).re ≤ (A.trace).re := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact (re_trace_le_of_matrix_le (phiMap_le_self (phiMap_iter_posSemidef hA j))).trans ih
    rw [tailTrace_zero_of_posSemidef hA] at hτ ⊢
    nlinarith [htr_le k]
  have hrN : r < Fintype.card n := by
    by_contra hle
    have h0 := tailTrace_eq_zero_of_card_le A (not_lt.mp hle)
    linarith
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let d₀ : Fin (Fintype.card n) → ℝ := fun j ↦ A.toEuclideanLin.singularValues j
  have hd₀_nn (j : Fin (Fintype.card n)) : 0 ≤ d₀ j := A.toEuclideanLin.singularValues_nonneg j
  have hd₀_eq : d₀ = hA.isHermitian.eigenvalues ∘ e := by
    ext j
    simp only [Function.comp_def, d₀, e, hA.isHermitian.eigenvalues_apply_equivOfCardEq,
      Matrix.singularValues_toEuclideanLin_of_posSemidef hA j]
  let d : ℕ → Fin (Fintype.card n) → ℝ := fun j ↦ diagPhiStep^[j] d₀
  have htr_eq (j : ℕ) : ((phiMap^[j] A).trace).re = ∑ l : Fin (Fintype.card n), d j l := by
    rw [trace_phiMap_iter_eq hA j, ← Fintype.sum_equiv e _ _ fun l ↦ by
      rw [← diagPhiStep_equiv_apply e hA.isHermitian.eigenvalues j l, ← hd₀_eq]]
  let I_top : Finset (Fin (Fintype.card n)) := Finset.univ.filter (fun l ↦ (l : ℕ) < r)
  let I_tail : Finset (Fin (Fintype.card n)) := Finset.univ.filter (fun l ↦ r ≤ (l : ℕ))
  let S₁ : ℕ → ℝ := fun j ↦ ∑ l ∈ I_top, d j l
  let S₂ : ℕ → ℝ := fun j ↦ ∑ l ∈ I_tail, d j l
  let τ : ℝ := tailTrace A r
  have hτ_eq : τ = S₂ 0 := by simp [τ, S₂, I_tail, d, tailTrace_def, d₀]
  have hS₁_card : I_top.card = r := by
    rw [Fin.card_filter_val_lt, min_eq_right hrN.le]
  let idx₀ : Fin (Fintype.card n) := ⟨0, lt_of_le_of_lt (Nat.zero_le r) hrN⟩
  let idx_r : Fin (Fintype.card n) := ⟨r, hrN⟩
  have hne_0r : idx₀ ≠ idx_r := by
    intro h
    have hv := congrArg Fin.val h
    simp only [idx₀, idx_r] at hv
    omega
  have hdr_pos : 0 < d₀ idx_r := by
    by_contra hle
    have hr0 : d₀ idx_r = 0 := le_antisymm (not_lt.mp hle) (hd₀_nn idx_r)
    have hall0 : ∀ l ∈ I_tail, d₀ l = 0 := fun l hl ↦ by
      have hl_ge : (idx_r : ℕ) ≤ (l : ℕ) := (Finset.mem_filter.mp hl).2
      have hanti := A.toEuclideanLin.singularValues_antitone hl_ge
      exact le_antisymm (hanti.trans_eq hr0) (hd₀_nn l)
    have hτ0 : τ = 0 := by
      rw [hτ_eq]
      exact Finset.sum_eq_zero hall0
    linarith
  have hd0_pos : 0 < d₀ idx₀ :=
    hdr_pos.trans_le (A.toEuclideanLin.singularValues_antitone (Nat.zero_le r))
  have hd_pos (j : ℕ) : 0 < d j idx₀ ∧ 0 < d j idx_r :=
    (diagPhiStep_iter_pos_of_two_pos hd₀_nn hne_0r hd0_pos hdr_pos j).1
  have hS₁_pos (j : ℕ) : 0 < S₁ j := by
    have hmem : idx₀ ∈ I_top := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩
    exact lt_of_lt_of_le (hd_pos j).1 (Finset.single_le_sum (fun l _ ↦
      diagPhiStep_iter_nonneg hd₀_nn j l) hmem)
  have hS₂_pos (j : ℕ) : 0 < S₂ j := by
    have hmem : idx_r ∈ I_tail := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    exact lt_of_lt_of_le (hd_pos j).2 (Finset.single_le_sum (fun l _ ↦
      diagPhiStep_iter_nonneg hd₀_nn j l) hmem)
  have hT_split (j : ℕ) : ((phiMap^[j] A).trace).re = S₁ j + S₂ j := by
    rw [htr_eq j]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (Fintype.card n)))
      (fun l ↦ (l : ℕ) < r) (d j)
    simpa only [not_lt, I_top, I_tail] using hpart.symm
  have hd_decr (j : ℕ) (l : Fin (Fintype.card n)) : d (j + 1) l ≤ d j l := by
    dsimp only [d]
    rw [Function.iterate_succ_apply']
    exact diagPhiStep_le_self_of_nonneg (diagPhiStep_iter_nonneg hd₀_nn j) l
  have hS₁_decr (j : ℕ) : S₁ (j + 1) ≤ S₁ j := Finset.sum_le_sum fun l _ ↦ hd_decr j l
  have hS₂_decr (j : ℕ) : S₂ (j + 1) ≤ S₂ j := Finset.sum_le_sum fun l _ ↦ hd_decr j l
  have hS₂_le_τ (j : ℕ) : S₂ j ≤ τ := by
    rw [hτ_eq]
    exact antitone_nat_of_succ_le hS₂_decr (Nat.zero_le j)
  let y : ℕ → ℝ := fun j ↦ S₁ j / τ
  have hy_pos (j : ℕ) : 0 < y j := div_pos (hS₁_pos j) hτ
  have hy_decr (j : ℕ) : y (j + 1) ≤ y j :=
    div_le_div_of_nonneg_right (hS₁_decr j) hτ.le
  have hy_mono : Antitone y := antitone_nat_of_succ_le hy_decr
  have hT_pos (j : ℕ) : 0 < ((phiMap^[j] A).trace).re := by
    rw [hT_split j]; exact add_pos (hS₁_pos j) (hS₂_pos j)
  have hy_step (j : ℕ) : y (j + 1) ≤ y j - y j ^ 2 / ((r : ℝ) * (y j + 1)) := by
    have hTj_eq : ∑ l, d j l = ((phiMap^[j] A).trace).re := (htr_eq j).symm
    have hdiff : S₁ j - S₁ (j + 1) = (∑ l ∈ I_top, d j l ^ 2) / ((phiMap^[j] A).trace).re := by
      have hterm (l : Fin (Fintype.card n)) :
          d j l - d (j + 1) l = d j l ^ 2 / ((phiMap^[j] A).trace).re := by
        dsimp only [d]
        rw [Function.iterate_succ_apply',
          diagPhiStep_apply_of_sum_ne_zero (hTj_eq ▸ (hT_pos j).ne'), hTj_eq]
        ring
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_div]
    have hcs : S₁ j ^ 2 ≤ (r : ℝ) * ∑ l ∈ I_top, d j l ^ 2 := by
      simpa only [hS₁_card] using sq_sum_le_card_mul_sum_sq (s := I_top) (f := d j)
    have hT_le : ((phiMap^[j] A).trace).re ≤ (y j + 1) * τ := by
      rw [hT_split j]
      have hy_eq : S₁ j = y j * τ := (div_mul_cancel₀ (S₁ j) hτ.ne').symm
      linarith [hS₂_le_τ j]
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have hstep1 : S₁ j ^ 2 / ((r : ℝ) * ((phiMap^[j] A).trace).re) ≤ S₁ j - S₁ (j + 1) := by
      rw [hdiff, div_le_div_iff₀ (mul_pos hr_pos (hT_pos j)) (hT_pos j)]
      calc S₁ j ^ 2 * ((phiMap^[j] A).trace).re
          ≤ ((r : ℝ) * ∑ l ∈ I_top, d j l ^ 2) * ((phiMap^[j] A).trace).re :=
            mul_le_mul_of_nonneg_right hcs (hT_pos j).le
        _ = (∑ l ∈ I_top, d j l ^ 2) * ((r : ℝ) * ((phiMap^[j] A).trace).re) := by ring
    have hstep2 : S₁ j ^ 2 / ((r : ℝ) * ((y j + 1) * τ)) ≤
        S₁ j ^ 2 / ((r : ℝ) * ((phiMap^[j] A).trace).re) := by
      gcongr
      exact mul_pos hr_pos (hT_pos j)
    have hS1_step : S₁ (j + 1) ≤ S₁ j - S₁ j ^ 2 / ((r : ℝ) * ((y j + 1) * τ)) := by
      linarith [hstep2.trans hstep1]
    have hy_step_eq : (S₁ j - S₁ j ^ 2 / ((r : ℝ) * ((y j + 1) * τ))) / τ =
        y j - y j ^ 2 / ((r : ℝ) * (y j + 1)) := by
      have hden : (y j + 1) * τ = S₁ j + τ := by
        dsimp only [y]; rw [add_mul, one_mul, div_mul_cancel₀ _ hτ.ne']
      have hden' : y j + 1 = (S₁ j + τ) / τ := by
        dsimp only [y]; rw [add_div, div_self hτ.ne']
      have hSτ_pos : 0 < S₁ j + τ := add_pos (hS₁_pos j) hτ
      rw [hden, hden']
      dsimp only [y]
      rw [sub_div]
      congr 1
      rw [eq_div_iff (mul_ne_zero hr_pos.ne' (div_ne_zero hSτ_pos.ne' hτ.ne'))]
      calc (S₁ j ^ 2 / ((r : ℝ) * (S₁ j + τ))) / τ * ((r : ℝ) * ((S₁ j + τ) / τ))
          = (S₁ j ^ 2 / ((r : ℝ) * (S₁ j + τ))) * ((r : ℝ) * (S₁ j + τ)) / τ ^ 2 := by ring
        _ = S₁ j ^ 2 / τ ^ 2 := by
            rw [div_mul_cancel₀ _ (mul_ne_zero hr_pos.ne' hSτ_pos.ne')]
        _ = (S₁ j / τ) ^ 2 := (div_pow _ _ _).symm
    exact (div_le_div_of_nonneg_right hS1_step hτ.le).trans_eq hy_step_eq
  have hyk_le : y k ≤ ε := by
    by_contra hlt
    have hε_lt : ε < y k := not_le.mp hlt
    let L : ℕ → ℝ := fun j ↦ (r : ℝ) * (Real.log (y j) - 1 / y j)
    have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hL_step (j : ℕ) : L (j + 1) ≤ L j - 1 := by
      have h1 := lyapunov_step_ge_one hr_ge (hy_pos j) (hy_pos (j + 1)) (hy_step j)
      dsimp only [L]
      linarith
    have hL_tele : (k : ℝ) ≤ L 0 - L k := by
      have hsum : ∑ j ∈ Finset.range k, (1 : ℝ) ≤ ∑ j ∈ Finset.range k, (L j - L (j + 1)) :=
        Finset.sum_le_sum fun j _ ↦ by linarith [hL_step j]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Finset.sum_range_sub' L k] at hsum
      exact hsum
    have hy0_lt : y 0 < 1 / (τ / (A.trace).re) := by
      have hT0 : (A.trace).re = S₁ 0 + τ := by
        simpa [hτ_eq] using hT_split 0
      dsimp only [y]
      rw [one_div_div, hT0]
      have hdiv : S₁ 0 / τ < (S₁ 0 + τ) / τ := div_lt_div_of_pos_right (by linarith) hτ
      exact hdiv
    have hη_pos : 0 < τ / (A.trace).re := div_pos hτ (by simpa using hT_pos 0)
    have hratio : y 0 / y k < 1 / (ε * (τ / (A.trace).re)) := by
      have hy0_pos : 0 < y 0 := hy_pos 0
      have h1 : y 0 / y k < y 0 / ε := div_lt_div_of_pos_left hy0_pos hε hε_lt
      have h2 : y 0 / ε < (1 / (τ / (A.trace).re)) / ε := div_lt_div_of_pos_right hy0_lt hε
      calc y 0 / y k < y 0 / ε := h1
        _ < (1 / (τ / (A.trace).re)) / ε := h2
        _ = 1 / (ε * (τ / (A.trace).re)) := by ring
    have hlog_lt : Real.log (y 0) - Real.log (y k) <
        Real.log (1 / (ε * (τ / (A.trace).re))) := by
      rw [← Real.log_div (hy_pos 0).ne' (hy_pos k).ne']
      exact Real.log_lt_log (div_pos (hy_pos 0) (hy_pos k)) hratio
    have hinv_lt : 1 / y k - 1 / y 0 < 1 / ε := by
      have h1 : 1 / y k < 1 / ε := one_div_lt_one_div_of_lt hε hε_lt
      have h2 : 0 < 1 / y 0 := one_div_pos.mpr (hy_pos 0)
      linarith
    have hL_lt : L 0 - L k < (r : ℝ) / ε +
        (r : ℝ) * Real.log (1 / (ε * (τ / (A.trace).re))) := by
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
      have heq : L 0 - L k = (r : ℝ) * ((Real.log (y 0) - Real.log (y k)) +
          (1 / y k - 1 / y 0)) := by
        dsimp only [L]; ring
      rw [heq]
      have hsum_lt : (Real.log (y 0) - Real.log (y k)) + (1 / y k - 1 / y 0) <
          1 / ε + Real.log (1 / (ε * (τ / (A.trace).re))) := by linarith
      calc (r : ℝ) * ((Real.log (y 0) - Real.log (y k)) + (1 / y k - 1 / y 0))
          < (r : ℝ) * (1 / ε + Real.log (1 / (ε * (τ / (A.trace).re)))) :=
            mul_lt_mul_of_pos_left hsum_lt hr_pos
        _ = (r : ℝ) / ε + (r : ℝ) * Real.log (1 / (ε * (τ / (A.trace).re))) := by ring
    linarith [hL_tele, hL_lt]
  have hSk_le : S₁ k ≤ ε * τ := by
    have heq : S₁ k = y k * τ := (div_mul_cancel₀ (S₁ k) hτ.ne').symm
    rw [heq]
    exact mul_le_mul_of_nonneg_right hyk_le hτ.le
  rw [hT_split k]
  linarith [hS₂_le_τ k]

/-- **Theorem 3** (`\label{theorem:rpchol_bound}`, `paper.tex:308–322`, trace form): for any PSD
matrix `A`, rank cutoff `r`, and `ε > 0` with `0 < ((A - A.truncatedSVD r).trace).re`,
`𝔼[tr(A - Ahat^{(k)})] ≤ (1 + ε) * tr(A - [[A]]_r)` whenever
`k ≥ r / ε + r * Real.log (1 / (ε * (tr(A - [[A]]_r) / tr A)))`. -/
theorem integral_rpcholApproxPMF_trace_sub_le_oversampled [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) {r k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (htr : 0 < ((A - A.truncatedSVD r).trace).re)
    (hk : (r : ℝ) / ε +
      (r : ℝ) * Real.log (1 / (ε * (((A - A.truncatedSVD r).trace).re / (A.trace).re))) ≤ k) :
    ∫ Ahat, ((A - Ahat).trace).re ∂(rpcholApproxPMF A k).toMeasure ≤
      (1 + ε) * ((A - A.truncatedSVD r).trace).re := by
  rw [re_trace_sub_truncatedSVD_of_posSemidef hA r] at htr hk ⊢
  rw [integral_rpcholApproxPMF_trace_sub, ← re_trace_integral_pmf (rpcholResidualPMF A k)
    (finite_support_rpcholResidualPMF A k) (fun R ↦ R)]
  exact (re_trace_le_of_matrix_le (integral_rpcholResidualPMF_le_phiMap_iter hA k)).trans
    (trace_phiMap_iter_le hA hε htr hk)

/-- **Theorem 3 (nuclear norm form)**:
`𝔼[‖A - Ahat^{(k)}‖_1] ≤ (1 + ε) * ‖A - [[A]]_r‖_1`. -/
theorem integral_rpcholApproxPMF_schattenNorm_one_sub_le_oversampled [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {r k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (htr : 0 < (A - A.truncatedSVD r).schattenNorm 1)
    (hk : (r : ℝ) / ε +
      (r : ℝ) * Real.log (1 / (ε * ((A - A.truncatedSVD r).schattenNorm 1 /
        A.schattenNorm 1))) ≤ k) :
    ∫ Ahat, (A - Ahat).schattenNorm 1 ∂(rpcholApproxPMF A k).toMeasure ≤
      (1 + ε) * (A - A.truncatedSVD r).schattenNorm 1 := by
  have hLHS :
      ∫ Ahat, (A - Ahat).schattenNorm 1 ∂(rpcholApproxPMF A k).toMeasure =
        ∫ Ahat, ((A - Ahat).trace).re ∂(rpcholApproxPMF A k).toMeasure := by
    rw [PMF.integral_eq_tsum _ _
        (integrable_of_finite_support_pmf _ (finite_support_rpcholApproxPMF A k) _),
      PMF.integral_eq_tsum _ _
        (integrable_of_finite_support_pmf _ (finite_support_rpcholApproxPMF A k) _)]
    refine tsum_congr fun Ahat ↦ ?_
    by_cases hmem : Ahat ∈ (rpcholApproxPMF A k).support
    · rw [rpcholApproxPMF_def, PMF.mem_support_map_iff] at hmem
      obtain ⟨s, hs, rfl⟩ := hmem
      obtain ⟨hadd, _, hpsd⟩ := mem_support_rpcholStatePMF A k s hs
      have hsub : (A - s.1).PosSemidef := by
        rw [sub_eq_of_eq_add' hadd.symm]
        exact hpsd hA
      rw [re_trace_eq_schattenNorm_one_of_posSemidef hsub]
    · rw [((rpcholApproxPMF A k).apply_eq_zero_iff Ahat).mpr hmem, ENNReal.toReal_zero,
        zero_smul, zero_smul]
  rw [← re_trace_eq_schattenNorm_one_of_posSemidef
      (posSemidef_sub_truncatedSVD_of_posSemidef hA r)] at htr hk ⊢
  rw [← re_trace_eq_schattenNorm_one_of_posSemidef hA] at hk
  rw [hLHS]
  exact integral_rpcholApproxPMF_trace_sub_le_oversampled hA hε htr hk

end Theorem3Oversampled

/-! ### 4. Concrete `Fin 3` non-vacuity witness -/

section Witness

/-- Concrete full-rank `3 × 3` diagonal PSD witness `A = Matrix.diagonal ![4, 2, 1]` jointly
instantiating Lemma 2, Eq. (12), Theorem 3 (`r = 1`, `ε = 1`, `k = 2`), and exact rank-3 recovery
(`k = 3`), with strict separation `((phiMap^[2] A).trace).re = 18 / 7 < 4 = 2^2 * tailTrace A 2 <
6 = (1 + 1) * tailTrace A 1`. -/
theorem rpchol_bounds_witness_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(4 : ℂ), 2, 1]
    A.PosSemidef ∧
      A.rank = 3 ∧
      (A.trace).re = 7 ∧
      tailTrace A 1 = 3 ∧
      tailTrace A 2 = 1 ∧
      (1 : ℝ) / 1 + (1 : ℝ) * Real.log (1 / (1 * (tailTrace A 1 / (A.trace).re))) < 2 ∧
      ((phiMap^[2] A).trace).re = 18 / 7 ∧
      ((phiMap^[2] A).trace).re < 2 ^ 2 * tailTrace A 2 ∧
      2 ^ 2 * tailTrace A 2 < (1 + 1) * tailTrace A 1 ∧
      ∫ R, (R.trace).re ∂(rpcholResidualPMF A 2).toMeasure ≤ 18 / 7 ∧
      ∫ Ahat, ((A - Ahat).trace).re ∂(rpcholApproxPMF A 3).toMeasure = 0 := by
  classical
  intro A
  let d : Fin 3 → ℝ := ![4, 2, 1]
  have hA_eq : A = Matrix.diagonal fun i ↦ (d i : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, d]
  have hd_nn : ∀ i : Fin 3, 0 ≤ (d i : ℂ) := fun i ↦ by fin_cases i <;> simp [d]
  have hA_psd : A.PosSemidef := hA_eq ▸ Matrix.PosSemidef.diagonal hd_nn
  have hN : Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) = 3 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hA_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA_psd.isHermitian
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  have hd_anti : Antitone d := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [d]; norm_num
  have hb (i : Fin 3) : A.toEuclideanLin (b i) = (d i : ℂ) • b i := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [b, A, d, Matrix.toLpLin_apply]
  have heig : hA_sym.eigenvalues hN = d := hA_sym.eigenvalues_eq_of_eigenbasis hN b hd_anti hb
  have hsv (j : Fin 3) : A.toEuclideanLin.singularValues j = d j := by
    rw [Matrix.singularValues_toEuclideanLin_of_posSemidef hA_psd j]; exact congrFun heig j
  have hsv1 : A.toEuclideanLin.singularValues 1 = d 1 := by simpa using hsv 1
  have hsv2 : A.toEuclideanLin.singularValues 2 = d 2 := by simpa using hsv 2
  have hrank : A.rank = 3 := by
    rw [hA_psd.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
    have h_all (i : Fin 3) : hA_psd.isHermitian.eigenvalues₀ i ≠ 0 := by
      have hi : hA_psd.isHermitian.eigenvalues₀ i = d i := congrFun heig i
      rw [hi]; fin_cases i <;> simp [d]
    exact (Fintype.card_congr (Equiv.subtypeUnivEquiv h_all)).trans (Fintype.card_fin 3)
  have htr : (A.trace).re = 7 := by simp [A, Matrix.trace, Fin.sum_univ_three]; norm_num
  have htail1 : tailTrace A 1 = 3 := by
    rw [tailTrace_def, Finset.sum_filter,
      Fintype.sum_equiv (finCongr (Fintype.card_fin 3)) _
        (fun j : Fin 3 ↦ if 1 ≤ (j : ℕ) then A.toEuclideanLin.singularValues j else 0)
        (fun j ↦ by simp),
      Fin.sum_univ_three]
    simp [hsv1, hsv2, d]; norm_num
  have htail2 : tailTrace A 2 = 1 := by
    rw [tailTrace_def, Finset.sum_filter,
      Fintype.sum_equiv (finCongr (Fintype.card_fin 3)) _
        (fun j : Fin 3 ↦ if 2 ≤ (j : ℕ) then A.toEuclideanLin.singularValues j else 0)
        (fun j ↦ by simp),
      Fin.sum_univ_three]
    simp [hsv2, d]
  have hlog : (1 : ℝ) / 1 + (1 : ℝ) * Real.log (1 / (1 * (tailTrace A 1 / (A.trace).re))) < 2 := by
    rw [htail1, htr]
    have hexp : (7 / 3 : ℝ) < Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hs; linarith
    have hlog_lt : Real.log (7 / 3) < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
    rw [show (1 : ℝ) / (1 * (3 / 7)) = 7 / 3 by norm_num]; linarith
  have hphi2 : ((phiMap^[2] A).trace).re = 18 / 7 := by
    have hphi := phiMap_iter_diagonal d 2
    rw [← hA_eq] at hphi
    rw [hphi, Matrix.trace_diagonal, Complex.re_sum, Fin.sum_univ_three]
    simp only [Complex.ofReal_re]
    have h1_0 : diagPhiStep d 0 = 12 / 7 := by
      rw [diagPhiStep_apply_of_sum_ne_zero (by simp [d, Fin.sum_univ_three]; norm_num)]
      simp [d, Fin.sum_univ_three]; norm_num
    have h1_1 : diagPhiStep d 1 = 10 / 7 := by
      rw [diagPhiStep_apply_of_sum_ne_zero (by simp [d, Fin.sum_univ_three]; norm_num)]
      simp [d, Fin.sum_univ_three]; norm_num
    have h1_2 : diagPhiStep d 2 = 6 / 7 := by
      rw [diagPhiStep_apply_of_sum_ne_zero (by simp [d, Fin.sum_univ_three]; norm_num)]
      simp [d, Fin.sum_univ_three]; norm_num
    have hsum1 : ∑ j : Fin 3, diagPhiStep d j = 4 := by
      rw [Fin.sum_univ_three, h1_0, h1_1, h1_2]; norm_num
    have h2 (i : Fin 3) : diagPhiStep^[2] d i = diagPhiStep d i - (diagPhiStep d i) ^ 2 / 4 := by
      rw [Function.iterate_succ_apply', Function.iterate_one,
        diagPhiStep_apply_of_sum_ne_zero (by rw [hsum1]; norm_num), hsum1]
    rw [h2 0, h2 1, h2 2, h1_0, h1_1, h1_2]; norm_num
  have hres2 : ∫ R, (R.trace).re ∂(rpcholResidualPMF A 2).toMeasure ≤ 18 / 7 := by
    rw [← re_trace_integral_pmf (rpcholResidualPMF A 2) (finite_support_rpcholResidualPMF A 2) _]
    exact (re_trace_le_of_matrix_le (integral_rpcholResidualPMF_le_phiMap_iter hA_psd 2)).trans_eq
      hphi2
  have happ3 : ∫ Ahat, ((A - Ahat).trace).re ∂(rpcholApproxPMF A 3).toMeasure = 0 :=
    integral_rpcholApproxPMF_trace_sub_eq_zero_of_rank_le hA_psd hrank.le
  refine ⟨hA_psd, hrank, htr, htail1, htail2, hlog, hphi2, ?_, ?_, hres2, happ3⟩
  · rw [hphi2, htail2]; norm_num
  · rw [htail2, htail1]; norm_num

end Witness

end Papers.arxiv_2601_22344

end
