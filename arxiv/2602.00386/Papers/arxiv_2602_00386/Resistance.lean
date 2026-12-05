module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał P. Karpowicz and Gilbert Strang, "Generalized Inverses of Matrix Products: From Fundamental
Subspaces to Randomized Decompositions", arXiv:2602.00386 (preprint dated 2026-01-30),
https://arxiv.org/abs/2602.00386. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_00386/README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.WeightedConnectivity
public import Papers.arxiv_2602_00386.Laplacian

/-!
# Variational Characterization, Spectral Resistance Error Bounds, and Path-Graph Verification

This module formalizes the second half of Section 6.2 (*Effective resistance calculations*) and
Section 7.2 of Karpowicz and Strang, *Generalized Inverses of Matrix Products: From Fundamental
Subspaces to Randomized Decompositions* (`arXiv:2602.00386v1`, dated 2026-01-30), under standard
Lean axioms: variational supremum characterizations over `ι → ℝ` and `ker(M)⊥`, spectral ordering
of Laplacian eigenvalues (`λ₁(L) = 0` and `λ₂(L) = N.algebraicConnectivity > 0`), the
principal-submatrix underestimate `R̃_{ij} ≤ R_{ij}`, additive error bounds `≤ 2 / λ₂(L)`,
ordering-inference rules, vacuity of the strict `2 / λ₂(L)` threshold, `η`-bounded ordering
inference, and worked verification on `pathFourNetwork`.

## Main declarations

- `Papers.arxiv_2602_00386.two_mul_dotProduct_sub_dotProduct_mulVec_le_pinv`,
  `Papers.arxiv_2602_00386.bddAbove_range_two_mul_dotProduct_sub_dotProduct_mulVec`,
  `Papers.arxiv_2602_00386.sSup_two_mul_dotProduct_sub_dotProduct_mulVec`,
  `Papers.arxiv_2602_00386.sSup_two_mul_dotProduct_sub_dotProduct_mulVec_orth_ker`.
- `Papers.arxiv_2602_00386.laplacian_smallest_eigenvalue_eq_zero`,
  `Papers.arxiv_2602_00386.algebraicConnectivity_eq_eigenvalues₀`,
  `Papers.arxiv_2602_00386.algebraicConnectivity_le_eigenvalues₀`,
  `Papers.arxiv_2602_00386.dotProduct_pinv_mulVec_le_div_algebraicConnectivity`,
  `Papers.arxiv_2602_00386.mpEffectiveResistance_le_two_div_algebraicConnectivity`,
  `Papers.arxiv_2602_00386.effectiveResistance_le_two_div_algebraicConnectivity`.
- `Papers.arxiv_2602_00386.approxEffectiveResistance_le_mpEffectiveResistance`,
  `zero_le_sub_approxEffectiveResistance_le`, `abs_sub_approxEffectiveResistance_le`,
  `effectiveResistance_lt_of_approx_sub_lt`, `effectiveResistance_gt_of_approx_sub_gt`,
  `abs_approxEffectiveResistance_sub_le_two_div_algebraicConnectivity`,
  `effectiveResistance_lt_of_approx_sub_lt_of_error_le`,
  `effectiveResistance_gt_of_approx_sub_gt_of_error_le`.
- `Papers.arxiv_2602_00386.pathFourNetwork`, `pathFourNetwork_pinv`,
  `pathFourNetwork_algebraicConnectivity`, `pathFourNetwork_two_div_algebraicConnectivity`,
  `pathFourNetwork_mpEffectiveResistance`, `pathFourNetwork_approxEffectiveResistance`,
  `pathFourNetwork_estimate_summary`, `pathFourNetwork_nonvacuous_ordering_witness`.

## Source correspondence

Corresponds to `mpk_gs_pseudoinverse_laa.tex`, Section 6.2 (*Effective resistance calculations*,
Theorem 8 and ordering inference rules, lines 1591–1840), and Section 7.2 (lines 1896–1901).

## Formalization notes

In the ordering inference rules of Theorem 8 (Section 6.2 of `arXiv:2602.00386v1`), the strict
hypothesis
`|\tilde{R}_{ij} - \tilde{R}_{ik}| > 2 / \lambda_2(L)` is never satisfied on any connected network
because `0 ≤ \tilde{R}_{pq} ≤ R_{pq} ≤ 2 / \lambda_2(L)` implies
`|\tilde{R}_{ij} - \tilde{R}_{ik}| ≤ 2 / \lambda_2(L)` for all `i, j, k`
(`abs_approxEffectiveResistance_sub_le_two_div_algebraicConnectivity`). Any upper bound
`R_{ij} - \tilde{R}_{ij} ≤ η` yields the non-vacuous ordering-inference rules
`effectiveResistance_lt_of_approx_sub_lt_of_error_le` and
`effectiveResistance_gt_of_approx_sub_gt_of_error_le`, witnessed on `pathFourNetwork` in
`pathFourNetwork_nonvacuous_ordering_witness`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_00386

open Matrix ElectricalNetwork ElectricalNetwork.ResistorNetwork
open scoped Matrix MatrixOrder

/-! ### 1. Variational Characterization of Positive Semidefinite Quadratic Forms -/

/-- **Variational upper bound for PSD quadratic forms**: for positive semidefinite `M` and
`d ∈ range(M)`, `2 dᵀ u - uᵀ M u ≤ dᵀ M⁺ d` for every `u`. -/
theorem two_mul_dotProduct_sub_dotProduct_mulVec_le_pinv {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {d : ι → ℝ} (hd : d ∈ LinearMap.range M.mulVecLin)
    (u : ι → ℝ) : 2 * (d ⬝ᵥ u) - u ⬝ᵥ M *ᵥ u ≤ d ⬝ᵥ M.pinv *ᵥ d := by
  obtain ⟨x, hx⟩ := hd
  have hMpinvd : M *ᵥ (M.pinv *ᵥ d) = d := by
    change M *ᵥ x = d at hx
    rw [← hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
  have hMT : Mᵀ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hv : 0 ≤ (u - M.pinv *ᵥ d) ⬝ᵥ M *ᵥ (u - M.pinv *ᵥ d) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (u - M.pinv *ᵥ d)
  have h1 : (M.pinv *ᵥ d) ⬝ᵥ (M *ᵥ u) = d ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, hMpinvd]
  have hexp : (u - M.pinv *ᵥ d) ⬝ᵥ M *ᵥ (u - M.pinv *ᵥ d) =
      u ⬝ᵥ M *ᵥ u - 2 * (d ⬝ᵥ u) + d ⬝ᵥ M.pinv *ᵥ d := by
    simp only [Matrix.mulVec_sub, hMpinvd, sub_dotProduct, dotProduct_sub, h1, dotProduct_comm u d,
      dotProduct_comm (M.pinv *ᵥ d) d]; ring
  linarith

/-- For positive semidefinite `M` and `d ∈ range(M)`, the quadratic functional
`u ↦ 2 dᵀ u - uᵀ M u` is bounded above on `ι → ℝ`. -/
theorem bddAbove_range_two_mul_dotProduct_sub_dotProduct_mulVec {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {d : ι → ℝ} (hd : d ∈ LinearMap.range M.mulVecLin) :
    BddAbove (Set.range fun u : ι → ℝ ↦ 2 * (d ⬝ᵥ u) - u ⬝ᵥ M *ᵥ u) :=
  ⟨d ⬝ᵥ M.pinv *ᵥ d, by
    rintro _ ⟨u, rfl⟩; exact two_mul_dotProduct_sub_dotProduct_mulVec_le_pinv hM hd u⟩

/-- **Variational supremum characterization**: for positive semidefinite `M` and `d ∈ range(M)`,
`sup_u (2 dᵀ u - uᵀ M u) = dᵀ M⁺ d`. -/
theorem sSup_two_mul_dotProduct_sub_dotProduct_mulVec {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {d : ι → ℝ} (hd : d ∈ LinearMap.range M.mulVecLin) :
    sSup (Set.range fun u : ι → ℝ ↦ 2 * (d ⬝ᵥ u) - u ⬝ᵥ M *ᵥ u) = d ⬝ᵥ M.pinv *ᵥ d := by
  obtain ⟨x, hx⟩ := hd
  have hMpinvd : M *ᵥ (M.pinv *ᵥ d) = d := by
    change M *ᵥ x = d at hx
    rw [← hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
      (le_csSup (bddAbove_range_two_mul_dotProduct_sub_dotProduct_mulVec hM ⟨x, hx⟩)
        ⟨M.pinv *ᵥ d, ?_⟩)
  · rintro _ ⟨u, rfl⟩; exact two_mul_dotProduct_sub_dotProduct_mulVec_le_pinv hM ⟨x, hx⟩ u
  · dsimp only; rw [hMpinvd, dotProduct_comm (M.pinv *ᵥ d) d]; ring

/-- **Kernel-orthogonal variational supremum characterization**: for positive semidefinite `M` and
`d ∈ range(M)`, the subspace `S_orth = {u | ∀ z ∈ ker(M), u ⬝ᵥ z = 0}` is nonempty, the image of
`u ↦ 2 dᵀ u - uᵀ M u` on `S_orth` is bounded above, and its supremum equals `dᵀ M⁺ d`. -/
theorem sSup_two_mul_dotProduct_sub_dotProduct_mulVec_orth_ker {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {d : ι → ℝ} (hd : d ∈ LinearMap.range M.mulVecLin) :
    let S_orth : Set (ι → ℝ) := {u : ι → ℝ | ∀ z ∈ LinearMap.ker M.mulVecLin, u ⬝ᵥ z = 0}
    S_orth.Nonempty ∧
      BddAbove ((fun u : ι → ℝ ↦ 2 * (d ⬝ᵥ u) - u ⬝ᵥ M *ᵥ u) '' S_orth) ∧
      sSup ((fun u : ι → ℝ ↦ 2 * (d ⬝ᵥ u) - u ⬝ᵥ M *ᵥ u) '' S_orth) = d ⬝ᵥ M.pinv *ᵥ d := by
  intro S_orth
  have hne : S_orth.Nonempty := ⟨0, fun z _ ↦ zero_dotProduct z⟩
  have hbdd : BddAbove ((fun u : ι → ℝ ↦ 2 * (d ⬝ᵥ u) - u ⬝ᵥ M *ᵥ u) '' S_orth) :=
    ⟨d ⬝ᵥ M.pinv *ᵥ d, by
      rintro _ ⟨u, _, rfl⟩; exact two_mul_dotProduct_sub_dotProduct_mulVec_le_pinv hM hd u⟩
  refine ⟨hne, hbdd, ?_⟩
  obtain ⟨x, hx⟩ := hd
  have hMpinvd : M *ᵥ (M.pinv *ᵥ d) = d := by
    change M *ᵥ x = d at hx
    rw [← hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
  have hMT : Mᵀ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hcomm : M.pinv * M = M * M.pinv := by
    calc M.pinv * M = M.pinvᴴ * Mᴴ := by
          rw [(isHermitian_pinv hM.isHermitian).eq, hM.isHermitian.eq]
      _ = (M * M.pinv)ᴴ := (Matrix.conjTranspose_mul M M.pinv).symm
      _ = M * M.pinv := (Matrix.isHermitian_mul_pinv M).eq
  have hmem : M.pinv *ᵥ d ∈ S_orth := by
    intro z hz
    have hz0 : M *ᵥ z = 0 := LinearMap.mem_ker.mp hz
    have hpinv_eq : M.pinv = M * (M.pinv * M.pinv) := by
      calc M.pinv = (M.pinv * M) * M.pinv := (Matrix.pinv_mul_self_mul_pinv M).symm
        _ = (M * M.pinv) * M.pinv := by rw [hcomm]
        _ = M * (M.pinv * M.pinv) := Matrix.mul_assoc _ _ _
    set w := (M.pinv * M.pinv) *ᵥ d
    have hMw : M *ᵥ w = w ᵥ* M := by
      have h := (Matrix.vecMul_transpose Mᵀ w).symm; rwa [Matrix.transpose_transpose, hMT] at h
    rw [hpinv_eq, ← Matrix.mulVec_mulVec, hMw, ← Matrix.dotProduct_mulVec, hz0, dotProduct_zero]
  refine le_antisymm (csSup_le (hne.image _) ?_) (le_csSup hbdd ⟨M.pinv *ᵥ d, hmem, ?_⟩)
  · rintro _ ⟨u, _, rfl⟩
    exact two_mul_dotProduct_sub_dotProduct_mulVec_le_pinv hM ⟨x, hx⟩ u
  · dsimp only; rw [hMpinvd, dotProduct_comm (M.pinv *ᵥ d) d]; ring

/-! ### 2. Weighted `λ₂(L)`, Resistance Underestimate, and Spectral Error Bounds -/

section SpectralResistanceBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eigenvalues₀_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (k : Fin (Fintype.card ι)) :
    0 ≤ hA.isHermitian.eigenvalues₀ k := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  simpa [Matrix.IsHermitian.eigenvalues, e] using hA.eigenvalues_nonneg (e k)

private lemma rank_eq_card_eigenvalues₀_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A.rank = Fintype.card {k : Fin (Fintype.card ι) // hA.eigenvalues₀ k ≠ 0} := by
  rw [hA.rank_eq_card_non_zero_eigs]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  exact Fintype.card_congr (Equiv.subtypeEquiv e.symm fun i ↦ by
    simp [Matrix.IsHermitian.eigenvalues, e])

/-- On any nonempty vertex set, the smallest Laplacian eigenvalue (at the last index
`|V| - 1` of Mathlib's antitone enumeration `eigenvalues₀`) equals `0`. -/
theorem laplacian_smallest_eigenvalue_eq_zero [Nonempty V] (N : ResistorNetwork V) :
    N.isHermitian_laplacianMatrix.eigenvalues₀
      ⟨Fintype.card V - 1, by have := Fintype.card_pos (α := V); omega⟩ = 0 := by
  have hn : 0 < Fintype.card V := Fintype.card_pos (α := V)
  have hL := N.isHermitian_laplacianMatrix; have hpsd := N.posSemidef_laplacianMatrix
  let k₀ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  by_contra hne
  have hpos := lt_of_le_of_ne (eigenvalues₀_nonneg_of_posSemidef hpsd k₀) (Ne.symm hne)
  have hall_ne : ∀ j : Fin (Fintype.card V), hL.eigenvalues₀ j ≠ 0 := fun j ↦
    (lt_of_lt_of_le hpos (hL.eigenvalues₀_antitone (by
      rw [Fin.le_def]; dsimp [k₀]; have := j.isLt; omega))).ne'
  have hfull : N.laplacianMatrix.rank = Fintype.card V := by
    rw [rank_eq_card_eigenvalues₀_ne_zero hL, Fintype.card_subtype_compl]
    have hempty : Fintype.card {j : Fin (Fintype.card V) // hL.eigenvalues₀ j = 0} = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun j ↦ absurd j.2 (hall_ne j.1)⟩
    simp only [hempty, Fintype.card_fin, Nat.sub_zero]
  have := N.rank_laplacianMatrix_le; omega

/-- Spectral bridge: on any nontrivial finite vertex set, the variational algebraic connectivity
`N.algebraicConnectivity` equals the second-smallest Laplacian eigenvalue in Mathlib's decreasing
enumeration `eigenvalues₀`. -/
theorem algebraicConnectivity_eq_eigenvalues₀ [Nontrivial V] (N : ResistorNetwork V) :
    N.algebraicConnectivity =
      N.isHermitian_laplacianMatrix.eigenvalues₀
        ⟨Fintype.card V - 2, by have := Fintype.one_lt_card (α := V); omega⟩ := by
  have hn : 1 < Fintype.card V := Fintype.one_lt_card (α := V)
  have hL := N.isHermitian_laplacianMatrix
  have hpsd := N.posSemidef_laplacianMatrix
  let idx : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  change N.algebraicConnectivity = hL.eigenvalues₀ idx
  by_cases hconn : N.Connected
  · have hrank := N.rank_laplacianMatrix_of_connected hconn
    rw [rank_eq_card_eigenvalues₀_ne_zero hL] at hrank
    have hμ_pos : 0 < hL.eigenvalues₀ idx := by
      by_contra hle
      push Not at hle
      have hle_zero : ∀ k : Fin (Fintype.card V), Fintype.card V - 2 ≤ k.1 →
          hL.eigenvalues₀ k = 0 := fun k hk ↦ le_antisymm
        ((hL.eigenvalues₀_antitone (by rw [Fin.le_def]; exact hk)).trans hle)
        (eigenvalues₀_nonneg_of_posSemidef hpsd k)
      let f : {k : Fin (Fintype.card V) // hL.eigenvalues₀ k ≠ 0} → Fin (Fintype.card V - 2) :=
        fun k ↦ ⟨k.1.1, lt_of_not_ge fun hge ↦ k.2 (hle_zero k.1 hge)⟩
      have hf : Function.Injective f := fun a b hab ↦
        Subtype.ext (Fin.ext (by simpa [f] using congrArg Fin.val hab))
      have := (Fintype.card_le_of_injective f hf).trans_eq (Fintype.card_fin _)
      omega
    have hlam_pos : 0 < N.algebraicConnectivity :=
      N.algebraicConnectivity_pos_iff_connected.mpr hconn
    let U : Matrix V V ℝ := (hL.eigenvectorUnitary : Matrix V V ℝ)
    have hspec : N.laplacianMatrix = U * Matrix.diagonal hL.eigenvalues * star U := by
      simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hL.spectral_theorem
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hL.eigenvectorUnitary
    have hUUs : U * star U = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    refine le_antisymm ?_ ?_
    · let k₀ : V := e idx
      let v : V → ℝ := U *ᵥ Pi.single k₀ (1 : ℝ)
      have heig_k₀ : hL.eigenvalues k₀ = hL.eigenvalues₀ idx := by
        simp [Matrix.IsHermitian.eigenvalues, k₀, e]
      have hv_ne : v ≠ 0 := by
        intro hv0
        have h1 : (star U *ᵥ v) k₀ = 0 := by rw [hv0, Matrix.mulVec_zero]; rfl
        have h2 : star U *ᵥ v = Pi.single k₀ (1 : ℝ) := by
          simp only [v, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
        rw [h2, Pi.single_eq_same] at h1
        exact one_ne_zero h1
      have hv_eig : N.laplacianMatrix *ᵥ v = hL.eigenvalues₀ idx • v := by
        rw [← heig_k₀]
        conv_lhs => rw [hspec]
        calc (U * Matrix.diagonal hL.eigenvalues * star U) *ᵥ (U *ᵥ Pi.single k₀ (1 : ℝ))
            = U *ᵥ (Matrix.diagonal hL.eigenvalues *ᵥ
                ((star U * U) *ᵥ Pi.single k₀ (1 : ℝ))) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = U *ᵥ (Matrix.diagonal hL.eigenvalues *ᵥ Pi.single k₀ (1 : ℝ)) := by
                rw [hUU, Matrix.one_mulVec]
          _ = U *ᵥ (hL.eigenvalues k₀ • Pi.single k₀ (1 : ℝ)) := by
                congr 1; ext i; by_cases hik : i = k₀ <;>
                  simp [Matrix.mulVec_diagonal, hik]
          _ = hL.eigenvalues k₀ • v := by rw [Matrix.mulVec_smul]
      have hv_sum : ∑ x : V, v x = 0 := by
        have h0 := N.sum_laplacianMatrix_mulVec_eq_zero v
        rw [hv_eig] at h0
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h0
        exact (mul_eq_zero.mp h0).resolve_left hμ_pos.ne'
      exact N.algebraicConnectivity_le_of_eigenvector hv_ne hv_sum hv_eig
    · obtain ⟨u, hu1, _, hueig⟩ := N.exists_unit_eigenvector_algebraicConnectivity
      let c : V → ℝ := star U *ᵥ u
      have hcc : c ⬝ᵥ c = 1 := by
        have hdot : c ⬝ᵥ c = u ⬝ᵥ u := by
          simp only [c, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            show (star U)ᵀ = U from rfl, Matrix.mulVec_mulVec, hUUs, Matrix.one_mulVec]
        rw [hdot, dotProduct]
        simpa only [sq] using hu1
      have hck : ∃ k : V, c k ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : c ⬝ᵥ c = 0 := by simp [dotProduct, hall]
        linarith
      obtain ⟨k, hck⟩ := hck
      have hdiag : Matrix.diagonal hL.eigenvalues *ᵥ c = N.algebraicConnectivity • c := by
        have hmul := congrArg (star U *ᵥ ·) hueig
        rw [Matrix.mulVec_smul] at hmul
        rw [← hmul]
        conv_rhs => rw [hspec]
        simp only [c, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
      have hek : hL.eigenvalues k = N.algebraicConnectivity := by
        have hk := congrFun hdiag k
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hk
        exact mul_right_cancel₀ hck hk
      let j : Fin (Fintype.card V) := e.symm k
      have hej : hL.eigenvalues₀ j = N.algebraicConnectivity := by
        rw [← hek]; simp [Matrix.IsHermitian.eigenvalues, j, e]
      have hjlt : j.1 < Fintype.card V - 1 := by
        by_contra hge
        have hlast : j = ⟨Fintype.card V - 1, by omega⟩ :=
          Fin.ext (by dsimp; have := j.isLt; omega)
        have h0 : hL.eigenvalues₀ j = 0 := by
          rw [hlast, laplacian_smallest_eigenvalue_eq_zero N]
        linarith
      rw [← hej]
      exact hL.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp [idx]; omega)
  · classical
    have hlam0 : N.algebraicConnectivity = 0 :=
      le_antisymm (not_lt.mp (fun h ↦ hconn (N.algebraicConnectivity_pos_iff_connected.mp h)))
        N.algebraicConnectivity_nonneg
    have hμ0 : hL.eigenvalues₀ idx = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne (eigenvalues₀_nonneg_of_posSemidef hpsd idx) (Ne.symm hne)
      have hnotpre : ¬ N.supportGraph.Preconnected := fun hpre ↦
        hconn (SimpleGraph.Connected.mk hpre)
      simp only [SimpleGraph.Preconnected, not_forall] at hnotpre
      obtain ⟨u, v, huv⟩ := hnotpre
      have hcomp_ne : N.supportGraph.connectedComponentMk u ≠
          N.supportGraph.connectedComponentMk v := fun heq ↦
        huv (SimpleGraph.ConnectedComponent.eq.mp heq)
      have : Nontrivial N.supportGraph.ConnectedComponent := ⟨⟨_, _, hcomp_ne⟩⟩
      have hcard_comp : 1 < Fintype.card N.supportGraph.ConnectedComponent := Fintype.one_lt_card
      have hrank := N.rank_laplacianMatrix_eq_card_sub_card_components
      rw [rank_eq_card_eigenvalues₀_ne_zero hL] at hrank
      let g : Fin (Fintype.card V - 1) →
          {k : Fin (Fintype.card V) // hL.eigenvalues₀ k ≠ 0} := fun i ↦
        ⟨⟨i.1, by omega⟩, (lt_of_lt_of_le hpos
          (hL.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp [idx]; omega))).ne'⟩
      have hg : Function.Injective g := fun a b hab ↦
        Fin.ext (by simpa [g] using congrArg (fun x ↦ x.1.1) hab)
      have hle := Fintype.card_le_of_injective g hg
      rw [Fintype.card_fin] at hle
      omega
    rw [hlam0, hμ0]

/-- Every Laplacian eigenvalue in `eigenvalues₀` preceding the last index `|V| - 1` is at least
`N.algebraicConnectivity`. -/
theorem algebraicConnectivity_le_eigenvalues₀ [Nontrivial V] (N : ResistorNetwork V)
    (k : Fin (Fintype.card V)) (hk : k.1 < Fintype.card V - 1) :
    N.algebraicConnectivity ≤ N.isHermitian_laplacianMatrix.eigenvalues₀ k := by
  rw [algebraicConnectivity_eq_eigenvalues₀]
  exact N.isHermitian_laplacianMatrix.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; omega)

private lemma pinv_eq_eigenvectorUnitary_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.IsHermitian) :
    let U : Matrix ι ι ℝ := (hL.eigenvectorUnitary : Matrix ι ι ℝ)
    L.pinv = U * Matrix.diagonal (fun k ↦ (hL.eigenvalues k)⁻¹) * star U := by
  intro U
  have hspec : L = U * Matrix.diagonal hL.eigenvalues * star U := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hL.spectral_theorem
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hL.eigenvectorUnitary
  let D := Matrix.diagonal hL.eigenvalues
  let Dp := Matrix.diagonal (fun k ↦ (hL.eigenvalues k)⁻¹)
  have hmul1 : L * (U * Dp * star U) = U * (D * Dp) * star U := by
    rw [hspec]; calc (U * D * star U) * (U * Dp * star U)
        = U * (D * ((star U * U) * Dp)) * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * Dp) * star U := by rw [hUU, Matrix.one_mul]
  have hmul2 : (U * Dp * star U) * L = U * (Dp * D) * star U := by
    rw [hspec]; calc (U * Dp * star U) * (U * D * star U)
        = U * (Dp * ((star U * U) * D)) * star U := by simp only [Matrix.mul_assoc]
      _ = U * (Dp * D) * star U := by rw [hUU, Matrix.one_mul]
  symm; rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmul1, hspec]
    calc (U * (D * Dp) * star U) * (U * D * star U)
        = U * (D * Dp * ((star U * U) * D)) * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * Dp * D) * star U := by rw [hUU, Matrix.one_mul, ← Matrix.mul_assoc]
      _ = U * D * star U := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 2; ext k j; by_cases hkj : k = j
          · subst hkj; simp [D, mul_inv_mul_cancel]
          · simp [D, hkj]
  · rw [hmul2]
    calc (U * (Dp * D) * star U) * (U * Dp * star U)
        = U * (Dp * D * ((star U * U) * Dp)) * star U := by simp only [Matrix.mul_assoc]
      _ = U * (Dp * D * Dp) * star U := by rw [hUU, Matrix.one_mul, ← Matrix.mul_assoc]
      _ = U * Dp * star U := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 2; ext k j; by_cases hkj : k = j
          · subst hkj; by_cases hk : hL.eigenvalues k = 0 <;> simp [Dp, hk]
          · simp [Dp, hkj]
  · rw [hmul1, Matrix.diagonal_mul_diagonal]
    exact Matrix.isHermitian_mul_mul_conjTranspose U (Matrix.isHermitian_diagonal _)
  · rw [hmul2, Matrix.diagonal_mul_diagonal]
    exact Matrix.isHermitian_mul_mul_conjTranspose U (Matrix.isHermitian_diagonal _)

/-- Spectral quadratic upper bound `yᵀ L_N⁺ y ≤ (y ⬝ᵥ y) / N.algebraicConnectivity` for every
vector `y : V → ℝ` on a connected network with at least two vertices. -/
theorem dotProduct_pinv_mulVec_le_div_algebraicConnectivity [Nontrivial V]
    {N : ResistorNetwork V} (hconn : N.Connected) (y : V → ℝ) :
    y ⬝ᵥ N.laplacianMatrix.pinv *ᵥ y ≤ (y ⬝ᵥ y) / N.algebraicConnectivity := by
  have hn : 1 < Fintype.card V := Fintype.one_lt_card (α := V)
  have hL := N.isHermitian_laplacianMatrix
  have hlam2 : 0 < N.algebraicConnectivity :=
    N.algebraicConnectivity_pos_iff_connected.mpr hconn
  let U : Matrix V V ℝ := (hL.eigenvectorUnitary : Matrix V V ℝ)
  have hUUs : U * star U = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
  let c : V → ℝ := star U *ᵥ y
  have hcc : c ⬝ᵥ c = y ⬝ᵥ y := by
    simp only [c, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      show (star U)ᵀ = U from rfl, Matrix.mulVec_mulVec, hUUs, Matrix.one_mulVec]
  have hlam_ge : ∀ k : V, hL.eigenvalues k ≠ 0 → N.algebraicConnectivity ≤ hL.eigenvalues k := by
    intro k hk
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let idx := e.symm k
    have heig : hL.eigenvalues k = hL.eigenvalues₀ idx := by
      simp [Matrix.IsHermitian.eigenvalues, idx, e]
    rw [heig]; refine algebraicConnectivity_le_eigenvalues₀ N idx ?_
    by_contra hge
    have hlast : idx = ⟨Fintype.card V - 1, by omega⟩ := Fin.ext (by dsimp; have := idx.isLt; omega)
    exact hk (by rw [heig, hlast, laplacian_smallest_eigenvalue_eq_zero N])
  have hquad : y ⬝ᵥ N.laplacianMatrix.pinv *ᵥ y = ∑ k : V, (hL.eigenvalues k)⁻¹ * (c k) ^ 2 := by
    rw [pinv_eq_eigenvectorUnitary_mul_diagonal hL]
    change y ⬝ᵥ (U * Matrix.diagonal (fun k ↦ (hL.eigenvalues k)⁻¹) * star U) *ᵥ y = _
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, show Uᵀ = star U from rfl]
    simp only [c, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hquad, div_eq_inv_mul, ← hcc, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : hL.eigenvalues k = 0
  · rw [hk, inv_zero (G₀ := ℝ), zero_mul]
    exact mul_nonneg (inv_nonneg.mpr hlam2.le) (mul_self_nonneg (c k))
  · simpa only [sq] using mul_le_mul_of_nonneg_right
      (inv_anti₀ hlam2 (hlam_ge k hk)) (mul_self_nonneg (c k))

/-- Spectral upper bound on effective resistance: on a connected network with at least two
vertices, `N.mpEffectiveResistance i j ≤ 2 / N.algebraicConnectivity` for all `i, j : V`. -/
theorem mpEffectiveResistance_le_two_div_algebraicConnectivity [Nontrivial V]
    {N : ResistorNetwork V} (hconn : N.Connected) (i j : V) :
    N.mpEffectiveResistance i j ≤ 2 / N.algebraicConnectivity := by
  have hle := dotProduct_pinv_mulVec_le_div_algebraicConnectivity hconn (unitDemand i j)
  rw [← mpEffectiveResistance_eq_pinv] at hle
  have hnorm : unitDemand i j ⬝ᵥ unitDemand i j ≤ 2 := by
    change ∑ k : V, unitDemand i j k * unitDemand i j k ≤ 2
    rw [sum_mul_unitDemand]
    by_cases hij : i = j
    · subst hij; simp [unitDemand_self]
    · rw [unitDemand_apply_left hij, unitDemand_apply_right hij]; norm_num
  exact hle.trans
    (div_le_div_of_nonneg_right hnorm (N.algebraicConnectivity_pos_iff_connected.mpr hconn).le)

omit [DecidableEq V] in
/-- Spectral upper bound on Thomson effective resistance: on a connected network with at least two
vertices, `N.effectiveResistance i j ≤ 2 / N.algebraicConnectivity` for all `i, j : V`. -/
theorem effectiveResistance_le_two_div_algebraicConnectivity [Nontrivial V]
    {N : ResistorNetwork V} (hconn : N.Connected) (i j : V) :
    N.effectiveResistance i j ≤ 2 / N.algebraicConnectivity := by
  classical
  rw [← mpEffectiveResistance_eq_effectiveResistance_of_connected hconn]
  exact mpEffectiveResistance_le_two_div_algebraicConnectivity hconn i j

private noncomputable def pairEquiv {i j : V} (hij : i ≠ j) : Fin 2 ≃ ({i, j} : Set V) where
  toFun a := if a = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
  invFun x := if x.1 = i then 0 else 1
  left_inv a := by fin_cases a <;> simp [hij.symm]
  right_inv x := by
    rcases x with ⟨x, hx⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [hij.symm]

/-- **Principal submatrix resistance underestimate**: for any reachable pair `i, j`,
`approxEffectiveResistance N i j ≤ N.mpEffectiveResistance i j`. -/
theorem approxEffectiveResistance_le_mpEffectiveResistance {N : ResistorNetwork V}
    {i j : V} (hreach : N.supportGraph.Reachable i j) :
    approxEffectiveResistance N i j ≤ N.mpEffectiveResistance i j := by
  by_cases hij : i = j
  · subst hij; simp
  · classical
    obtain ⟨hinv, hrange⟩ := mpEffectiveResistance_eq_kronReduce_pair N hreach
    set e := pairEquiv hij
    set K₂ := (kronReduce N ({i, j} : Set V)).submatrix e e
    set A₂ := N.laplacianMatrix.submatrix ![i, j] ![i, j]
    have hA₂_eq : A₂ = (N.laplacianMatrix.submatrix (Subtype.val : ({i, j} : Set V) → V)
        Subtype.val).submatrix e e := by ext a b; fin_cases a <;> fin_cases b <;> rfl
    have hdiff_psd : (A₂ - K₂).PosSemidef := by
      rw [hA₂_eq]; exact (posSemidef_submatrix_sub_kronReduce N ({i, j} : Set V)).submatrix e
    have hK₂_psd : K₂.PosSemidef := (posSemidef_kronReduce N ({i, j} : Set V)).submatrix e
    let d : Fin 2 → ℝ := ![1, -1]
    let u : Fin 2 → ℝ := A₂.pinv *ᵥ d
    have hquad_A₂ : d ⬝ᵥ A₂.pinv *ᵥ d = 2 * (d ⬝ᵥ u) - u ⬝ᵥ A₂ *ᵥ u := by
      have hPT : A₂.pinvᵀ = A₂.pinv := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (isHermitian_pinv (N.isHermitian_laplacianMatrix.submatrix _)).eq
      have h1 : u ⬝ᵥ A₂ *ᵥ u = d ⬝ᵥ A₂.pinv *ᵥ d := by
        calc u ⬝ᵥ A₂ *ᵥ u = (d ᵥ* A₂.pinvᵀ) ⬝ᵥ A₂ *ᵥ (A₂.pinv *ᵥ d) := by
              simp only [u]; rw [← Matrix.vecMul_transpose]
          _ = d ⬝ᵥ ((A₂.pinvᵀ * A₂ * A₂.pinv) *ᵥ d) := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
                ← Matrix.mulVec_mulVec]
          _ = d ⬝ᵥ A₂.pinv *ᵥ d := by rw [hPT, Matrix.pinv_mul_self_mul_pinv]
      change d ⬝ᵥ u = 2 * (d ⬝ᵥ u) - u ⬝ᵥ A₂ *ᵥ u; linarith
    have hquad_le : u ⬝ᵥ K₂ *ᵥ u ≤ u ⬝ᵥ A₂ *ᵥ u := by
      simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using
        hdiff_psd.dotProduct_mulVec_nonneg u
    have hunit : unitDemand (⟨i, by simp⟩ : ({i, j} : Set V)) ⟨j, by simp⟩ = d ∘ e.symm := by
      ext ⟨x, hx⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [e, pairEquiv, d, hij, Ne.symm hij, unitDemand_def]
    have hK₂_eq : N.mpEffectiveResistance i j = d ⬝ᵥ K₂.pinv *ᵥ d := by
      rw [hinv]; simp only [K₂, pinv_submatrix_equiv, hunit, Matrix.submatrix_mulVec_equiv]
      have hcomp : (d ∘ e.symm) ∘ e = d := funext fun a ↦ by simp
      have hsum := e.symm.sum_comp (fun a ↦ d a * (((kronReduce N {i, j}).pinv *ᵥ
        (d ∘ e.symm)) (e a)))
      simpa only [dotProduct, Function.comp_apply, hcomp, Equiv.apply_symm_apply] using hsum
    have hK₂_range : d ∈ LinearMap.range K₂.mulVecLin := by
      obtain ⟨w, hw⟩ := hrange; refine ⟨w ∘ e, ?_⟩
      change K₂ *ᵥ (w ∘ e) = d
      rw [Matrix.submatrix_mulVec_equiv, show (w ∘ e) ∘ e.symm = w from funext fun x ↦ by simp,
        show (kronReduce N ({i, j} : Set V)) *ᵥ w =
          unitDemand (⟨i, by simp⟩ : ({i, j} : Set V)) ⟨j, by simp⟩ from hw, hunit]
      ext a; simp
    rw [approxEffectiveResistance_def, hK₂_eq]; change d ⬝ᵥ A₂.pinv *ᵥ d ≤ d ⬝ᵥ K₂.pinv *ᵥ d
    rw [hquad_A₂]; exact (sub_le_sub_left hquad_le _).trans
      (two_mul_dotProduct_sub_dotProduct_mulVec_le_pinv hK₂_psd hK₂_range u)

/-- On a connected network, `approxEffectiveResistance N i j ≤ N.mpEffectiveResistance i j` holds
for all `i, j : V`. -/
theorem approxEffectiveResistance_le_mpEffectiveResistance_of_connected
    {N : ResistorNetwork V} (hconn : N.Connected) (i j : V) :
    approxEffectiveResistance N i j ≤ N.mpEffectiveResistance i j :=
  approxEffectiveResistance_le_mpEffectiveResistance (hconn.preconnected i j)

/-- On a connected network, `approxEffectiveResistance N i j ≤ N.effectiveResistance i j` holds
for all `i, j : V`. -/
theorem approxEffectiveResistance_le_effectiveResistance_of_connected
    {N : ResistorNetwork V} (hconn : N.Connected) (i j : V) :
    approxEffectiveResistance N i j ≤ N.effectiveResistance i j := by
  rw [← mpEffectiveResistance_eq_effectiveResistance_of_connected hconn]
  exact approxEffectiveResistance_le_mpEffectiveResistance_of_connected hconn i j

/-- Nonnegative approximation error bound `0 ≤ R_{ij} - R̃_{ij} ≤ 2 / λ₂(L_N)` on a connected
network with at least two vertices. -/
theorem zero_le_sub_approxEffectiveResistance_le [Nontrivial V] {N : ResistorNetwork V}
    (hconn : N.Connected) (i j : V) :
    0 ≤ N.mpEffectiveResistance i j - approxEffectiveResistance N i j ∧
      N.mpEffectiveResistance i j - approxEffectiveResistance N i j ≤
        2 / N.algebraicConnectivity := by
  have hle := approxEffectiveResistance_le_mpEffectiveResistance_of_connected hconn i j
  have hnn := approxEffectiveResistance_nonneg N i j
  have hub := mpEffectiveResistance_le_two_div_algebraicConnectivity hconn i j
  exact ⟨sub_nonneg.mpr hle, by linarith⟩

/-- Additive error bound on resistance differences:
`|(R̃_{ij} - R̃_{ik}) - (R_{ij} - R_{ik})| ≤ 2 / λ₂(L_N)` for all `i, j, k : V`. -/
theorem abs_sub_approxEffectiveResistance_le [Nontrivial V] {N : ResistorNetwork V}
    (hconn : N.Connected) (i j k : V) :
    |(approxEffectiveResistance N i j - approxEffectiveResistance N i k) -
        (N.mpEffectiveResistance i j - N.mpEffectiveResistance i k)| ≤
      2 / N.algebraicConnectivity := by
  obtain ⟨h1_lo, h1_hi⟩ := zero_le_sub_approxEffectiveResistance_le hconn i j
  obtain ⟨h2_lo, h2_hi⟩ := zero_le_sub_approxEffectiveResistance_le hconn i k
  rw [abs_le]; constructor <;> linarith

/-- Thomson-resistance version of the additive error bound on resistance differences:
`|(R̃_{ij} - R̃_{ik}) - (R_{\mathrm{eff}}(i, j) - R_{\mathrm{eff}}(i, k))| ≤ 2 / λ₂(L_N)`. -/
theorem abs_sub_approxEffectiveResistance_effectiveResistance_le [Nontrivial V]
    {N : ResistorNetwork V} (hconn : N.Connected) (i j k : V) :
    |(approxEffectiveResistance N i j - approxEffectiveResistance N i k) -
        (N.effectiveResistance i j - N.effectiveResistance i k)| ≤
      2 / N.algebraicConnectivity := by
  rw [← mpEffectiveResistance_eq_effectiveResistance_of_connected hconn i j,
    ← mpEffectiveResistance_eq_effectiveResistance_of_connected hconn i k]
  exact abs_sub_approxEffectiveResistance_le hconn i j k

/-- Lower ordering inference rule for `mpEffectiveResistance`:
if `R̃_{ij} - R̃_{ik} < -(2 / λ₂(L_N))`, then `R_{ij} - R_{ik} < 0`. -/
theorem mpEffectiveResistance_lt_of_approx_sub_lt [Nontrivial V] {N : ResistorNetwork V}
    (hconn : N.Connected) {i j k : V}
    (h : approxEffectiveResistance N i j - approxEffectiveResistance N i k <
      -(2 / N.algebraicConnectivity)) :
    N.mpEffectiveResistance i j - N.mpEffectiveResistance i k < 0 := by
  have herr := (abs_le.mp (abs_sub_approxEffectiveResistance_le hconn i j k)).1; linarith

/-- Lower ordering inference rule for `effectiveResistance`:
if `R̃_{ij} - R̃_{ik} < -(2 / λ₂(L_N))`, then `R_{\mathrm{eff}}(i, j) - R_{\mathrm{eff}}(i, k) < 0`.
-/
theorem effectiveResistance_lt_of_approx_sub_lt [Nontrivial V] {N : ResistorNetwork V}
    (hconn : N.Connected) {i j k : V}
    (h : approxEffectiveResistance N i j - approxEffectiveResistance N i k <
      -(2 / N.algebraicConnectivity)) :
    N.effectiveResistance i j - N.effectiveResistance i k < 0 := by
  rw [← mpEffectiveResistance_eq_effectiveResistance_of_connected hconn i j,
    ← mpEffectiveResistance_eq_effectiveResistance_of_connected hconn i k]
  exact mpEffectiveResistance_lt_of_approx_sub_lt hconn h

/-- Upper ordering inference rule for `mpEffectiveResistance`:
if `R̃_{ij} - R̃_{ik} > 2 / λ₂(L_N)`, then `R_{ij} - R_{ik} > 0`. -/
theorem mpEffectiveResistance_gt_of_approx_sub_gt [Nontrivial V] {N : ResistorNetwork V}
    (hconn : N.Connected) {i j k : V}
    (h : approxEffectiveResistance N i j - approxEffectiveResistance N i k >
      2 / N.algebraicConnectivity) :
    N.mpEffectiveResistance i j - N.mpEffectiveResistance i k > 0 := by
  have herr := (abs_le.mp (abs_sub_approxEffectiveResistance_le hconn i j k)).2; linarith

/-- Upper ordering inference rule for `effectiveResistance`:
if `R̃_{ij} - R̃_{ik} > 2 / λ₂(L_N)`, then `R_{\mathrm{eff}}(i, j) - R_{\mathrm{eff}}(i, k) > 0`. -/
theorem effectiveResistance_gt_of_approx_sub_gt [Nontrivial V] {N : ResistorNetwork V}
    (hconn : N.Connected) {i j k : V}
    (h : approxEffectiveResistance N i j - approxEffectiveResistance N i k >
      2 / N.algebraicConnectivity) :
    N.effectiveResistance i j - N.effectiveResistance i k > 0 := by
  rw [← mpEffectiveResistance_eq_effectiveResistance_of_connected hconn i j,
    ← mpEffectiveResistance_eq_effectiveResistance_of_connected hconn i k]
  exact mpEffectiveResistance_gt_of_approx_sub_gt hconn h

/-- **Threshold vacuity bound**: on any connected network with at least two vertices,
`|R̃_{ij} - R̃_{ik}| ≤ 2 / λ₂(L_N)` for all `i, j, k : V`; hence the strict threshold
`|R̃_{ij} - R̃_{ik}| > 2 / λ₂(L_N)` is never attained on any connected network. -/
theorem abs_approxEffectiveResistance_sub_le_two_div_algebraicConnectivity [Nontrivial V]
    {N : ResistorNetwork V} (hconn : N.Connected) (i j k : V) :
    |approxEffectiveResistance N i j - approxEffectiveResistance N i k| ≤
      2 / N.algebraicConnectivity := by
  have hij_nn := approxEffectiveResistance_nonneg N i j
  have hik_nn := approxEffectiveResistance_nonneg N i k
  have hij_ub := (approxEffectiveResistance_le_mpEffectiveResistance_of_connected hconn i j).trans
    (mpEffectiveResistance_le_two_div_algebraicConnectivity hconn i j)
  have hik_ub := (approxEffectiveResistance_le_mpEffectiveResistance_of_connected hconn i k).trans
    (mpEffectiveResistance_le_two_div_algebraicConnectivity hconn i k)
  rw [abs_le]; constructor <;> linarith

/-- Non-vacuous lower ordering inference rule: on a connected network, if the one-sided
underestimation error on `(i, j)` satisfies `R_{\mathrm{eff}}(i, j) - R̃_{ij} ≤ η` and
`R̃_{ij} - R̃_{ik} < -η`, then `R_{\mathrm{eff}}(i, j) - R_{\mathrm{eff}}(i, k) < 0`. -/
theorem effectiveResistance_lt_of_approx_sub_lt_of_error_le {N : ResistorNetwork V}
    (hconn : N.Connected) {i j k : V} {η : ℝ}
    (herr : N.effectiveResistance i j - approxEffectiveResistance N i j ≤ η)
    (hgap : approxEffectiveResistance N i j - approxEffectiveResistance N i k < -η) :
    N.effectiveResistance i j - N.effectiveResistance i k < 0 := by
  have := approxEffectiveResistance_le_effectiveResistance_of_connected hconn i k; linarith

/-- Non-vacuous upper ordering inference rule: on a connected network, if the one-sided
underestimation error on `(i, k)` satisfies `R_{\mathrm{eff}}(i, k) - R̃_{ik} ≤ η` and
`R̃_{ij} - R̃_{ik} > η`, then `R_{\mathrm{eff}}(i, j) - R_{\mathrm{eff}}(i, k) > 0`. -/
theorem effectiveResistance_gt_of_approx_sub_gt_of_error_le {N : ResistorNetwork V}
    (hconn : N.Connected) {i j k : V} {η : ℝ}
    (herr : N.effectiveResistance i k - approxEffectiveResistance N i k ≤ η)
    (hgap : approxEffectiveResistance N i j - approxEffectiveResistance N i k > η) :
    N.effectiveResistance i j - N.effectiveResistance i k > 0 := by
  have := approxEffectiveResistance_le_effectiveResistance_of_connected hconn i j; linarith

end SpectralResistanceBounds

/-! ### 3. Worked Four-Vertex Path Graph Example -/

/-- The four-vertex unit-conductance path network `0 - 1 - 2 - 3` on `Fin 4`. -/
def pathFourNetwork : ResistorNetwork (Fin 4) where
  conductance i j :=
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
        (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0
  conductance_nonneg i j := by split_ifs <;> norm_num
  conductance_symm i j := by fin_cases i <;> fin_cases j <;> simp
  conductance_self i := by fin_cases i <;> simp

/-- Definitional characterization of `pathFourNetwork`. -/
theorem pathFourNetwork_def :
    pathFourNetwork =
      { conductance := fun i j ↦
          if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
              (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0
        conductance_nonneg := fun i j ↦ by split_ifs <;> norm_num
        conductance_symm := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
        conductance_self := fun i ↦ by fin_cases i <;> simp } := by rfl

/-- Entrywise conductance evaluation for `pathFourNetwork`. -/
@[simp, grind =]
theorem pathFourNetwork_conductance (i j : Fin 4) :
    pathFourNetwork.conductance i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0 := by rfl

/-- `pathFourNetwork` is connected. -/
theorem pathFourNetwork_connected : pathFourNetwork.Connected := by
  have r01 : pathFourNetwork.supportGraph.Reachable 0 1 :=
    SimpleGraph.Adj.reachable (by rw [ResistorNetwork.supportGraph_adj]; simp)
  have r12 : pathFourNetwork.supportGraph.Reachable 1 2 :=
    SimpleGraph.Adj.reachable (by rw [ResistorNetwork.supportGraph_adj]; simp)
  have r23 : pathFourNetwork.supportGraph.Reachable 2 3 :=
    SimpleGraph.Adj.reachable (by rw [ResistorNetwork.supportGraph_adj]; simp)
  have r0 : ∀ v : Fin 4, pathFourNetwork.supportGraph.Reachable 0 v := fun v ↦ by
    fin_cases v <;> first | exact .rfl | exact r01 | exact r01.trans r12 |
      exact (r01.trans r12).trans r23
  exact SimpleGraph.Connected.mk fun u v ↦ (r0 u).symm.trans (r0 v)

/-- Explicit Laplacian matrix of `pathFourNetwork`. -/
theorem pathFourNetwork_laplacianMatrix :
    pathFourNetwork.laplacianMatrix =
      Matrix.of ![![1, -1, 0, 0], ![-1, 2, -1, 0], ![0, -1, 2, -1], ![0, 0, -1, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [ResistorNetwork.laplacianMatrix_apply, pathFourNetwork_conductance,
      Fin.sum_univ_four, Matrix.of_apply] <;> norm_num

private lemma pinv_eq_of_penrose {n : ℕ} (M G : Matrix (Fin n) (Fin n) ℝ)
    (h1 : M * G * M = M) (h2 : G * M * G = G)
    (h3 : (M * G).IsHermitian) (h4 : (G * M).IsHermitian) : M.pinv = G :=
  (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨h1, h2, h3, h4⟩).symm

private lemma pinv_fin2_of_mul_eq_one {M G : Matrix (Fin 2) (Fin 2) ℝ}
    (hMG : M * G = 1) (hGM : G * M = 1) : M.pinv = G :=
  pinv_eq_of_penrose M G (by rw [hMG, Matrix.one_mul]) (by rw [hGM, Matrix.one_mul])
    (by rw [hMG]; exact Matrix.isHermitian_one) (by rw [hGM]; exact Matrix.isHermitian_one)

/-- Explicit Moore–Penrose pseudoinverse of `pathFourNetwork.laplacianMatrix`. -/
theorem pathFourNetwork_pinv :
    pathFourNetwork.laplacianMatrix.pinv =
      (1 / 8 : ℝ) •
        Matrix.of ![![7, 1, -3, -5], ![1, 3, -1, -3], ![-3, -1, 3, 1], ![-5, -3, 1, 7]] := by
  rw [pathFourNetwork_laplacianMatrix]
  refine pinv_eq_of_penrose _ _ ?_ ?_
      (Matrix.IsHermitian.ext fun i j ↦ ?_) (Matrix.IsHermitian.ext fun i j ↦ ?_) <;>
    (try ext i j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma list_mergeSort_ge_eq (l : List ℝ) (hp : l.Pairwise (· ≥ ·)) :
    l.mergeSort (fun x1 x2 ↦ decide (x2 ≤ x1)) = l := by
  apply List.mergeSort_of_pairwise; simpa [decide_eq_true_eq, ge_iff_le] using hp

/-- The algebraic connectivity `λ₂(L)` of `pathFourNetwork` is `2 - √2`. -/
theorem pathFourNetwork_algebraicConnectivity :
    pathFourNetwork.algebraicConnectivity = 2 - Real.sqrt 2 := by
  rw [algebraicConnectivity_eq_eigenvalues₀]
  set L := pathFourNetwork.laplacianMatrix
  have hL := pathFourNetwork.isHermitian_laplacianMatrix
  have hchar : L.charpoly =
      (Polynomial.X - Polynomial.C (2 + Real.sqrt 2)) * (Polynomial.X - Polynomial.C 2) *
        (Polynomial.X - Polynomial.C (2 - Real.sqrt 2)) * (Polynomial.X - Polynomial.C 0) := by
    let M : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
      Matrix.of ![![Polynomial.X - 1, 1, 0, 0], ![1, Polynomial.X - 2, 1, 0],
        ![0, 1, Polynomial.X - 2, 1], ![0, 0, 1, Polynomial.X - 1]]
    have hM : L.charmatrix = M := by
      rw [show L = _ from pathFourNetwork_laplacianMatrix]
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, Polynomial.C_ofNat]
    have hdet : M.det =
        Polynomial.X * (Polynomial.X - 2) * (Polynomial.X ^ 2 - 4 * Polynomial.X + 2) := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      have hs : ∀ k : Fin 4, ∀ a b : Fin 3,
          M.submatrix Fin.succ (Fin.succAbove k) a b = M a.succ (k.succAbove b) := fun _ _ _ ↦ rfl
      simp only [Matrix.det_fin_three, hs, show Fin.succ 0 = (1 : Fin 4) from rfl,
        show Fin.succ 1 = (2 : Fin 4) from rfl, show Fin.succ 2 = (3 : Fin 4) from rfl,
        show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl,
        show (0 : Fin 4).succAbove 2 = 3 from rfl, show (1 : Fin 4).succAbove 0 = 0 from rfl,
        show (1 : Fin 4).succAbove 1 = 2 from rfl, show (1 : Fin 4).succAbove 2 = 3 from rfl,
        Fin.val_zero, Fin.val_one]
      simp [M]; ring
    rw [Matrix.charpoly, hM, hdet]
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_ofNat, map_zero]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [← Polynomial.C_pow, hsq]; simp only [Polynomial.C_ofNat]; ring
  have hroots : L.charpoly.roots = {2 + Real.sqrt 2, 2, 2 - Real.sqrt 2, 0} := by
    rw [hchar]
    have hne12 := mul_ne_zero (Polynomial.X_sub_C_ne_zero (2 + Real.sqrt 2))
      (Polynomial.X_sub_C_ne_zero (2 : ℝ))
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne12 (Polynomial.X_sub_C_ne_zero _))
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul (mul_ne_zero hne12 (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul hne12, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp [Multiset.insert_eq_cons]
  have hsort := hL.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots] at hsort
  have hs1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpair : ([2 + Real.sqrt 2, 2, 2 - Real.sqrt 2, 0] : List ℝ).Pairwise (· ≥ ·) := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_cons.mpr ⟨by simp, List.Pairwise.nil⟩⟩⟩⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> linarith
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> linarith
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; linarith
  have hlist : List.ofFn hL.eigenvalues₀ = [2 + Real.sqrt 2, 2, 2 - Real.sqrt 2, 0] := by
    rw [← hsort]
    have hmap : Multiset.map (RCLike.re : ℝ → ℝ) {2 + Real.sqrt 2, 2, 2 - Real.sqrt 2, 0} =
        ((2 + Real.sqrt 2) ::ₘ (2 : ℝ) ::ₘ (2 - Real.sqrt 2) ::ₘ {0}) := by
      simp [Multiset.insert_eq_cons]
    rw [hmap]; exact list_mergeSort_ge_eq _ hpair
  have hget := congrArg (fun l : List ℝ ↦ l[2]?) hlist
  have hidx : (List.ofFn hL.eigenvalues₀)[2]? =
      some (hL.eigenvalues₀ ⟨2, by rw [Fintype.card_fin]; norm_num⟩) := by
    rw [List.getElem?_ofFn]; simp
  rw [hidx] at hget; exact Option.some.inj hget

/-- Spectral error threshold `2 / λ₂(L) = 2 + √2` for `pathFourNetwork`. -/
theorem pathFourNetwork_two_div_algebraicConnectivity :
    2 / pathFourNetwork.algebraicConnectivity = 2 + Real.sqrt 2 := by
  rw [pathFourNetwork_algebraicConnectivity]
  have hs2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hne : 2 - Real.sqrt 2 ≠ 0 := by linarith
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hne]; linarith

/-- Exact effective resistances on `pathFourNetwork`: `R_{01} = 1`, `R_{02} = 2`, `R_{03} = 3`. -/
theorem pathFourNetwork_mpEffectiveResistance :
    pathFourNetwork.mpEffectiveResistance 0 1 = 1 ∧
      pathFourNetwork.mpEffectiveResistance 0 2 = 2 ∧
      pathFourNetwork.mpEffectiveResistance 0 3 = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [mpEffectiveResistance_eq_pinv, pathFourNetwork_pinv]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, unitDemand_def]; norm_num

/-- Thomson effective resistances on `pathFourNetwork`: `R_{01} = 1`, `R_{02} = 2`, `R_{03} = 3`. -/
theorem pathFourNetwork_effectiveResistance :
    pathFourNetwork.effectiveResistance 0 1 = 1 ∧
      pathFourNetwork.effectiveResistance 0 2 = 2 ∧
      pathFourNetwork.effectiveResistance 0 3 = 3 := by
  simp_rw [← ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected
    pathFourNetwork_connected]
  exact pathFourNetwork_mpEffectiveResistance

/-- Principal-submatrix resistance approximations on `pathFourNetwork`:
`R̃_{01} = 1`, `R̃_{02} = 3 / 2`, `R̃_{03} = 2`. -/
theorem pathFourNetwork_approxEffectiveResistance :
    approxEffectiveResistance pathFourNetwork 0 1 = 1 ∧
      approxEffectiveResistance pathFourNetwork 0 2 = 3 / 2 ∧
      approxEffectiveResistance pathFourNetwork 0 3 = 2 := by
  set L₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, -1, 0, 0], ![-1, 2, -1, 0], ![0, -1, 2, -1], ![0, 0, -1, 1]]
  have hL₀ : pathFourNetwork.laplacianMatrix = L₀ := pathFourNetwork_laplacianMatrix
  refine ⟨?_, ?_, ?_⟩ <;> rw [approxEffectiveResistance_def, hL₀]
  · have hsub : L₀.submatrix ![0, 1] ![0, 1] = Matrix.of ![![1, -1], ![-1, 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hsub, pinv_fin2_of_mul_eq_one (G := Matrix.of ![![2, 1], ![1, 1]])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          norm_num)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          norm_num)]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  · have hsub : L₀.submatrix ![0, 2] ![0, 2] = Matrix.of ![![1, 0], ![0, 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hsub, pinv_fin2_of_mul_eq_one (G := Matrix.of ![![1, 0], ![0, (1 / 2 : ℝ)]])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  · have hsub : L₀.submatrix ![0, 3] ![0, 3] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L₀]
    rw [hsub, Matrix.pinv_one]; simp [dotProduct, Matrix.one_mulVec, Fin.sum_univ_two]; norm_num

/-- Concrete verification of underestimates, additive error bounds, and ordering inference on
`pathFourNetwork`. -/
theorem pathFourNetwork_estimate_summary :
    let ε01 := pathFourNetwork.mpEffectiveResistance 0 1 -
      approxEffectiveResistance pathFourNetwork 0 1
    let ε02 := pathFourNetwork.mpEffectiveResistance 0 2 -
      approxEffectiveResistance pathFourNetwork 0 2
    let ε03 := pathFourNetwork.mpEffectiveResistance 0 3 -
      approxEffectiveResistance pathFourNetwork 0 3
    ε01 = 0 ∧ ε02 = 1 / 2 ∧ ε03 = 1 ∧
      0 ≤ ε01 ∧ ε01 ≤ 2 / pathFourNetwork.algebraicConnectivity ∧
      0 ≤ ε02 ∧ ε02 ≤ 2 / pathFourNetwork.algebraicConnectivity ∧
      0 ≤ ε03 ∧ ε03 ≤ 2 / pathFourNetwork.algebraicConnectivity ∧
      ∀ i j k : Fin 4,
        |(approxEffectiveResistance pathFourNetwork i j -
            approxEffectiveResistance pathFourNetwork i k) -
          (pathFourNetwork.mpEffectiveResistance i j -
            pathFourNetwork.mpEffectiveResistance i k)| ≤
          2 / pathFourNetwork.algebraicConnectivity ∧
        (approxEffectiveResistance pathFourNetwork i j -
            approxEffectiveResistance pathFourNetwork i k <
          -(2 / pathFourNetwork.algebraicConnectivity) →
          pathFourNetwork.mpEffectiveResistance i j -
            pathFourNetwork.mpEffectiveResistance i k < 0) ∧
        (approxEffectiveResistance pathFourNetwork i j -
            approxEffectiveResistance pathFourNetwork i k >
          2 / pathFourNetwork.algebraicConnectivity →
          pathFourNetwork.mpEffectiveResistance i j -
            pathFourNetwork.mpEffectiveResistance i k > 0) := by
  have hconn := pathFourNetwork_connected
  obtain ⟨r01, r02, r03⟩ := pathFourNetwork_mpEffectiveResistance
  obtain ⟨a01, a02, a03⟩ := pathFourNetwork_approxEffectiveResistance
  let b := zero_le_sub_approxEffectiveResistance_le hconn
  exact ⟨by linarith, by linarith, by linarith, (b 0 1).1, (b 0 1).2, (b 0 2).1, (b 0 2).2,
    (b 0 3).1, (b 0 3).2, fun i j k ↦ ⟨abs_sub_approxEffectiveResistance_le hconn i j k,
      mpEffectiveResistance_lt_of_approx_sub_lt hconn,
      mpEffectiveResistance_gt_of_approx_sub_gt hconn⟩⟩

/-- Non-vacuous joint witness for `effectiveResistance_lt_of_approx_sub_lt_of_error_le` on
`pathFourNetwork` with `i = 0`, `j = 1`, `k = 3`, and error budget `η = 1 / 2`. -/
theorem pathFourNetwork_nonvacuous_ordering_witness :
    pathFourNetwork.Connected ∧
      pathFourNetwork.effectiveResistance 0 1 -
          approxEffectiveResistance pathFourNetwork 0 1 ≤ 1 / 2 ∧
      approxEffectiveResistance pathFourNetwork 0 1 -
          approxEffectiveResistance pathFourNetwork 0 3 < -(1 / 2) ∧
      pathFourNetwork.effectiveResistance 0 1 -
          pathFourNetwork.effectiveResistance 0 3 < 0 := by
  have hconn := pathFourNetwork_connected
  obtain ⟨r01, _, _⟩ := pathFourNetwork_effectiveResistance
  obtain ⟨a01, _, a03⟩ := pathFourNetwork_approxEffectiveResistance
  have herr : pathFourNetwork.effectiveResistance 0 1 -
      approxEffectiveResistance pathFourNetwork 0 1 ≤ 1 / 2 := by linarith
  have hgap : approxEffectiveResistance pathFourNetwork 0 1 -
      approxEffectiveResistance pathFourNetwork 0 3 < -(1 / 2) := by linarith
  exact ⟨hconn, herr, hgap, effectiveResistance_lt_of_approx_sub_lt_of_error_le hconn herr hgap⟩

end Papers.arxiv_2602_00386

end
