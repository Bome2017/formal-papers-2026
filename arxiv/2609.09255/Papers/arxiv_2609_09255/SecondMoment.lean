module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meher Chaitanya, Cameron Musco, Aristides
   Gionis, "CAST: Canonical Approximate Schur Tree for Approximate Cholesky on Graphs",
   arXiv:2609.09255 (v1), https://arxiv.org/abs/2609.09255v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09255.LocalTheory

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Local Second-Moment Certificate for the CAST-`ρ` Update

Formalizes the normalized local second-moment analysis of the `CAST-ρ` update in
*CAST: Canonical Approximate Schur Tree for Approximate Cholesky on Graphs*
(`arXiv:2609.09255v1`) under standard Lean axioms.

## Main declarations

- `schurRangeProj`, `isHermitian_schurRangeProj`, `schurRangeProj_mul_self`,
  `posSemidef_schurRangeProj`, `normalizedOp_schurCliqueLaplacian_self`,
  `schurRangeProj_add_allOnes`, `schurRangeProj_ne_zero`: orthogonal range projection `Π_{K_v}`.
- `castNormalizedAtom`, `isHermitian_castNormalizedAtom`, `castNormalizedAtom_nonneg`,
  `castNormalizedAtom_le_inv_rho_rangeProj`, `castNormalizedAtom_mul_self`,
  `castNormalizedAtom_bounds_and_sq`, `spectralNorm_castNormalizedAtom_eq_inv_rho`: normalized
  auxiliary-edge contribution `A_e`, bounds `0 ≤ A_e ≤ (1 / ρ) • Π_{K_v}`, `A_e^2 = (1 / ρ) • A_e`,
  and cross-block spectral norm `‖A_e‖ = 1 / ρ`.
- `wustEdgeIndicator`, `wustExpectation_wustEdgeIndicator`,
  `wustExpectation_centered_wustEdgeIndicator_mul`, `wust_indicator_cov_eq_diagonal_sub_hadamard`,
  `wust_indicator_cov_le_diagonal`: covariance domination `Cov(X) ≤ diag(p)` for weighted random
  spanning-tree edge indicators.
- `castNormalizedError`, `isHermitian_castNormalizedError`,
  `castNormalizedError_eq_sum_centered_atoms`, `wustExpectation_castNormalizedError_eq_zero`,
  `wustExpectation_castNormalizedError_sq_le_sum_sq`, `sum_wustEdgeProb_smul_castNormalizedAtom`,
  `wustExpectation_castNormalizedError_sq_le`, `cast_local_second_moment`,
  `wustExpectation_castNormalizedError_sq_le_rho_one`: normalized local Schur error `Y_v` and
  `𝔼[Y_v] = 0`, `𝔼[Y_v^2] ≤ (1 / ρ) • Π_{K_v}` for all `1 ≤ d` and `1 ≤ ρ`.
- `cast_second_moment_fin_three_rho_two_witness`, `cast_second_moment_fin_three_rho_one_witness`:
  concrete non-vacuity witnesses on `d = 3`, `a = ![1, 2, 3]`, `ρ ∈ {1, 2}`.

## Source correspondence

`Preprint.tex` (`arXiv:2609.09255v1`):
- `\label{ssec:second-moment}` (`§4.3, L724–806`): `schurRangeProj`, `isHermitian_schurRangeProj`,
  `schurRangeProj_mul_self`, `posSemidef_schurRangeProj`, `normalizedOp_schurCliqueLaplacian_self`,
  `schurRangeProj_add_allOnes`, `schurRangeProj_ne_zero`, `castNormalizedAtom`,
  `castNormalizedError`.
- `\label{lem:atom-bound}`, `\label{app:atom_bound}` (`§4.3, L750–759`,
  `Appendix B.7, L1442–1480`): `castNormalizedAtom_mk_of_same_terminal`,
  `isHermitian_castNormalizedAtom`, `castNormalizedAtom_nonneg`,
  `castNormalizedAtom_le_inv_rho_rangeProj`, `castNormalizedAtom_mul_self`,
  `castNormalizedAtom_bounds_and_sq`, `spectralNorm_castNormalizedAtom_eq_inv_rho`.
- `\label{lem:dpp}`, `\label{app:dpp}` (`§4.3, L768–778`, `Appendix B.8, L1482–1507`):
  `wustEdgeIndicator`, `wustExpectation_wustEdgeIndicator`,
  `wustExpectation_centered_wustEdgeIndicator_mul`, `wust_indicator_cov_eq_diagonal_sub_hadamard`,
  `wust_indicator_cov_le_diagonal`.
- `\label{thm:local-second-moment}`, `\label{app:local-second-moment}` (`§4.3, L785–804`,
  `Appendix B.9, L1509–1565`): `isHermitian_castNormalizedError`,
  `castNormalizedError_eq_sum_centered_atoms`, `wustExpectation_castNormalizedError_eq_zero`,
  `wustExpectation_castNormalizedError_sq_le_sum_sq`, `sum_wustEdgeProb_smul_castNormalizedAtom`,
  `wustExpectation_castNormalizedError_sq_le`, `cast_local_second_moment`,
  `wustExpectation_castNormalizedError_sq_le_rho_one`,
  `cast_second_moment_fin_three_rho_two_witness`, `cast_second_moment_fin_three_rho_one_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09255

open Matrix SimpleGraph ElectricalNetwork
open scoped MatrixOrder BigOperators

/-! ### 1. Range Projector `Π_{K_v}` and Normalized Auxiliary-Edge Atoms `A_e` -/

section AtomBound

private lemma isHermitian_smul_real {V : Type*} {M : Matrix V V ℝ} (hM : M.IsHermitian) (c : ℝ) :
    (c • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.eq]

private lemma dotProduct_mul_self_mulVec {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (z : V → ℝ) : z ⬝ᵥ ((A * A) *ᵥ z) = (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := by
  have hsym : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]

private lemma posSemidef_schurCliqueLaplacian {d : ℕ} (a : Fin d → ℝ) :
    (schurCliqueLaplacian a).PosSemidef := by
  rw [schurCliqueLaplacian_def]; exact (schurCliqueNetwork a).posSemidef_laplacianMatrix

private lemma isHermitian_schurCliqueLaplacian {d : ℕ} (a : Fin d → ℝ) :
    (schurCliqueLaplacian a).IsHermitian := (posSemidef_schurCliqueLaplacian a).isHermitian

/-- Orthogonal projection `Π_{K_v}` onto the range of the pivot Schur-clique Laplacian `K_v`. -/
noncomputable def schurRangeProj {d : ℕ} (a : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (schurCliqueLaplacian a).hermitianRangeProj

/-- Definitional unfolding of `schurRangeProj a` as `(schurCliqueLaplacian a).hermitianRangeProj`.
-/
theorem schurRangeProj_def {d : ℕ} (a : Fin d → ℝ) :
    schurRangeProj a = (schurCliqueLaplacian a).hermitianRangeProj := by rw [schurRangeProj]

/-- The Schur-clique range projector `Π_{K_v}` is symmetric (Hermitian). -/
theorem isHermitian_schurRangeProj {d : ℕ} (a : Fin d → ℝ) : (schurRangeProj a).IsHermitian := by
  rw [schurRangeProj_def]; exact Matrix.isHermitian_hermitianRangeProj (schurCliqueLaplacian a)

/-- The Schur-clique range projector `Π_{K_v}` is idempotent: `Π_{K_v} * Π_{K_v} = Π_{K_v}`. -/
@[simp]
theorem schurRangeProj_mul_self {d : ℕ} (a : Fin d → ℝ) :
    schurRangeProj a * schurRangeProj a = schurRangeProj a := by
  rw [schurRangeProj_def]; exact Matrix.hermitianRangeProj_mul_self (schurCliqueLaplacian a)

/-- The Schur-clique range projector `Π_{K_v}` is positive semidefinite. -/
theorem posSemidef_schurRangeProj {d : ℕ} (a : Fin d → ℝ) : (schurRangeProj a).PosSemidef := by
  have hfac : schurRangeProj a =
      (schurRangeProj a)ᴴ * (1 : Matrix (Fin d) (Fin d) ℝ) * schurRangeProj a := by
    rw [(isHermitian_schurRangeProj a).eq, Matrix.mul_one, schurRangeProj_mul_self]
  rw [hfac]; exact Matrix.PosSemidef.one.conjTranspose_mul_mul_same (schurRangeProj a)

/-- Conjugating `K_v` by `K_v^{+/2}` yields `Π_{K_v}`. -/
theorem normalizedOp_schurCliqueLaplacian_self {d : ℕ} (a : Fin d → ℝ) :
    normalizedOp (schurCliqueLaplacian a) (schurCliqueLaplacian a) = schurRangeProj a := by
  rw [schurRangeProj_def]
  exact normalizedOp_self_eq_hermitianRangeProj (posSemidef_schurCliqueLaplacian a)

/-- For `1 ≤ d` and `a > 0`, `Π_{K_v}` is the orthogonal projection onto `1_d^⊥`:
`schurRangeProj a + d⁻¹ • allOnesMatrix (Fin d) = 1`. -/
theorem schurRangeProj_add_allOnes {d : ℕ} (hd : 1 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) : schurRangeProj a + (d : ℝ)⁻¹ • allOnesMatrix (Fin d) = 1 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hconn : (schurCliqueNetwork a).Connected := by
    rw [ResistorNetwork.connected_iff]
    suffices (schurCliqueNetwork a).supportGraph = (⊤ : SimpleGraph (Fin d)) by
      rw [this]; exact SimpleGraph.connected_top
    ext i j; rw [ResistorNetwork.supportGraph_adj, SimpleGraph.top_adj]
    by_cases hij : i = j
    · subst hij; simp [ResistorNetwork.conductance_self]
    · rw [schurCliqueNetwork_conductance_of_ne ha hij]
      exact iff_of_true (div_pos (mul_pos (ha i) (ha j)) (weightSum_pos ha)) hij
  have h := (schurCliqueNetwork a).hermitianRangeProj_laplacianMatrix_add_allOnes hconn
  rwa [Fintype.card_fin, ← schurCliqueLaplacian_def, ← schurRangeProj_def] at h

/-- When `2 ≤ d` and `a > 0`, the Schur-clique range projector `Π_{K_v}` is nonzero. -/
theorem schurRangeProj_ne_zero {d : ℕ} (hd : 2 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) : schurRangeProj a ≠ 0 := by
  intro h0
  have h1 := schurRangeProj_add_allOnes (by omega : 1 ≤ d) ha
  rw [h0, zero_add] at h1
  have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ :=
    fun heq ↦ Nat.zero_ne_one (congrArg Fin.val heq)
  have hent := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨1, by omega⟩
  simp only [Matrix.smul_apply, allOnesMatrix_apply, smul_eq_mul, mul_one,
    Matrix.one_apply_ne hne, inv_eq_zero] at hent
  exact (Nat.cast_ne_zero.mpr (by omega) : (d : ℝ) ≠ 0) hent

/-- Normalized auxiliary-edge contribution `A_e = K_v^{+/2} H_e K_v^{+/2}` in the energy geometry
of `K_v`. -/
noncomputable def castNormalizedAtom {d ρ : ℕ} (a : Fin d → ℝ)
    (e : Sym2 (AuxVertex d ρ)) : Matrix (Fin d) (Fin d) ℝ :=
  normalizedOp (schurCliqueLaplacian a) (castAtomMatrix a e)

/-- Definitional unfolding of `castNormalizedAtom a e`. -/
theorem castNormalizedAtom_def {d ρ : ℕ} (a : Fin d → ℝ) (e : Sym2 (AuxVertex d ρ)) :
    castNormalizedAtom a e = normalizedOp (schurCliqueLaplacian a) (castAtomMatrix a e) := by
  rw [castNormalizedAtom]

/-- Within-block auxiliary edges (`φ(p) = φ(q)`) satisfy `A_{s(p, q)} = 0`. -/
theorem castNormalizedAtom_mk_of_same_terminal {d ρ : ℕ} (a : Fin d → ℝ)
    {p q : AuxVertex d ρ} (h : auxTerminal p = auxTerminal q) :
    castNormalizedAtom a s(p, q) = 0 := by
  rw [castNormalizedAtom_def, castAtomMatrix_mk_of_same_terminal a h, normalizedOp_zero]

private lemma isHermitian_castAtomMatrix {d ρ : ℕ} (a : Fin d → ℝ) (e : Sym2 (AuxVertex d ρ)) :
    (castAtomMatrix a e).IsHermitian := by
  induction e using Sym2.ind with
  | _ p q => rw [castAtomMatrix_mk]; exact isHermitian_smul_real (isHermitian_rankOnePair _ _) _

/-- Every normalized auxiliary-edge matrix `A_e` is symmetric (Hermitian). -/
theorem isHermitian_castNormalizedAtom {d ρ : ℕ} (a : Fin d → ℝ) (e : Sym2 (AuxVertex d ρ)) :
    (castNormalizedAtom a e).IsHermitian := by
  rw [castNormalizedAtom_def]; exact isHermitian_normalizedOp _ (isHermitian_castAtomMatrix a e)

private lemma normalizedOp_smul_rankOnePair {V : Type*} [Fintype V] [DecidableEq V]
    (K : Matrix V V ℝ) (c : ℝ) (i j : V) :
    normalizedOp K (c • rankOnePair i j) =
      c • Matrix.vecMulVec (CFC.sqrt K.hermitianPseudoInverse *ᵥ unitDemand i j)
        (CFC.sqrt K.hermitianPseudoInverse *ᵥ unitDemand i j) := by
  have hSsym : (CFC.sqrt K.hermitianPseudoInverse)ᵀ = CFC.sqrt K.hermitianPseudoInverse := by
    simpa [Matrix.IsHermitian] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K.hermitianPseudoInverse)).isHermitian
  rw [normalizedOp_smul, normalizedOp_def, rankOnePair_eq_vecMulVec_unitDemand]; congr 1; ext x y
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum, eq_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hSky : CFC.sqrt K.hermitianPseudoInverse k y = CFC.sqrt K.hermitianPseudoInverse y k := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSsym y) k
  rw [hSky]; ring

private lemma hermitianRangeProj_mul_sqrt_pseudoInverse {V : Type*} [Fintype V] [DecidableEq V]
    {K : Matrix V V ℝ} (hK : K.PosSemidef) :
    K.hermitianRangeProj * CFC.sqrt K.hermitianPseudoInverse =
      CFC.sqrt K.hermitianPseudoInverse := by
  let S := CFC.sqrt K.hermitianPseudoInverse
  have hSherm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hRangeS : S.hermitianRangeProj = K.hermitianRangeProj := by
    rw [Matrix.hermitianRangeProj_cfc_sqrt (Matrix.posSemidef_hermitianPseudoInverse hK),
      Matrix.hermitianRangeProj_def,
      Matrix.hermitianPseudoInverse_hermitianPseudoInverse hK.isHermitian,
      (K.commute_hermitianPseudoInverse).symm.eq, ← Matrix.hermitianRangeProj_def]
  change K.hermitianRangeProj * S = S; rw [← hRangeS]; exact Matrix.hermitianRangeProj_mul_eq hSherm

private lemma castNormalizedAtom_cross_block_eq {d ρ : ℕ} (hρ : 1 ≤ ρ) {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) {p q : AuxVertex d ρ} (hpq : auxTerminal p ≠ auxTerminal q) :
    let K := schurCliqueLaplacian a
    let u := CFC.sqrt K.hermitianPseudoInverse *ᵥ unitDemand (auxTerminal p) (auxTerminal q)
    let c := (1 / (ρ : ℝ)) * (a p.1 * a q.1 / (a p.1 + a q.1))
    0 < c ∧ castNormalizedAtom a s(p, q) = c • Matrix.vecMulVec u u ∧
      c * (u ⬝ᵥ u) = 1 / (ρ : ℝ) ∧ schurRangeProj a *ᵥ u = u := by
  intro K u c
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hap := ha p.1; have haq := ha q.1; have hsum_pos := add_pos hap haq
  have hc_pos : 0 < c := mul_pos (div_pos one_pos hρ_pos) (div_pos (mul_pos hap haq) hsum_pos)
  have hA : castNormalizedAtom a s(p, q) = c • Matrix.vecMulVec u u := by
    rw [castNormalizedAtom_def, castAtomMatrix_mk, castAtomConductance_eq hρ a p q]
    exact normalizedOp_smul_rankOnePair K c (auxTerminal p) (auxTerminal q)
  let S := CFC.sqrt K.hermitianPseudoInverse
  have hKpsd := posSemidef_schurCliqueLaplacian a
  have hSherm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hSsq := CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_hermitianPseudoInverse hKpsd).nonneg
  let b := unitDemand (auxTerminal p) (auxTerminal q)
  have hu_norm : u ⬝ᵥ u = 1 / a p.1 + 1 / a q.1 := by
    rw [← dotProduct_mul_self_mulVec hSherm b, hSsq, schurCliqueLaplacian_def a,
      ← ResistorNetwork.mpEffectiveResistance_def, mpEffectiveResistance_schurClique ha hpq,
      auxTerminal_def, auxTerminal_def]
  have hcu : c * (u ⬝ᵥ u) = 1 / (ρ : ℝ) := by
    rw [hu_norm]; dsimp only [c]; field_simp [hρ_pos.ne', hap.ne', haq.ne', hsum_pos.ne']; ring
  have hproj : schurRangeProj a *ᵥ u = u := by
    rw [schurRangeProj_def]; change K.hermitianRangeProj *ᵥ (S *ᵥ b) = S *ᵥ b
    rw [Matrix.mulVec_mulVec, hermitianRangeProj_mul_sqrt_pseudoInverse hKpsd]
  exact ⟨hc_pos, hA, hcu, hproj⟩

/-- Every normalized auxiliary-edge contribution `A_e` is positive semidefinite (`0 ≤ A_e`). -/
theorem castNormalizedAtom_nonneg {d ρ : ℕ} {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i)
    (e : Sym2 (AuxVertex d ρ)) : 0 ≤ castNormalizedAtom a e := by
  rw [Matrix.nonneg_iff_posSemidef, castNormalizedAtom_def]
  refine posSemidef_normalizedOp _ ?_
  induction e using Sym2.ind with
  | _ p q =>
    rw [castAtomMatrix_mk]
    have hcp : 0 ≤ auxConductance a p := by
      rw [auxConductance_def]; exact div_nonneg (ha p.1).le (Nat.cast_nonneg ρ)
    have hcq : 0 ≤ auxConductance a q := by
      rw [auxConductance_def]; exact div_nonneg (ha q.1).le (Nat.cast_nonneg ρ)
    exact (posSemidef_rankOnePair _ _).smul (div_nonneg (mul_nonneg hcp hcq) (add_nonneg hcp hcq))

/-- For every `ρ ≥ 1`, positive terminal conductances `a > 0`, and auxiliary pair `e`,
`A_e ≤ (1 / ρ) • Π_{K_v}` in the Loewner order. -/
theorem castNormalizedAtom_le_inv_rho_rangeProj {d ρ : ℕ} (hρ : 1 ≤ ρ) {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) (e : Sym2 (AuxVertex d ρ)) :
    castNormalizedAtom a e ≤ (1 / (ρ : ℝ)) • schurRangeProj a := by
  induction e using Sym2.ind with
  | _ p q =>
    by_cases hpq : auxTerminal p = auxTerminal q
    · rw [castNormalizedAtom_mk_of_same_terminal a hpq, Matrix.nonneg_iff_posSemidef]
      exact (posSemidef_schurRangeProj a).smul (by positivity)
    · obtain ⟨hc_pos, hA, hcu, hproj⟩ := castNormalizedAtom_cross_block_eq hρ ha hpq
      let K := schurCliqueLaplacian a
      let u := CFC.sqrt K.hermitianPseudoInverse *ᵥ unitDemand (auxTerminal p) (auxTerminal q)
      let c := (1 / (ρ : ℝ)) * (a p.1 * a q.1 / (a p.1 + a q.1))
      rw [Matrix.le_iff]
      have hH := (isHermitian_smul_real (isHermitian_schurRangeProj a) (1 / (ρ : ℝ))).sub
        (isHermitian_castNormalizedAtom a s(p, q))
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦ ?_
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, hA]
      have hquad_u : z ⬝ᵥ ((c • Matrix.vecMulVec u u) *ᵥ z) = c * (u ⬝ᵥ z) ^ 2 := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      let P := schurRangeProj a
      have hPsym : Pᵀ = P := by simpa [Matrix.IsHermitian] using isHermitian_schurRangeProj a
      let w := P *ᵥ z
      change P *ᵥ u = u at hproj
      have huz : u ⬝ᵥ z = u ⬝ᵥ w := by
        nth_rw 1 [← hproj]
        rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, hPsym]
      have hww : w ⬝ᵥ w = z ⬝ᵥ (P *ᵥ z) := by
        rw [← dotProduct_mul_self_mulVec (isHermitian_schurRangeProj a) z, schurRangeProj_mul_self]
      have hcs : (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := by
        simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
      calc z ⬝ᵥ ((c • Matrix.vecMulVec u u) *ᵥ z)
          = c * (u ⬝ᵥ w) ^ 2 := by rw [hquad_u, huz]
        _ ≤ c * ((u ⬝ᵥ u) * (w ⬝ᵥ w)) := mul_le_mul_of_nonneg_left hcs hc_pos.le
        _ = (c * (u ⬝ᵥ u)) * (w ⬝ᵥ w) := by ring
        _ = z ⬝ᵥ (((1 / (ρ : ℝ)) • P) *ᵥ z) := by
            rw [hcu, hww, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Scaled idempotence of normalized auxiliary-edge contributions: `A_e * A_e = (1 / ρ) • A_e`. -/
theorem castNormalizedAtom_mul_self {d ρ : ℕ} (hρ : 1 ≤ ρ) {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) (e : Sym2 (AuxVertex d ρ)) :
    castNormalizedAtom a e * castNormalizedAtom a e = (1 / (ρ : ℝ)) • castNormalizedAtom a e := by
  induction e using Sym2.ind with
  | _ p q =>
    by_cases hpq : auxTerminal p = auxTerminal q
    · rw [castNormalizedAtom_mk_of_same_terminal a hpq, Matrix.mul_zero, smul_zero]
    · obtain ⟨_, hA, hcu, _⟩ := castNormalizedAtom_cross_block_eq hρ ha hpq
      let K := schurCliqueLaplacian a
      let u := CFC.sqrt K.hermitianPseudoInverse *ᵥ unitDemand (auxTerminal p) (auxTerminal q)
      let c := (1 / (ρ : ℝ)) * (a p.1 * a q.1 / (a p.1 + a q.1))
      rw [hA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.vecMulVec_mul_vecMulVec,
        Matrix.vecMulVec_smul, smul_smul, smul_smul]; congr 1
      calc c * c * (u ⬝ᵥ u) = (c * (u ⬝ᵥ u)) * c := by ring
        _ = 1 / (ρ : ℝ) * c := by rw [hcu]

/-- Combined normalized auxiliary-edge certificate: `0 ≤ A_e ≤ (1 / ρ) • Π_{K_v}` and
`A_e^2 = (1 / ρ) • A_e`. -/
theorem castNormalizedAtom_bounds_and_sq {d ρ : ℕ} (hρ : 1 ≤ ρ) {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) (e : Sym2 (AuxVertex d ρ)) :
    0 ≤ castNormalizedAtom a e ∧ castNormalizedAtom a e ≤ (1 / (ρ : ℝ)) • schurRangeProj a ∧
      castNormalizedAtom a e * castNormalizedAtom a e = (1 / (ρ : ℝ)) • castNormalizedAtom a e :=
  ⟨castNormalizedAtom_nonneg ha e, castNormalizedAtom_le_inv_rho_rangeProj hρ ha e,
    castNormalizedAtom_mul_self hρ ha e⟩

/-- Every cross-block auxiliary edge (`φ(p) ≠ φ(q)`) has exact normalized spectral norm `1 / ρ`. -/
theorem spectralNorm_castNormalizedAtom_eq_inv_rho {d ρ : ℕ} (hρ : 1 ≤ ρ) {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) {p q : AuxVertex d ρ} (hpq : auxTerminal p ≠ auxTerminal q) :
    Matrix.spectralNorm (castNormalizedAtom a s(p, q)) = 1 / (ρ : ℝ) := by
  obtain ⟨hc_pos, hA, hcu, _⟩ := castNormalizedAtom_cross_block_eq hρ ha hpq
  rw [hA, spectralNorm_smul_vecMulVec_self hc_pos.le, hcu]

end AtomBound

/-! ### 2. Determinantal Covariance Domination for WUST Edge Indicators -/

section CovarianceDomination

variable {V : Type*}

/-- Edge-inclusion indicator `X_e(T) = 1_{e ∈ E(T)}` of an unordered pair `e` in a graph `T`. -/
noncomputable def wustEdgeIndicator (e : Sym2 V) (T : SimpleGraph V) : ℝ :=
  @ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `wustEdgeIndicator e T`. -/
theorem wustEdgeIndicator_def (e : Sym2 V) (T : SimpleGraph V) :
    wustEdgeIndicator e T = @ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) 1 0 := by
  rw [wustEdgeIndicator]

private lemma wustEdgeIndicator_of_mem {e : Sym2 V} {T : SimpleGraph V} (h : e ∈ T.edgeSet) :
    wustEdgeIndicator e T = 1 := by rw [wustEdgeIndicator_def]; simp only [h, ↓reduceIte]

private lemma wustEdgeIndicator_of_not_mem {e : Sym2 V} {T : SimpleGraph V} (h : e ∉ T.edgeSet) :
    wustEdgeIndicator e T = 0 := by rw [wustEdgeIndicator_def]; simp only [h, ↓reduceIte]

variable [Fintype V]

private lemma wustExpectation_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (F₁ F₂ : SimpleGraph V → E) :
    wustExpectation G w (fun T ↦ F₁ T - F₂ T) =
      wustExpectation G w F₁ - wustExpectation G w F₂ := by
  simp only [wustExpectation_def, smul_sub, Finset.sum_sub_distrib]

private lemma wustExpectation_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (c : ℝ) (F : SimpleGraph V → E) :
    wustExpectation G w (fun T ↦ c • F T) = c • wustExpectation G w F := by
  rw [wustExpectation_def, wustExpectation_def]
  have hsum : (∑ T ∈ G.spanningTrees, T.spanningTreeWeight w • (c • F T)) =
      c • ∑ T ∈ G.spanningTrees, T.spanningTreeWeight w • F T := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun T _ ↦ smul_comm _ _ _
  rw [hsum, smul_comm]

private lemma wustExpectation_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (s : Finset ι) (F : ι → SimpleGraph V → E) :
    wustExpectation G w (fun T ↦ ∑ i ∈ s, F i T) = ∑ i ∈ s, wustExpectation G w (F i) := by
  rw [wustExpectation_def]; simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.smul_sum, ← wustExpectation_def]

private lemma wustExpectation_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    {G : SimpleGraph V} (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (x : E) : wustExpectation G w (fun _ ↦ x) = x := by
  have hZ : 0 < G.spanningTreePartitionFun w := hG.spanningTreePartitionFun_pos hw
  rw [wustExpectation_def, ← Finset.sum_smul, ← SimpleGraph.spanningTreePartitionFun_def,
    smul_smul, inv_mul_cancel₀ hZ.ne', one_smul]

/-- Under `wustExpectation G w`, the expectation of `X_e` equals `G.wustEdgeProb w e`. -/
theorem wustExpectation_wustEdgeIndicator (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V) :
    wustExpectation G w (wustEdgeIndicator e) = G.wustEdgeProb w e := by
  rw [wustExpectation_def, SimpleGraph.wustEdgeProb_def, div_eq_inv_mul, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [wustEdgeIndicator_def, smul_eq_mul]
  by_cases he : e ∈ T.edgeSet <;> simp only [he, ↓reduceIte, mul_one, mul_zero]

private lemma wustExpectation_wustEdgeIndicator_mul (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (e f : Sym2 V) :
    wustExpectation G w (fun T ↦ wustEdgeIndicator e T * wustEdgeIndicator f T) =
      G.wustPairProb w e f := by
  rw [wustExpectation_def, SimpleGraph.wustPairProb_def, div_eq_inv_mul, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [wustEdgeIndicator_def, wustEdgeIndicator_def, smul_eq_mul]
  by_cases he : e ∈ T.edgeSet <;> by_cases hf : f ∈ T.edgeSet <;>
    simp only [he, hf, and_self, and_true, and_false, ↓reduceIte, mul_one, mul_zero]

/-- On a connected weighted graph `(G, w)` with positive edge weights, the centered covariance
`𝔼[(X_e - p_e)(X_f - p_f)]` under `wustExpectation G w` equals `G.wustCovMatrix w e f`. -/
theorem wustExpectation_centered_wustEdgeIndicator_mul {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (e f : G.edgeFinset) :
    wustExpectation G w
        (fun T ↦ (wustEdgeIndicator e.1 T - G.wustEdgeProb w e.1) *
          (wustEdgeIndicator f.1 T - G.wustEdgeProb w f.1)) =
      G.wustCovMatrix w e f := by
  let pe := G.wustEdgeProb w e.1; let pf := G.wustEdgeProb w f.1
  have hexp : (fun T ↦ (wustEdgeIndicator e.1 T - pe) * (wustEdgeIndicator f.1 T - pf)) =
      fun T ↦ (wustEdgeIndicator e.1 T * wustEdgeIndicator f.1 T - pf • wustEdgeIndicator e.1 T) -
        (pe • wustEdgeIndicator f.1 T - pe * pf) := by ext T; simp only [smul_eq_mul]; ring
  rw [hexp, wustExpectation_sub, wustExpectation_sub, wustExpectation_sub,
    wustExpectation_wustEdgeIndicator_mul, wustExpectation_smul, wustExpectation_smul,
    wustExpectation_wustEdgeIndicator, wustExpectation_wustEdgeIndicator,
    wustExpectation_const hG hw, SimpleGraph.wustCovMatrix_apply]
  simp only [smul_eq_mul, pe, pf]; ring

variable [DecidableEq V]

/-- Determinantal Hadamard decomposition of the WUST edge-indicator covariance matrix:
`Cov(X) = diag(𝔼[X]) - M ⊙ M`, where `M = G.transferCurrentMatrix w r`. -/
theorem wust_indicator_cov_eq_diagonal_sub_hadamard {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (r : V) :
    Matrix.of (fun e f : G.edgeFinset ↦
        wustExpectation G w
          (fun T ↦ (wustEdgeIndicator e.1 T - wustExpectation G w (wustEdgeIndicator e.1)) *
            (wustEdgeIndicator f.1 T - wustExpectation G w (wustEdgeIndicator f.1)))) =
      Matrix.diagonal (fun e : G.edgeFinset ↦ wustExpectation G w (wustEdgeIndicator e.1)) -
        G.transferCurrentMatrix w r ⊙ G.transferCurrentMatrix w r := by
  have hmat : Matrix.of (fun e f : G.edgeFinset ↦
        wustExpectation G w
          (fun T ↦ (wustEdgeIndicator e.1 T - wustExpectation G w (wustEdgeIndicator e.1)) *
            (wustEdgeIndicator f.1 T - wustExpectation G w (wustEdgeIndicator f.1)))) =
      G.wustCovMatrix w := by
    ext e f; simp only [Matrix.of_apply, wustExpectation_wustEdgeIndicator]
    exact wustExpectation_centered_wustEdgeIndicator_mul hG hw e f
  have hdiag : (fun e : G.edgeFinset ↦ wustExpectation G w (wustEdgeIndicator e.1)) =
       fun e : G.edgeFinset ↦ G.wustEdgeProb w e.1 :=
    funext fun e ↦ wustExpectation_wustEdgeIndicator G w e.1
  rw [hmat, hdiag]; exact SimpleGraph.wustCovMatrix_eq_diagonal_sub_hadamard hG hw r

/-- Covariance domination for weighted random spanning-tree indicators: on any finite connected
weighted graph `(G, w)` with positive edge weights, the covariance matrix `C` of `X_e = 1_{e ∈ T}`
with marginals `p_e = 𝔼[X_e]` equals `G.wustCovMatrix w` and satisfies `C ≤ diag(p)` in the Loewner
order. -/
theorem wust_indicator_cov_le_diagonal {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    let p : G.edgeFinset → ℝ := fun e ↦ wustExpectation G w (wustEdgeIndicator e.1)
    let C : Matrix G.edgeFinset G.edgeFinset ℝ := Matrix.of fun e f ↦
      wustExpectation G w
        (fun T ↦ (wustEdgeIndicator e.1 T - p e) * (wustEdgeIndicator f.1 T - p f))
    C = G.wustCovMatrix w ∧ C ≤ Matrix.diagonal p := by
  intro p C
  have hC : C = G.wustCovMatrix w := by
    ext e f; simp only [C, p, Matrix.of_apply, wustExpectation_wustEdgeIndicator]
    exact wustExpectation_centered_wustEdgeIndicator_mul hG hw e f
  have hp : p = fun e : G.edgeFinset ↦ G.wustEdgeProb w e.1 :=
    funext fun e ↦ wustExpectation_wustEdgeIndicator G w e.1
  refine ⟨hC, ?_⟩
  rw [hC, hp]; exact SimpleGraph.wustCovMatrix_le_diagonal hG hw

end CovarianceDomination

/-! ### 3. Normalized Local Schur Error `Y_v` and `1 / ρ` Second-Moment Bound -/

section SecondMomentBound

/-- Normalized local Schur error `Y_v(T) = K_v^{+/2} (K̂_v(T) - K_v) K_v^{+/2}` of `CAST-ρ`. -/
noncomputable def castNormalizedError {d ρ : ℕ} (a : Fin d → ℝ)
    (T : SimpleGraph (AuxVertex d ρ)) : Matrix (Fin d) (Fin d) ℝ :=
  normalizedOp (schurCliqueLaplacian a) (castUpdate a T - schurCliqueLaplacian a)

/-- Definitional unfolding of `castNormalizedError a T`. -/
theorem castNormalizedError_def {d ρ : ℕ} (a : Fin d → ℝ) (T : SimpleGraph (AuxVertex d ρ)) :
    castNormalizedError a T =
      normalizedOp (schurCliqueLaplacian a) (castUpdate a T - schurCliqueLaplacian a) := by
  rw [castNormalizedError]

private lemma castUpdate_eq_sum_indicator {d ρ : ℕ} (a : Fin d → ℝ)
    (T : SimpleGraph (AuxVertex d ρ)) :
    castUpdate a T =
      ∑ e ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeFinset,
        wustEdgeIndicator e T • castAtomMatrix a e := by
  rw [castUpdate_def]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e ∈ T.edgeSet
  · simp only [he, ↓reduceIte, wustEdgeIndicator_of_mem he, one_smul]
  · simp only [he, ↓reduceIte, wustEdgeIndicator_of_not_mem he, zero_smul]

/-- For every graph `T`, the normalized local Schur error `Y_v(T)` is symmetric (Hermitian). -/
theorem isHermitian_castNormalizedError {d ρ : ℕ} (a : Fin d → ℝ)
    (T : SimpleGraph (AuxVertex d ρ)) : (castNormalizedError a T).IsHermitian := by
  rw [castNormalizedError_def]; refine isHermitian_normalizedOp _ ?_
  have hcast : (castUpdate a T).IsHermitian := by
    rw [castUpdate_eq_sum_indicator, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun e _ ↦
      (isHermitian_smul_real (isHermitian_castAtomMatrix a e) _).eq
  exact hcast.sub (isHermitian_schurCliqueLaplacian a)

/-- Centered edgewise expansion: for `1 ≤ d`, `1 ≤ ρ`, and `a > 0`,
`Y_v(T) = ∑_{e ∈ E^{exp}} (X_e(T) - p_e) • A_e`. -/
theorem castNormalizedError_eq_sum_centered_atoms {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) (T : SimpleGraph (AuxVertex d ρ)) :
    castNormalizedError a T =
      ∑ e ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeFinset,
        (wustEdgeIndicator e T -
          (⊤ : SimpleGraph (AuxVertex d ρ)).wustEdgeProb (expandedCliqueWeight a) e) •
            castNormalizedAtom a e := by
  have hdiff : castUpdate a T - schurCliqueLaplacian a =
      ∑ e ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeFinset,
        (wustEdgeIndicator e T -
          (⊤ : SimpleGraph (AuxVertex d ρ)).wustEdgeProb (expandedCliqueWeight a) e) •
             castAtomMatrix a e := by
    rw [castUpdate_eq_sum_indicator, ← sum_wustEdgeProb_smul_castAtomMatrix hd hρ ha,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ (sub_smul _ _ _).symm
  rw [castNormalizedError_def, hdiff, normalizedOp_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [normalizedOp_smul, ← castNormalizedAtom_def]

/-- Mean-zero property of the normalized local Schur error: for `1 ≤ d`, `1 ≤ ρ`, and `a > 0`,
`𝔼[Y_v] = 0`. -/
theorem wustExpectation_castNormalizedError_eq_zero {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) :
    wustExpectation (⊤ : SimpleGraph (AuxVertex d ρ)) (expandedCliqueWeight a)
      (castNormalizedError a) = 0 := by
  let _ : Nonempty (AuxVertex d ρ) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let G : SimpleGraph (AuxVertex d ρ) := ⊤; let w := expandedCliqueWeight (ρ := ρ) a
  have hG : G.Connected := SimpleGraph.connected_top
  have hw : ∀ e ∈ G.edgeSet, 0 < w e := fun e he ↦ expandedCliqueWeight_pos hd hρ ha he
  have hlin : wustExpectation G w (castNormalizedError a) =
      normalizedOp (schurCliqueLaplacian a)
        (wustExpectation G w (castUpdate a) - schurCliqueLaplacian a) := by
    have hpull : wustExpectation G w (castNormalizedError a) =
        normalizedOp (schurCliqueLaplacian a)
          (wustExpectation G w (fun T ↦ castUpdate a T - schurCliqueLaplacian a)) := by
      rw [wustExpectation_def, wustExpectation_def, normalizedOp_smul, normalizedOp_sum]
      congr 1; refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [normalizedOp_smul, ← castNormalizedError_def]
    rw [hpull, wustExpectation_sub, wustExpectation_const hG hw]
  rw [hlin, wustExpectation_castUpdate_eq_schurCliqueLaplacian hd hρ ha, sub_self,
    normalizedOp_zero]

private lemma isHermitian_wustExpectation {W V : Type*} [Fintype W]
    (G : SimpleGraph W) (w : Sym2 W → ℝ) {F : SimpleGraph W → Matrix V V ℝ}
    (hF : ∀ T, (F T).IsHermitian) : (wustExpectation G w F).IsHermitian := by
  rw [wustExpectation_def]; refine isHermitian_smul_real ?_ _
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun T _ ↦ (isHermitian_smul_real (hF T) _).eq

private lemma dotProduct_wustExpectation_mulVec {W : Type*} [Fintype W] {d : ℕ}
    (G : SimpleGraph W) (w : Sym2 W → ℝ) (F : SimpleGraph W → Matrix (Fin d) (Fin d) ℝ)
    (z : Fin d → ℝ) :
    z ⬝ᵥ (wustExpectation G w F *ᵥ z) = wustExpectation G w (fun T ↦ z ⬝ᵥ (F T *ᵥ z)) := by
  rw [wustExpectation_def, wustExpectation_def, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.sum_mulVec, smul_eq_mul, smul_eq_mul]; congr 1
  simp only [dotProduct, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Edgewise covariance-domination second-moment bound `𝔼[Y_v^2] ≤ ∑_{e ∈ E^{exp}} p_e • A_e^2`. -/
theorem wustExpectation_castNormalizedError_sq_le_sum_sq {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) :
    wustExpectation (⊤ : SimpleGraph (AuxVertex d ρ)) (expandedCliqueWeight a)
        (fun T ↦ castNormalizedError a T * castNormalizedError a T) ≤
      ∑ e ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeFinset,
        (⊤ : SimpleGraph (AuxVertex d ρ)).wustEdgeProb (expandedCliqueWeight a) e •
          (castNormalizedAtom a e * castNormalizedAtom a e) := by
  classical
  let _ : Nonempty (AuxVertex d ρ) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let G : SimpleGraph (AuxVertex d ρ) := ⊤; let w := expandedCliqueWeight (ρ := ρ) a
  have hG : G.Connected := SimpleGraph.connected_top
  have hw : ∀ e ∈ G.edgeSet, 0 < w e := fun e he ↦ expandedCliqueWeight_pos hd hρ ha he
  let M := wustExpectation G w (fun T ↦ castNormalizedError a T * castNormalizedError a T)
  let R := ∑ e ∈ G.edgeFinset,
    G.wustEdgeProb w e • (castNormalizedAtom a e * castNormalizedAtom a e)
  have hMH : M.IsHermitian := isHermitian_wustExpectation G w fun T ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (isHermitian_castNormalizedError a T).eq]
  have hRH : R.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun e _ ↦ (isHermitian_smul_real ?_ _).eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (isHermitian_castNormalizedAtom a e).eq]
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hRH.sub hMH) fun z ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  let ξ : G.edgeFinset → SimpleGraph (AuxVertex d ρ) → ℝ :=
    fun e T ↦ wustEdgeIndicator e.1 T - G.wustEdgeProb w e.1
  let u : G.edgeFinset → Fin d → ℝ := fun e ↦ castNormalizedAtom a e.1 *ᵥ z
  have hYz : ∀ T i, (castNormalizedError a T *ᵥ z) i = ∑ e : G.edgeFinset, ξ e T * u e i :=
    fun T i ↦ by
      rw [castNormalizedError_eq_sum_centered_atoms hd hρ ha T, Matrix.sum_mulVec, Finset.sum_apply,
        ← Finset.sum_attach G.edgeFinset]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have hquad_T : ∀ T,
      z ⬝ᵥ ((castNormalizedError a T * castNormalizedError a T) *ᵥ z) =
        ∑ i : Fin d, ∑ e : G.edgeFinset, ∑ f : G.edgeFinset,
          (ξ e T * ξ f T) * (u e i * u f i) := fun T ↦ by
    rw [dotProduct_mul_self_mulVec (isHermitian_castNormalizedError a T) z]
    simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hYz T i, Finset.sum_mul]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ by ring
  have hLHS : z ⬝ᵥ (M *ᵥ z) =
      ∑ i : Fin d, (fun e : G.edgeFinset ↦ u e i) ⬝ᵥ
        (G.wustCovMatrix w *ᵥ (fun f : G.edgeFinset ↦ u f i)) := by
    dsimp only [M]; rw [dotProduct_wustExpectation_mulVec]
    have hfun : (fun T ↦ z ⬝ᵥ ((castNormalizedError a T * castNormalizedError a T) *ᵥ z)) =
        fun T ↦ ∑ i : Fin d, ∑ e : G.edgeFinset, ∑ f : G.edgeFinset,
          (u e i * u f i) • (ξ e T * ξ f T) := by
      ext T; rw [hquad_T T]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦
        Finset.sum_congr rfl fun f _ ↦ by simp only [smul_eq_mul, mul_comm]
    rw [hfun, wustExpectation_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [wustExpectation_sum]; simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [wustExpectation_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [wustExpectation_smul, smul_eq_mul,
      wustExpectation_centered_wustEdgeIndicator_mul hG hw e f]; ring
  have hcov_dom := Matrix.le_iff.mp (SimpleGraph.wustCovMatrix_le_diagonal hG hw)
  have hcoord : ∀ i : Fin d,
      (fun e : G.edgeFinset ↦ u e i) ⬝ᵥ
          (G.wustCovMatrix w *ᵥ (fun f : G.edgeFinset ↦ u f i)) ≤
        ∑ e : G.edgeFinset, G.wustEdgeProb w e.1 * (u e i) ^ 2 := fun i ↦ by
    have hnn := hcov_dom.dotProduct_mulVec_nonneg (fun e ↦ u e i)
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
    refine hnn.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun e _ ↦ by ring
  have hRHS : ∑ i : Fin d, (∑ e : G.edgeFinset, G.wustEdgeProb w e.1 * (u e i) ^ 2) =
      z ⬝ᵥ (R *ᵥ z) := by
    rw [Finset.sum_comm]
    have hsum_e : (∑ e : G.edgeFinset, ∑ i : Fin d, G.wustEdgeProb w e.1 * (u e i) ^ 2) =
        ∑ e : G.edgeFinset, G.wustEdgeProb w e.1 *
          (z ⬝ᵥ ((castNormalizedAtom a e.1 * castNormalizedAtom a e.1) *ᵥ z)) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.mul_sum, dotProduct_mul_self_mulVec (isHermitian_castNormalizedAtom a e.1) z]
      dsimp only [u]; simp only [dotProduct, sq]
    rw [hsum_e]; dsimp only [R]; rw [Matrix.sum_mulVec, ← Finset.sum_attach G.edgeFinset]
    simp only [dotProduct, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hLHS, ← hRHS]; exact Finset.sum_le_sum fun i _ ↦ hcoord i

/-- Marginal-weighted sum of normalized auxiliary-edge contributions: for `1 ≤ d`, `1 ≤ ρ`, and
`a > 0`, `∑_{e ∈ E^{exp}} p_e • A_e = Π_{K_v}`. -/
theorem sum_wustEdgeProb_smul_castNormalizedAtom {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) :
    (∑ e ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeFinset,
        (⊤ : SimpleGraph (AuxVertex d ρ)).wustEdgeProb (expandedCliqueWeight a) e •
          castNormalizedAtom a e) = schurRangeProj a := by
  simp_rw [castNormalizedAtom_def, ← normalizedOp_smul]
  rw [← normalizedOp_sum, sum_wustEdgeProb_smul_castAtomMatrix hd hρ ha,
    normalizedOp_schurCliqueLaplacian_self]

/-- Local `1 / ρ` second-moment bound for `CAST-ρ`: for `1 ≤ d`, `1 ≤ ρ`, and `a > 0`,
`𝔼[Y_v^2] ≤ (1 / ρ) • Π_{K_v}` in the Loewner order. -/
theorem wustExpectation_castNormalizedError_sq_le {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) :
    wustExpectation (⊤ : SimpleGraph (AuxVertex d ρ)) (expandedCliqueWeight a)
        (fun T ↦ castNormalizedError a T * castNormalizedError a T) ≤
      (1 / (ρ : ℝ)) • schurRangeProj a := by
  refine (wustExpectation_castNormalizedError_sq_le_sum_sq hd hρ ha).trans_eq ?_
  have hsq :
      (∑ e ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeFinset,
          (⊤ : SimpleGraph (AuxVertex d ρ)).wustEdgeProb (expandedCliqueWeight a) e •
            (castNormalizedAtom a e * castNormalizedAtom a e)) =
        (1 / (ρ : ℝ)) • ∑ e ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeFinset,
          (⊤ : SimpleGraph (AuxVertex d ρ)).wustEdgeProb (expandedCliqueWeight a) e •
            castNormalizedAtom a e := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [castNormalizedAtom_mul_self hρ ha e, smul_comm]
  rw [hsq, sum_wustEdgeProb_smul_castNormalizedAtom hd hρ ha]

/-- Local second-moment certificate for `CAST-ρ`: for `1 ≤ d`, `1 ≤ ρ`, and positive incident
conductances `a > 0`, `𝔼[Y_v] = 0` and `𝔼[Y_v^2] ≤ (1 / ρ) • Π_{K_v}`. -/
theorem cast_local_second_moment {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) :
    wustExpectation (⊤ : SimpleGraph (AuxVertex d ρ)) (expandedCliqueWeight a)
        (castNormalizedError a) = 0 ∧
      wustExpectation (⊤ : SimpleGraph (AuxVertex d ρ)) (expandedCliqueWeight a)
        (fun T ↦ castNormalizedError a T * castNormalizedError a T) ≤
          (1 / (ρ : ℝ)) • schurRangeProj a :=
  ⟨wustExpectation_castNormalizedError_eq_zero hd hρ ha,
    wustExpectation_castNormalizedError_sq_le hd hρ ha⟩

/-- Base `ρ = 1` specialization of the local second-moment bound: for `1 ≤ d` and `a > 0`,
`𝔼[Y_v^2] ≤ Π_{K_v}`. -/
theorem wustExpectation_castNormalizedError_sq_le_rho_one {d : ℕ} (hd : 1 ≤ d)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) :
    wustExpectation (⊤ : SimpleGraph (AuxVertex d 1)) (expandedCliqueWeight a)
        (fun T ↦ castNormalizedError a T * castNormalizedError a T) ≤ schurRangeProj a := by
  simpa using wustExpectation_castNormalizedError_sq_le hd (le_rfl : 1 ≤ 1) ha

end SecondMomentBound

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete joint non-vacuity witness on a `3`-terminal star with distinct conductances
`a = ![1, 2, 3]` and `ρ = 2` (`6` auxiliary vertices). -/
theorem cast_second_moment_fin_three_rho_two_witness :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    (∀ i : Fin 3, 0 < a i) ∧ Fintype.card (AuxVertex 3 2) = 6 ∧
      Matrix.spectralNorm
          (castNormalizedAtom (ρ := 2) a s(((0 : Fin 3), (0 : Fin 2)), (1, 1))) =
        (1 / 2 : ℝ) ∧
      wustExpectation (⊤ : SimpleGraph (AuxVertex 3 2)) (expandedCliqueWeight a)
        (castNormalizedError a) = 0 ∧
      wustExpectation (⊤ : SimpleGraph (AuxVertex 3 2)) (expandedCliqueWeight a)
        (fun T ↦ castNormalizedError a T * castNormalizedError a T) ≤
          (1 / 2 : ℝ) • schurRangeProj a ∧
      schurRangeProj a ≠ 0 := by
  intro a
  have ha : ∀ i : Fin 3, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hterm : auxTerminal ((0 : Fin 3), (0 : Fin 2)) ≠ auxTerminal ((1 : Fin 3), (1 : Fin 2)) := by
    rw [auxTerminal_mk, auxTerminal_mk]; decide
  obtain ⟨hmean, hsq⟩ := cast_local_second_moment (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) ha
  exact ⟨ha, by decide,
    by simpa using spectralNorm_castNormalizedAtom_eq_inv_rho (by decide : 1 ≤ 2) ha hterm,
    hmean, by simpa using hsq, schurRangeProj_ne_zero (by decide) ha⟩

/-- Concrete non-vacuity witness at `ρ = 1` (`CAST-1`) on `d = 3`, `a = ![1, 2, 3]`. -/
theorem cast_second_moment_fin_three_rho_one_witness :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    Matrix.spectralNorm (castNormalizedAtom (ρ := 1) a s(((0 : Fin 3), (0 : Fin 1)), (2, 0))) =
        1 ∧
      wustExpectation (⊤ : SimpleGraph (AuxVertex 3 1)) (expandedCliqueWeight a)
        (castNormalizedError a) = 0 ∧
      wustExpectation (⊤ : SimpleGraph (AuxVertex 3 1)) (expandedCliqueWeight a)
        (fun T ↦ castNormalizedError a T * castNormalizedError a T) ≤ schurRangeProj a ∧
      schurRangeProj a ≠ 0 := by
  intro a
  have ha : ∀ i : Fin 3, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hterm : auxTerminal ((0 : Fin 3), (0 : Fin 1)) ≠ auxTerminal ((2 : Fin 3), (0 : Fin 1)) := by
    rw [auxTerminal_mk, auxTerminal_mk]; decide
  exact ⟨by simpa using spectralNorm_castNormalizedAtom_eq_inv_rho (le_rfl : 1 ≤ 1) ha hterm,
    wustExpectation_castNormalizedError_eq_zero (by decide : 1 ≤ 3) le_rfl ha,
    wustExpectation_castNormalizedError_sq_le_rho_one (by decide : 1 ≤ 3) ha,
    schurRangeProj_ne_zero (by decide : 2 ≤ 3) ha⟩

end Witnesses

end Papers.arxiv_2609_09255

end
