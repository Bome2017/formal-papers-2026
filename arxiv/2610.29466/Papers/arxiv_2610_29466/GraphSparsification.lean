module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neophytos Charalambides, Mert Pilanci,
   Alfred O. Hero, "Approximate Matrix Multiplication through Joint Leverage Score Sampling",
   arXiv:2610.29466 (v1), https://arxiv.org/abs/2610.29466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29466.ApproximationGuarantees
public import Papers.arxiv_2610_29466.SparsifierSampling

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Foster Bounds, Rayleigh Monotonicity, and Repaired Intersection Sparsification

This module formalizes the Foster rank identities for weighted boundary matrices, the Cauchy–Schwarz
upper bound on total joint effective-resistance weight, Rayleigh anti-monotonicity sufficient
conditions for resistance domination, the repaired intersection-network spectral sparsification
guarantee (Corollary 19, Section 3.3, lines 910–917 of `arXiv:2610.29466v1`),
its Spielman–Srivastava single-network specialization, and a distinct-network non-vacuity witness.
All results in this module are proved under standard Lean axioms.

## Main declarations

- **Foster rank identities and joint effective-resistance weight bounds (Section 3.3, lines 888,
  900–906)**:
  `Papers.arxiv_2610_29466.rank_boundaryMatrix_eq_rank_laplacianMatrix`,
  `Papers.arxiv_2610_29466.sum_projLeverageScore_boundaryMatrix_eq_rank`,
  `Papers.arxiv_2610_29466.sum_projLeverageScore_boundaryMatrix_le`,
  `Papers.arxiv_2610_29466.sum_projLeverageScore_boundaryMatrix_of_connected`,
  `Papers.arxiv_2610_29466.sum_jointERWeight_le`,
  `Papers.arxiv_2610_29466.sum_jointERWeight_self_of_connected`.
- **Rayleigh anti-monotonicity and resistance domination**:
  `Papers.arxiv_2610_29466.mpEffectiveResistance_anti_of_conductance_le`,
  `Papers.arxiv_2610_29466.connected_of_intersectNetwork_connected`,
  `Papers.arxiv_2610_29466.jointEffectiveResistance_ge_of_conductance_le`.
- **Repaired Corollary 19 (`\label{main_thm}`, lines 910–917) and specializations**:
  `Papers.arxiv_2610_29466.two_le_of_sum_jointERWeight_pos`,
  `Papers.arxiv_2610_29466.sum_jointERWeight_pos_of_domination`,
  `Papers.arxiv_2610_29466.cor_intersection_sparsifier`,
  `Papers.arxiv_2610_29466.cor_single_network_sparsifier`,
  `Papers.arxiv_2610_29466.cor_intersection_sparsifier_nonvacuous_witness`.

## Source correspondence

- `latex_version.tex`, Subsection `\label{graph_spars_subsec}`,
  boundary leverage scores, joint effective-resistance distribution (`\eqref{sampling_distr_ER}`,
  lines 888–908), and Corollary 19 (`\label{main_thm}`, `arXiv:2610.29466v1`, lines 910–917).

## Formalization Notes

As established by `Papers.arxiv_2610_29466.main_thm_shortcut_counterexample` in
`SparsifierSampling.lean`, unguarded sampling in Corollary 19 (`\label{main_thm}`,
`arXiv:2610.29466v1`, Section 3.3, lines 910–917) can miss bridge edges of `H = G₁ ∩ G₂` when
high-conductance shortcut paths lie outside `E_H`. Adding active-edge resistance domination
`c * H.mpEffectiveResistance u v ≤ jointEffectiveResistance N₁ N₂ u v` (`c > 0`) restores both the
high-probability `ε`-spectral sparsifier guarantee and the expected edge-sparsity bound
`𝔼[|E_{H̃}|] ≤ r` (`Papers.arxiv_2610_29466.cor_intersection_sparsifier`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_29466

open ElectricalNetwork Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator

/-! ### 1. Foster Rank Identities and Total Joint Effective-Resistance Weight Bound -/

section FosterAndWeightBounds

/-- For every resistor network `N` on `Fin n`, `(boundaryMatrix N).rank = N.laplacianMatrix.rank`
(since `N.laplacianMatrix = (boundaryMatrix N)ᵀ * boundaryMatrix N` over `ℝ`). -/
theorem rank_boundaryMatrix_eq_rank_laplacianMatrix {n : ℕ}
    (N : ResistorNetwork (Fin n)) :
    (boundaryMatrix N).rank = N.laplacianMatrix.rank := by
  let B := boundaryMatrix N
  have hker : LinearMap.ker (Bᵀ * B).mulVecLin = LinearMap.ker B.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mulVec_zero]⟩
    have hdot : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = 0 := by
      calc (B *ᵥ x) ⬝ᵥ (B *ᵥ x)
          = (x ᵥ* Bᵀ) ⬝ᵥ (B *ᵥ x) := by rw [vecMul_transpose]
        _ = x ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ x)) := (dotProduct_mulVec x Bᵀ (B *ᵥ x)).symm
        _ = 0 := by rw [h, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hdot
  have hrn₁ := B.mulVecLin.finrank_range_add_finrank_ker
  have hrn₂ := (Bᵀ * B).mulVecLin.finrank_range_add_finrank_ker
  rw [← transpose_boundaryMatrix_mul_self N]
  change Module.finrank ℝ (LinearMap.range B.mulVecLin) =
    Module.finrank ℝ (LinearMap.range (Bᵀ * B).mulVecLin)
  rw [hker] at hrn₂
  omega

/-- Foster identity in boundary-leverage form: the sum of projection leverage scores of
`boundaryMatrix N` equals `(N.laplacianMatrix.rank : ℝ)`. -/
theorem sum_projLeverageScore_boundaryMatrix_eq_rank {n : ℕ}
    (N : ResistorNetwork (Fin n)) :
    ∑ e : Fin (Nat.choose n 2), projLeverageScore (boundaryMatrix N) e =
      (N.laplacianMatrix.rank : ℝ) := by
  rw [sum_projLeverageScore_eq_rank, rank_boundaryMatrix_eq_rank_laplacianMatrix]

/-- Unconditional Foster upper bound (`1 ≤ n`): the boundary projection leverage scores of any
network `N` on `Fin n` sum to at most `n - 1`. -/
theorem sum_projLeverageScore_boundaryMatrix_le {n : ℕ} (hn : 1 ≤ n)
    (N : ResistorNetwork (Fin n)) :
    ∑ e : Fin (Nat.choose n 2), projLeverageScore (boundaryMatrix N) e ≤ (n : ℝ) - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [sum_projLeverageScore_boundaryMatrix_eq_rank]
  have hle : (N.laplacianMatrix.rank : ℝ) ≤ ((Fintype.card (Fin n) - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr N.rank_laplacianMatrix_le
  rwa [Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one] at hle

/-- Connected Foster identity: for any connected resistor network `N` on `Fin n`, the boundary
projection leverage scores sum to `n - 1`. -/
theorem sum_projLeverageScore_boundaryMatrix_of_connected {n : ℕ}
    {N : ResistorNetwork (Fin n)} (hconn : N.Connected) :
    ∑ e : Fin (Nat.choose n 2), projLeverageScore (boundaryMatrix N) e = (n : ℝ) - 1 := by
  have : Nonempty (Fin n) := hconn.nonempty
  have hn : 1 ≤ n := Fin.pos_iff_nonempty.mpr ‹Nonempty (Fin n)›
  rw [sum_projLeverageScore_boundaryMatrix_eq_rank, N.rank_laplacianMatrix_of_connected hconn,
    Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]

/-- **Cauchy–Schwarz upper bound on total joint effective-resistance weight**: for any two resistor
networks `N₁, N₂` on `Fin n` (`1 ≤ n`), `∑ e, jointERWeight N₁ N₂ e ≤ n - 1`. -/
theorem sum_jointERWeight_le {n : ℕ} (hn : 1 ≤ n)
    (N₁ N₂ : ResistorNetwork (Fin n)) :
    ∑ e : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e ≤ (n : ℝ) - 1 := by
  have hn_sub : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hn)
  have hsum_nn : 0 ≤ ∑ e : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e :=
    Finset.sum_nonneg fun e _ ↦ jointERWeight_nonneg N₁ N₂ e
  have hfac (e : Fin (Nat.choose n 2)) :
      jointERWeight N₁ N₂ e =
        Real.sqrt (projLeverageScore (boundaryMatrix N₁) e) *
          Real.sqrt (projLeverageScore (boundaryMatrix N₂) e) := by
    rw [jointERWeight_eq_sqrt_projLeverageScore,
      Real.sqrt_mul (projLeverageScore_nonneg (boundaryMatrix N₁) e)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun e : Fin (Nat.choose n 2) ↦ Real.sqrt (projLeverageScore (boundaryMatrix N₁) e))
    (fun e : Fin (Nat.choose n 2) ↦ Real.sqrt (projLeverageScore (boundaryMatrix N₂) e))
  simp_rw [← hfac] at hcs
  have hsq (N : ResistorNetwork (Fin n)) :
      ∑ e : Fin (Nat.choose n 2), Real.sqrt (projLeverageScore (boundaryMatrix N) e) ^ 2 ≤
        (n : ℝ) - 1 := by
    rw [Finset.sum_congr rfl fun e _ ↦ Real.sq_sqrt (projLeverageScore_nonneg _ e)]
    exact sum_projLeverageScore_boundaryMatrix_le hn N
  refine (sq_le_sq₀ hsum_nn hn_sub).mp ?_
  calc (∑ e : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e) ^ 2
      ≤ (∑ e : Fin (Nat.choose n 2), Real.sqrt (projLeverageScore (boundaryMatrix N₁) e) ^ 2) *
          (∑ e : Fin (Nat.choose n 2),
            Real.sqrt (projLeverageScore (boundaryMatrix N₂) e) ^ 2) := hcs
    _ ≤ ((n : ℝ) - 1) * ((n : ℝ) - 1) :=
        mul_le_mul (hsq N₁) (hsq N₂) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_sub
    _ = ((n : ℝ) - 1) ^ 2 := (sq ((n : ℝ) - 1)).symm

/-- Self-pairing Foster identity: for a connected resistor network `G` on `Fin n`,
`∑ e, jointERWeight G G e = n - 1`. -/
theorem sum_jointERWeight_self_of_connected {n : ℕ}
    {G : ResistorNetwork (Fin n)} (hG : G.Connected) :
    ∑ e : Fin (Nat.choose n 2), jointERWeight G G e = (n : ℝ) - 1 := by
  have heq (e : Fin (Nat.choose n 2)) :
      jointERWeight G G e = projLeverageScore (boundaryMatrix G) e := by
    rw [jointERWeight_eq_sqrt_projLeverageScore,
      Real.sqrt_mul_self (projLeverageScore_nonneg (boundaryMatrix G) e)]
  simp_rw [heq]
  exact sum_projLeverageScore_boundaryMatrix_of_connected hG

end FosterAndWeightBounds

/-! ### 2. Rayleigh Anti-Monotonicity and Sufficient Condition for Resistance Domination -/

section RayleighDomination

private lemma reachable_of_conductance_le_mul {V : Type*} {G H : ResistorNetwork V}
    {K : ℝ} (hK : 0 < K) (hle : ∀ u v, G.conductance u v ≤ K * H.conductance u v)
    {u v : V} (hreach : G.supportGraph.Reachable u v) :
    H.supportGraph.Reachable u v := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a b c hadj _ ih =>
    have hb : 0 < K * H.conductance a b := lt_of_lt_of_le hadj (hle a b)
    have hadj_H : H.supportGraph.Adj a b := pos_of_mul_pos_right hb hK.le
    exact hadj_H.reachable.trans ih

/-- **Rayleigh anti-monotonicity for Moore–Penrose effective resistance**: if `G` is connected,
`0 < K`, and `G.conductance u v ≤ K * H.conductance u v` for all `u, v`, then
`K⁻¹ * H.mpEffectiveResistance u v ≤ G.mpEffectiveResistance u v` for all `u, v`. -/
theorem mpEffectiveResistance_anti_of_conductance_le {V : Type*} [Fintype V] [DecidableEq V]
    {G H : ResistorNetwork V} (hG : G.Connected) {K : ℝ} (hK : 0 < K)
    (hle : ∀ u v, G.conductance u v ≤ K * H.conductance u v) (u v : V) :
    K⁻¹ * H.mpEffectiveResistance u v ≤ G.mpEffectiveResistance u v := by
  have hreach_G : G.supportGraph.Reachable u v := hG.preconnected u v
  have hreach_H : H.supportGraph.Reachable u v :=
    reachable_of_conductance_le_mul hK hle hreach_G
  rw [ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance hreach_G,
    ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance hreach_H,
    ← H.effectiveResistance_scale hK u v]
  exact ResistorNetwork.effectiveResistance_anti_of_le hle hreach_G

/-- Connectivity of `intersectNetwork N₁ N₂` implies connectivity of both `N₁` and `N₂`. -/
theorem connected_of_intersectNetwork_connected {V : Type*}
    {N₁ N₂ : ResistorNetwork V} (hH : (intersectNetwork N₁ N₂).Connected) :
    N₁.Connected ∧ N₂.Connected := by
  have : Nonempty V := hH.nonempty
  have hwalk : ∀ {u v : V}, (intersectNetwork N₁ N₂).supportGraph.Reachable u v →
      N₁.supportGraph.Reachable u v ∧ N₂.supportGraph.Reachable u v := by
    intro u v ⟨w⟩
    induction w with
    | nil => exact ⟨SimpleGraph.Reachable.rfl, SimpleGraph.Reachable.rfl⟩
    | @cons a b c hadj _ ih =>
      obtain ⟨h1, h2⟩ := (intersectNetwork_supportGraph_adj N₁ N₂ a b).mp hadj
      exact ⟨h1.reachable.trans ih.1, h2.reachable.trans ih.2⟩
  exact ⟨SimpleGraph.Connected.mk fun u v ↦ (hwalk (hH.preconnected u v)).1,
    SimpleGraph.Connected.mk fun u v ↦ (hwalk (hH.preconnected u v)).2⟩

/-- **Bounded-conductance-ratio sufficient condition for joint resistance domination**: if
`H = intersectNetwork N₁ N₂` is connected and both `N₁` and `N₂` have conductances bounded above by
`K * H.conductance` (`0 < K`), then `K⁻¹ * H.mpEffectiveResistance u v ≤ jointEffectiveResistance N₁
N₂ u v` for all `u, v : Fin n`. -/
theorem jointEffectiveResistance_ge_of_conductance_le {n : ℕ}
    {N₁ N₂ : ResistorNetwork (Fin n)} (hH : (intersectNetwork N₁ N₂).Connected)
    {K : ℝ} (hK : 0 < K)
    (h₁ : ∀ u v, N₁.conductance u v ≤ K * (intersectNetwork N₁ N₂).conductance u v)
    (h₂ : ∀ u v, N₂.conductance u v ≤ K * (intersectNetwork N₁ N₂).conductance u v)
    (u v : Fin n) :
    K⁻¹ * (intersectNetwork N₁ N₂).mpEffectiveResistance u v ≤
      jointEffectiveResistance N₁ N₂ u v := by
  obtain ⟨hN₁, hN₂⟩ := connected_of_intersectNetwork_connected hH
  have hle₁ := mpEffectiveResistance_anti_of_conductance_le hN₁ hK h₁ u v
  have hle₂ := mpEffectiveResistance_anti_of_conductance_le hN₂ hK h₂ u v
  have hlhs_nn : 0 ≤ K⁻¹ * (intersectNetwork N₁ N₂).mpEffectiveResistance u v :=
    mul_nonneg (inv_nonneg.mpr hK.le) ((intersectNetwork N₁ N₂).mpEffectiveResistance_nonneg u v)
  rw [jointEffectiveResistance_def]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]
  exact mul_le_mul hle₁ hle₂ hlhs_nn (N₁.mpEffectiveResistance_nonneg u v)

end RayleighDomination

/-! ### 3. Repaired Intersection-Network Spectral Sparsification -/

section IntersectionSparsification

private lemma exists_rank_orthonormal_factorization {E n : ℕ} (A : Matrix (Fin E) (Fin n) ℝ) :
    ∃ (U : Matrix (Fin E) (Fin A.rank) ℝ) (R : Matrix (Fin A.rank) (Fin n) ℝ),
      Uᵀ * U = 1 ∧ A = U * R ∧ ∀ i : Fin E, leverageScore U i = projLeverageScore A i := by
  let d := A.rank
  have hd : d ≤ min E n := le_min
    (by simpa only [Fintype.card_fin] using A.rank_le_card_height)
    (by simpa only [Fintype.card_fin] using A.rank_le_card_width)
  let D := canonicalThinSVD A
  have hD : D.IsOrderedThinSVD A := isOrderedThinSVD_canonicalThinSVD A
  obtain ⟨hDU_orth, hDV_orth, hs_nn, hA_eval⟩ := (CompactSVD.isCompactSVD_iff D A).mp hD.1
  let U : Matrix (Fin E) (Fin d) ℝ := D.U.submatrix id (Fin.castLE hd)
  let V : Matrix (Fin n) (Fin d) ℝ := D.V.submatrix id (Fin.castLE hd)
  let s : Fin d → ℝ := fun k ↦ D.s (Fin.castLE hd k)
  have hs_pos (k : Fin d) : 0 < s k :=
    (hD.singularValues_pos_iff_lt_rank (Fin.castLE hd k)).mpr k.2
  have hs_zero (j : Fin (min E n)) (hj : ¬ (j : ℕ) < d) : D.s j = 0 :=
    le_antisymm (not_lt.mp fun hpos ↦ hj ((hD.singularValues_pos_iff_lt_rank j).mp hpos)) (hs_nn j)
  have hsub_orth {p : ℕ} {Q : Matrix (Fin p) (Fin (min E n)) ℝ} (hQ : Qᵀ * Q = 1) :
      (Q.submatrix id (Fin.castLE hd))ᵀ * Q.submatrix id (Fin.castLE hd) = 1 := by
    ext a b
    have hab := congrFun (congrFun hQ (Fin.castLE hd a)) (Fin.castLE hd b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at hab ⊢
    simpa only [(Fin.castLE_injective hd).eq_iff] using hab
  have hU : Uᵀ * U = 1 := hsub_orth hDU_orth
  have hV : Vᵀ * V = 1 := hsub_orth hDV_orth
  let R : Matrix (Fin d) (Fin n) ℝ := Matrix.diagonal s * Vᵀ
  have hA_fac : A = U * R := by
    rw [show U * R = (CompactSVD.mk U s V).eval by rw [CompactSVD.eval_def, Matrix.mul_assoc],
      hA_eval]
    ext i j
    rw [CompactSVD.eval_apply, CompactSVD.eval_apply]
    symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun k : Fin (min E n) ↦ (k : ℕ) < d)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun k _ ↦ Fin.castLE hd k)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective hd h)
        (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    · intro k _ hk
      simp [hs_zero k (by simpa using hk)]
  let sinv : Fin d → ℝ := fun k ↦ (s k)⁻¹
  have hdiag_mul : Matrix.diagonal s * Matrix.diagonal sinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun k : Fin d ↦ s k * sinv k) = fun _ ↦ 1 from
        funext fun k ↦ mul_inv_cancel₀ (hs_pos k).ne',
      Matrix.diagonal_one]
  have hdiag_mul' : Matrix.diagonal sinv * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun k : Fin d ↦ sinv k * s k) = fun _ ↦ 1 from
        funext fun k ↦ inv_mul_cancel₀ (hs_pos k).ne',
      Matrix.diagonal_one]
  let X : Matrix (Fin n) (Fin E) ℝ := V * Matrix.diagonal sinv * Uᵀ
  have hAX : A * X = U * Uᵀ := by
    calc A * X = (U * (Matrix.diagonal s * Vᵀ)) * (V * Matrix.diagonal sinv * Uᵀ) := by rw [hA_fac]
      _ = U * Matrix.diagonal s * (Vᵀ * V) * Matrix.diagonal sinv * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal s * Matrix.diagonal sinv) * Uᵀ := by
          rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hdiag_mul, Matrix.mul_one]
  have hXA : X * A = V * Vᵀ := by
    calc X * A = (V * Matrix.diagonal sinv * Uᵀ) * (U * (Matrix.diagonal s * Vᵀ)) := by rw [hA_fac]
      _ = V * Matrix.diagonal sinv * (Uᵀ * U) * Matrix.diagonal s * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal sinv * Matrix.diagonal s) * Vᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Vᵀ := by rw [hdiag_mul', Matrix.mul_one]
  have hpinv : A.pinv = X := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc A * X * A = (U * Uᵀ) * (U * R) := by rw [hAX, hA_fac]
        _ = U * (Uᵀ * U) * R := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hU, Matrix.mul_one, ← hA_fac]
    · calc X * A * X = (V * Vᵀ) * (V * Matrix.diagonal sinv * Uᵀ) := by rw [hXA]
        _ = V * (Vᵀ * V) * Matrix.diagonal sinv * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hV, Matrix.mul_one]
    · simp [hAX, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    · simp [hXA, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨U, R, hU, hA_fac, fun i ↦ ?_⟩
  rw [projLeverageScore_def, hpinv, hAX, Matrix.mul_apply, leverageScore_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply, Real.norm_eq_abs, sq_abs, sq]

/-- Positivity of the normalizing joint-effective-resistance weight sum forces `2 ≤ n`. -/
theorem two_le_of_sum_jointERWeight_pos {n : ℕ} {N₁ N₂ : ResistorNetwork (Fin n)}
    (hZ : 0 < ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e') : 2 ≤ n := by
  by_contra hlt
  have hchoose : Nat.choose n 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h0 : ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e' = 0 :=
    Finset.sum_eq_zero fun e' _ ↦ Fin.elim0 (hchoose ▸ e')
  linarith

private lemma mul_projLeverageScore_le_jointERWeight_of_domination {n : ℕ}
    {N₁ N₂ : ResistorNetwork (Fin n)} {c : ℝ}
    (hdom : ∀ u v : Fin n, 0 < (intersectNetwork N₁ N₂).conductance u v →
      c * (intersectNetwork N₁ N₂).mpEffectiveResistance u v ≤
        jointEffectiveResistance N₁ N₂ u v)
    (e : Fin (Nat.choose n 2)) :
    c * projLeverageScore (boundaryMatrix (intersectNetwork N₁ N₂)) e ≤
      jointERWeight N₁ N₂ e := by
  rw [projLeverageScore_boundaryMatrix, jointERWeight_def]
  rcases eq_or_lt_of_le ((intersectNetwork N₁ N₂).conductance_nonneg
      (edgeEquiv n e).1.1 (edgeEquiv n e).1.2) with hw0 | hw_pos
  · rw [← hw0, zero_mul, mul_zero, zero_mul]
  · calc c * ((intersectNetwork N₁ N₂).conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 *
            (intersectNetwork N₁ N₂).mpEffectiveResistance
              (edgeEquiv n e).1.1 (edgeEquiv n e).1.2)
        = (intersectNetwork N₁ N₂).conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 *
            (c * (intersectNetwork N₁ N₂).mpEffectiveResistance
              (edgeEquiv n e).1.1 (edgeEquiv n e).1.2) := by ring
      _ ≤ (intersectNetwork N₁ N₂).conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 *
            jointEffectiveResistance N₁ N₂ (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 :=
          mul_le_mul_of_nonneg_left (hdom _ _ hw_pos) hw_pos.le

/-- Under active-edge resistance domination (`c > 0`) on a connected intersection network
`H = intersectNetwork N₁ N₂` on `n ≥ 2` vertices, the normalizing sum of `jointERWeight N₁ N₂` is
strictly positive. -/
theorem sum_jointERWeight_pos_of_domination {n : ℕ} (hn : 2 ≤ n)
    {N₁ N₂ : ResistorNetwork (Fin n)} (hH : (intersectNetwork N₁ N₂).Connected)
    {c : ℝ} (hc : 0 < c)
    (hdom : ∀ u v : Fin n, 0 < (intersectNetwork N₁ N₂).conductance u v →
      c * (intersectNetwork N₁ N₂).mpEffectiveResistance u v ≤
        jointEffectiveResistance N₁ N₂ u v) :
    0 < ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e' := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hsum_ge : c * ((n : ℝ) - 1) ≤
      ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e' := by
    rw [← sum_projLeverageScore_boundaryMatrix_of_connected hH, Finset.mul_sum]
    exact Finset.sum_le_sum fun e' _ ↦
      mul_projLeverageScore_le_jointERWeight_of_domination hdom e'
  exact lt_of_lt_of_le (mul_pos hc hn1) hsum_ge

/-- **Intersection-network spectral sparsification under active-edge resistance domination**:
let `H = intersectNetwork N₁ N₂` on `Fin n` with positive total joint-effective-resistance weight
`hZ`. Suppose active-edge resistance domination `c * H.mpEffectiveResistance u v ≤
jointEffectiveResistance N₁ N₂ u v` (`0 < c`) holds on every edge `(u, v)` with
`0 < H.conductance u v`. Then for any `0 < δ`, `0 < ε < 1`, and sample budget
`(64 / 3) * (n - 1) * log (2 * (n - 1) / δ) / (c * ε²) ≤ r`, sampling `r` edges with replacement
under `jointERMeasure hZ r` produces an `ε`-spectral sparsifier of `H` with probability at least
`1 - δ`, and the expected number of active undirected edges satisfies `𝔼[|E_{H̃}|] ≤ r`. -/
theorem cor_intersection_sparsifier {n r : ℕ} {N₁ N₂ : ResistorNetwork (Fin n)}
    (hZ : 0 < ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e')
    {c δ ε : ℝ} (hc : 0 < c)
    (hdom : ∀ u v : Fin n, 0 < (intersectNetwork N₁ N₂).conductance u v →
      c * (intersectNetwork N₁ N₂).mpEffectiveResistance u v ≤
        jointEffectiveResistance N₁ N₂ u v)
    (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε < 1)
    (hr : (64 / 3) * ((n : ℝ) - 1) * Real.log (2 * ((n : ℝ) - 1) / δ) /
      (c * ε ^ 2) ≤ (r : ℝ)) :
    let H := intersectNetwork N₁ N₂
    1 - δ ≤
        (jointERMeasure hZ r).real
          {ω : Fin r → Fin (Nat.choose n 2) |
            IsSpectralSparsifier H (sparsifiedNetwork H (jointERProb N₁ N₂) ω) ε} ∧
      ∫ ω, ((Finset.univ.filter fun e : Fin (Nat.choose n 2) ↦
          0 < (sparsifiedNetwork H (jointERProb N₁ N₂) ω).conductance
            (edgeEquiv n e).1.1 (edgeEquiv n e).1.2).card : ℝ) ∂(jointERMeasure hZ r) ≤
        (r : ℝ) := by
  intro H
  refine ⟨?_, expected_card_activeEdges_sparsifiedNetwork_le H (jointERProb N₁ N₂)
    (jointERMeasure hZ r)⟩
  by_cases hδ1 : 1 ≤ δ
  · exact le_trans (by linarith) measureReal_nonneg
  · have hn2 : 2 ≤ n := two_le_of_sum_jointERWeight_pos hZ
    have hn1 : 1 ≤ n := by omega
    have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
      linarith
    let B_H := boundaryMatrix H
    let d := B_H.rank
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_zero : d = 0 := Nat.eq_zero_of_not_pos hd0
      have hcond_zero (e : Fin (Nat.choose n 2)) :
          H.conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 = 0 := by
        by_contra hw_ne
        have hw_pos : 0 < H.conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 :=
          lt_of_le_of_ne (H.conductance_nonneg _ _) (Ne.symm hw_ne)
        have hmp_pos : 0 < H.mpEffectiveResistance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 :=
          ResistorNetwork.mpEffectiveResistance_pos_of_ne_of_reachable
            (ne_of_lt (edgeEquiv n e).2) (SimpleGraph.Adj.reachable hw_pos)
        have hlev_pos : 0 < projLeverageScore B_H e := by
          rw [projLeverageScore_boundaryMatrix]
          exact mul_pos hw_pos hmp_pos
        have hsum_pos : 0 < ∑ e' : Fin (Nat.choose n 2), projLeverageScore B_H e' :=
          lt_of_lt_of_le hlev_pos
            (Finset.single_le_sum (fun e' _ ↦ projLeverageScore_nonneg B_H e') (Finset.mem_univ e))
        rw [sum_projLeverageScore_eq_rank, show B_H.rank = 0 from hd_zero, Nat.cast_zero]
          at hsum_pos
        exact lt_irrefl 0 hsum_pos
      have hZ_zero : ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e' = 0 :=
        Finset.sum_eq_zero fun e' _ ↦ by rw [jointERWeight_def, hcond_zero e', zero_mul]
      linarith
    have hdr_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hdr_le : (d : ℝ) ≤ (n : ℝ) - 1 := by
      rw [← sum_projLeverageScore_eq_rank B_H]
      exact sum_projLeverageScore_boundaryMatrix_le hn1 H
    obtain ⟨U_H, R_H, hU_H, hBH_fac, hlev⟩ := exists_rank_orthonormal_factorization B_H
    let β : ℝ := c * (d : ℝ) / ((n : ℝ) - 1)
    have hβ : 0 < β := div_pos (mul_pos hc hdr_pos) hn_sub_pos
    have hZ_le : ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e' ≤ (n : ℝ) - 1 :=
      sum_jointERWeight_le hn1 N₁ N₂
    have hpHat (e : Fin (Nat.choose n 2)) :
        β * (leverageScore U_H e / (d : ℝ)) ≤ (jointERPMF hZ e).toReal := by
      rw [hlev e, jointERPMF_toReal, jointERProb_def]
      calc β * (projLeverageScore B_H e / (d : ℝ))
          = c * projLeverageScore B_H e / ((n : ℝ) - 1) := by
              dsimp only [β]; field_simp [hdr_pos.ne', hn_sub_pos.ne']
        _ ≤ jointERWeight N₁ N₂ e / ((n : ℝ) - 1) :=
              div_le_div_of_nonneg_right
                (mul_projLeverageScore_le_jointERWeight_of_domination hdom e) hn_sub_pos.le
        _ ≤ jointERWeight N₁ N₂ e / ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e' :=
              div_le_div_of_nonneg_left (jointERWeight_nonneg N₁ N₂ e) hZ hZ_le
    have hr_lvg :
        (16 / 3) * (d : ℝ) * Real.log (2 * (d : ℝ) / δ) / (β * (ε / 2) ^ 2) ≤ (r : ℝ) := by
      have hlog_le : Real.log (2 * (d : ℝ) / δ) ≤ Real.log (2 * ((n : ℝ) - 1) / δ) :=
        Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_right (by linarith) hδ.le)
      have halg :
          (16 / 3) * (d : ℝ) * Real.log (2 * (d : ℝ) / δ) / (β * (ε / 2) ^ 2) =
            (64 / 3) * ((n : ℝ) - 1) * Real.log (2 * (d : ℝ) / δ) / (c * ε ^ 2) := by
        dsimp only [β]
        field_simp [hc.ne', hdr_pos.ne', hn_sub_pos.ne', hε.ne']
        ring
      rw [halg]
      exact le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (by positivity)) hr
    have hlvg := lvg_score_sampling_thm hU_H hd_pos (jointERPMF hZ) hβ hpHat hδ
      (by linarith : 0 < ε / 2) (by linarith : ε / 2 ≤ 1) hr_lvg
    rw [← jointERMeasure_def hZ r] at hlvg
    have hprob_eq : (fun e ↦ (jointERPMF hZ e).toReal) = jointERProb N₁ N₂ :=
      funext (jointERPMF_toReal hZ)
    refine hlvg.trans (measureReal_mono fun ω hω ↦ ?_)
    simp only [mem_ofPred_eq, hprob_eq, ← jlsSketch_def] at hω ⊢
    exact isSpectralSparsifier_of_norm_sub_gram_le hU_H hBH_fac
      (transpose_boundaryMatrix_mul_self H)
      (sparsifiedNetwork_laplacianMatrix H (jointERProb_nonneg N₁ N₂) ω).symm
      hε.le hε1.le hω

end IntersectionSparsification

/-! ### 4. Spielman–Srivastava Specialization and Distinct-Network Non-Vacuity Witness -/

section SpecializationAndWitness

/-- **Single-network Spielman–Srivastava specialization** (`N₁ = N₂ = G`, `c = 1`):
for any connected resistor network `G` on `Fin n` (`2 ≤ n`), `0 < δ`, `0 < ε < 1`, and
`(64 / 3) * (n - 1) * log (2 * (n - 1) / δ) / ε² ≤ r`, sampling `r` edges with replacement
according to `w_e r_e / (n - 1)` produces an `ε`-spectral sparsifier of `G` with probability at
least `1 - δ` and expected active-edge count at most `r`. -/
theorem cor_single_network_sparsifier {n r : ℕ} (hn : 2 ≤ n)
    {G : ResistorNetwork (Fin n)} (hG : G.Connected)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε < 1)
    (hr : (64 / 3) * ((n : ℝ) - 1) * Real.log (2 * ((n : ℝ) - 1) / δ) / ε ^ 2 ≤ (r : ℝ)) :
    let hZ : 0 < ∑ e' : Fin (Nat.choose n 2), jointERWeight G G e' := by
      rw [sum_jointERWeight_self_of_connected hG]
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    1 - δ ≤
        (jointERMeasure hZ r).real
          {ω : Fin r → Fin (Nat.choose n 2) |
            IsSpectralSparsifier G (sparsifiedNetwork G (jointERProb G G) ω) ε} ∧
      ∫ ω, ((Finset.univ.filter fun e : Fin (Nat.choose n 2) ↦
          0 < (sparsifiedNetwork G (jointERProb G G) ω).conductance
            (edgeEquiv n e).1.1 (edgeEquiv n e).1.2).card : ℝ) ∂(jointERMeasure hZ r) ≤
        (r : ℝ) := by
  intro hZ
  have hdom (u v : Fin n) (_ : 0 < (intersectNetwork G G).conductance u v) :
      1 * (intersectNetwork G G).mpEffectiveResistance u v ≤
        jointEffectiveResistance G G u v := by
    simp [intersectNetwork_self, jointEffectiveResistance_self_network]
  have hr1 : (64 / 3) * ((n : ℝ) - 1) * Real.log (2 * ((n : ℝ) - 1) / δ) /
      (1 * ε ^ 2) ≤ (r : ℝ) := by simpa only [one_mul] using hr
  simpa only [intersectNetwork_self] using
    cor_intersection_sparsifier hZ zero_lt_one hdom hδ hε hε1 hr1

private def witnessBoostNet (b : Fin 5) : ResistorNetwork (Fin 5) where
  conductance u v := if u = v then 0 else if s(u, v) = s((0 : Fin 5), b) then 2 else 1
  conductance_nonneg u v := by split_ifs <;> norm_num
  conductance_symm u v := by
    rw [Sym2.eq_swap]
    by_cases h : u = v <;> simp [h, eq_comm]
  conductance_self u := by simp

private lemma witnessBoostNet_le {b₁ b₂ : Fin 5} (hb : b₁ ≠ b₂) (u v : Fin 5) :
    (witnessBoostNet b₁).conductance u v ≤
      Real.sqrt 2 *
        (intersectNetwork (witnessBoostNet b₁) (witnessBoostNet b₂)).conductance u v := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  rw [intersectNetwork_conductance]
  dsimp only [witnessBoostNet]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ↓reduceIte]
    by_cases h1 : s(u, v) = s((0 : Fin 5), b₁)
    · have hnot2 : ¬ s((0 : Fin 5), b₁) = s((0 : Fin 5), b₂) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h0, h⟩
        · exact hb h
        · exact hb (h.trans h0)
      simp only [h1, hnot2, ↓reduceIte, mul_one, hsq2, le_rfl]
    · simp only [h1, ↓reduceIte, one_mul]
      split_ifs
      · linarith [hsq2]
      · rw [Real.sqrt_one, mul_one]; exact hge1

/-- **Distinct-network non-vacuity witness for `cor_intersection_sparsifier`**:
there exist two genuinely distinct connected 5-vertex networks `N₁ ≠ N₂` whose intersection
`H = intersectNetwork N₁ N₂` is connected and satisfies active-edge resistance domination via
`jointEffectiveResistance_ge_of_conductance_le` (`K = √2`, `c = (√2)⁻¹`), such that at distortion
`ε = 1 / 2` (`1 / √5 < 1 / 2 < 1`), failure tolerance `δ = 1 / 4`, and explicit sample count
`r = 2560`, `sparsifiedNetwork H (jointERProb N₁ N₂) ω` is a `(1 / 2)`-spectral sparsifier of `H`
with probability at least `3 / 4` and has expected active-edge count at most `2560`. -/
theorem cor_intersection_sparsifier_nonvacuous_witness :
    (1 / Real.sqrt 5 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
      ∃ (N₁ N₂ : ResistorNetwork (Fin 5))
        (hZ : 0 < ∑ e' : Fin (Nat.choose 5 2), jointERWeight N₁ N₂ e'),
        N₁ ≠ N₂ ∧ N₁.Connected ∧ N₂.Connected ∧ (intersectNetwork N₁ N₂).Connected ∧
          (3 / 4 : ℝ) ≤
            (jointERMeasure hZ 2560).real
              {ω : Fin 2560 → Fin (Nat.choose 5 2) |
                IsSpectralSparsifier (intersectNetwork N₁ N₂)
                  (sparsifiedNetwork (intersectNetwork N₁ N₂) (jointERProb N₁ N₂) ω) (1 / 2)} ∧
          ∫ ω, ((Finset.univ.filter fun e : Fin (Nat.choose 5 2) ↦
              0 < (sparsifiedNetwork (intersectNetwork N₁ N₂) (jointERProb N₁ N₂) ω).conductance
                (edgeEquiv 5 e).1.1 (edgeEquiv 5 e).1.2).card : ℝ) ∂(jointERMeasure hZ 2560) ≤
            2560 := by
  have hε_range : 1 / Real.sqrt 5 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := by
    refine ⟨?_, by norm_num⟩
    have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_iff₀ h5]
    have hlt : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  let N₁ := witnessBoostNet 1
  let N₂ := witnessBoostNet 2
  let H := intersectNetwork N₁ N₂
  have hne : N₁ ≠ N₂ := fun h ↦ by
    have h01 : N₁.conductance 0 1 = N₂.conductance 0 1 := congrFun (congrFun (congrArg _ h) 0) 1
    norm_num [N₁, N₂, witnessBoostNet, Sym2.eq_iff] at h01
  have hH_conn : H.Connected := SimpleGraph.Connected.mk fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.rfl
    · refine SimpleGraph.Adj.reachable ?_
      rw [ResistorNetwork.supportGraph_adj, intersectNetwork_conductance, Real.sqrt_pos]
      have hpos (b : Fin 5) : 0 < (witnessBoostNet b).conductance u v := by
        dsimp only [witnessBoostNet]; split_ifs <;> norm_num
      exact mul_pos (hpos 1) (hpos 2)
  obtain ⟨hN₁_conn, hN₂_conn⟩ := connected_of_intersectNetwork_connected hH_conn
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hle₁ : ∀ u v : Fin 5, N₁.conductance u v ≤ Real.sqrt 2 * H.conductance u v :=
    witnessBoostNet_le (by decide : (1 : Fin 5) ≠ 2)
  have hle₂ : ∀ u v : Fin 5, N₂.conductance u v ≤ Real.sqrt 2 * H.conductance u v := fun u v ↦ by
    simpa only [H, intersectNetwork_comm N₁ N₂] using
      witnessBoostNet_le (by decide : (2 : Fin 5) ≠ 1) u v
  have hdom (u v : Fin 5) (_ : 0 < H.conductance u v) :
      (Real.sqrt 2)⁻¹ * H.mpEffectiveResistance u v ≤
        jointEffectiveResistance N₁ N₂ u v :=
    jointEffectiveResistance_ge_of_conductance_le hH_conn hsqrt2_pos hle₁ hle₂ u v
  have hc_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr hsqrt2_pos
  have hZ : 0 < ∑ e' : Fin (Nat.choose 5 2), jointERWeight N₁ N₂ e' :=
    sum_jointERWeight_pos_of_domination (by decide) hH_conn hc_pos hdom
  have hr :
      (64 / 3) * ((5 : ℝ) - 1) * Real.log (2 * ((5 : ℝ) - 1) / (1 / 4 : ℝ)) /
        ((Real.sqrt 2)⁻¹ * (1 / 2 : ℝ) ^ 2) ≤ (2560 : ℝ) := by
    have hlog32 : Real.log (2 * ((5 : ℝ) - 1) / (1 / 4 : ℝ)) ≤ 5 := by
      have h32 : 2 * ((5 : ℝ) - 1) / (1 / 4 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h32, Real.log_pow]; norm_num; linarith
    have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hrewrite :
        (64 / 3) * ((5 : ℝ) - 1) * Real.log (2 * ((5 : ℝ) - 1) / (1 / 4 : ℝ)) /
            ((Real.sqrt 2)⁻¹ * (1 / 2 : ℝ) ^ 2) =
          (1024 / 3 : ℝ) * Real.sqrt 2 * Real.log (2 * ((5 : ℝ) - 1) / (1 / 4 : ℝ)) := by
      field_simp [hsqrt2_pos.ne']; ring
    have hlog_nn : 0 ≤ Real.log (2 * ((5 : ℝ) - 1) / (1 / 4 : ℝ)) :=
      Real.log_nonneg (by norm_num)
    rw [hrewrite]; nlinarith
  obtain ⟨hprob, hexp⟩ := cor_intersection_sparsifier hZ hc_pos hdom
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hr
  exact ⟨hε_range, N₁, N₂, hZ, hne, hN₁_conn, hN₂_conn, hH_conn, by linarith,
    by simpa using hexp⟩

end SpecializationAndWitness

end Papers.arxiv_2610_29466

end
