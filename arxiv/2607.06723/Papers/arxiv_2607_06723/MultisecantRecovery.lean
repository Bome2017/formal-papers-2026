module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Optimization Geometrodynamics:
   Variational Reduction and Interaction Curvature", arXiv:2607.06723,
   https://arxiv.org/abs/2607.06723. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06723.ActionSolver

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Matrix.Rpow

/-!
# Canonical Multi-Secant Recovery and Sharp Rank Threshold

This module formalizes Section 7 and Appendix F.4
(`f_solver_recovery_proofs.tex:442-496`) of *Optimization Geometrodynamics: Variational Reduction
and Interaction Curvature* (`arXiv:2607.06723`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), establishing:

* the determinant-one inverse shape $P_\star = c_H H^{-1}$ with $c_H = (\det H)^{1/d}$;
* cumulative shape-normalized action fibers $\mathscr{C}_k = \{P \in \mathscr{P}_d : P A_k =
  B_k\}$ and canonical outer projections
  $P_k = \arg\min_{P \in \mathscr{C}_k} d_{\mathrm{AI}}(P_{k-1}, P)$;
* Theorem 8: unique updates preserving earlier secants,
  the $\mathrm{CAT}(0)$ Pythagorean decrease, telescoping
  energy, Cauchy--Schwarz path length, the sharp rank threshold $r_K = d - 1$ vs. $r \le d - 2$,
  block round count
  $K = \lceil (d - 1) / b \rceil$, and congruence
  reduction of each outer projection to `certified_action_solver`;
* the 2D unknown-scale counterexample (`06_multisecant_recovery.tex:75-89`) showing that the
  scalar gauge $c_H$ cannot be dropped.

## Main declarations

* `Papers.arxiv_2607_06723.inverseShapeScalar`,
  `Papers.arxiv_2607_06723.inverseShapeMatrix`: inverse shape scalar $c_H = (\det H)^{1/d}$
  and matrix $P_\star = c_H H^{-1} \in \mathscr{P}_d$.
* `Papers.arxiv_2607_06723.nestedActionA`, `Papers.arxiv_2607_06723.nestedActionB`,
  `Papers.arxiv_2607_06723.nestedActionBase`, `Papers.arxiv_2607_06723.nestedFiber`,
  `Papers.arxiv_2607_06723.multisecantSeq`: cumulative shape-normalized actions, nested
  fibers, and outer $\mathrm{CAT}(0)$ projection sequence.
* `Papers.arxiv_2607_06723.nested_multisecant_recovery`: complete Theorem 8 covering all
  recovery laws, sharp threshold, block rounds, and `ActionSolver` congruence reduction.
* `Papers.arxiv_2607_06723.twoDimHessian`, `Papers.arxiv_2607_06723.twoDimProbe`,
  `Papers.arxiv_2607_06723.unknown_scale_counterexample`: 2D unknown-scale counterexample.

## Source correspondence

* `sections/06_multisecant_recovery.tex` &
  `appendix/f_solver_recovery_proofs.tex`:
  , ,
  , ,
  , ,
  , ,
  , and the 2D counterexample.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Matrix Metric Set Topology
open Matrix (PosDefMatrix)
open scoped MatrixOrder Topology

namespace Papers.arxiv_2607_06723

open Matrix.PosDefMatrix (frobNorm)

/-! ### Private matrix and arithmetic helpers -/

section Helpers

private lemma isHermitian_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hM.eq

private lemma isHermitian_of_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : Mᵀ = M) :
    M.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact hM

private lemma posDef_diagonal_two {t : ℝ} (ht : 0 < t) :
    (diagonal ![1, t] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_of_transpose_eq (by simp)) fun x hx ↦ ?_
  have hdot : star x ⬝ᵥ (diagonal ![1, t] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x =
      x 0 ^ 2 + t * x 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hdot]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (mul_nonneg ht.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ht (sq_pos_of_ne_zero h1))

private lemma slSym_diag_pair_mem {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    diagonal (fun i : Fin n ↦ (if i = i₀ then t else 0) + (if i = i₁ then -t else 0)) ∈
      slSymSubspace n := by
  intro i₀ i₁
  rw [mem_slSymSubspace]
  refine ⟨isHermitian_of_transpose_eq (by simp), ?_⟩
  rw [Matrix.trace_diagonal, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

private lemma detOneExp_diag_pair_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun t : ℝ ↦
      detOneExp
        ⟨diagonal (fun i : Fin n ↦
          (if i = ⟨0, by omega⟩ then t else 0) + (if i = ⟨1, by omega⟩ then -t else 0)),
          slSym_diag_pair_mem hn t⟩) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have hval := congrArg Fin.val h
    dsimp only [i₀, i₁] at hval
    omega
  intro t₁ t₂ ht
  have hlog := congrArg (fun S ↦ (detOneLog S : Matrix (Fin n) (Fin n) ℝ) i₀ i₀) ht
  simpa [i₀, i₁, hne] using hlog

end Helpers

/-! ### 1. Determinant-one inverse shape -/

section InverseShape

/-- The determinant-normalization scalar $c_H = (\det H)^{1/d}$ for $H \in \mathrm{SPD}^d$. -/
def inverseShapeScalar {d : ℕ} (H : PosDefMatrix (Fin d)) : ℝ :=
  ((H : Matrix (Fin d) (Fin d) ℝ).det) ^ (1 / (d : ℝ))

/-- Definitional equality for `inverseShapeScalar`. -/
theorem inverseShapeScalar_def {d : ℕ} (H : PosDefMatrix (Fin d)) :
    inverseShapeScalar H = ((H : Matrix (Fin d) (Fin d) ℝ).det) ^ (1 / (d : ℝ)) := by
  rfl

/-- Strict positivity $c_H > 0$ for every $H \in \mathrm{SPD}^d$. -/
theorem inverseShapeScalar_pos {d : ℕ} (H : PosDefMatrix (Fin d)) :
    0 < inverseShapeScalar H :=
  Real.rpow_pos_of_pos H.prop.det_pos _

/-- Power identity $c_H^d = \det H$ for every $H \in \mathrm{SPD}^d$. -/
theorem inverseShapeScalar_pow_d_eq_det {d : ℕ} (H : PosDefMatrix (Fin d)) :
    inverseShapeScalar H ^ d = (H : Matrix (Fin d) (Fin d) ℝ).det := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Matrix.det_isEmpty]
  · have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [inverseShapeScalar_def, ← Real.rpow_natCast, ← Real.rpow_mul H.prop.det_pos.le,
      one_div_mul_cancel hd_ne, Real.rpow_one]

/-- The determinant-one inverse shape $P_\star = c_H H^{-1} \in \mathscr{P}_d$. -/
def inverseShapeMatrix {d : ℕ} (H : PosDefMatrix (Fin d)) : DetOneSPD d :=
  ⟨⟨inverseShapeScalar H • ((H⁻¹ : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ),
      (H⁻¹).prop.smul (inverseShapeScalar_pos H)⟩, by
    rw [PosDefMatrix.coe_mk, Matrix.det_smul, Fintype.card_fin, inverseShapeScalar_pow_d_eq_det,
      PosDefMatrix.coe_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      mul_inv_cancel₀ H.prop.det_pos.ne']⟩

/-- Definitional matrix equality for `inverseShapeMatrix`. -/
theorem inverseShapeMatrix_def {d : ℕ} (H : PosDefMatrix (Fin d)) :
    ((inverseShapeMatrix H : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) =
      inverseShapeScalar H • (H : Matrix (Fin d) (Fin d) ℝ)⁻¹ := by
  rfl

/-- Coercion of `inverseShapeMatrix H` to `Matrix (Fin d) (Fin d) ℝ`. -/
@[simp]
theorem coe_inverseShapeMatrix {d : ℕ} (H : PosDefMatrix (Fin d)) :
    ((inverseShapeMatrix H : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) =
      inverseShapeScalar H • (H : Matrix (Fin d) (Fin d) ℝ)⁻¹ := by
  rfl

/-- Right multiplication identity $P_\star H = c_H I_d$. -/
theorem inverseShapeMatrix_mul_H {d : ℕ} (H : PosDefMatrix (Fin d)) :
    ((inverseShapeMatrix H : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) *
        (H : Matrix (Fin d) (Fin d) ℝ) =
      inverseShapeScalar H • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [coe_inverseShapeMatrix, smul_mul_assoc,
    nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp H.prop.isUnit)]

/-- Left multiplication identity $H P_\star = c_H I_d$. -/
theorem H_mul_inverseShapeMatrix {d : ℕ} (H : PosDefMatrix (Fin d)) :
    (H : Matrix (Fin d) (Fin d) ℝ) *
        ((inverseShapeMatrix H : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) =
      inverseShapeScalar H • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [coe_inverseShapeMatrix, mul_smul_comm,
    mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp H.prop.isUnit)]

end InverseShape

/-! ### 2. Nested column spaces, action fibers, and outer projections -/

section NestedFibers

/-- Column-space inclusion `range S₁.mulVecLin ≤ range S₂.mulVecLin` holds if and only if
`S₁ = S₂ * E` for some coefficient matrix `E`. -/
theorem nested_cols_iff_range_le {d r₁ r₂ : ℕ}
    (S₁ : Matrix (Fin d) (Fin r₁) ℝ) (S₂ : Matrix (Fin d) (Fin r₂) ℝ) :
    LinearMap.range S₁.mulVecLin ≤ LinearMap.range S₂.mulVecLin ↔
      ∃ E : Matrix (Fin r₂) (Fin r₁) ℝ, S₁ = S₂ * E := by
  constructor
  · intro hle
    have hcol (j : Fin r₁) : ∃ e : Fin r₂ → ℝ, S₂ *ᵥ e = S₁ *ᵥ Pi.single j 1 := by
      have hmem : S₁.mulVecLin (Pi.single j 1) ∈ LinearMap.range S₂.mulVecLin :=
        hle ⟨Pi.single j 1, rfl⟩
      simpa [Matrix.mulVecLin_apply] using hmem
    choose e he using hcol
    refine ⟨Matrix.of fun i j ↦ e j i, ?_⟩
    ext i j
    have hij := congrFun (he j) i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hij
    simpa [Matrix.mul_apply] using hij.symm
  · rintro ⟨E, rfl⟩ v ⟨x, rfl⟩
    exact ⟨E *ᵥ x, by simp [mulVec_mulVec]⟩

/-- Iterated column-space inclusion from step-by-step nesting. -/
theorem range_le_of_nested {d : ℕ} {r : ℕ → ℕ}
    {S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ}
    (h_nested : ∀ k : ℕ, LinearMap.range (S k).mulVecLin ≤
      LinearMap.range (S (k + 1)).mulVecLin)
    {j k : ℕ} (hjk : j ≤ k) :
    LinearMap.range (S j).mulVecLin ≤ LinearMap.range (S k).mulVecLin := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hjk
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (h_nested k)

/-- The cumulative Hessian action matrix $A_k = H S^{(k)}$. -/
def nestedActionA {d r : ℕ} (H : PosDefMatrix (Fin d)) (S : Matrix (Fin d) (Fin r) ℝ) :
    Matrix (Fin d) (Fin r) ℝ :=
  (H : Matrix (Fin d) (Fin d) ℝ) * S

/-- Definitional equality for `nestedActionA`. -/
theorem nestedActionA_def {d r : ℕ} (H : PosDefMatrix (Fin d)) (S : Matrix (Fin d) (Fin r) ℝ) :
    nestedActionA H S = (H : Matrix (Fin d) (Fin d) ℝ) * S := by
  rfl

/-- Full column rank of `S` implies full column rank of `nestedActionA H S = H * S`. -/
theorem nestedActionA_mulVec_injective {d r : ℕ} (H : PosDefMatrix (Fin d))
    {S : Matrix (Fin d) (Fin r) ℝ} (hS : Function.Injective S.mulVec) :
    Function.Injective (nestedActionA H S).mulVec := by
  intro x y hxy
  rw [nestedActionA_def, ← mulVec_mulVec, ← mulVec_mulVec] at hxy
  exact hS (Matrix.mulVec_injective_of_isUnit H.prop.isUnit hxy)

/-- The cumulative shape-normalized target $B_k = c_H S^{(k)}$. -/
def nestedActionB {d r : ℕ} (H : PosDefMatrix (Fin d)) (S : Matrix (Fin d) (Fin r) ℝ) :
    Matrix (Fin d) (Fin r) ℝ :=
  inverseShapeScalar H • S

/-- Definitional equality for `nestedActionB`. -/
theorem nestedActionB_def {d r : ℕ} (H : PosDefMatrix (Fin d)) (S : Matrix (Fin d) (Fin r) ℝ) :
    nestedActionB H S = inverseShapeScalar H • S := by
  rfl

/-- Admissibility $A_k^\top B_k = c_H (S^{(k)})^\top H S^{(k)} \in \mathrm{SPD}^r$ for full
column rank $S^{(k)}$. -/
theorem nestedActionAB_posDef {d r : ℕ} (H : PosDefMatrix (Fin d))
    {S : Matrix (Fin d) (Fin r) ℝ} (hS : Function.Injective S.mulVec) :
    ((nestedActionA H S)ᵀ * nestedActionB H S).PosDef := by
  rw [nestedActionA_def, nestedActionB_def, transpose_mul, isHermitian_transpose_eq H.prop.1,
    Matrix.mul_smul]
  have hSHS : (Sᵀ * (H : Matrix (Fin d) (Fin d) ℝ) * S).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      H.prop.conjTranspose_mul_mul_same hS
  exact hSHS.smul (inverseShapeScalar_pos H)

/-- Admissibility of the congruent transformed action pair
$(\widetilde{A}, \widetilde{B}) = (P_{\mathrm{ref}}^{1/2} A, P_{\mathrm{ref}}^{-1/2} B)$. -/
theorem nestedAction_congr_posDef {d r : ℕ} (H : PosDefMatrix (Fin d))
    {S : Matrix (Fin d) (Fin r) ℝ} (hS : Function.Injective S.mulVec) (P_ref : DetOneSPD d) :
    (((P_ref.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ) * nestedActionA H S)ᵀ *
      ((P_ref.toPosDef.invSqrt : Matrix (Fin d) (Fin d) ℝ) * nestedActionB H S)).PosDef := by
  rw [transpose_mul, isHermitian_transpose_eq P_ref.toPosDef.sqrt.prop.1, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ P_ref.toPosDef.invSqrt.val, P_ref.toPosDef.sqrt_mul_invSqrt,
    Matrix.one_mul]
  exact nestedActionAB_posDef H hS

/-- Admissible `ActionBase` wrapper for `nestedActionB H S` relative to `nestedActionA H S`. -/
def nestedActionBase {d r : ℕ} (H : PosDefMatrix (Fin d)) {S : Matrix (Fin d) (Fin r) ℝ}
    (hS : Function.Injective S.mulVec) : ActionBase (nestedActionA H S) :=
  ⟨nestedActionB H S, nestedActionAB_posDef H hS⟩

/-- Definitional equality for `nestedActionBase`. -/
theorem nestedActionBase_def {d r : ℕ} (H : PosDefMatrix (Fin d)) {S : Matrix (Fin d) (Fin r) ℝ}
    (hS : Function.Injective S.mulVec) :
    nestedActionBase H hS = ⟨nestedActionB H S, nestedActionAB_posDef H hS⟩ := by
  rfl

/-- Underlying matrix of `nestedActionBase H hS`. -/
@[simp]
theorem coe_nestedActionBase {d r : ℕ} (H : PosDefMatrix (Fin d)) {S : Matrix (Fin d) (Fin r) ℝ}
    (hS : Function.Injective S.mulVec) :
    ((nestedActionBase H hS : ActionBase (nestedActionA H S)) : Matrix (Fin d) (Fin r) ℝ) =
      nestedActionB H S := by
  rfl

/-- The cumulative shape-normalized action fiber
$\mathscr{C}_k = \{P \in \mathscr{P}_d : P A_k = B_k\}$. -/
def nestedFiber {d r : ℕ} (H : PosDefMatrix (Fin d)) (S : Matrix (Fin d) (Fin r) ℝ) :
    Set (DetOneSPD d) :=
  ActionFiber (nestedActionA H S) (nestedActionB H S)

/-- Definitional equality for `nestedFiber`. -/
theorem nestedFiber_def {d r : ℕ} (H : PosDefMatrix (Fin d)) (S : Matrix (Fin d) (Fin r) ℝ) :
    nestedFiber H S = ActionFiber (nestedActionA H S) (nestedActionB H S) := by
  rfl

/-- Membership characterization for `nestedFiber H S`. -/
@[simp]
theorem mem_nestedFiber_iff {d r : ℕ} {H : PosDefMatrix (Fin d)}
    {S : Matrix (Fin d) (Fin r) ℝ} {P : DetOneSPD d} :
    P ∈ nestedFiber H S ↔
      ((P : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) * nestedActionA H S =
        nestedActionB H S := by
  rw [nestedFiber_def, mem_actionFiber_iff, actionMap_apply]

/-- The determinant-one inverse shape $P_\star$ lies in every fiber $\mathscr{C}_k$. -/
theorem inverseShapeMatrix_mem_nestedFiber {d r : ℕ} (H : PosDefMatrix (Fin d))
    (S : Matrix (Fin d) (Fin r) ℝ) :
    inverseShapeMatrix H ∈ nestedFiber H S := by
  rw [mem_nestedFiber_iff, nestedActionA_def, nestedActionB_def, ← Matrix.mul_assoc,
    inverseShapeMatrix_mul_H, Matrix.smul_mul, Matrix.one_mul]

/-- Every shape-normalized fiber `nestedFiber H S` is nonempty. -/
theorem nestedFiber_nonempty {d r : ℕ} (H : PosDefMatrix (Fin d)) (S : Matrix (Fin d) (Fin r) ℝ) :
    (nestedFiber H S).Nonempty :=
  ⟨inverseShapeMatrix H, inverseShapeMatrix_mem_nestedFiber H S⟩

/-- Every shape-normalized fiber `nestedFiber H S` is closed in `DetOneSPD d`. -/
theorem nestedFiber_isClosed {d r : ℕ} (H : PosDefMatrix (Fin d)) (S : Matrix (Fin d) (Fin r) ℝ) :
    IsClosed (nestedFiber H S) :=
  actionFiber_isClosed _ _

/-- Every shape-normalized fiber `nestedFiber H S` is complete in `DetOneSPD d`. -/
theorem nestedFiber_isComplete {d r : ℕ} (H : PosDefMatrix (Fin d))
    (S : Matrix (Fin d) (Fin r) ℝ) : IsComplete (nestedFiber H S) :=
  actionFiber_isComplete _ _

/-- Every full-column-rank fiber `nestedFiber H S` is geodesically convex in `DetOneSPD d`. -/
theorem nestedFiber_isGeodesicallyConvex {d r : ℕ} (H : PosDefMatrix (Fin d))
    {S : Matrix (Fin d) (Fin r) ℝ} (hS : Function.Injective S.mulVec) :
    Metric.IsGeodesicallyConvex (nestedFiber H S) :=
  actionFiber_isGeodesicallyConvex (nestedActionA_mulVec_injective H hS)

/-- Column-space inclusion implies reverse inclusion of action fibers:
$\mathrm{col}\, S_1 \subseteq \mathrm{col}\, S_2 \implies \mathscr{C}(S_2) \subseteq
\mathscr{C}(S_1)$. -/
theorem nestedFiber_antitone_of_range_le {d r₁ r₂ : ℕ} (H : PosDefMatrix (Fin d))
    {S₁ : Matrix (Fin d) (Fin r₁) ℝ} {S₂ : Matrix (Fin d) (Fin r₂) ℝ}
    (hle : LinearMap.range S₁.mulVecLin ≤ LinearMap.range S₂.mulVecLin) :
    nestedFiber H S₂ ⊆ nestedFiber H S₁ := by
  obtain ⟨E, rfl⟩ := (nested_cols_iff_range_le S₁ S₂).mp hle
  intro P hP
  rw [mem_nestedFiber_iff, nestedActionA_def, nestedActionB_def] at hP ⊢
  calc ((P : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) *
        ((H : Matrix (Fin d) (Fin d) ℝ) * (S₂ * E))
      = (((P : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) *
          ((H : Matrix (Fin d) (Fin d) ℝ) * S₂)) * E := by
        simp only [Matrix.mul_assoc]
    _ = (inverseShapeScalar H • S₂) * E := by rw [hP]
    _ = inverseShapeScalar H • (S₂ * E) := Matrix.smul_mul _ _ _

/-- Nested column spaces give $\mathscr{C}_k \subseteq \mathscr{C}_j$ whenever $j \le k$. -/
theorem nestedFiber_antitone {d : ℕ} (H : PosDefMatrix (Fin d)) {r : ℕ → ℕ}
    {S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ}
    (h_nested : ∀ k : ℕ, LinearMap.range (S k).mulVecLin ≤
      LinearMap.range (S (k + 1)).mulVecLin)
    {j k : ℕ} (hjk : j ≤ k) :
    nestedFiber H (S k) ⊆ nestedFiber H (S j) :=
  nestedFiber_antitone_of_range_le H (range_le_of_nested h_nested hjk)

/-- The canonical multi-secant outer projection sequence
$P_0$ given, $P_{k+1} = \arg\min_{P \in \mathscr{C}_{k+1}} d_{\mathrm{AI}}(P_k, P)$. -/
def multisecantSeq {d : ℕ} (H : PosDefMatrix (Fin d)) {r : ℕ → ℕ}
    (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec)
    (P₀ : DetOneSPD d) : ℕ → DetOneSPD d
  | 0 => P₀
  | k + 1 =>
    Metric.catZeroProj
      (nestedFiber_nonempty H (S (k + 1)))
      (nestedFiber_isComplete H (S (k + 1)))
      (nestedFiber_isGeodesicallyConvex H (hS_inj (k + 1)))
      (multisecantSeq H S hS_inj P₀ k)

/-- Definitional equality for `multisecantSeq`. -/
theorem multisecantSeq_def {d : ℕ} (H : PosDefMatrix (Fin d)) {r : ℕ → ℕ}
    (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec)
    (P₀ : DetOneSPD d) :
    multisecantSeq H S hS_inj P₀ = fun k ↦ match k with
      | 0 => P₀
      | k + 1 =>
        Metric.catZeroProj
          (nestedFiber_nonempty H (S (k + 1)))
          (nestedFiber_isComplete H (S (k + 1)))
          (nestedFiber_isGeodesicallyConvex H (hS_inj (k + 1)))
          (multisecantSeq H S hS_inj P₀ k) := by
  funext k; cases k <;> rfl

/-- Base step $P_0$ of `multisecantSeq`. -/
@[simp]
theorem multisecantSeq_zero {d : ℕ} (H : PosDefMatrix (Fin d)) {r : ℕ → ℕ}
    (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec)
    (P₀ : DetOneSPD d) :
    multisecantSeq H S hS_inj P₀ 0 = P₀ := by
  rfl

/-- Recursive projection step $P_{k+1}$ of `multisecantSeq`. -/
@[simp]
theorem multisecantSeq_succ {d : ℕ} (H : PosDefMatrix (Fin d)) {r : ℕ → ℕ}
    (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec)
    (P₀ : DetOneSPD d) (k : ℕ) :
    multisecantSeq H S hS_inj P₀ (k + 1) =
      Metric.catZeroProj
        (nestedFiber_nonempty H (S (k + 1)))
        (nestedFiber_isComplete H (S (k + 1)))
        (nestedFiber_isGeodesicallyConvex H (hS_inj (k + 1)))
        (multisecantSeq H S hS_inj P₀ k) := by
  rfl

end NestedFibers

/-! ### 3. Theorem 8: Nested canonical multi-secant recovery -/

section MultisecantRecovery

/-- Each outer projection step admits a unique nearest point in $\mathscr{C}_{k+1}$ from $P_k$,
namely $P_{k+1} = \mathrm{multisecantSeq}\, H\, S\, hS_{\mathrm{inj}}\, P_0\, (k + 1)$. -/
theorem existsUnique_multisecantSeq_step {d : ℕ} (H : PosDefMatrix (Fin d)) {r : ℕ → ℕ}
    (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec)
    (P₀ : DetOneSPD d) (k : ℕ) :
    ∃! P : DetOneSPD d,
      P ∈ nestedFiber H (S (k + 1)) ∧
        ∀ Q ∈ nestedFiber H (S (k + 1)),
          dist (multisecantSeq H S hS_inj P₀ k) P ≤
            dist (multisecantSeq H S hS_inj P₀ k) Q :=
  Metric.existsUnique_catZeroProj
    (nestedFiber_nonempty H (S (k + 1)))
    (nestedFiber_isComplete H (S (k + 1)))
    (nestedFiber_isGeodesicallyConvex H (hS_inj (k + 1)))
    (multisecantSeq H S hS_inj P₀ k)

/-- Every update $P_{k+1}$ lies in $\mathscr{C}_{k+1}$ and minimizes distance to $P_k$. -/
theorem multisecantSeq_mem_nestedFiber {d : ℕ} (H : PosDefMatrix (Fin d)) {r : ℕ → ℕ}
    (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec)
    (P₀ : DetOneSPD d) (k : ℕ) :
    multisecantSeq H S hS_inj P₀ (k + 1) ∈ nestedFiber H (S (k + 1)) ∧
      ∀ Q ∈ nestedFiber H (S (k + 1)),
        dist (multisecantSeq H S hS_inj P₀ k) (multisecantSeq H S hS_inj P₀ (k + 1)) ≤
          dist (multisecantSeq H S hS_inj P₀ k) Q :=
  ⟨Metric.catZeroProj_mem _ _ _ _, fun _ hQ ↦ Metric.dist_catZeroProj_le _ _ _ _ hQ⟩

/-- Every outer projection $P_{k+1}$ preserves all earlier cumulative secants
($P_{k+1} \in \mathscr{C}_j$ for all $j \le k + 1$). -/
theorem multisecantSeq_preserves_earlier {d : ℕ} (H : PosDefMatrix (Fin d)) {r : ℕ → ℕ}
    (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec)
    (h_nested : ∀ k : ℕ, LinearMap.range (S k).mulVecLin ≤
      LinearMap.range (S (k + 1)).mulVecLin)
    (P₀ : DetOneSPD d) {j k : ℕ} (hjk : j ≤ k + 1) :
    multisecantSeq H S hS_inj P₀ (k + 1) ∈ nestedFiber H (S j) :=
  nestedFiber_antitone H h_nested hjk (multisecantSeq_mem_nestedFiber H S hS_inj P₀ k).1

/-- **CAT(0) Pythagorean inequality:** for every $k$,
$d_{\mathrm{AI}}(P_{k+1}, P_\star)^2 + d_{\mathrm{AI}}(P_k, P_{k+1})^2 \le
d_{\mathrm{AI}}(P_k, P_\star)^2$. -/
theorem multisecantSeq_pythagorean {d : ℕ} (H : PosDefMatrix (Fin d)) {r : ℕ → ℕ}
    (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec)
    (P₀ : DetOneSPD d) (k : ℕ) :
    dist (multisecantSeq H S hS_inj P₀ (k + 1)) (inverseShapeMatrix H) ^ 2 +
        dist (multisecantSeq H S hS_inj P₀ k) (multisecantSeq H S hS_inj P₀ (k + 1)) ^ 2 ≤
      dist (multisecantSeq H S hS_inj P₀ k) (inverseShapeMatrix H) ^ 2 := by
  have h := Metric.dist_catZeroProj_sq_add_dist_sq_le
    (nestedFiber_nonempty H (S (k + 1)))
    (nestedFiber_isComplete H (S (k + 1)))
    (nestedFiber_isGeodesicallyConvex H (hS_inj (k + 1)))
    (multisecantSeq H S hS_inj P₀ k)
    (inverseShapeMatrix_mem_nestedFiber H (S (k + 1)))
  rw [← multisecantSeq_succ H S hS_inj P₀ k] at h
  linarith

/-- **Telescoping step energy bound:**
$\sum_{j=0}^{k-1} d_{\mathrm{AI}}(P_j, P_{j+1})^2 \le d_{\mathrm{AI}}(P_0, P_\star)^2 -
d_{\mathrm{AI}}(P_k, P_\star)^2$. -/
theorem multisecantSeq_energy {d : ℕ} (H : PosDefMatrix (Fin d)) {r : ℕ → ℕ}
    (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec)
    (P₀ : DetOneSPD d) (k : ℕ) :
    ∑ j ∈ Finset.range k,
        dist (multisecantSeq H S hS_inj P₀ j) (multisecantSeq H S hS_inj P₀ (j + 1)) ^ 2 ≤
      dist P₀ (inverseShapeMatrix H) ^ 2 -
        dist (multisecantSeq H S hS_inj P₀ k) (inverseShapeMatrix H) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpy := multisecantSeq_pythagorean H S hS_inj P₀ k
    linarith

/-- **Cauchy--Schwarz path length bound:**
$\sum_{j=0}^{k-1} d_{\mathrm{AI}}(P_j, P_{j+1}) \le \sqrt{k}\, d_{\mathrm{AI}}(P_0, P_\star)$. -/
theorem multisecantSeq_length {d : ℕ} (H : PosDefMatrix (Fin d)) {r : ℕ → ℕ}
    (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec)
    (P₀ : DetOneSPD d) (k : ℕ) :
    ∑ j ∈ Finset.range k,
        dist (multisecantSeq H S hS_inj P₀ j) (multisecantSeq H S hS_inj P₀ (j + 1)) ≤
      Real.sqrt k * dist P₀ (inverseShapeMatrix H) := by
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := Finset.range k)
    (f := fun j ↦
      dist (multisecantSeq H S hS_inj P₀ j) (multisecantSeq H S hS_inj P₀ (j + 1)))
  rw [Finset.card_range] at hcs
  have henergy := multisecantSeq_energy H S hS_inj P₀ k
  have hsum_le :
      (∑ j ∈ Finset.range k,
        dist (multisecantSeq H S hS_inj P₀ j) (multisecantSeq H S hS_inj P₀ (j + 1))) ^ 2 ≤
      (k : ℝ) * dist P₀ (inverseShapeMatrix H) ^ 2 := by
    have hsub :
        dist P₀ (inverseShapeMatrix H) ^ 2 -
          dist (multisecantSeq H S hS_inj P₀ k) (inverseShapeMatrix H) ^ 2 ≤
        dist P₀ (inverseShapeMatrix H) ^ 2 := by
      linarith [sq_nonneg (dist (multisecantSeq H S hS_inj P₀ k) (inverseShapeMatrix H))]
    exact hcs.trans (mul_le_mul_of_nonneg_left (henergy.trans hsub) (Nat.cast_nonneg k))
  have hsqrt := Real.sqrt_le_sqrt hsum_le
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ dist_nonneg),
    Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq dist_nonneg] at hsqrt
  exact hsqrt

/-- The $1 \times 1$ determinant-one SPD slice `DetOneSPD 1` is a singleton `{1}`. -/
theorem detOneSPD_one_eq_one (P : DetOneSPD 1) : P = 1 := by
  apply DetOneSPD.ext
  ext i j
  fin_cases i; fin_cases j
  have hdet := P.det_eq_one
  rw [Matrix.det_fin_one] at hdet
  simpa using hdet

/-- **Sharp identification threshold:**
when $1 \le d$ and the cumulative probe matrix $S$ has full column rank $r = d - 1$, the action
fiber collapses to the singleton $\{P_\star\}$. -/
theorem nestedFiber_eq_singleton_of_rank_eq_sub_one {d r : ℕ} (hd : 1 ≤ d)
    (H : PosDefMatrix (Fin d)) {S : Matrix (Fin d) (Fin r) ℝ}
    (hS : Function.Injective S.mulVec) (hr : r = d - 1) :
    nestedFiber H S = {inverseShapeMatrix H} := by
  ext Q
  rw [Set.mem_singleton_iff]
  refine ⟨fun hQ ↦ ?_, ?_⟩
  · obtain ⟨F⟩ := exists_actionFrame (nestedActionA_mulVec_injective H hS)
      (by omega : r + 1 = d) zero_lt_one
    let B := nestedActionBase H hS
    obtain ⟨S₁, hS₁⟩ := (actionFiber_mem_iff_exists F B Q).mp hQ
    obtain ⟨S₂, hS₂⟩ := (actionFiber_mem_iff_exists F B (inverseShapeMatrix H)).mp
      (inverseShapeMatrix_mem_nestedFiber H S)
    rw [← hS₁, ← hS₂, detOneSPD_one_eq_one S₁, detOneSPD_one_eq_one S₂]
  · rintro rfl
    exact inverseShapeMatrix_mem_nestedFiber H S

/-- Exact identification $P_K = P_\star$ whenever $1 \le d$, $r_K = d - 1$, and either $1 \le K$
or $d = 1$. -/
theorem multisecantSeq_eq_inverseShapeMatrix_of_rank_eq_sub_one {d : ℕ} (hd : 1 ≤ d)
    (H : PosDefMatrix (Fin d)) {r : ℕ → ℕ}
    (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec)
    (P₀ : DetOneSPD d) {K : ℕ} (hK_ord : 1 ≤ K ∨ d = 1) (hrK : r K = d - 1) :
    multisecantSeq H S hS_inj P₀ K = inverseShapeMatrix H := by
  rcases hK_ord with hK | rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    have hmem := (multisecantSeq_mem_nestedFiber H S hS_inj P₀ k).1
    rw [nestedFiber_eq_singleton_of_rank_eq_sub_one hd H (hS_inj (k + 1)) hrK] at hmem
    exact hmem
  · have h1 := detOneSPD_one_eq_one (multisecantSeq H S hS_inj P₀ K)
    have h2 := detOneSPD_one_eq_one (inverseShapeMatrix H)
    exact h1.trans h2.symm

/-- **Converse underdetermined threshold (`06_multisecant_recovery.tex:61-62`):**
for $2 \le d$, any cumulative rank $r \le d - 2$ leaves infinitely many determinant-one SPD
completions in `nestedFiber H S`. -/
theorem nestedFiber_infinite_of_rank_le_sub_two {d r : ℕ} (hd : 2 ≤ d)
    (H : PosDefMatrix (Fin d)) {S : Matrix (Fin d) (Fin r) ℝ}
    (hS : Function.Injective S.mulVec) (hr : r ≤ d - 2) :
    (nestedFiber H S).Infinite := by
  have hn : 2 ≤ d - r := by omega
  obtain ⟨F⟩ := exists_actionFrame (nestedActionA_mulVec_injective H hS)
    (Nat.add_sub_of_le (by omega : r ≤ d)) (by omega : 0 < d - r)
  let B := nestedActionBase H hS
  let g : ℝ → DetOneSPD d := fun t ↦
    actionBundleMap F B
      (detOneExp
        ⟨diagonal (fun i : Fin (d - r) ↦
          (if i = ⟨0, by omega⟩ then t else 0) + (if i = ⟨1, by omega⟩ then -t else 0)),
          slSym_diag_pair_mem hn t⟩)
  have hg_inj : Function.Injective g :=
    (isometry_actionBundleMap F B).injective.comp (detOneExp_diag_pair_injective hn)
  have hg_mem : Set.range g ⊆ nestedFiber H S := by
    rintro _ ⟨t, rfl⟩
    rw [nestedFiber_def]
    exact mem_actionFiber_iff.mpr (actionMap_actionBundleMap F B _)
  exact (Set.infinite_range_of_injective hg_inj).mono hg_mem

/-- Ceiling division identity $\lceil m / b \rceil = (m + b - 1) / b$ in $\mathbb{N}$ for
$1 \le b$. -/
theorem nat_ceil_div_eq_sub_div (m b : ℕ) (hb : 1 ≤ b) :
    Nat.ceil ((m : ℝ) / (b : ℝ)) = (m + b - 1) / b := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_div, Nat.ceil_zero, zero_add]
    exact (Nat.div_eq_of_lt (by omega : b - 1 < b)).symm
  · set q := (m + b - 1) / b
    have hq_pos : 0 < q := Nat.div_pos (by omega) hb
    obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
    have hq_bounds : q' * b < m ∧ m ≤ (q' + 1) * b := by
      have h1 := Nat.div_mul_le_self (m + b - 1) b
      have h2 := Nat.lt_div_mul_add (by omega : 0 < b) (a := m + b - 1)
      change q * b ≤ m + b - 1 at h1
      change m + b - 1 < q * b + b at h2
      rw [hq', Nat.succ_eq_add_one] at h1 h2
      have hmul : (q' + 1) * b = q' * b + b := Nat.add_one_mul q' b
      omega
    refine (Nat.ceil_eq_iff (by omega : q' + 1 ≠ 0)).mpr ⟨?_, ?_⟩ |>.trans hq'.symm
    · rw [lt_div_iff₀ hb_pos]
      simpa using (by exact_mod_cast hq_bounds.1 : ((q' : ℝ) * (b : ℝ)) < (m : ℝ))
    · rw [div_le_iff₀ hb_pos]
      exact_mod_cast hq_bounds.2

/-- **Block identification round count:**
if $1 \le b$, $1 \le d$, every pre-final round contributes $b$ new independent probe directions,
and the final round (when $0 < K$) contributes a positive remainder $\le b$ to reach rank
$r_K = d - 1$, then $K = \lceil (d - 1) / b \rceil$ and $P_K = P_\star$. -/
theorem block_identification_rounds {d b K : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (H : PosDefMatrix (Fin d)) {r : ℕ → ℕ}
    (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec) (P₀ : DetOneSPD d)
    (hr0 : r 0 = 0) (hrK : r K = d - 1)
    (hK_zero : K = 0 → d = 1)
    (h_pre : ∀ j : ℕ, j + 1 < K → r (j + 1) = r j + b)
    (h_final : 0 < K → r (K - 1) < r K ∧ r K - r (K - 1) ≤ b) :
    K = Nat.ceil ((d - 1 : ℝ) / (b : ℝ)) ∧
      multisecantSeq H S hS_inj P₀ K = inverseShapeMatrix H := by
  have hK_eq : K = Nat.ceil ((d - 1 : ℝ) / (b : ℝ)) := by
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have hd1 : d = 1 := hK_zero rfl
      subst hd1
      simp
    · obtain ⟨K', hK'⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
      have hr_prefix : ∀ j : ℕ, j < K → r j = j * b := by
        intro j hj
        induction j with
        | zero => simp [hr0]
        | succ j ih =>
          rw [h_pre j hj, ih (Nat.lt_of_succ_lt hj), Nat.succ_mul]
      have hr_km1 : r K' = K' * b := hr_prefix K' (by omega)
      obtain ⟨h_lt, h_le⟩ := h_final hK
      rw [hK', Nat.succ_sub_one, hr_km1] at h_lt h_le
      have hrK' : r K'.succ = d - 1 := by rwa [← hK']
      rw [hrK'] at h_lt h_le
      have hmul : (K' + 1) * b = K' * b + b := Nat.add_one_mul K' b
      have h_bounds : K' * b < d - 1 ∧ d - 1 ≤ (K' + 1) * b := by omega
      have hsub : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hd, Nat.cast_one]
      refine hK'.trans (Eq.symm ((Nat.ceil_eq_iff (by omega : K' + 1 ≠ 0)).mpr ⟨?_, ?_⟩))
      · rw [lt_div_iff₀ hb_pos, hsub]
        simpa using (by exact_mod_cast h_bounds.1 : (K' : ℝ) * (b : ℝ) < ((d - 1 : ℕ) : ℝ))
      · rw [div_le_iff₀ hb_pos, hsub]
        exact_mod_cast h_bounds.2
  have hord : 1 ≤ K ∨ d = 1 := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · exact Or.inr (hK_zero h0)
    · exact Or.inl hpos
  exact ⟨hK_eq, multisecantSeq_eq_inverseShapeMatrix_of_rank_eq_sub_one hd H S hS_inj P₀ hord hrK⟩

/-- For the explicit truncated block schedule $r_k = \min(k b, d - 1)$ with $1 \le b$ and
$1 \le d$, setting $K = \lceil (d - 1) / b \rceil$ gives $r_K = d - 1$, $b$ new columns on every
pre-final step, positive remainder $\le b$ on the final step, and $P_K = P_\star$. -/
theorem block_schedule_min_rounds {d b : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (H : PosDefMatrix (Fin d)) {r : ℕ → ℕ}
    (hr : ∀ k : ℕ, r k = min (k * b) (d - 1))
    (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec) (P₀ : DetOneSPD d) :
    let K := Nat.ceil ((d - 1 : ℝ) / (b : ℝ))
    r K = d - 1 ∧
      (∀ j : ℕ, j + 1 < K → r (j + 1) = r j + b) ∧
      (0 < K → r (K - 1) < r K ∧ r K - r (K - 1) ≤ b) ∧
      multisecantSeq H S hS_inj P₀ K = inverseShapeMatrix H := by
  intro K
  have hd_le_Kb : d - 1 ≤ K * b := by
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
    have hle : (d - 1 : ℝ) / (b : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hb_pos] at hle
    have hle' : ((d - 1 : ℕ) : ℝ) ≤ ((K * b : ℕ) : ℝ) := by
      simpa [Nat.cast_sub hd, Nat.cast_mul] using hle
    exact Nat.cast_le.mp hle'
  have hlt_Km1 : ∀ j : ℕ, j < K → j * b < d - 1 := by
    intro j hj
    have hK_pos : 0 < K := lt_of_le_of_lt (Nat.zero_le _) hj
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
    have hnn : 0 ≤ (d - 1 : ℝ) / (b : ℝ) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hd)) hb_pos.le
    have hceil_lt : ((K : ℝ) - 1) < (d - 1 : ℝ) / (b : ℝ) := by
      have := Nat.ceil_lt_add_one hnn
      linarith
    have hj_le : (j : ℝ) ≤ (K : ℝ) - 1 := by
      have : j ≤ K - 1 := Nat.le_pred_of_lt hj
      have : (j : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub hK_pos, Nat.cast_one] at this
    have hj_lt : (j : ℝ) < (d - 1 : ℝ) / (b : ℝ) := lt_of_le_of_lt hj_le hceil_lt
    rw [lt_div_iff₀ hb_pos] at hj_lt
    have hj_lt' : ((j * b : ℕ) : ℝ) < ((d - 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_sub hd, Nat.cast_mul] using hj_lt
    exact Nat.cast_lt.mp hj_lt'
  have hrK : r K = d - 1 := by rw [hr K]; exact min_eq_right hd_le_Kb
  have h_pre : ∀ j : ℕ, j + 1 < K → r (j + 1) = r j + b := by
    intro j hj
    have hj1 := hlt_Km1 (j + 1) hj
    have hj0 := hlt_Km1 j (Nat.lt_of_succ_lt hj)
    rw [hr (j + 1), hr j, min_eq_left hj1.le, min_eq_left hj0.le, Nat.succ_mul]
  have h_final : 0 < K → r (K - 1) < r K ∧ r K - r (K - 1) ≤ b := by
    intro hK
    have hlt := hlt_Km1 (K - 1) (Nat.sub_lt hK zero_lt_one)
    rw [hr (K - 1), min_eq_left hlt.le, hrK]
    obtain ⟨K', hK'⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
    rw [hK', Nat.succ_sub_one] at hlt ⊢
    rw [hK', Nat.succ_mul] at hd_le_Kb
    omega
  have hord : 1 ≤ K ∨ d = 1 := by
    rcases eq_or_ne d 1 with rfl | hd_ne
    · exact Or.inr rfl
    · refine Or.inl ?_
      have hpos : (0 : ℝ) < (d - 1 : ℝ) / (b : ℝ) := by
        have h1 : 1 ≤ (d - 1 : ℕ) := by omega
        have h1' : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub hd, Nat.cast_one] at h1'
        exact div_pos h1' (by exact_mod_cast hb)
      exact Nat.ceil_pos.mpr hpos
  exact ⟨hrK, h_pre, h_final,
    multisecantSeq_eq_inverseShapeMatrix_of_rank_eq_sub_one hd H S hS_inj P₀ hord hrK⟩

/-- Each outer projection step $P_{k+1}$ equals `canonicalRefController` on the cumulative
action problem `(nestedActionA H (S (k + 1)), nestedActionBase H (hS_inj (k + 1)))` with
reference point $P_k$. -/
theorem multisecantSeq_step_eq_canonicalRefController {d : ℕ} (H : PosDefMatrix (Fin d))
    {r : ℕ → ℕ} (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec)
    (P₀ : DetOneSPD d) (k : ℕ) (hlt : r (k + 1) < d) :
    multisecantSeq H S hS_inj P₀ (k + 1) =
      canonicalRefController (nestedActionA_mulVec_injective H (hS_inj (k + 1))) hlt
        (multisecantSeq H S hS_inj P₀ k) (nestedActionBase H (hS_inj (k + 1))) := by
  rw [multisecantSeq_succ, canonicalRefController_def]
  exact Metric.eq_catZeroProj_of_dist_le _ _ _ (Metric.catZeroProj_mem _ _ _ _)
    fun Q hQ ↦ Metric.dist_catZeroProj_le _ _ _ _ hQ

/-- Equivalence of the whitened fiber and congruence invariance of the objective
(`f_solver_recovery_proofs.tex:483-492`): for any $P \in \mathscr{P}_d$ and reference
$P_{\mathrm{ref}} \in \mathscr{P}_d$, $\widetilde{P} = P_{\mathrm{ref}}^{-1/2} P
P_{\mathrm{ref}}^{-1/2}$ satisfies $\widetilde{P} \widetilde{A} = \widetilde{B} \iff
P A = B$ and $d_{\mathrm{AI}}(I_d, \widetilde{P}) = d_{\mathrm{AI}}(P_{\mathrm{ref}}, P)$. -/
theorem multisecantSeq_congr_fiber_iff {d r : ℕ} (H : PosDefMatrix (Fin d))
    {S : Matrix (Fin d) (Fin r) ℝ} (P_ref P : DetOneSPD d) :
    let Atilde : Matrix (Fin d) (Fin r) ℝ :=
      (P_ref.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ) * nestedActionA H S
    let Btilde : Matrix (Fin d) (Fin r) ℝ :=
      (P_ref.toPosDef.invSqrt : Matrix (Fin d) (Fin d) ℝ) * nestedActionB H S
    let Ptilde : DetOneSPD d :=
      DetOneSPD.congrSL (P_ref.toPosDef.invSqrt : Matrix (Fin d) (Fin d) ℝ)
        (detOneSPD_invSqrt_abs_det P_ref) P
    (Ptilde ∈ ActionFiber Atilde Btilde ↔ P ∈ nestedFiber H S) ∧
      dist (1 : DetOneSPD d) Ptilde = dist P_ref P := by
  intro Atilde Btilde Ptilde
  let Ph : Matrix (Fin d) (Fin d) ℝ := P_ref.toPosDef.sqrt
  let Pnh : Matrix (Fin d) (Fin d) ℝ := P_ref.toPosDef.invSqrt
  have hPnh_t : Pnhᵀ = Pnh := isHermitian_transpose_eq P_ref.toPosDef.invSqrt.prop.1
  have hPh_Pnh : Ph * Pnh = 1 := P_ref.toPosDef.sqrt_mul_invSqrt
  have hPnh_Ph : Pnh * Ph = 1 := P_ref.toPosDef.invSqrt_mul_sqrt
  have hmem : Ptilde ∈ ActionFiber Atilde Btilde ↔ P ∈ nestedFiber H S := by
    rw [mem_actionFiber_iff, actionMap_apply, mem_nestedFiber_iff]
    dsimp only [Ptilde]
    rw [DetOneSPD.coe_congrSL, hPnh_t]
    constructor
    · intro h
      calc (P : PosDefMatrix (Fin d)).val * nestedActionA H S
          = (Ph * Pnh) * ((P : PosDefMatrix (Fin d)).val * ((Pnh * Ph) * nestedActionA H S)) := by
            rw [hPh_Pnh, hPnh_Ph, Matrix.one_mul, Matrix.one_mul]
        _ = Ph * (Pnh * (P : PosDefMatrix (Fin d)).val * Pnh * Atilde) := by
            dsimp only [Atilde, Ph]; simp only [Matrix.mul_assoc]
        _ = Ph * Btilde := by rw [h]
        _ = nestedActionB H S := by
            dsimp only [Btilde]; rw [← Matrix.mul_assoc, hPh_Pnh, Matrix.one_mul]
    · intro h
      calc Pnh * (P : PosDefMatrix (Fin d)).val * Pnh * Atilde
          = Pnh * ((P : PosDefMatrix (Fin d)).val * ((Pnh * Ph) * nestedActionA H S)) := by
            dsimp only [Atilde, Ph]; simp only [Matrix.mul_assoc]
        _ = Pnh * ((P : PosDefMatrix (Fin d)).val * nestedActionA H S) := by
            rw [hPnh_Ph, Matrix.one_mul]
        _ = Btilde := by rw [h]
  have hdist : dist (1 : DetOneSPD d) Ptilde = dist P_ref P := by
    have h1 : DetOneSPD.congrSL Pnh (detOneSPD_invSqrt_abs_det P_ref) P_ref = 1 := by
      apply DetOneSPD.ext; ext : 1
      rw [DetOneSPD.coe_congrSL, hPnh_t, DetOneSPD.coe_one, PosDefMatrix.coe_one]
      have h := congrArg PosDefMatrix.val P_ref.toPosDef.congr_invSqrt_self
      rwa [PosDefMatrix.coe_congr, PosDefMatrix.coe_one, hPnh_t] at h
    rw [← h1]
    exact DetOneSPD.dist_congrSL Pnh (detOneSPD_invSqrt_abs_det P_ref) P_ref P
  exact ⟨hmem, hdist⟩

/-- **Outer-to-inner `ActionSolver` congruence reduction (`f_solver_recovery_proofs.tex:483-495`):**
for any step $k$ with $r_{k+1} < d$, congruence by $P_k^{1/2}$ reduces $P_{k+1}$ to
`canonicalController` on $(\widetilde{A}_{k+1}, \widetilde{B}_{k+1})$, and transporting the
certified inner iteration `actionSolverPSeq` back via $P_k^{1/2} (\cdot) P_k^{1/2}$ yields
feasible iterates in $\mathscr{C}_{k+1}$ with global linear convergence and sharp a posteriori
residual certificates to $P_{k+1}$. -/
theorem multisecantSeq_step_congr_actionSolver {d : ℕ} (H : PosDefMatrix (Fin d))
    {r : ℕ → ℕ} (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec)
    (P₀ : DetOneSPD d) (k : ℕ) (hlt : r (k + 1) < d)
    (Ftilde : ActionFrame (n := d - r (k + 1))
      (((multisecantSeq H S hS_inj P₀ k).toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ) *
        nestedActionA H (S (k + 1))))
    (S₀ : DetOneSPD (d - r (k + 1))) :
    let Pk := multisecantSeq H S hS_inj P₀ k
    let Pnext := multisecantSeq H S hS_inj P₀ (k + 1)
    let Atilde : Matrix (Fin d) (Fin (r (k + 1))) ℝ :=
      (Pk.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ) * nestedActionA H (S (k + 1))
    let BtildeMat : Matrix (Fin d) (Fin (r (k + 1))) ℝ :=
      (Pk.toPosDef.invSqrt : Matrix (Fin d) (Fin d) ℝ) * nestedActionB H (S (k + 1))
    let Btilde : ActionBase Atilde :=
      ⟨BtildeMat, nestedAction_congr_posDef H (hS_inj (k + 1)) Pk⟩
    let Pinner : ℕ → DetOneSPD d := fun j ↦
      DetOneSPD.congrSL (Pk.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ)
        (detOneSPD_sqrt_abs_det Pk) (actionSolverPSeq Ftilde Btilde S₀ j)
    let D₀ := actionSolverD₀ Ftilde Btilde S₀
    let q₀ := actionSolverQ₀ Ftilde Btilde S₀
    Pnext =
        DetOneSPD.congrSL (Pk.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ)
          (detOneSPD_sqrt_abs_det Pk)
          (canonicalController Ftilde.mulVec_injective Ftilde.dim_lt Btilde) ∧
      ((Pnext : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) =
        (Pk.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ) *
          ((canonicalController Ftilde.mulVec_injective Ftilde.dim_lt Btilde :
              PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) *
          (Pk.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ) ∧
      dist Pk Pnext = canonicalCost Ftilde.mulVec_injective Ftilde.dim_lt Btilde ∧
      (∀ j : ℕ,
        Pinner j ∈ nestedFiber H (S (k + 1)) ∧
          dist (Pinner j) Pnext ≤ D₀ * q₀ ^ ((j : ℝ) / 2) ∧
          dist (Pinner j) Pnext ≤
            frobNorm (actionWhitenedResidual Ftilde Btilde (actionSolverSeq Ftilde Btilde S₀ j))) ∧
      Tendsto Pinner atTop (𝓝 Pnext) := by
  intro Pk Pnext Atilde BtildeMat Btilde Pinner D₀ q₀
  have hcongr := canonicalRefController_eq_congr_sqrt
    (nestedActionA_mulVec_injective H (hS_inj (k + 1))) hlt Pk
    (nestedActionBase H (hS_inj (k + 1)))
  have hPnext_ref : Pnext =
      canonicalRefController (nestedActionA_mulVec_injective H (hS_inj (k + 1))) hlt Pk
        (nestedActionBase H (hS_inj (k + 1))) :=
    multisecantSeq_step_eq_canonicalRefController H S hS_inj P₀ k hlt
  have hPnext_eq : Pnext =
      DetOneSPD.congrSL (Pk.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ)
        (detOneSPD_sqrt_abs_det Pk)
        (canonicalController Ftilde.mulVec_injective Ftilde.dim_lt Btilde) := by
    rw [hPnext_ref]
    exact hcongr.1
  have hPnext_mat : ((Pnext : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) =
      (Pk.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ) *
        ((canonicalController Ftilde.mulVec_injective Ftilde.dim_lt Btilde :
            PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) *
        (Pk.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hPnext_ref]
    exact hcongr.2.1
  have hdist_ref : dist Pk Pnext = canonicalCost Ftilde.mulVec_injective Ftilde.dim_lt Btilde := by
    rw [hPnext_ref]
    exact hcongr.2.2
  obtain ⟨hfeas, _, _, _, _, hdist_rate, _, hcert, hcomp_imp⟩ :=
    certified_action_solver Ftilde Btilde S₀
  have hinv_congr (P : DetOneSPD d) :
      DetOneSPD.congrSL (Pk.toPosDef.invSqrt : Matrix (Fin d) (Fin d) ℝ)
        (detOneSPD_invSqrt_abs_det Pk)
        (DetOneSPD.congrSL (Pk.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ)
          (detOneSPD_sqrt_abs_det Pk) P) = P := by
    apply DetOneSPD.ext; ext : 1
    rw [DetOneSPD.coe_congrSL, DetOneSPD.coe_congrSL,
      isHermitian_transpose_eq Pk.toPosDef.invSqrt.prop.1,
      isHermitian_transpose_eq Pk.toPosDef.sqrt.prop.1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pk.toPosDef.invSqrt.val Pk.toPosDef.sqrt.val,
      Pk.toPosDef.invSqrt_mul_sqrt, Matrix.one_mul,
      Pk.toPosDef.sqrt_mul_invSqrt, Matrix.mul_one]
  have hstep (j : ℕ) :
      Pinner j ∈ nestedFiber H (S (k + 1)) ∧
        dist (Pinner j) Pnext ≤ D₀ * q₀ ^ ((j : ℝ) / 2) ∧
        dist (Pinner j) Pnext ≤
          frobNorm (actionWhitenedResidual Ftilde Btilde (actionSolverSeq Ftilde Btilde S₀ j)) := by
    have hmem_tilde : actionSolverPSeq Ftilde Btilde S₀ j ∈ ActionFiber Atilde BtildeMat :=
      (hfeas j).1
    have hmem : Pinner j ∈ nestedFiber H (S (k + 1)) := by
      have hiff := (multisecantSeq_congr_fiber_iff H (S := S (k + 1)) Pk (Pinner j)).1
      dsimp only [Pinner] at hiff
      rw [hinv_congr] at hiff
      exact hiff.mp hmem_tilde
    have hdist_eq : dist (Pinner j) Pnext =
        dist (actionSolverPSeq Ftilde Btilde S₀ j)
          (canonicalController Ftilde.mulVec_injective Ftilde.dim_lt Btilde) := by
      dsimp only [Pinner]
      rw [hPnext_eq]
      exact DetOneSPD.dist_congrSL (Pk.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ)
        (detOneSPD_sqrt_abs_det Pk) _ _
    refine ⟨hmem, ?_, ?_⟩
    · rw [hdist_eq]
      exact (hdist_rate j).2
    · rw [hdist_eq]
      exact (hcert j).1
  have htend : Tendsto Pinner atTop (𝓝 Pnext) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases eq_or_lt_of_le (actionSolverD₀_nonneg Ftilde Btilde S₀) with hD0 | hD0
    · refine ⟨0, fun j _ ↦ ?_⟩
      have h1 := (hstep j).2.1
      dsimp only [D₀] at h1
      rw [← hD0, zero_mul] at h1
      exact lt_of_le_of_lt h1 hε
    · have hcomp := hcomp_imp hD0
      let N : ℕ :=
        Nat.ceil ((2 / actionSolverChi₀ Ftilde Btilde S₀) * max 0 (Real.log (D₀ / (ε / 2))))
      refine ⟨N, fun j hj ↦ ?_⟩
      have hle_half : dist (Pinner j) Pnext ≤ ε / 2 := by
        have hdist_eq : dist (Pinner j) Pnext =
            dist (actionSolverPSeq Ftilde Btilde S₀ j)
              (canonicalController Ftilde.mulVec_injective Ftilde.dim_lt Btilde) := by
          dsimp only [Pinner]
          rw [hPnext_eq]
          exact DetOneSPD.dist_congrSL (Pk.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ)
            (detOneSPD_sqrt_abs_det Pk) _ _
        rw [hdist_eq]
        exact hcomp.2.1 j (ε / 2) (half_pos hε)
          ((Nat.le_ceil _).trans (by exact_mod_cast hj))
      linarith
  exact ⟨hPnext_eq, hPnext_mat, hdist_ref, hstep, htend⟩

/-- **Theorem 8: Nested canonical multi-secant identification.**
For any fixed quadratic Hessian $H \in \mathrm{SPD}^d$, inverse shape $P_\star = c_H H^{-1}$,
nested full-column-rank probe family $S^{(k)} \in \mathbb{R}^{d \times r_k}$, and initial state
$P_0 \in \mathscr{P}_d$:
1. every outer projection $P_{k+1}$ exists uniquely, lies in $\mathscr{C}_{k+1}$, and preserves
   all earlier cumulative secants ($P_{k+1} \in \mathscr{C}_j$ for all $j \le k + 1$);
2. every step obeys the $\mathrm{CAT}(0)$ Pythagorean inequality
   $d_{\mathrm{AI}}(P_{k+1}, P_\star)^2 + d_{\mathrm{AI}}(P_k, P_{k+1})^2 \le
   d_{\mathrm{AI}}(P_k, P_\star)^2$;
3. the step energies telescope to $\sum_{j=0}^{k-1} d_{\mathrm{AI}}(P_j, P_{j+1})^2 \le
   d_{\mathrm{AI}}(P_0, P_\star)^2 - d_{\mathrm{AI}}(P_k, P_\star)^2$;
4. the total path length satisfies $\sum_{j=0}^{k-1} d_{\mathrm{AI}}(P_j, P_{j+1}) \le
   \sqrt{k}\, d_{\mathrm{AI}}(P_0, P_\star)$;
5. the determinant-one identification threshold is sharp: $r_K = d - 1$ yields
   $\mathscr{C}_K = \{P_\star\}$ and $P_K = P_\star$,
   whereas for $2 \le d$, any rank $r' \le d - 2$ leaves infinitely many determinant-one SPD
   completions;
6. block probes of size $b \ge 1$ achieve exact recovery in $K = \lceil (d - 1) / b \rceil$ rounds;
7. whenever $r_{k+1} < d$, congruence by $P_k^{1/2}$ reduces step $k + 1$ to the identity-reference
   `ActionSolver` problem with global linear convergence and posterior residual certificates. -/
theorem nested_multisecant_recovery {d : ℕ} (H : PosDefMatrix (Fin d)) {r : ℕ → ℕ}
    (S : ∀ k : ℕ, Matrix (Fin d) (Fin (r k)) ℝ)
    (hS_inj : ∀ k : ℕ, Function.Injective (S k).mulVec)
    (h_nested : ∀ k : ℕ, LinearMap.range (S k).mulVecLin ≤
      LinearMap.range (S (k + 1)).mulVecLin)
    (P₀ : DetOneSPD d) :
    let PSeq := multisecantSeq H S hS_inj P₀
    let P_star := inverseShapeMatrix H
    (∀ k : ℕ,
      (∃! P : DetOneSPD d,
        P ∈ nestedFiber H (S (k + 1)) ∧
          ∀ Q ∈ nestedFiber H (S (k + 1)), dist (PSeq k) P ≤ dist (PSeq k) Q) ∧
        PSeq (k + 1) ∈ nestedFiber H (S (k + 1)) ∧
        ∀ j : ℕ, j ≤ k + 1 → PSeq (k + 1) ∈ nestedFiber H (S j)) ∧
      (∀ k : ℕ,
        dist (PSeq (k + 1)) P_star ^ 2 + dist (PSeq k) (PSeq (k + 1)) ^ 2 ≤
          dist (PSeq k) P_star ^ 2) ∧
      (∀ k : ℕ,
        ∑ j ∈ Finset.range k, dist (PSeq j) (PSeq (j + 1)) ^ 2 ≤
          dist P₀ P_star ^ 2 - dist (PSeq k) P_star ^ 2) ∧
      (∀ k : ℕ,
        ∑ j ∈ Finset.range k, dist (PSeq j) (PSeq (j + 1)) ≤
          Real.sqrt k * dist P₀ P_star) ∧
      ((∀ {K : ℕ}, 1 ≤ d → (1 ≤ K ∨ d = 1) → r K = d - 1 →
          nestedFiber H (S K) = {P_star} ∧ PSeq K = P_star) ∧
        (∀ {r' : ℕ} (S' : Matrix (Fin d) (Fin r') ℝ),
          2 ≤ d → Function.Injective S'.mulVec → r' ≤ d - 2 →
            (nestedFiber H S').Infinite)) ∧
      (∀ {b K : ℕ}, 1 ≤ b → 1 ≤ d → r 0 = 0 → r K = d - 1 → (K = 0 → d = 1) →
        (∀ j : ℕ, j + 1 < K → r (j + 1) = r j + b) →
        (0 < K → r (K - 1) < r K ∧ r K - r (K - 1) ≤ b) →
        K = Nat.ceil ((d - 1 : ℝ) / (b : ℝ)) ∧ PSeq K = P_star) ∧
      (∀ (k : ℕ)
        (Ftilde : ActionFrame (n := d - r (k + 1))
          (((multisecantSeq H S hS_inj P₀ k).toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ) *
            nestedActionA H (S (k + 1))))
        (S₀ : DetOneSPD (d - r (k + 1))),
        let Atilde : Matrix (Fin d) (Fin (r (k + 1))) ℝ :=
          ((PSeq k).toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ) * nestedActionA H (S (k + 1))
        let BtildeMat : Matrix (Fin d) (Fin (r (k + 1))) ℝ :=
          ((PSeq k).toPosDef.invSqrt : Matrix (Fin d) (Fin d) ℝ) * nestedActionB H (S (k + 1))
        let Btilde : ActionBase Atilde :=
          ⟨BtildeMat, nestedAction_congr_posDef H (hS_inj (k + 1)) (PSeq k)⟩
        let Pinner : ℕ → DetOneSPD d := fun j ↦
          DetOneSPD.congrSL ((PSeq k).toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ)
            (detOneSPD_sqrt_abs_det (PSeq k)) (actionSolverPSeq Ftilde Btilde S₀ j)
        PSeq (k + 1) =
            DetOneSPD.congrSL ((PSeq k).toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ)
              (detOneSPD_sqrt_abs_det (PSeq k))
              (canonicalController Ftilde.mulVec_injective Ftilde.dim_lt Btilde) ∧
          (∀ j : ℕ,
            Pinner j ∈ nestedFiber H (S (k + 1)) ∧
              dist (Pinner j) (PSeq (k + 1)) ≤
                actionSolverD₀ Ftilde Btilde S₀ *
                  actionSolverQ₀ Ftilde Btilde S₀ ^ ((j : ℝ) / 2) ∧
              dist (Pinner j) (PSeq (k + 1)) ≤
                frobNorm
                  (actionWhitenedResidual Ftilde Btilde (actionSolverSeq Ftilde Btilde S₀ j))) ∧
          Tendsto Pinner atTop (𝓝 (PSeq (k + 1)))) := by
  intro PSeq P_star
  refine ⟨fun k ↦ ⟨existsUnique_multisecantSeq_step H S hS_inj P₀ k,
      (multisecantSeq_mem_nestedFiber H S hS_inj P₀ k).1,
      fun j hj ↦ multisecantSeq_preserves_earlier H S hS_inj h_nested P₀ hj⟩,
    fun k ↦ multisecantSeq_pythagorean H S hS_inj P₀ k,
    fun k ↦ multisecantSeq_energy H S hS_inj P₀ k,
    fun k ↦ multisecantSeq_length H S hS_inj P₀ k,
    ⟨fun {K} hd hord hrK ↦
        ⟨nestedFiber_eq_singleton_of_rank_eq_sub_one hd H (hS_inj K) hrK,
         multisecantSeq_eq_inverseShapeMatrix_of_rank_eq_sub_one hd H S hS_inj P₀ hord hrK⟩,
     fun {r'} S' hd hS' hr' ↦ nestedFiber_infinite_of_rank_le_sub_two hd H hS' hr'⟩,
    fun {b K} hb hd hr0 hrK hK0 h_pre h_final ↦
      block_identification_rounds hb hd H S hS_inj P₀ hr0 hrK hK0 h_pre h_final,
    fun k Ftilde S₀ ↦ ?_⟩
  intro Atilde BtildeMat Btilde Pinner
  have h := multisecantSeq_step_congr_actionSolver H S hS_inj P₀ k Ftilde.dim_lt Ftilde S₀
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

end MultisecantRecovery

/-! ### 4. Two-dimensional unknown-scale counterexample (`06_multisecant_recovery.tex:75-89`) -/

section UnknownScaleCounterexample

/-- Two-dimensional diagonal SPD Hessian $H_t = \mathrm{diag}(1, t)$ for $t > 0$
(`06_multisecant_recovery.tex:78`). -/
def twoDimHessian (t : ℝ) (ht : 0 < t) : PosDefMatrix (Fin 2) :=
  ⟨diagonal ![1, t], posDef_diagonal_two ht⟩

/-- Definitional equality for `twoDimHessian`. -/
theorem twoDimHessian_def (t : ℝ) (ht : 0 < t) :
    (twoDimHessian t ht : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![1, t] := by
  rfl

/-- Underlying matrix of `twoDimHessian t ht`. -/
@[simp]
theorem coe_twoDimHessian (t : ℝ) (ht : 0 < t) :
    (twoDimHessian t ht : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![1, t] := by
  rfl

/-- Standard unit probe matrix $s = e_1 \in \mathbb{R}^{2 \times 1}$
(`06_multisecant_recovery.tex:78`). -/
def twoDimProbe : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Definitional equality for `twoDimProbe`. -/
theorem twoDimProbe_def :
    twoDimProbe = Matrix.of fun i : Fin 2 ↦ fun _ : Fin 1 ↦ if i = 0 then (1 : ℝ) else 0 := by
  rfl

/-- **Unknown-scale counterexample (`06_multisecant_recovery.tex:75-89`):**
in dimension $d = 2$, $H_t = \mathrm{diag}(1, t)$ ($t > 0$) produces the exact same ordinary
secant observation $H_t e_1 = e_1$ in $d - 1 = 1$ direction for every $t > 0$, yet the
determinant-one inverse shape $(\det H_t)^{1/2} H_t^{-1} = \mathrm{diag}(\sqrt{t}, 1/\sqrt{t})$
strictly varies with $t$. -/
theorem unknown_scale_counterexample :
    (∀ (t : ℝ) (ht : 0 < t),
      (twoDimHessian t ht : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = ![1, 0] ∧
      (twoDimHessian t ht : Matrix (Fin 2) (Fin 2) ℝ) * twoDimProbe = twoDimProbe ∧
      inverseShapeScalar (twoDimHessian t ht) = Real.sqrt t ∧
      ((inverseShapeMatrix (twoDimHessian t ht) : PosDefMatrix (Fin 2)) :
          Matrix (Fin 2) (Fin 2) ℝ) =
        diagonal ![Real.sqrt t, 1 / Real.sqrt t]) ∧
      (∀ {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂),
        t₁ ≠ t₂ → inverseShapeMatrix (twoDimHessian t₁ ht₁) ≠
          inverseShapeMatrix (twoDimHessian t₂ ht₂)) := by
  have hobs (t : ℝ) (ht : 0 < t) :
      (twoDimHessian t ht : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = ![1, 0] ∧
      (twoDimHessian t ht : Matrix (Fin 2) (Fin 2) ℝ) * twoDimProbe = twoDimProbe ∧
      inverseShapeScalar (twoDimHessian t ht) = Real.sqrt t ∧
      ((inverseShapeMatrix (twoDimHessian t ht) : PosDefMatrix (Fin 2)) :
          Matrix (Fin 2) (Fin 2) ℝ) =
        diagonal ![Real.sqrt t, 1 / Real.sqrt t] := by
    have hmulv : (twoDimHessian t ht : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = ![1, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    have hmulm : (twoDimHessian t ht : Matrix (Fin 2) (Fin 2) ℝ) * twoDimProbe = twoDimProbe := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [twoDimProbe, Matrix.mul_apply]
    have hdet : (twoDimHessian t ht : Matrix (Fin 2) (Fin 2) ℝ).det = t := by
      rw [coe_twoDimHessian, Matrix.det_diagonal]
      simp [Fin.prod_univ_two]
    have hc : inverseShapeScalar (twoDimHessian t ht) = Real.sqrt t := by
      rw [inverseShapeScalar_def, hdet, Real.sqrt_eq_rpow]
      norm_num
    have hinv_mat : ((twoDimHessian t ht : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) =
        diagonal ![1, t⁻¹] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [coe_twoDimHessian, diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [ht.ne']
    have hshape : ((inverseShapeMatrix (twoDimHessian t ht) : PosDefMatrix (Fin 2)) :
        Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![Real.sqrt t, 1 / Real.sqrt t] := by
      rw [coe_inverseShapeMatrix, hc, hinv_mat]
      ext i j
      fin_cases i <;> fin_cases j
      · simp
      · simp
      · simp
      · change Real.sqrt t * (diagonal ![1, t⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
          (diagonal ![Real.sqrt t, 1 / Real.sqrt t] : Matrix (Fin 2) (Fin 2) ℝ) 1 1
        simp only [diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
        field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne']
        linarith
    exact ⟨hmulv, hmulm, hc, hshape⟩
  refine ⟨hobs, fun {t₁ t₂} ht₁ ht₂ hne heq ↦ hne ?_⟩
  have hmat := congrArg (fun P : DetOneSPD 2 ↦
    ((P : PosDefMatrix (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) heq
  rw [(hobs t₁ ht₁).2.2.2, (hobs t₂ ht₂).2.2.2] at hmat
  simp only [diagonal_apply_eq, Matrix.cons_val_zero] at hmat
  have hsq := congrArg (· ^ 2) hmat
  rwa [Real.sq_sqrt ht₁.le, Real.sq_sqrt ht₂.le] at hsq

end UnknownScaleCounterexample

end Papers.arxiv_2607_06723
