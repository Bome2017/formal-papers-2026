module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Papers.arxiv_2605_11806.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import Mathlib.Tactic.Positivity
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Matrix Spectral Tools and Projection-Resolvent Identities (`arXiv:2605.11806`)

Self-contained spectral calculus, Courant–Fischer eigenvalue comparison, push-through resolvent
identities, and Loewner contraction estimates for Bing and Wang (`arXiv:2605.11806`):

* Resolvent functional calculus `M * (M + λ I)⁻¹ = cfc (t ↦ t / (t + λ)) M`, symmetry, Loewner
  contraction `0 ≤ M * (M + λ I)⁻¹ ≤ I`, and eigenvalue trace formulas.
* Contraction square and trace inequalities (`posSemidef_mul_self_le`,
  `posSemidef_l2_opNorm_le_one`, `trace_mul_le_trace_of_posSemidef_le_one`,
  `trace_add_mul_transpose_le`).
* Isospectrality of `Aᵀ * A` and `A * Aᵀ`, Courant–Fischer eigenvalue dominance for `Q K Q ≤ K`,
  and variance eigenvalue comparison (`lem_comp`, `\eqref{var_comp}`).
* Push-through resolvent identities for OLS projections (`lem_rem_Q_PQ_lbd`, `\eqref{eq_QX_Plbd}`,
  `\eqref{eq_QX_Qlbd}`) and repaired ridge projections (`lem_rem_Q_PQ_lbd_ridge`, proving exact
  `Q_μ^{1/2}` conjugations plus the Loewner bound `Q_μ P_{μ,λ} ≤ Ṽ Ṽ_λ⁻¹`,
  `0 ≤ P_μ + Q_μ P_{μ,λ} ≤ I`, and trace reduction for `P_μ^2`).
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Matrix ProbabilityTheory
open scoped BigOperators InnerProductSpace MatrixOrder

section EigenvaluesHelper

/-- Decreasingly sorted eigenvalues of a real symmetric matrix indexed by `Fin n`. -/
noncomputable def sortedEig {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (i : Fin n) :
    ℝ :=
  (isHermitian_iff_isSymm.mpr hM).eigenvalues₀ (i.cast (Fintype.card_fin n).symm)

theorem sortedEig_def {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (i : Fin n) :
    sortedEig hM i =
      (isHermitian_iff_isSymm.mpr hM).eigenvalues₀ (i.cast (Fintype.card_fin n).symm) :=
  rfl

theorem sortedEig_antitone {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    Antitone (sortedEig hM) := fun _ _ hij ↦
  (isHermitian_iff_isSymm.mpr hM).eigenvalues₀_antitone (show _ ≤ _ from hij)

theorem sortedEig_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (i : Fin n) :
    0 ≤ sortedEig hM.isHermitian.isSymm i :=
  hM.eigenvalues₀_nonneg _

theorem trace_cfc_eq_sum_sortedEig {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (f : ℝ → ℝ) :
    (cfc f M).trace = ∑ i : Fin n, f (sortedEig hM i) := by
  let hMh := isHermitian_iff_isSymm.mpr hM
  rw [hMh.trace_cfc f]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let c : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  calc ∑ j : Fin n, f (hMh.eigenvalues j)
      = ∑ k : Fin (Fintype.card (Fin n)), f (hMh.eigenvalues (e k)) :=
        (Fintype.sum_equiv e (fun k ↦ f (hMh.eigenvalues (e k)))
          (fun j ↦ f (hMh.eigenvalues j)) fun _ ↦ rfl).symm
    _ = ∑ k : Fin (Fintype.card (Fin n)), f (hMh.eigenvalues₀ k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hMh.eigenvalues_apply_equivOfCardEq]
    _ = ∑ i : Fin n, f (sortedEig hM i) :=
        Fintype.sum_equiv c _ _ fun k ↦ by
          simp [sortedEig_def, c]

theorem trace_eq_sum_sortedEig {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    M.trace = ∑ i : Fin n, sortedEig hM i := by
  let hMh := isHermitian_iff_isSymm.mpr hM
  have hid : cfc (fun t : ℝ ↦ t) M = M := cfc_id' ℝ M hMh.isSelfAdjoint
  simpa only [hid] using trace_cfc_eq_sum_sortedEig hM (fun t ↦ t)

end EigenvaluesHelper

section LoewnerAndTrace

variable {ι : Type*} [Fintype ι]

/-- Diagonal entries of a real PSD matrix are nonnegative, hence its trace is nonnegative. -/
theorem posSemidef_trace_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : 0 ≤ M.trace := by
  classical
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h := hM.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  simp only [dotProduct, Matrix.mulVec, Pi.single_apply, star_trivial, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h

theorem trace_le_trace_of_le {A B : Matrix ι ι ℝ} (hAB : A ≤ B) : A.trace ≤ B.trace := by
  have h := posSemidef_trace_nonneg (Matrix.le_iff.mp hAB)
  rw [Matrix.trace_sub] at h
  linarith

/-- Symmetric `Q` with `0 ≤ Q ≤ 1` has all eigenvalues in `[0, 1]`. -/
theorem eigenvalues_mem_Icc_of_posSemidef_le_one [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hQ1 : Q ≤ 1) (i : ι) :
    hQ.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hQ.eigenvalues_nonneg i, ?_⟩
  let v : ι → ℝ := (hQ.isHermitian.eigenvectorBasis i : EuclideanSpace ℝ ι).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 := hQ.isHermitian.eigenvectorBasis.norm_eq_one i
    rw [EuclideanSpace.norm_eq] at h1
    have hsq : ∑ j, ‖(hQ.isHermitian.eigenvectorBasis i) j‖ ^ 2 = 1 := by
      simpa only [Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one,
        one_pow] using h1
    simpa [v, dotProduct, Real.norm_eq_abs, sq] using hsq
  have heig : Q *ᵥ v = hQ.isHermitian.eigenvalues i • v :=
    hQ.isHermitian.mulVec_eigenvectorBasis i
  have hpos := (Matrix.le_iff.mp hQ1).dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, heig, dotProduct_smul,
    smul_eq_mul, hv_norm, mul_one] at hpos
  linarith

/-- If `Q.PosSemidef` and `Q ≤ 1`, then `Q * Q ≤ Q`. -/
theorem posSemidef_mul_self_le [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (hQ1 : Q ≤ 1) : Q * Q ≤ Q := by
  rw [Matrix.le_iff]
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ Q) := Q.finite_real_spectrum.continuousOn f
  have hid : Q - Q * Q = cfc (fun t : ℝ ↦ t - t * t) Q := by
    rw [cfc_sub (fun t : ℝ ↦ t) (fun t : ℝ ↦ t * t) Q (hcont _) (hcont _),
      cfc_id' ℝ Q hQ.isHermitian.isSelfAdjoint,
      cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) Q (hcont _) (hcont _),
      cfc_id' ℝ Q hQ.isHermitian.isSelfAdjoint]
  rw [hid, hQ.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe]
  refine PosSemidef.diagonal fun i ↦ ?_
  have hmem := eigenvalues_mem_Icc_of_posSemidef_le_one hQ hQ1 i
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Pi.zero_apply]
  nlinarith [hmem.1, hmem.2]

/-- If `Q.PosSemidef` and `Q ≤ 1`, then its L2 operator norm is at most `1`. -/
theorem posSemidef_l2_opNorm_le_one [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (hQ1 : Q ≤ 1) :
    open scoped Matrix.Norms.L2Operator in ‖Q‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [hQ.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hmem := eigenvalues_mem_Icc_of_posSemidef_le_one hQ hQ1 i
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

/-- If `A.PosSemidef`, `B.PosSemidef`, and `B ≤ 1`, then `(A * B).trace ≤ A.trace`. -/
theorem trace_mul_le_trace_of_posSemidef_le_one [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB1 : B ≤ 1) : (A * B).trace ≤ A.trace := by
  let S := Matrix.posSemidefRpow (1 / 2) A
  have hSS : S * S = A := by
    calc S * S = Matrix.posSemidefRpow (1 / 2 + 1 / 2) A :=
          Matrix.posSemidefRpow_mul_posSemidefRpow hA (1 / 2) (1 / 2)
      _ = Matrix.posSemidefRpow 1 A := by norm_num
      _ = A := Matrix.posSemidefRpow_one hA.isHermitian
  have hST : Sᵀ = S := (Matrix.isSymm_posSemidefRpow (1 / 2) A).eq
  have hpos : (S * (1 - B) * S).PosSemidef := by
    have h := (Matrix.le_iff.mp hB1).mul_mul_conjTranspose_same S
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hST] using h
  have htr : 0 ≤ (S * (1 - B) * S).trace := posSemidef_trace_nonneg hpos
  have heq : (S * (1 - B) * S).trace = A.trace - (A * B).trace := by
    calc (S * (1 - B) * S).trace
        = ((1 - B) * S * S).trace := by
          rw [Matrix.mul_assoc S, Matrix.trace_mul_comm]
      _ = ((1 - B) * (S * S)).trace := by rw [Matrix.mul_assoc]
      _ = (A * (1 - B)).trace := by rw [hSS, Matrix.trace_mul_comm]
      _ = (A - A * B).trace := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = A.trace - (A * B).trace := Matrix.trace_sub _ _
  linarith

/-- For any square matrices `A, B`, `((A + B)ᵀ * (A + B)).trace ≤ 2 * (Aᵀ * A).trace +
2 * (Bᵀ * B).trace`. -/
theorem trace_add_mul_transpose_le (A B : Matrix ι ι ℝ) :
    ((A + B)ᵀ * (A + B)).trace ≤ 2 * (Aᵀ * A).trace + 2 * (Bᵀ * B).trace := by
  have hpsd : ((A - B)ᵀ * (A - B)).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (A - B)
  have htr := posSemidef_trace_nonneg hpsd
  have hid : (A - B)ᵀ * (A - B) + (A + B)ᵀ * (A + B) =
      (2 : ℝ) • (Aᵀ * A) + (2 : ℝ) • (Bᵀ * B) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, two_smul]
    abel
  have htr_eq := congrArg Matrix.trace hid
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at htr_eq
  linarith

end LoewnerAndTrace

section ResolventCFC

/-- For PSD `M` and `lam > 0`, `M + lam • 1` is positive definite (hence invertible). -/
theorem posSemidef_add_smul_posDef {ι : Type*} [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (M + lam • (1 : Matrix ι ι ℝ)).PosDef := by
  have h := ((PosDef.one (n := ι) (R := ℝ)).smul hlam).add_posSemidef hM
  rwa [add_comm] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mul_add_smul_inv_eq_cfc {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    M * (M + lam • 1)⁻¹ = cfc (fun t : ℝ ↦ t / (t + lam)) M := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ M) := M.finite_real_spectrum.continuousOn f
  have hden : ∀ t ∈ spectrum ℝ M, t + lam ≠ 0 := fun t ht ↦ by
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hM.nonneg ht
    linarith
  have hpoly : cfc (fun t : ℝ ↦ t + lam) M = M + lam • 1 := by
    rw [cfc_add M (fun t ↦ t) (fun _ ↦ lam) (hcont _) (hcont _),
      cfc_id' ℝ M hM.isHermitian.isSelfAdjoint, cfc_const lam M hM.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  calc M * (M + lam • 1)⁻¹
      = cfc (fun t : ℝ ↦ t) M * Ring.inverse (cfc (fun t : ℝ ↦ t + lam) M) := by
        rw [cfc_id' ℝ M hM.isHermitian.isSelfAdjoint, hpoly, Matrix.nonsing_inv_eq_ringInverse]
    _ = cfc (fun t : ℝ ↦ t) M * cfc (fun t : ℝ ↦ (t + lam)⁻¹) M := by
        rw [cfc_inv (fun t : ℝ ↦ t + lam) M hden (hcont _) hM.isHermitian.isSelfAdjoint]
    _ = cfc (fun t : ℝ ↦ t * (t + lam)⁻¹) M := (cfc_mul _ _ _ (hcont _) (hcont _)).symm
    _ = cfc (fun t : ℝ ↦ t / (t + lam)) M := cfc_congr fun _ _ ↦ (div_eq_mul_inv _ _).symm

theorem add_smul_inv_eq_cfc {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (M + lam • 1)⁻¹ = cfc (fun t : ℝ ↦ (t + lam)⁻¹) M := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ M) := M.finite_real_spectrum.continuousOn f
  have hden : ∀ t ∈ spectrum ℝ M, t + lam ≠ 0 := fun t ht ↦ by
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hM.nonneg ht
    linarith
  have hpoly : cfc (fun t : ℝ ↦ t + lam) M = M + lam • 1 := by
    rw [cfc_add M (fun t ↦ t) (fun _ ↦ lam) (hcont _) (hcont _),
      cfc_id' ℝ M hM.isHermitian.isSelfAdjoint, cfc_const lam M hM.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  rw [Matrix.nonsing_inv_eq_ringInverse, ← hpoly,
    cfc_inv (fun t : ℝ ↦ t + lam) M hden (hcont _) hM.isHermitian.isSelfAdjoint]

theorem mul_add_smul_inv_sq_eq_cfc {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    (M * (M + lam • 1)⁻¹) ^ 2 = cfc (fun t : ℝ ↦ (t / (t + lam)) ^ 2) M := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ M) := M.finite_real_spectrum.continuousOn f
  rw [sq, mul_add_smul_inv_eq_cfc hM hlam, ← cfc_mul _ _ _ (hcont _) (hcont _)]
  exact cfc_congr fun _ _ ↦ (sq _).symm

theorem mul_add_smul_inv_isSymm {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    (M * (M + lam • 1)⁻¹).IsSymm := by
  rw [mul_add_smul_inv_eq_cfc hM hlam]
  exact isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ M)

theorem one_sub_mul_add_smul_inv {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    1 - M * (M + lam • 1)⁻¹ = lam • (M + lam • 1)⁻¹ := by
  let _ : Invertible (M + lam • (1 : Matrix ι ι ℝ)) :=
    (posSemidef_add_smul_posDef hM hlam).isUnit.invertible
  calc 1 - M * (M + lam • 1)⁻¹
      = (M + lam • 1) * (M + lam • 1)⁻¹ - M * (M + lam • 1)⁻¹ := by
        rw [Matrix.mul_inv_of_invertible]
    _ = ((M + lam • 1) - M) * (M + lam • 1)⁻¹ := (Matrix.sub_mul _ _ _).symm
    _ = lam • (M + lam • 1)⁻¹ := by
        rw [add_sub_cancel_left, Matrix.smul_mul, Matrix.one_mul]

theorem mul_add_smul_inv_comm {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    M * (M + lam • 1)⁻¹ = (M + lam • 1)⁻¹ * M := by
  let _ : Invertible (M + lam • (1 : Matrix ι ι ℝ)) :=
    (posSemidef_add_smul_posDef hM hlam).isUnit.invertible
  have hsym := (mul_add_smul_inv_isSymm hM hlam).eq
  symm
  calc (M + lam • 1)⁻¹ * M
      = ((M + lam • 1)⁻¹)ᵀ * Mᵀ := by
        rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_smul,
          Matrix.transpose_one, hM.isHermitian.isSymm.eq]
    _ = (M * (M + lam • 1)⁻¹)ᵀ := (Matrix.transpose_mul _ _).symm
    _ = M * (M + lam • 1)⁻¹ := hsym

theorem mul_add_smul_inv_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    (M * (M + lam • 1)⁻¹).PosSemidef := by
  rw [mul_add_smul_inv_eq_cfc hM hlam, hM.isHermitian.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      Unitary.isUnit_coe]
  exact PosSemidef.diagonal fun i ↦
    div_nonneg (hM.eigenvalues_nonneg i) (by linarith [hM.eigenvalues_nonneg i])

theorem mul_add_smul_inv_le_one {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    M * (M + lam • 1)⁻¹ ≤ (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff, one_sub_mul_add_smul_inv hM hlam]
  exact (posSemidef_add_smul_posDef hM hlam).inv.posSemidef.smul hlam.le

theorem mul_add_smul_inv_sq_eq {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    (M * (M + lam • 1)⁻¹) ^ 2 = M ^ 2 * ((M + lam • 1)⁻¹) ^ 2 := by
  rw [sq, sq, sq, Matrix.mul_assoc M, ← Matrix.mul_assoc (M + lam • 1)⁻¹ M,
    ← mul_add_smul_inv_comm hM hlam]
  simp only [Matrix.mul_assoc]

theorem trace_mul_add_smul_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    (M * (M + lam • 1)⁻¹).trace =
      ∑ i : Fin n, sortedEig hM.isHermitian.isSymm i /
        (sortedEig hM.isHermitian.isSymm i + lam) := by
  rw [mul_add_smul_inv_eq_cfc hM hlam, trace_cfc_eq_sum_sortedEig hM.isHermitian.isSymm]

theorem trace_mul_add_smul_inv_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    ((M * (M + lam • 1)⁻¹) ^ 2).trace =
      ∑ i : Fin n, (sortedEig hM.isHermitian.isSymm i /
        (sortedEig hM.isHermitian.isSymm i + lam)) ^ 2 := by
  rw [mul_add_smul_inv_sq_eq_cfc hM hlam, trace_cfc_eq_sum_sortedEig hM.isHermitian.isSymm]

theorem trace_mul_add_smul_inv_sq_le_trace_mul_add_smul_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ((M * (M + lam • 1)⁻¹) ^ 2).trace ≤ (M * (M + lam • 1)⁻¹).trace := by
  rw [sq]
  exact trace_le_trace_of_le
    (posSemidef_mul_self_le (mul_add_smul_inv_posSemidef hM hlam) (mul_add_smul_inv_le_one hM hlam))

end ResolventCFC

section EigenvalueComparison

variable {n : ℕ}

/-- `Aᵀ * A` and `A * Aᵀ` share identical decreasingly sorted eigenvalues. -/
theorem sortedEig_transpose_mul_self_eq (A : Matrix (Fin n) (Fin n) ℝ) :
    let h1 : (Aᵀ * A).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self A
    let h2 : (A * Aᵀ).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
    sortedEig h1.isSymm = sortedEig h2.isSymm := by
  intro h1 h2
  have hs1 := h1.sort_roots_charpoly_eq_eigenvalues₀
  have hs2 := h2.sort_roots_charpoly_eq_eigenvalues₀
  have hc : (Aᵀ * A).charpoly = (A * Aᵀ).charpoly := Matrix.charpoly_mul_comm Aᵀ A
  have heq : List.ofFn h1.eigenvalues₀ = List.ofFn h2.eigenvalues₀ := by
    rw [← hs1, ← hs2, hc]
  ext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) heq
  simpa [sortedEig_def] using hget

/-- If `A.IsSymm`, `B.IsSymm`, and `A ≤ B`, then `sortedEig hA i ≤ sortedEig hB i` for every `i`. -/
theorem sortedEig_mono_of_le {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hAB : A ≤ B) (i : Fin n) :
    sortedEig hA i ≤ sortedEig hB i := by
  let hAh := isHermitian_iff_isSymm.mpr hA
  let hBh := isHermitian_iff_isSymm.mpr hB
  have hA_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAh
  have hB_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hBh
  have hquad : ∀ x : EuclideanSpace ℝ (Fin n),
      RCLike.re ⟪A.toEuclideanLin x, x⟫_ℝ ≤ RCLike.re ⟪B.toEuclideanLin x, x⟫_ℝ := fun x ↦ by
    have hpos := (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg x.ofLp
    have hdiff : RCLike.re ⟪B.toEuclideanLin x, x⟫_ℝ - RCLike.re ⟪A.toEuclideanLin x, x⟫_ℝ =
        x.ofLp ⬝ᵥ ((B - A) *ᵥ x.ofLp) := by
      simp only [RCLike.re_to_real, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.toLpLin_apply, Matrix.sub_mulVec, Pi.sub_apply, dotProduct]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [star_trivial] at hpos
    linarith
  have hmono := hA_sym.eigenvalue_mono hB_sym finrank_euclideanSpace hquad
    (i.cast (Fintype.card_fin n).symm)
  simpa only [sortedEig_def, Matrix.IsHermitian.eigenvalues₀] using hmono

theorem posSemidef_conj_self {Q K : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hK : K.PosSemidef) : (Q * K * Q).PosSemidef := by
  have hQT : Qᵀ = Q := hQ.isHermitian.isSymm.eq
  have h := hK.conjTranspose_mul_mul_same Q
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hQT] at h

/-- Eigenvalue comparison (`lem_comp`, l. 1179 & l. 1682): for any symmetric PSD `Q` with
`Q ≤ 1` and PSD `K`, every sorted eigenvalue of `Q * K * Q` is bounded above by the corresponding
sorted eigenvalue of `K`. -/
theorem sortedEig_conj_le_of_posSemidef_le_one {Q K : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hQ1 : Q ≤ 1) (hK : K.PosSemidef) (i : Fin n) :
    sortedEig (posSemidef_conj_self hQ hK).isHermitian.isSymm i ≤
      sortedEig hK.isHermitian.isSymm i := by
  let S := Matrix.posSemidefRpow (1 / 2) K
  have hST : Sᵀ = S := (Matrix.isSymm_posSemidefRpow (1 / 2) K).eq
  have hQT : Qᵀ = Q := hQ.isHermitian.isSymm.eq
  have hSS : S * S = K := by
    calc S * S = Matrix.posSemidefRpow (1 / 2 + 1 / 2) K :=
          Matrix.posSemidefRpow_mul_posSemidefRpow hK (1 / 2) (1 / 2)
      _ = Matrix.posSemidefRpow 1 K := by norm_num
      _ = K := Matrix.posSemidefRpow_one hK.isHermitian
  let A := S * Q
  have hAtA : Aᵀ * A = Q * K * Q := by
    calc Aᵀ * A = (Qᵀ * Sᵀ) * (S * Q) := by rw [Matrix.transpose_mul]
      _ = Q * (S * S) * Q := by rw [hQT, hST]; simp only [Matrix.mul_assoc]
      _ = Q * K * Q := by rw [hSS]
  have hAAt : A * Aᵀ = S * (Q * Q) * S := by
    calc A * Aᵀ = (S * Q) * (Qᵀ * Sᵀ) := by rw [Matrix.transpose_mul]
      _ = S * (Q * Q) * S := by rw [hQT, hST]; simp only [Matrix.mul_assoc]
  have hAAt_psd : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  have hAAt_le_K : A * Aᵀ ≤ K := by
    rw [hAAt, Matrix.le_iff]
    have hqq : (Q * Q ≤ 1) := (posSemidef_mul_self_le hQ hQ1).trans hQ1
    have hdiff : K - S * (Q * Q) * S = S * (1 - Q * Q) * S := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSS]
    rw [hdiff]
    have h := (Matrix.le_iff.mp hqq).mul_mul_conjTranspose_same S
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hST] at h
  have hAtA_herm : (Aᵀ * A).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self A
  have hAAt_herm : (A * Aᵀ).IsHermitian := hAAt_psd.isHermitian
  have heig_eq : sortedEig (posSemidef_conj_self hQ hK).isHermitian.isSymm i =
      sortedEig hAAt_herm.isSymm i := by
    have hchar : (Q * K * Q).charpoly = (A * Aᵀ).charpoly := by
      rw [← hAtA]
      exact Matrix.charpoly_mul_comm Aᵀ A
    have h1 := (isHermitian_iff_isSymm.mpr
      (posSemidef_conj_self hQ hK).isHermitian.isSymm).sort_roots_charpoly_eq_eigenvalues₀
    have h2 := (isHermitian_iff_isSymm.mpr hAAt_herm.isSymm).sort_roots_charpoly_eq_eigenvalues₀
    have heq : List.ofFn
          (isHermitian_iff_isSymm.mpr
            (posSemidef_conj_self hQ hK).isHermitian.isSymm).eigenvalues₀ =
        List.ofFn (isHermitian_iff_isSymm.mpr hAAt_herm.isSymm).eigenvalues₀ := by
      rw [← h1, ← h2, hchar]
    have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) heq
    simpa [sortedEig_def] using hget
  rw [heig_eq]
  exact sortedEig_mono_of_le hAAt_herm.isSymm hK.isHermitian.isSymm hAAt_le_K i

private lemma div_add_mono_nonneg {a b lam : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hlam : 0 < lam) :
    a / (a + lam) ≤ b / (b + lam) := by
  have ha_pos : 0 < a + lam := by linarith
  have hb_pos : 0 < b + lam := by linarith
  rw [div_le_div_iff₀ ha_pos hb_pos]
  nlinarith

/-- **Lemma (`lem_comp`, `\eqref{var_comp}`)**: For symmetric PSD `Q ≤ 1`, PSD `K`, and `lam > 0`,
both the squared and linear effective-dimension sums of `Q K Q` are bounded by those of `K`. -/
theorem sum_div_add_sq_conj_le {Q K : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hQ1 : Q ≤ 1) (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    let V := Q * K * Q
    ((V * (V + lam • 1)⁻¹) ^ 2).trace ≤ ((K * (K + lam • 1)⁻¹) ^ 2).trace := by
  intro V
  have hV : V.PosSemidef := posSemidef_conj_self hQ hK
  rw [trace_mul_add_smul_inv_sq hV hlam, trace_mul_add_smul_inv_sq hK hlam]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h0 : 0 ≤ sortedEig hV.isHermitian.isSymm i := sortedEig_nonneg hV i
  have hle := sortedEig_conj_le_of_posSemidef_le_one hQ hQ1 hK i
  have hfrac := div_add_mono_nonneg h0 hle hlam
  have hfrac_nn : 0 ≤ sortedEig hV.isHermitian.isSymm i /
      (sortedEig hV.isHermitian.isSymm i + lam) :=
    div_nonneg h0 (by linarith)
  exact pow_le_pow_left₀ hfrac_nn hfrac 2

theorem trace_conj_mul_add_smul_inv_le {Q K : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hQ1 : Q ≤ 1) (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    let V := Q * K * Q
    (V * (V + lam • 1)⁻¹).trace ≤ (K * (K + lam • 1)⁻¹).trace := by
  intro V
  have hV : V.PosSemidef := posSemidef_conj_self hQ hK
  rw [trace_mul_add_smul_inv hV hlam, trace_mul_add_smul_inv hK hlam]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact div_add_mono_nonneg (sortedEig_nonneg hV i)
    (sortedEig_conj_le_of_posSemidef_le_one hQ hQ1 hK i) hlam

end EigenvalueComparison

section PushThroughIdentities

variable {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}

/-- General push-through identity for `Q * K + lam • 1`:
`K * (Q * K + lam • 1)⁻¹ = K^{1/2} * (K^{1/2} * Q * K^{1/2} + lam • 1)⁻¹ * K^{1/2}`. -/
theorem mul_add_smul_inv_eq_rpow_conj {Q K : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    let S := Matrix.posSemidefRpow (1 / 2) K
    K * (Q * K + lam • 1)⁻¹ = S * (S * Q * S + lam • 1)⁻¹ * S := by
  intro S
  have hST : Sᵀ = S := (Matrix.isSymm_posSemidefRpow (1 / 2) K).eq
  have hSS : S * S = K := by
    calc S * S = Matrix.posSemidefRpow (1 / 2 + 1 / 2) K :=
          Matrix.posSemidefRpow_mul_posSemidefRpow hK (1 / 2) (1 / 2)
      _ = Matrix.posSemidefRpow 1 K := by norm_num
      _ = K := Matrix.posSemidefRpow_one hK.isHermitian
  have hSQS_psd : (S * Q * S).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hST] using
      hQ.conjTranspose_mul_mul_same S
  let _ : Invertible (Q * K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (isUnit_mul_add_smul_of_posSemidef hQ hK hlam).invertible
  let _ : Invertible (S * Q * S + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (posSemidef_add_smul_posDef hSQS_psd hlam).isUnit.invertible
  have hint : S * (Q * K + lam • 1) = (S * Q * S + lam • 1) * S := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, ← hSS]
    simp only [Matrix.mul_assoc]
  have hpush : (S * Q * S + lam • 1)⁻¹ * S = S * (Q * K + lam • 1)⁻¹ := by
    calc (S * Q * S + lam • 1)⁻¹ * S
        = (S * Q * S + lam • 1)⁻¹ * S *
            ((Q * K + lam • 1) * (Q * K + lam • 1)⁻¹) := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = (S * Q * S + lam • 1)⁻¹ * (S * (Q * K + lam • 1)) * (Q * K + lam • 1)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = ((S * Q * S + lam • 1)⁻¹ * (S * Q * S + lam • 1)) *
            S * (Q * K + lam • 1)⁻¹ := by
          rw [hint]; simp only [Matrix.mul_assoc]
      _ = S * (Q * K + lam • 1)⁻¹ := by
          rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
  calc K * (Q * K + lam • 1)⁻¹ = S * (S * (Q * K + lam • 1)⁻¹) := by
        rw [← Matrix.mul_assoc, hSS]
    _ = S * ((S * Q * S + lam • 1)⁻¹ * S) := by rw [← hpush]
    _ = S * (S * Q * S + lam • 1)⁻¹ * S := by simp only [Matrix.mul_assoc]

/-- Dual push-through when `Q.PosDef`:
`Q * K * (Q * K + lam • 1)⁻¹ * Q = Q^{1/2} * M * (M + lam • 1)⁻¹ * Q^{1/2}`
for `M = Q^{1/2} * K * Q^{1/2}`. -/
theorem mul_mul_add_smul_inv_mul_eq_rpow_conj {Q K : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    let R := Matrix.posSemidefRpow (1 / 2) Q
    let M := R * K * R
    Q * K * (Q * K + lam • 1)⁻¹ * Q = R * (M * (M + lam • 1)⁻¹) * R := by
  intro R M
  have hQ_psd : Q.PosSemidef := hQ.posSemidef
  have hRT : Rᵀ = R := (Matrix.isSymm_posSemidefRpow (1 / 2) Q).eq
  have hRR : R * R = Q := by
    calc R * R = Matrix.posSemidefRpow (1 / 2 + 1 / 2) Q :=
          Matrix.posSemidefRpow_mul_posSemidefRpow hQ_psd (1 / 2) (1 / 2)
      _ = Matrix.posSemidefRpow 1 Q := by norm_num
      _ = Q := Matrix.posSemidefRpow_one hQ_psd.isHermitian
  have hM_psd : M.PosSemidef := by
    simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial, hRT] using
      hK.conjTranspose_mul_mul_same R
  let _ : Invertible (Q * K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (isUnit_mul_add_smul_of_posSemidef hQ_psd hK hlam).invertible
  let _ : Invertible (M + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (posSemidef_add_smul_posDef hM_psd hlam).isUnit.invertible
  have hint : (M + lam • 1) * (R * K) = (R * K) * (Q * K + lam • 1) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, ← hRR]
    simp only [M, Matrix.mul_assoc]
  have hpush : (R * K) * (Q * K + lam • 1)⁻¹ = (M + lam • 1)⁻¹ * (R * K) := by
    calc (R * K) * (Q * K + lam • 1)⁻¹
        = ((M + lam • 1)⁻¹ * (M + lam • 1)) * (R * K) * (Q * K + lam • 1)⁻¹ := by
          rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
      _ = (M + lam • 1)⁻¹ * ((M + lam • 1) * (R * K)) * (Q * K + lam • 1)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (M + lam • 1)⁻¹ * (R * K) * ((Q * K + lam • 1) * (Q * K + lam • 1)⁻¹) := by
          rw [hint]; simp only [Matrix.mul_assoc]
      _ = (M + lam • 1)⁻¹ * (R * K) := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
  calc Q * K * (Q * K + lam • 1)⁻¹ * Q
      = R * (R * K * (Q * K + lam • 1)⁻¹) * (R * R) := by
        rw [← hRR]; simp only [Matrix.mul_assoc]
    _ = R * ((M + lam • 1)⁻¹ * (R * K)) * (R * R) := by rw [hpush]
    _ = R * ((M + lam • 1)⁻¹ * M) * R := by simp only [M, Matrix.mul_assoc]
    _ = R * (M * (M + lam • 1)⁻¹) * R := by rw [mul_add_smul_inv_comm hM_psd hlam]

/-- **Lemma 1 (`lem_rem_Q_PQ_lbd`, `\eqref{eq_QX_Plbd}`, `\eqref{eq_QX_Qlbd}`)**:
exact push-through and contraction norm bounds for OLS projections under full-rank `X`. -/
theorem ols_projComp_resolvent_identities (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    {X : Fin n → ↥𝒳} (hX : Function.Injective (designMatrix X).mulVec)
    {lam : ℝ} (hlam : 0 < lam) :
    let Q := projCompMatrix X
    let K := kernelMatrix H X
    let S := Matrix.posSemidefRpow (1 / 2) K
    let P_lam := K * (Q * K + lam • 1)⁻¹ * Q
    let Q_lam := 1 - P_lam
    let V := Q * K * Q
    Q * P_lam = Q * S * (S * Q * S + lam • 1)⁻¹ * S * Q ∧
      Q * P_lam = V * (V + lam • 1)⁻¹ ∧
      Q * Q_lam = lam • (Q * (V + lam • 1)⁻¹ * Q) ∧
      open scoped Matrix.Norms.L2Operator in
        (‖Q * P_lam‖ ≤ 1 ∧ ‖Q * Q_lam‖ ≤ 1) := by
  intro Q K S P_lam Q_lam V
  have hQ_psd : Q.PosSemidef := projCompMatrix_posSemidef hX
  have hQ_idem : Q * Q = Q := projCompMatrix_mul_self hX
  have hQT : Qᵀ = Q := (projCompMatrix_isSymm X).eq
  have hK_psd : K.PosSemidef := kernelMatrix_posSemidef H X
  have hV : V.PosSemidef := posSemidef_conj_self hQ_psd hK_psd
  have hpush1 : Q * P_lam = Q * S * (S * Q * S + lam • 1)⁻¹ * S * Q := by
    have h := mul_add_smul_inv_eq_rpow_conj hQ_psd hK_psd hlam
    dsimp only [P_lam, S]
    calc Q * (K * (Q * K + lam • 1)⁻¹ * Q)
        = Q * (K * (Q * K + lam • 1)⁻¹) * Q := by simp only [Matrix.mul_assoc]
      _ = Q * (S * (S * Q * S + lam • 1)⁻¹ * S) * Q := by rw [h]
      _ = Q * S * (S * Q * S + lam • 1)⁻¹ * S * Q := by simp only [Matrix.mul_assoc]
  let _ : Invertible (Q * K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (isUnit_mul_add_smul_of_posSemidef hQ_psd hK_psd hlam).invertible
  let _ : Invertible (V + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (posSemidef_add_smul_posDef hV hlam).isUnit.invertible
  have hint : (V + lam • 1) * (Q * K) = (Q * K) * (Q * K + lam • 1) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    have h1 : V * (Q * K) = (Q * K) * (Q * K) := by
      calc (Q * K * Q) * (Q * K) = Q * K * (Q * Q) * K := by simp only [Matrix.mul_assoc]
        _ = (Q * K) * (Q * K) := by rw [hQ_idem]; simp only [Matrix.mul_assoc]
    rw [h1]
  have hpush_QK : (Q * K) * (Q * K + lam • 1)⁻¹ = (V + lam • 1)⁻¹ * (Q * K) := by
    calc (Q * K) * (Q * K + lam • 1)⁻¹
        = ((V + lam • 1)⁻¹ * (V + lam • 1)) * (Q * K) * (Q * K + lam • 1)⁻¹ := by
          rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
      _ = (V + lam • 1)⁻¹ * ((V + lam • 1) * (Q * K)) * (Q * K + lam • 1)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (V + lam • 1)⁻¹ * (Q * K) * ((Q * K + lam • 1) * (Q * K + lam • 1)⁻¹) := by
          rw [hint]; simp only [Matrix.mul_assoc]
      _ = (V + lam • 1)⁻¹ * (Q * K) := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hQP_eq : Q * P_lam = V * (V + lam • 1)⁻¹ := by
    calc Q * P_lam = ((Q * K) * (Q * K + lam • 1)⁻¹) * Q := by
          dsimp only [P_lam]; simp only [Matrix.mul_assoc]
      _ = (V + lam • 1)⁻¹ * (Q * K * Q) := by rw [hpush_QK]; simp only [Matrix.mul_assoc]
      _ = V * (V + lam • 1)⁻¹ := (mul_add_smul_inv_comm hV hlam).symm
  have hQ_QP : Q * (Q * P_lam) = Q * P_lam := by rw [← Matrix.mul_assoc, hQ_idem]
  have hQP_Q : (Q * P_lam) * Q = Q * P_lam := by simp only [P_lam, Matrix.mul_assoc, hQ_idem]
  have hQQ_eq : Q * Q_lam = lam • (Q * (V + lam • 1)⁻¹ * Q) := by
    calc Q * Q_lam = Q * (1 - P_lam) := rfl
      _ = Q - Q * P_lam := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = Q * Q - Q * ((Q * P_lam) * Q) := by rw [hQ_idem, hQP_Q, hQ_QP]
      _ = Q * (1 - V * (V + lam • 1)⁻¹) * Q := by
          rw [← hQP_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = lam • (Q * (V + lam • 1)⁻¹ * Q) := by
          rw [one_sub_mul_add_smul_inv hV hlam, Matrix.mul_smul, Matrix.smul_mul]
  have hQP_psd : (Q * P_lam).PosSemidef := hQP_eq ▸ mul_add_smul_inv_posSemidef hV hlam
  have hQP_le1 : Q * P_lam ≤ 1 := hQP_eq ▸ mul_add_smul_inv_le_one hV hlam
  have hQQ_psd : (Q * Q_lam).PosSemidef := by
    rw [hQQ_eq]
    have h := (posSemidef_add_smul_posDef hV hlam).inv.posSemidef.conjTranspose_mul_mul_same Q
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hQT] using h.smul hlam.le
  have hQQ_le1 : Q * Q_lam ≤ 1 := by
    have hdiff : 1 - Q * Q_lam = projMatrix X + Q * P_lam := by
      have hPQ : Q = 1 - projMatrix X := rfl
      calc 1 - Q * (1 - P_lam) = 1 - (Q - Q * P_lam) := by rw [Matrix.mul_sub, Matrix.mul_one]
        _ = (1 - Q) + Q * P_lam := by abel
        _ = projMatrix X + Q * P_lam := by rw [hPQ, sub_sub_cancel]
    rw [Matrix.le_iff, hdiff]
    exact (projMatrix_posSemidef hX).add hQP_psd
  exact ⟨hpush1, hQP_eq, hQQ_eq,
    ⟨posSemidef_l2_opNorm_le_one hQP_psd hQP_le1,
      posSemidef_l2_opNorm_le_one hQQ_psd hQQ_le1⟩⟩

/-- **Repaired Lemma 7 (`lem_rem_Q_PQ_lbd_ridge`, ll. 1601–1608)**:
exact `K^{1/2}` and `Q_μ^{1/2}` conjugations, Loewner dominance
`Q_μ P_{μ,λ} ≤ Ṽ (Ṽ + λ I)⁻¹` and `0 ≤ Q_μ P_{μ,λ} ≤ Q_μ`, `0 ≤ P_μ + Q_μ P_{μ,λ} ≤ 1`,
and contraction operator norm bounds. -/
theorem ridge_projComp_resolvent_bounds (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) {mu lam : ℝ} (hmu : 0 < mu) (hlam : 0 < lam) :
    let Q := ridgeCompMatrix X mu
    let P := ridgeProjMatrix X mu
    let K := kernelMatrix H X
    let S := Matrix.posSemidefRpow (1 / 2) K
    let R := Matrix.posSemidefRpow (1 / 2) Q
    let P_ml := K * (Q * K + lam • 1)⁻¹ * Q
    let Q_ml := 1 - P_ml
    let Vt := Q * K * Q
    Q * P_ml = Q * S * (S * Q * S + lam • 1)⁻¹ * S * Q ∧
      Q * P_ml = R * ((R * K * R) * (R * K * R + lam • 1)⁻¹) * R ∧
      Q * Q_ml = lam • (R * (R * K * R + lam • 1)⁻¹ * R) ∧
      (0 ≤ Q * P_ml ∧ Q * P_ml ≤ Q ∧ Q * P_ml ≤ Vt * (Vt + lam • 1)⁻¹) ∧
      (0 ≤ P + Q * P_ml ∧ P + Q * P_ml ≤ 1) ∧
      open scoped Matrix.Norms.L2Operator in
        (‖Q * P_ml‖ ≤ 1 ∧ ‖Q * Q_ml‖ ≤ 1) := by
  intro Q P K S R P_ml Q_ml Vt
  have hQ_pos : Q.PosDef := ridgeCompMatrix_posDef X hn hmu
  have hQ_psd : Q.PosSemidef := hQ_pos.posSemidef
  have hQT : Qᵀ = Q := (ridgeCompMatrix_isSymm X mu).eq
  have hQ_le1 : Q ≤ 1 := ridgeCompMatrix_le_one X hn hmu
  have hP_psd : P.PosSemidef := ridgeProjMatrix_posSemidef X hn hmu
  have hK_psd : K.PosSemidef := kernelMatrix_posSemidef H X
  have hRT : Rᵀ = R := (Matrix.isSymm_posSemidefRpow (1 / 2) Q).eq
  have hRR : R * R = Q := by
    calc R * R = Matrix.posSemidefRpow (1 / 2 + 1 / 2) Q :=
          Matrix.posSemidefRpow_mul_posSemidefRpow hQ_psd (1 / 2) (1 / 2)
      _ = Matrix.posSemidefRpow 1 Q := by norm_num
      _ = Q := Matrix.posSemidefRpow_one hQ_psd.isHermitian
  have hST : Sᵀ = S := (Matrix.isSymm_posSemidefRpow (1 / 2) K).eq
  have hSS : S * S = K := by
    calc S * S = Matrix.posSemidefRpow (1 / 2 + 1 / 2) K :=
          Matrix.posSemidefRpow_mul_posSemidefRpow hK_psd (1 / 2) (1 / 2)
      _ = Matrix.posSemidefRpow 1 K := by norm_num
      _ = K := Matrix.posSemidefRpow_one hK_psd.isHermitian
  have hM_psd : (R * K * R).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hRT] using
      hK_psd.conjTranspose_mul_mul_same R
  have hVt_psd : Vt.PosSemidef := posSemidef_conj_self hQ_psd hK_psd
  have hpush1 : Q * P_ml = Q * S * (S * Q * S + lam • 1)⁻¹ * S * Q := by
    have h := mul_add_smul_inv_eq_rpow_conj hQ_psd hK_psd hlam
    dsimp only [P_ml, S]
    calc Q * (K * (Q * K + lam • 1)⁻¹ * Q)
        = Q * (K * (Q * K + lam • 1)⁻¹) * Q := by simp only [Matrix.mul_assoc]
      _ = Q * (S * (S * Q * S + lam • 1)⁻¹ * S) * Q := by rw [h]
      _ = Q * S * (S * Q * S + lam • 1)⁻¹ * S * Q := by simp only [Matrix.mul_assoc]
  have hpush2 : Q * P_ml = R * ((R * K * R) * (R * K * R + lam • 1)⁻¹) * R := by
    simpa only [P_ml, Matrix.mul_assoc] using
      mul_mul_add_smul_inv_mul_eq_rpow_conj hQ_pos hK_psd hlam
  have hQQ_eq : Q * Q_ml = lam • (R * (R * K * R + lam • 1)⁻¹ * R) := by
    calc Q * Q_ml = Q * (1 - P_ml) := rfl
      _ = Q - Q * P_ml := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = R * (1 - (R * K * R) * (R * K * R + lam • 1)⁻¹) * R := by
          rw [hpush2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hRR]
      _ = lam • (R * (R * K * R + lam • 1)⁻¹ * R) := by
          rw [one_sub_mul_add_smul_inv hM_psd hlam, Matrix.mul_smul, Matrix.smul_mul]
  have hQP_psd : (Q * P_ml).PosSemidef := by
    rw [hpush2]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hRT] using
      (mul_add_smul_inv_posSemidef hM_psd hlam).conjTranspose_mul_mul_same R
  have hQP_le_Q : Q * P_ml ≤ Q := by
    rw [hpush2, Matrix.le_iff]
    have hdiff : Q - R * ((R * K * R) * (R * K * R + lam • 1)⁻¹) * R =
        R * (1 - (R * K * R) * (R * K * R + lam • 1)⁻¹) * R := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hRR]
    rw [hdiff]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hRT] using
      (Matrix.le_iff.mp (mul_add_smul_inv_le_one hM_psd hlam)).mul_mul_conjTranspose_same R
  have hQP_le_Vt : Q * P_ml ≤ Vt * (Vt + lam • 1)⁻¹ := by
    let B := S * Q
    have hBT : Bᵀ = Q * S := by rw [Matrix.transpose_mul, hST, hQT]
    have hBBt : B * Bᵀ = S * (Q * Q) * S := by
      rw [hBT]; simp only [B, Matrix.mul_assoc]
    have hBtB : Bᵀ * B = Vt := by
      rw [hBT]; calc Q * S * (S * Q) = Q * (S * S) * Q := by simp only [Matrix.mul_assoc]
        _ = Vt := by rw [hSS]
    have hBBt_psd : (B * Bᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose B
    have hSQS_psd : (S * Q * S).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hST] using
        hQ_psd.conjTranspose_mul_mul_same S
    have hBBt_le : B * Bᵀ + lam • 1 ≤ S * Q * S + lam • 1 := by
      rw [hBBt, Matrix.le_iff]
      have hdiff : (S * Q * S + lam • 1) - (S * (Q * Q) * S + lam • 1) =
          S * (Q - Q * Q) * S := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        abel
      rw [hdiff]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hST] using
        (Matrix.le_iff.mp (posSemidef_mul_self_le hQ_psd hQ_le1)).mul_mul_conjTranspose_same S
    have hinv_le := (posSemidef_add_smul_posDef hBBt_psd hlam).inv_le_inv hBBt_le
    have hconj_psd :
        (Bᵀ * ((B * Bᵀ + lam • 1)⁻¹ - (S * Q * S + lam • 1)⁻¹) * B).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.le_iff.mp hinv_le).conjTranspose_mul_mul_same B
    have hconj : Bᵀ * (S * Q * S + lam • 1)⁻¹ * B ≤ Bᵀ * (B * Bᵀ + lam • 1)⁻¹ * B := by
      rw [Matrix.le_iff]
      simpa only [Matrix.mul_sub, Matrix.sub_mul] using hconj_psd
    have hconj' : Q * S * (S * Q * S + lam • 1)⁻¹ * (S * Q) ≤
        Bᵀ * (B * Bᵀ + lam • 1)⁻¹ * B := by
      calc Q * S * (S * Q * S + lam • 1)⁻¹ * (S * Q)
          = Bᵀ * (S * Q * S + lam • 1)⁻¹ * B := by rw [hBT]
        _ ≤ Bᵀ * (B * Bᵀ + lam • 1)⁻¹ * B := hconj
    let _ : Invertible (B * Bᵀ + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
      (posSemidef_add_smul_posDef hBBt_psd hlam).isUnit.invertible
    let _ : Invertible (Vt + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
      (posSemidef_add_smul_posDef hVt_psd hlam).isUnit.invertible
    have hint_B : Bᵀ * (B * Bᵀ + lam • 1) = (Vt + lam • 1) * Bᵀ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, ← hBtB]
      simp only [Matrix.mul_assoc]
    have hpush_B : (Vt + lam • 1)⁻¹ * Bᵀ = Bᵀ * (B * Bᵀ + lam • 1)⁻¹ := by
      calc (Vt + lam • 1)⁻¹ * Bᵀ
          = (Vt + lam • 1)⁻¹ * Bᵀ *
              ((B * Bᵀ + lam • 1) * (B * Bᵀ + lam • 1)⁻¹) := by
            rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
        _ = (Vt + lam • 1)⁻¹ * (Bᵀ * (B * Bᵀ + lam • 1)) * (B * Bᵀ + lam • 1)⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = (Vt + lam • 1)⁻¹ * (Vt + lam • 1) * Bᵀ * (B * Bᵀ + lam • 1)⁻¹ := by
            rw [hint_B]; simp only [Matrix.mul_assoc]
        _ = Bᵀ * (B * Bᵀ + lam • 1)⁻¹ := by
            rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
    have hBt_B_eq : Bᵀ * (B * Bᵀ + lam • 1)⁻¹ * B = Vt * (Vt + lam • 1)⁻¹ := by
      calc Bᵀ * (B * Bᵀ + lam • 1)⁻¹ * B
          = (Vt + lam • 1)⁻¹ * Bᵀ * B := by rw [← hpush_B]
        _ = (Vt + lam • 1)⁻¹ * Vt := by rw [Matrix.mul_assoc, hBtB]
        _ = Vt * (Vt + lam • 1)⁻¹ := (mul_add_smul_inv_comm hVt_psd hlam).symm
    rw [hpush1, ← hBt_B_eq]
    simpa only [Matrix.mul_assoc] using hconj'
  have hQP_nn : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ Q * P_ml :=
    Matrix.le_iff.mpr (by simpa only [sub_zero] using hQP_psd)
  have hP_nn : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ P :=
    Matrix.le_iff.mpr (by simpa only [sub_zero] using hP_psd)
  have hPQ_sum_nn : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ P + Q * P_ml :=
    add_nonneg hP_nn hQP_nn
  have hPQ_sum_le1 : P + Q * P_ml ≤ 1 := by
    have hadd : P + Q * P_ml ≤ P + Q := add_le_add le_rfl hQP_le_Q
    have hPQ1 : P + Q = 1 := by
      simp only [P, Q, ridgeCompMatrix_def]
      abel
    rwa [hPQ1] at hadd
  have hQQ_psd : (Q * Q_ml).PosSemidef := by
    rw [hQQ_eq]
    have h := (posSemidef_add_smul_posDef hM_psd hlam).inv.posSemidef.conjTranspose_mul_mul_same R
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hRT] using h.smul hlam.le
  have hQQ_le1 : Q * Q_ml ≤ 1 := by
    have hdiff : 1 - Q * Q_ml = P + Q * P_ml := by
      have hPQ : Q = 1 - P := rfl
      calc 1 - Q * (1 - P_ml) = 1 - (Q - Q * P_ml) := by rw [Matrix.mul_sub, Matrix.mul_one]
        _ = (1 - Q) + Q * P_ml := by abel
        _ = P + Q * P_ml := by rw [hPQ, sub_sub_cancel]
    rw [Matrix.le_iff, hdiff]
    exact hP_psd.add hQP_psd
  have hQP_le1 : Q * P_ml ≤ 1 := hQP_le_Q.trans hQ_le1
  exact ⟨hpush1, hpush2, hQQ_eq, ⟨hQP_nn, hQP_le_Q, hQP_le_Vt⟩, ⟨hPQ_sum_nn, hPQ_sum_le1⟩,
    ⟨posSemidef_l2_opNorm_le_one hQP_psd hQP_le1,
      posSemidef_l2_opNorm_le_one hQQ_psd hQQ_le1⟩⟩

/-- Exact trace equality `(P_μ ^ 2).trace = ((whΣ * (whΣ + μ • 1)⁻¹) ^ 2).trace` where
`whΣ = n⁻¹ • gramMatrix (designMatrix X)` (`app_pf_thm_ridge`, `app_pf_thm_random_ridge`). -/
theorem ridgeProjMatrix_sq_trace_eq (hn : 0 < n) (X : Fin n → ↥𝒳) {mu : ℝ} (hmu : 0 < mu) :
    let P := ridgeProjMatrix X mu
    let whSigma : Matrix (Fin d) (Fin d) ℝ :=
      (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (designMatrix X)
    (P ^ 2).trace = ((whSigma * (whSigma + mu • 1)⁻¹) ^ 2).trace ∧
      P.trace = (whSigma * (whSigma + mu • 1)⁻¹).trace := by
  intro P whSigma
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Xm := designMatrix X
  let G := ProbabilityTheory.gramMatrix Xm
  let A := G + ((n : ℝ) * mu) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hA : A.PosDef := gramMatrix_add_smul_posDef X hn hmu
  let _ : Invertible A := hA.isUnit.invertible
  have hinv_eq : (whSigma + mu • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = (n : ℝ) • A⁻¹ := by
    have h1 : whSigma + mu • (1 : Matrix (Fin d) (Fin d) ℝ) = (n : ℝ)⁻¹ • A := by
      simp only [A, whSigma, G, smul_add, smul_smul]
      rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    rw [h1]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul,
      Matrix.mul_inv_of_invertible]
  have hM_eq : whSigma * (whSigma + mu • 1)⁻¹ = G * A⁻¹ := by
    rw [hinv_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  have htr1 : P.trace = (whSigma * (whSigma + mu • 1)⁻¹).trace := by
    calc P.trace = (Xm * (A⁻¹ * Xmᵀ)).trace := by
          simp only [P, ridgeProjMatrix_def, A, G, Xm, Matrix.mul_assoc]
      _ = ((A⁻¹ * Xmᵀ) * Xm).trace := Matrix.trace_mul_comm _ _
      _ = (G * A⁻¹).trace := by
          rw [Matrix.mul_assoc, ← gramMatrix_def, Matrix.trace_mul_comm]
      _ = (whSigma * (whSigma + mu • 1)⁻¹).trace := by rw [hM_eq]
  have htr2 : (P ^ 2).trace = ((whSigma * (whSigma + mu • 1)⁻¹) ^ 2).trace := by
    have hG : Xmᵀ * Xm = G := (ProbabilityTheory.gramMatrix_def Xm).symm
    calc (P ^ 2).trace
        = ((Xm * A⁻¹ * Xmᵀ) * (Xm * A⁻¹ * Xmᵀ)).trace := by
          simp only [sq, P, ridgeProjMatrix_def, A, G, Xm]
      _ = (Xm * (A⁻¹ * ((Xmᵀ * Xm) * A⁻¹) * Xmᵀ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Xm * (A⁻¹ * (G * A⁻¹) * Xmᵀ)).trace := by rw [hG]
      _ = ((A⁻¹ * G * A⁻¹) * (Xmᵀ * Xm)).trace := by
          rw [Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = ((G * A⁻¹) ^ 2).trace := by
          rw [hG, sq]
          calc ((A⁻¹ * G * A⁻¹) * G).trace
              = (G * (A⁻¹ * G * A⁻¹)).trace := Matrix.trace_mul_comm _ _
            _ = ((G * A⁻¹) * (G * A⁻¹)).trace := by simp only [Matrix.mul_assoc]
      _ = ((whSigma * (whSigma + mu • 1)⁻¹) ^ 2).trace := by rw [hM_eq]
  exact ⟨htr2, htr1⟩

end PushThroughIdentities

end Papers.arxiv_2605_11806
