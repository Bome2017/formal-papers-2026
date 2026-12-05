module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2610_06755.GowersHatami
public import Papers.arxiv_2610_06755.MajoranaTsirelson
public import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.FullCover
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Proper
public import TauCeti.Topology.Algebra.OrthogonalGroup
public import TauCeti.Topology.Algebra.QuadraticForm.OrthogonalGroup.Matrix

import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Map
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.Topology.Algebra.CliffordAlgebra.Pin.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Measurable Householder Decomposition, Pin Group, and Spin Representation

Formalizes the Majorana basis-change unitary and the Pin group
$\mathrm{Pin}(n)$ double cover, measurable decomposition,
irreducible spin representation, and rotation automorphisms (Sections 5.2–5.3) from
arXiv:2610.06755v1 (`self-testing.tex`, lines 486–504, 579–620,
657–660).

## Source correspondence
- Section 5.2: `maxEntangledState_unitary_conj_invariant`, `majoranaBasisUnitary`,
  `majoranaBasisUnitary_conj_majoranaVec`, `majoranaBasisUnitary_conj_majoranaMat`,
  `majoranaBasisUnitary_conjTranspose_conj_majoranaVec`.
- Section 5.3: `orthHouseholderLen`, `orthHouseholderVec`, `orthHouseholder_prod_eq`, `PinGroup`,
  `pinToOrthogonalMatrix`, `pinLen`, `pinVec`, `pinSign`, `pinDecomp_eq`, `spinRep`, `pinRotAut`,
  `pinRotAut_measurePreserving`, `pinRotAut_symm_measurePreserving`, `pinDecomp_pinRotAut_symm`.

## Formalization Notes
None.
-/

public section

open MeasureTheory Metric Set Matrix CliffordAlgebra QuantumInformation
open scoped ENNReal InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2610_06755
attribute [local instance] ClassicalStrategy.isProb
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Orth (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ
private abbrev SOrth (n : ℕ) := Matrix.specialOrthogonalGroup (Fin n) ℝ
private abbrev MajM (m : ℕ) := Matrix (Fin m → Bool) (Fin m → Bool) ℂ

/-! ### 1. Constructive Measurable Householder Decomposition of `Matrix.orthogonalGroup` -/
private def pinLiftOrth {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1))
  ℝ := Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M
  i' j') j) i
private lemma pinLiftOrth_listProd {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℝ)) : pinLiftOrth
    L.prod = (L.map pinLiftOrth).prod := by
  have hone : pinLiftOrth (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [pinLiftOrth,
      Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
  have hmul (A B : Matrix (Fin n) (Fin n) ℝ) : pinLiftOrth (A * B) = pinLiftOrth A * pinLiftOrth B
      := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [pinLiftOrth, Matrix.mul_apply]
  induction L with | nil => simp [hone] | cons A L ih => simp [hmul, ih]
private noncomputable def pinEmbedSphereSucc {n : ℕ} (u : Sphere n) : Sphere (n + 1) :=
  ⟨WithLp.toLp 2 (Fin.cases (0 : ℝ) (fun i ↦ u.val.ofLp i)), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 (Fin.cases (0 : ℝ) (fun i ↦ u.val.ofLp i)) : Euc (n + 1))‖ ^ 2 =
        ‖(u : Euc n)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp
    rw [norm_coe_sphere, one_pow] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cases (0 : ℝ) (fun i ↦ u.val.ofLp i)) :
      Euc (n + 1))]⟩
private lemma continuous_pinEmbedSphereSucc {n : ℕ} : Continuous (@pinEmbedSphereSucc n) :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    cases i using Fin.cases
    · exact continuous_const
    · exact ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)) _
private lemma householder_pinEmbedSphereSucc {n : ℕ} (u : Sphere n) : householder
    (pinEmbedSphereSucc u : Euc (n + 1)) = pinLiftOrth (householder (u : Euc n)) := by
  have hne {k : ℕ} (w : Sphere k) : (w : Euc k) ≠ 0 := fun h0 ↦ by
    have h1 := norm_coe_sphere w; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hu := hne u; have hemb := hne (pinEmbedSphereSucc u)
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [pinLiftOrth, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, householder_apply,
      hemb, hu, ↓reduceIte, norm_coe_sphere, one_pow, div_one] <;>
    simp [pinEmbedSphereSucc, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
private noncomputable def pinDefaultSphereSucc (n : ℕ) : Sphere (n + 1) := ⟨EuclideanSpace.single (0
  : Fin (n + 1)) (1 : ℝ), by simp⟩
private noncomputable def pinColZeroDiff {n : ℕ} (Q : Orth (n + 1)) : Euc (n + 1) := toEuclideanLin
  Q.1 (EuclideanSpace.single 0 1) - EuclideanSpace.single 0 1
private lemma continuous_pinColZeroDiff {n : ℕ} : Continuous (@pinColZeroDiff n) := by
  have hfn : (fun Q : Orth (n + 1) ↦ toEuclideanLin Q.1 (EuclideanSpace.single 0 1)) = fun Q : Orth
      (n + 1) ↦ WithLp.toLp 2 (fun i ↦ Q.1 i 0) := by ext Q i; simp [toLpLin_apply]
  refine Continuous.sub ?_ continuous_const; rw [hfn]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (continuous_apply 0).comp
    ((continuous_apply i).comp continuous_subtype_val))
private lemma orth_transpose_mul_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ Orth n) : Mᵀ
    * M = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hM
private lemma norm_orth_toEuclideanLin {n : ℕ} (Q : Orth n) (x : Euc n) : ‖toEuclideanLin Q.1 x‖ =
    ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [toLpLin_apply, dotProduct_mulVec, vecMul_mulVec, orth_transpose_mul_self Q.2]
private lemma householder_pinColZeroDiff_fixes_e0 {n : ℕ} (Q : Orth (n + 1)) : toEuclideanLin
    (householder (pinColZeroDiff Q) * Q.1) (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1
    := by
  let e₀ : Euc (n + 1) := EuclideanSpace.single 0 1; let w := toEuclideanLin Q.1 e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hw : ‖w‖ = 1 := by rw [norm_orth_toEuclideanLin, he₀]
  have horth : ⟪pinColZeroDiff Q, w + e₀⟫_ℝ = 0 := by
    change ⟪w - e₀, w + e₀⟫_ℝ = 0; rw [inner_sub_left, inner_add_right, inner_add_right,
      real_inner_comm e₀ w, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw, he₀]; ring
  have hd : (2 : ℝ) • w = pinColZeroDiff Q + (w + e₀) := by
    change (2 : ℝ) • w = (w - e₀) + (w + e₀); ext i; simp; ring
  have h2 : (2 : ℝ) • toEuclideanLin (householder (pinColZeroDiff Q)) w = (2 : ℝ) • e₀ := by
    rw [← map_smul, hd, map_add, householder_toEuclideanLin_self,
      householder_toEuclideanLin_of_inner_eq_zero horth]
    change -(w - e₀) + (w + e₀) = (2 : ℝ) • e₀; ext i; simp; ring
  rw [show toEuclideanLin (householder (pinColZeroDiff Q) * Q.1) e₀ =
    toEuclideanLin (householder (pinColZeroDiff Q)) w by ext i; simp [w, e₀, toLpLin_apply]]
  exact smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) h2
private lemma orth_fixes_e0_decompose {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M ∈
    Orth (n + 1)) (hfix : toEuclideanLin M (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1)
    : (Matrix.of fun i j : Fin n ↦ M i.succ j.succ) ∈ Orth n ∧ M = pinLiftOrth (Matrix.of fun i j :
    Fin n ↦ M i.succ j.succ) := by
  have hMTM := orth_transpose_mul_self hM; let e : Fin (n + 1) → ℝ := Pi.single 0 1
  have hcol : M *ᵥ e = e := by simpa [e, toLpLin_apply] using congrArg WithLp.ofLp hfix
  have hM_i0 (i) : M i 0 = e i := by simpa [e, mulVec_single_one] using congrFun hcol i
  have hM_0j (j) : M 0 j = e j := by
    have hrow : Mᵀ *ᵥ e = e := by rw [← hcol, mulVec_mulVec, hMTM, one_mulVec, hcol]
    simpa [e, mulVec_single_one, transpose_apply] using congrFun hrow j
  refine ⟨?_, by ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [pinLiftOrth, hM_0j, hM_i0, e, Fin.succ_ne_zero]⟩
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  ext i j; have hsub := congrFun (congrFun hMTM i.succ) j.succ
  rw [Matrix.mul_apply, Fin.sum_univ_succ, show Mᵀ i.succ 0 * M 0 j.succ = 0 by
    simp [transpose_apply, hM_0j, e, Fin.succ_ne_zero], zero_add] at hsub
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using hsub
private noncomputable def pinOrthReduce {n : ℕ} (Q : Orth (n + 1)) : Orth n :=
  let M := householder (pinColZeroDiff Q) * Q.1; ⟨Matrix.of fun i j ↦ M i.succ j.succ,
    (orth_fixes_e0_decompose (Submonoid.mul_mem _ (householder_mem_unitaryGroup _) Q.2)
      (householder_pinColZeroDiff_fixes_e0 Q)).1⟩
private lemma pinLiftOrth_pinOrthReduce {n : ℕ} (Q : Orth (n + 1)) : householder (pinColZeroDiff Q)
  * Q.1 = pinLiftOrth (pinOrthReduce Q).1 := (orth_fixes_e0_decompose (Submonoid.mul_mem _
  (householder_mem_unitaryGroup _) Q.2) (householder_pinColZeroDiff_fixes_e0 Q)).2
private noncomputable def pinColZeroUnit {n : ℕ} (Q : Orth (n + 1)) : Sphere (n + 1) := ⟨if
      pinColZeroDiff Q = 0 then (pinDefaultSphereSucc n).1 else ‖pinColZeroDiff Q‖⁻¹ •
      pinColZeroDiff Q, by
    split_ifs with hv
    · exact (pinDefaultSphereSucc n).2
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀
        (norm_ne_zero_iff.mpr hv)]⟩
private lemma measurable_pinOrthReduce {n : ℕ} : Measurable (@pinOrthReduce n) := by
  have hH : Measurable (fun Q : Orth (n + 1) ↦ householder (pinColZeroDiff Q)) := by
    refine (Measurable.of_eval_matrix _ fun i j ↦ ?_).comp continuous_pinColZeroDiff.measurable
    have hc (k : Fin (n + 1)) : Measurable (fun v : Euc (n + 1) ↦ v.ofLp k) := ((continuous_apply
      k).comp (PiLp.continuous_ofLp 2 _)).measurable
    have hfn : (fun v : Euc (n + 1) ↦ householder v i j) = fun v ↦ if v = 0 then (1 : Matrix (Fin
        (n + 1)) (Fin (n + 1)) ℝ) i j else (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j - (2 / ‖v‖
        ^ 2 : ℝ) * (v.ofLp i * v.ofLp j) := by
      ext v; by_cases hv : v = 0 <;> simp [householder_apply, hv]
    rw [hfn]; exact Measurable.ite isClosed_singleton.measurableSet measurable_const
      (measurable_const.sub ((measurable_const.div (continuous_norm.measurable.pow_const 2)).mul
      ((hc i).mul (hc j))))
  refine Measurable.subtype_mk (Measurable.of_eval_matrix _ fun i j ↦ ?_)
  simp only [Matrix.of_apply, Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (hH.eval_matrix (i := i.succ) (j := k)).mul
    (measurable_subtype_coe.eval_matrix (i := k) (j := j.succ))
private lemma measurable_pinColZeroUnit {n : ℕ} : Measurable (@pinColZeroUnit n) :=
  have hv := (@continuous_pinColZeroDiff n).measurable
  Measurable.subtype_mk (Measurable.ite (isClosed_singleton.measurableSet.preimage hv)
    measurable_const ((continuous_norm.measurable.comp hv).inv.smul hv))
/-- Number of unit-vector Householder reflections `0 ≤ k(Q) ≤ n` in the decomposition of `Q`. -/
noncomputable def orthHouseholderLen : {n : ℕ} → Matrix.orthogonalGroup (Fin n) ℝ → Fin (n + 1)
  | 0, _ => 0
  | _ + 1, Q =>
    if pinColZeroDiff Q = 0 then Fin.castSucc (orthHouseholderLen (pinOrthReduce Q))
    else Fin.succ (orthHouseholderLen (pinOrthReduce Q))
/-- The `j`-th unit-sphere Householder vector in the measurable decomposition of `Q`. -/
noncomputable def orthHouseholderVec :
    {n : ℕ} → Matrix.orthogonalGroup (Fin n) ℝ → Fin n → Sphere n
  | 0, _, j => Fin.elim0 j
  | n + 1, Q, j =>
    if pinColZeroDiff Q = 0 then if hj : j.val < n then pinEmbedSphereSucc (orthHouseholderVec
      (pinOrthReduce Q) ⟨j.val, hj⟩) else pinDefaultSphereSucc n
    else Fin.cases (pinColZeroUnit Q) (fun j' : Fin n ↦ pinEmbedSphereSucc (orthHouseholderVec
      (pinOrthReduce Q) j')) j
/-- `orthHouseholderLen` is Borel measurable on `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem measurable_orthHouseholderLen {n : ℕ} : Measurable (@orthHouseholderLen n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hrec := ih.comp (@measurable_pinOrthReduce n); have h0 := (isClosed_singleton (x :=
      0)).measurableSet.preimage (@continuous_pinColZeroDiff n).measurable
    exact Measurable.ite h0 ((measurable_of_countable (Fin.castSucc (n := n + 1))).comp hrec)
      ((measurable_of_countable (Fin.succ (n := n + 1))).comp hrec)
/-- Each `Q ↦ orthHouseholderVec Q j` is Borel measurable on `Orth n`. -/
theorem measurable_orthHouseholderVec {n : ℕ} (j : Fin n) : Measurable (fun Q :
    Matrix.orthogonalGroup (Fin n) ℝ ↦ orthHouseholderVec Q j) := by
  revert j; induction n with
  | zero => intro j; exact Fin.elim0 j
  | succ n ih =>
    intro j
    have hb1 : Measurable (fun Q : Orth (n + 1) ↦ if hj : j.val < n then pinEmbedSphereSucc
        (orthHouseholderVec (pinOrthReduce Q) ⟨j.val, hj⟩) else pinDefaultSphereSucc n) :=
      if hj : j.val < n then by simp only [hj, ↓reduceDIte]; exact
        continuous_pinEmbedSphereSucc.measurable.comp ((ih _).comp measurable_pinOrthReduce)
      else by simp only [hj, ↓reduceDIte]; exact measurable_const
    refine Measurable.ite ((isClosed_singleton (x := 0)).measurableSet.preimage
      (@continuous_pinColZeroDiff n).measurable) hb1 ?_
    cases j using Fin.cases with
    | zero => simp only [Fin.cases_zero]; exact measurable_pinColZeroUnit
    | succ j' => simp only [Fin.cases_succ]; exact
      continuous_pinEmbedSphereSucc.measurable.comp ((ih j').comp measurable_pinOrthReduce)
private noncomputable def orthHouseholderProd {n : ℕ} (Q : Orth n) : Matrix (Fin n) (Fin n) ℝ :=
  (List.ofFn fun j : Fin (orthHouseholderLen Q).val ↦
    householder (orthHouseholderVec Q ⟨j.val, by omega⟩).1).prod
/-- Every `Q ∈ O(n)` equals the product of its `orthHouseholderLen Q` Householder reflections. -/
theorem orthHouseholder_prod_eq {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) : (Q : Matrix (Fin n)
    (Fin n) ℝ) = (List.ofFn fun j : Fin (orthHouseholderLen Q).val ↦ householder (orthHouseholderVec
    Q ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp (orthHouseholderLen Q).isLt)⟩ :
    EuclideanSpace ℝ (Fin n))).prod := by
  change Q.1 = orthHouseholderProd Q
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
    let Q' := pinOrthReduce Q
    have hlift_ih : pinLiftOrth Q'.1 = (List.ofFn fun j : Fin (orthHouseholderLen Q').val ↦
        householder (pinEmbedSphereSucc (orthHouseholderVec Q' ⟨j.val, by omega⟩)).1).prod := by
      conv_lhs => rw [ih Q']; rw [orthHouseholderProd, pinLiftOrth_listProd, List.map_ofFn]
      exact congrArg List.prod (List.ext_getElem (by simp) fun k _ _ ↦ by
        simp only [List.getElem_ofFn, Function.comp_apply]
        exact (householder_pinEmbedSphereSucc _).symm)
    by_cases hv : pinColZeroDiff Q = 0
    · have hQ_eq : Q.1 = pinLiftOrth Q'.1 := by
        have hred := pinLiftOrth_pinOrthReduce Q; rwa [hv, householder_zero, Matrix.one_mul] at hred
      have hlen : (orthHouseholderLen Q).val = (orthHouseholderLen Q').val := by
        simp [orthHouseholderLen, hv, Q']
      rw [hQ_eq, hlift_ih, orthHouseholderProd]
      refine congrArg List.prod (List.ext_getElem (by simp [hlen]) fun k hk1 _ ↦ ?_)
      have hkn : k < n := Nat.lt_of_lt_of_le (by simpa using hk1) (Nat.lt_succ_iff.mp
        (orthHouseholderLen Q').isLt)
      simp only [List.getElem_ofFn]; congr 1; simp [orthHouseholderVec, hv, hkn, Q']
    · have hlen : (orthHouseholderLen Q).val = (orthHouseholderLen Q').val + 1 := by
        simp [orthHouseholderLen, hv, Q']
      have hunit : householder (pinColZeroUnit Q).1 = householder (pinColZeroDiff Q) := by
        simp only [pinColZeroUnit, hv, ↓reduceIte]
        exact householder_smul (inv_ne_zero (norm_ne_zero_iff.mpr hv)) (pinColZeroDiff Q)
      have hQ_eq : Q.1 = householder (pinColZeroUnit Q).1 * pinLiftOrth Q'.1 := by
        rw [hunit, ← pinLiftOrth_pinOrthReduce Q, ← Matrix.mul_assoc, householder_mul_self,
          Matrix.one_mul]
      let f (j : Fin ((orthHouseholderLen Q').val + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        householder (orthHouseholderVec Q ⟨j.val, by omega⟩).1
      have hlist : orthHouseholderProd Q = (List.ofFn f).prod := by
        unfold orthHouseholderProd
        exact congrArg List.prod (List.ext_getElem (by simp [hlen]) fun k _ _ ↦ by
          simp only [List.getElem_ofFn, f])
      rw [hQ_eq, hlift_ih, hlist, List.ofFn_succ, List.prod_cons]; congr 1
      · simp [f, orthHouseholderVec, hv]
      · refine congrArg List.prod (List.ext_getElem (by simp) fun k hk1 _ ↦ ?_)
        have hk' : k < (orthHouseholderLen Q').val := by simpa using hk1
        have hkn : k < n := Nat.lt_of_lt_of_le hk' (Nat.lt_succ_iff.mp (orthHouseholderLen Q').isLt)
        simp only [List.getElem_ofFn, f]; congr 1
        have hidx : (⟨(Fin.succ ⟨k, hk'⟩ : Fin ((orthHouseholderLen Q').val + 1)).val, by omega⟩ :
          Fin (n + 1)) = (⟨k, hkn⟩ : Fin n).succ := rfl
        rw [hidx]; simp [orthHouseholderVec, hv, Q']

/-! ### 2. Measurable Majorana Basis-Change Unitary and Entangled-State Invariance -/
private lemma measurable_dep_fin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {N : ℕ} {k :
    α → Fin N} (hk : Measurable k) {F : Fin N → α → β} (hF : ∀ c : Fin N, Measurable (F c)) :
    Measurable (fun a ↦ F (k a) a) := fun s hs ↦ by
  have hpre : (fun a ↦ F (k a) a) ⁻¹' s = ⋃ c : Fin N, k ⁻¹' {c} ∩ F c ⁻¹' s := by ext a; simp
  rw [hpre]; exact MeasurableSet.iUnion fun c ↦ (hk
    (MeasurableSingletonClass.measurableSet_singleton c)).inter (hF c hs)
private lemma measurable_list_prod {α M : Type*} [MeasurableSpace α] [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} {f :
    Fin n → α → M} (hf : ∀ j, Measurable (f j)) : Measurable (fun a ↦ (List.ofFn fun j ↦ f j
    a).prod) := by
  induction n with | zero => simp | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact continuous_mul.measurable.comp ((hf 0).prodMk (ih fun j ↦ hf j.succ))
private lemma measurable_matrix_list_prod {α d : Type*} [MeasurableSpace α] [Fintype d] [DecidableEq
    d] {n : ℕ} {f : Fin n → α → Matrix d d ℂ} (hf : ∀ j, Measurable (f j)) : Measurable (fun a ↦
    (List.ofFn fun j ↦ f j a).prod) := by
  induction n with | zero => simp [measurable_const] | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]; have htail := ih fun j ↦ hf j.succ
    refine Measurable.of_eval_matrix _ fun x y ↦ ?_; simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ ((hf 0).eval_matrix (i := x) (j := k)).mul
      (htail.eval_matrix (i := k) (j := y))
private lemma unitary_conjTranspose_mul_self {d : Type*} [Fintype d] [DecidableEq d] {U : Matrix d d
    ℂ} (hU : U ∈ unitaryGroup d ℂ) : Uᴴ * U = 1 := by
  simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
private lemma unitary_mul_conjTranspose_self {d : Type*} [Fintype d] [DecidableEq d] {U : Matrix d d
    ℂ} (hU : U ∈ unitaryGroup d ℂ) : U * Uᴴ = 1 := by
  simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
/-- For every unitary `U ∈ U(2^m)`, `(U ⊗ Ū) |ψ^+_{2^m}⟩ = |ψ^+_{2^m}⟩`. -/
theorem maxEntangledState_unitary_conj_invariant (m : ℕ) {U : Matrix (Fin m → Bool) (Fin m → Bool)
    ℂ} (hU : U ∈ unitaryGroup (Fin m → Bool) ℂ) : toEuclideanLin (U ⊗ₖ U.map star)
    (maxEntangledState m) = maxEntangledState m := by
  have hUstar : U.map star ∈ unitaryGroup (Fin m → Bool) ℂ := map_star_mem_unitaryGroup_iff.mpr hU
  have hkron : U ⊗ₖ U.map star ∈ unitaryGroup ((Fin m → Bool) × (Fin m → Bool)) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
      unitary_conjTranspose_mul_self hU, unitary_conjTranspose_mul_self hUstar, one_kronecker_one]
  let w := toEuclideanLin (U ⊗ₖ U.map star) (maxEntangledState m)
  have hw_norm : ‖w‖ = 1 := by
    have hUU := unitary_conjTranspose_mul_self hkron
    have hinner : ⟪w, w⟫_ℂ = ⟪maxEntangledState m, maxEntangledState m⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm, dotProduct_comm (maxEntangledState m).ofLp]
      simp only [w, toLpLin_apply, star_mulVec, dotProduct_mulVec, Matrix.vecMul_vecMul, hUU,
        vecMul_one]
    have hsq : ‖w‖ ^ 2 = ‖maxEntangledState m‖ ^ 2 := by
      exact_mod_cast (by simpa using hinner : (‖w‖ : ℂ) ^ 2 = (‖maxEntangledState m‖ : ℂ) ^ 2)
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq, norm_maxEntangledState]
  have hinner : ⟪maxEntangledState m, w⟫_ℂ = 1 := by
    rw [inner_maxEntangledState_kronecker]
    have htrans : (U.map star)ᵀ = Uᴴ := by ext i j; rfl
    rw [htrans, unitary_mul_conjTranspose_self hU, Matrix.trace_one, Fintype.card_pi_const,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel₀ (pow_ne_zero m (two_ne_zero : (2 : ℂ) ≠ 0))]
  have hrev : ⟪w, maxEntangledState m⟫_ℂ = 1 := by rw [← inner_conj_symm, hinner, map_one]
  have hsub : ‖w - maxEntangledState m‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, hw_norm, norm_maxEntangledState, hrev]; simp; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))
private lemma majoranaVec_mem_unitaryGroup (m : ℕ) (u : Sphere (2 * m)) : majoranaVec m u.1 ∈
    unitaryGroup (Fin m → Bool) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, (majoranaVec_isHermitian m _).eq,
    majoranaVec_mul_self_of_mem_sphere]
private lemma majoranaVec_sub (m : ℕ) (x y : Euc (2 * m)) : majoranaVec m (x - y) = majoranaVec m x
    - majoranaVec m y := by
  simp only [majoranaVec_def, PiLp.sub_apply, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
private lemma majoranaVec_smul (m : ℕ) (r : ℝ) (x : Euc (2 * m)) : majoranaVec m (r • x) = (r : ℂ) •
    majoranaVec m x := by
  simp only [majoranaVec_def, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.smul_sum,
    smul_smul]
private lemma majoranaVec_single_one (m : ℕ) (i : Fin (2 * m)) : majoranaVec m
    (EuclideanSpace.single i 1) = majoranaMat m i := by
  rw [majoranaVec_def, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    fun j _ hji ↦ by simp [hji]]; simp
private noncomputable def pinChirality (m : ℕ) : MajM m := (List.ofFn (majoranaMat m)).prod
private lemma pinChirality_mem_unitaryGroup (m : ℕ) : pinChirality m ∈ unitaryGroup (Fin m → Bool) ℂ
      := Submonoid.list_prod_mem _ fun _ hM ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM; rw [mem_unitaryGroup_iff', star_eq_conjTranspose,
      (majoranaMat_isHermitian m i).eq, majoranaMat_mul_self]
private lemma list_prod_majoranaMat_mul (m : ℕ) (L : List (Fin (2 * m))) (i : Fin (2 * m)) : (L.map
    (majoranaMat m)).prod * majoranaMat m i = (L.map fun j ↦ if j = i then (1 : ℂ) else -1).prod •
    (majoranaMat m i * (L.map (majoranaMat m)).prod) := by
  induction L with | nil => simp | cons j L ih =>
    have hj_comm : majoranaMat m j * majoranaMat m i = (if j = i then (1 : ℂ) else -1) •
        (majoranaMat m i * majoranaMat m j) := by
      by_cases hji : j = i
      · subst hji; simp
      · simpa [hji] using add_eq_zero_iff_eq_neg.mp
          (by simpa [hji] using majoranaMat_anticomm m j i)
    simp only [List.map_cons, List.prod_cons]; rw [Matrix.mul_assoc, ih, Matrix.mul_smul,
      ← Matrix.mul_assoc, hj_comm, Matrix.smul_mul, smul_smul,
      mul_comm _ (if j = i then (1 : ℂ) else -1), Matrix.mul_assoc]
private lemma pinChirality_conj_majoranaVec (m : ℕ) (v : Euc (2 * m)) : pinChirality m * majoranaVec
    m v * (pinChirality m)ᴴ = -majoranaVec m v := by
  have hmat (i : Fin (2 * m)) : pinChirality m * majoranaMat m i * (pinChirality m)ᴴ = -majoranaMat
      m i := by
    have hi_lt := i.isLt
    have hsign : ((List.finRange (2 * m)).map fun j : Fin (2 * m) ↦ if j = i then (1 : ℂ) else
        -1).prod = -1 := by
      rw [← Fin.prod_univ_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        (Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]).trans
          (Finset.prod_const (-1 : ℂ)),
        show (Finset.univ.erase i).card = 2 * (m - 1) + 1 by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega]
      simp only [↓reduceIte, one_mul, pow_add, pow_mul]; norm_num
    have hcomm : pinChirality m * majoranaMat m i = -(majoranaMat m i * pinChirality m) := by
      unfold pinChirality; rw [List.ofFn_eq_map, list_prod_majoranaMat_mul, hsign, neg_one_smul]
    rw [hcomm, neg_mul, Matrix.mul_assoc, unitary_mul_conjTranspose_self
      (pinChirality_mem_unitaryGroup m), Matrix.mul_one]
  rw [majoranaVec_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, hmat, smul_neg]
private noncomputable def pinReflUnit (m : ℕ) (u : Sphere (2 * m)) : MajM m := majoranaVec m u.1 *
  pinChirality m
private lemma householder_sphere_toEuclideanLin {n : ℕ} (u : Sphere n) (v : Euc n) : toEuclideanLin
    (householder u.1) v = v - (2 * ⟪u.1, v⟫_ℝ) • u.1 := by
  have horth : ⟪u.1, v - ⟪u.1, v⟫_ℝ • u.1⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_coe_sphere_self, mul_one, sub_self]
  conv_lhs => rw [show v = ⟪u.1, v⟫_ℝ • u.1 + (v - ⟪u.1, v⟫_ℝ • u.1) by abel]
  rw [map_add, map_smul, householder_toEuclideanLin_self,
    householder_toEuclideanLin_of_inner_eq_zero horth]; ext i; simp; ring
private lemma pinReflUnit_conj_majoranaVec (m : ℕ) (u : Sphere (2 * m)) (v : Euc (2 * m)) :
    pinReflUnit m u * majoranaVec m v * (pinReflUnit m u)ᴴ = majoranaVec m (toEuclideanLin
    (householder u.1) v) := by
  unfold pinReflUnit
  have hconj : (majoranaVec m u.1 * pinChirality m) * majoranaVec m v * (majoranaVec m u.1 *
      pinChirality m)ᴴ = -(majoranaVec m u.1 * majoranaVec m v * majoranaVec m u.1) := by
    rw [conjTranspose_mul, (majoranaVec_isHermitian m u.1).eq]
    refine (by simp only [Matrix.mul_assoc] : _ = majoranaVec m u.1 *
      (pinChirality m * majoranaVec m v * (pinChirality m)ᴴ) * majoranaVec m u.1).trans ?_
    rw [pinChirality_conj_majoranaVec, Matrix.mul_neg, Matrix.neg_mul]
  rw [hconj, householder_sphere_toEuclideanLin, majoranaVec_sub, majoranaVec_smul, eq_sub_of_add_eq
    (majoranaVec_anticomm m u.1 v), Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_assoc, majoranaVec_mul_self_of_mem_sphere, Matrix.mul_one, neg_sub]
/-- Measurable unitary `U_Q ∈ U(2^m)` for `Q ∈ O(2m)`. -/
noncomputable def majoranaBasisUnitary (m : ℕ) (Q : Matrix.orthogonalGroup (Fin (2 * m)) ℝ) : Matrix
  (Fin m → Bool) (Fin m → Bool) ℂ := (List.ofFn fun j : Fin (orthHouseholderLen Q).val ↦ pinReflUnit
  m (orthHouseholderVec Q ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp (orthHouseholderLen
  Q).isLt)⟩)).prod
/-- For every `Q ∈ O(2m)`, `majoranaBasisUnitary m Q` lies in `unitaryGroup`. -/
theorem majoranaBasisUnitary_mem_unitaryGroup (m : ℕ) (Q : Matrix.orthogonalGroup (Fin (2 * m)) ℝ) :
    majoranaBasisUnitary m Q ∈ unitaryGroup (Fin m → Bool) ℂ :=
  Submonoid.list_prod_mem _ fun _ hM ↦ by
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hM
    exact Submonoid.mul_mem _ (majoranaVec_mem_unitaryGroup m _) (pinChirality_mem_unitaryGroup m)
/-- `Q ↦ majoranaBasisUnitary m Q` is Borel measurable on `O(2m)`. -/
theorem measurable_majoranaBasisUnitary (m : ℕ) : Measurable (majoranaBasisUnitary m) := by
  have hrefl (j : Fin (2 * m)) : Measurable (fun Q : Orth (2 * m) ↦ pinReflUnit m
      (orthHouseholderVec Q j)) := by
    have hvec : Measurable (fun Q : Orth (2 * m) ↦ majoranaVec m (orthHouseholderVec Q j).1) := by
      refine Measurable.of_eval_matrix _ fun a b ↦ ?_
      simp only [majoranaVec_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.measurable_sum Finset.univ fun i _ ↦ (Complex.continuous_ofReal.measurable.comp
        (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
        (measurable_subtype_coe.comp (measurable_orthHouseholderVec j)))).mul measurable_const
    refine Measurable.of_eval_matrix _ fun a b ↦ ?_; simp only [pinReflUnit, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ (hvec.eval_matrix (i := a) (j := k)).mul
      measurable_const
  let F (c : Fin (2 * m + 1)) (Q : Orth (2 * m)) := (List.ofFn fun j : Fin c.val ↦ pinReflUnit m
    (orthHouseholderVec Q ⟨j.val, by omega⟩)).prod
  change Measurable (fun Q ↦ F (orthHouseholderLen Q) Q)
  exact measurable_dep_fin measurable_orthHouseholderLen fun c ↦ measurable_matrix_list_prod fun j ↦
    hrefl ⟨j.val, by omega⟩
private lemma list_pinReflUnit_conj_majoranaVec (m : ℕ) (L : List (Sphere (2 * m))) (v : Euc (2 *
    m)) : (L.map (pinReflUnit m)).prod * majoranaVec m v * ((L.map (pinReflUnit m)).prod)ᴴ =
    majoranaVec m (toEuclideanLin ((L.map fun u : Sphere (2 * m) ↦ householder u.val).prod) v) := by
  induction L with | nil => simp | cons u L ih =>
    simp only [List.map_cons, List.prod_cons, conjTranspose_mul]
    refine (by simp only [Matrix.mul_assoc] : _ = pinReflUnit m u * ((L.map (pinReflUnit m)).prod *
      majoranaVec m v * ((L.map (pinReflUnit m)).prod)ᴴ) * (pinReflUnit m u)ᴴ).trans ?_
    rw [ih, pinReflUnit_conj_majoranaVec]; congr 1; ext i; simp [toLpLin_apply, mulVec_mulVec]
/-- Conjugating `γ(v)` by `majoranaBasisUnitary m Q` rotates `v` by `Q`. -/
theorem majoranaBasisUnitary_conj_majoranaVec (m : ℕ) (Q : Matrix.orthogonalGroup (Fin (2 * m)) ℝ)
    (v : EuclideanSpace ℝ (Fin (2 * m))) : majoranaBasisUnitary m Q * majoranaVec m v *
    (majoranaBasisUnitary m Q)ᴴ = majoranaVec m (toEuclideanLin (Q : Matrix (Fin (2 * m)) (Fin (2 *
    m)) ℝ) v) := by
  let L : List (Sphere (2 * m)) := List.ofFn fun j : Fin (orthHouseholderLen Q).val ↦
    orthHouseholderVec Q ⟨j.val, by omega⟩
  have hU : majoranaBasisUnitary m Q = (L.map (pinReflUnit m)).prod := by
    dsimp only [majoranaBasisUnitary, L]; rw [List.map_ofFn]; rfl
  have hQ : Q.1 = (L.map fun u : Sphere (2 * m) ↦ householder u.val).prod := by
    dsimp only [L]; rw [List.map_ofFn]; exact orthHouseholder_prod_eq Q
  rw [hU, list_pinReflUnit_conj_majoranaVec, ← hQ]
/-- Basis-change identity: `U_Q γ_i U_Qᴴ = γ(Q e_i)`. -/
theorem majoranaBasisUnitary_conj_majoranaMat (m : ℕ) (Q : Matrix.orthogonalGroup (Fin (2 * m)) ℝ)
    (i : Fin (2 * m)) : majoranaBasisUnitary m Q * majoranaMat m i * (majoranaBasisUnitary m Q)ᴴ =
    majoranaVec m (toEuclideanLin (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (EuclideanSpace.single
    i 1)) := by rw [← majoranaVec_single_one, majoranaBasisUnitary_conj_majoranaVec]
/-- Inverse basis-change identity: `U_Qᴴ γ(Q e_i) U_Q = γ_i`. -/
theorem majoranaBasisUnitary_conjTranspose_conj_majoranaVec (m : ℕ) (Q : Matrix.orthogonalGroup (Fin
    (2 * m)) ℝ) (i : Fin (2 * m)) : (majoranaBasisUnitary m Q)ᴴ * majoranaVec m (toEuclideanLin (Q :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (EuclideanSpace.single i 1)) * majoranaBasisUnitary m Q =
    majoranaMat m i := by
  let U := majoranaBasisUnitary m Q
  have hUHU := unitary_conjTranspose_mul_self (majoranaBasisUnitary_mem_unitaryGroup m Q)
  rw [← majoranaBasisUnitary_conj_majoranaMat]
  exact (by simp only [U, Matrix.mul_assoc] : _ = (Uᴴ * U) * majoranaMat m i * (Uᴴ * U)).trans
    (by rw [hUHU, Matrix.one_mul, Matrix.mul_one])

/-! ### 3. Compact Group `PinGroup n`, Double Cover, `spinRep`, and `pinRotAut` -/
/-- Standard positive-definite Euclidean quadratic form `∑_i v_i^2` on `Fin n → ℝ`. -/
noncomputable def pinQuadForm (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (1 : Fin n → ℝ)
private lemma pinQuadForm_eq_dotProduct (n : ℕ) (v : Fin n → ℝ) : pinQuadForm n v = v ⬝ᵥ v := by
  simp [pinQuadForm, QuadraticMap.weightedSumSquares_apply, dotProduct]
private lemma pinQuadForm_ofLp_eq_norm_sq (n : ℕ) (x : Euc n) : pinQuadForm n x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, pinQuadForm_eq_dotProduct, dotProduct]; simp [sq]
private lemma pinQuadForm_posDef (n : ℕ) : (pinQuadForm n).PosDef := fun v hv ↦ by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv; rw [pinQuadForm_eq_dotProduct, dotProduct]
  exact lt_of_lt_of_le (mul_self_pos.mpr hi) (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j))
    (Finset.mem_univ i))
private lemma pinQuadForm_nondegenerate (n : ℕ) : (pinQuadForm n).Nondegenerate :=
  QuadraticMap.nondegenerate_weightedSumSquares fun _ ↦ isUnit_one.isRegular
private lemma pinQuadForm_ne_zero {n : ℕ} (hn : 1 ≤ n) : pinQuadForm n ≠ 0 := fun h0 ↦ by
  let e₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ (1 : ℝ)
  have hv : e₀ ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e₀] using congrFun h ⟨0, hn⟩)
  have hpos := pinQuadForm_posDef n e₀ hv; rw [h0] at hpos; simp at hpos
private lemma pinQuadForm_polar (n : ℕ) (u v : Fin n → ℝ) : QuadraticMap.polar (pinQuadForm n) u v =
    2 * (u ⬝ᵥ v) := by
  simp only [QuadraticMap.polar, pinQuadForm_eq_dotProduct, dotProduct, Pi.add_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma isSquare_or_neg_real (a : ℝ) : IsSquare a ∨ IsSquare (-a) := (le_total 0 a).elim (fun
  h ↦ Or.inl ⟨Real.sqrt a, (Real.mul_self_sqrt h).symm⟩) (fun h ↦ Or.inr ⟨Real.sqrt (-a),
  (Real.mul_self_sqrt (neg_nonneg.mpr h)).symm⟩)
/-- The Pin group `Pin(n)`, realized as `cliffordFullCover (pinQuadForm n)`. -/
def PinGroup (n : ℕ) : Type := cliffordFullCover (pinQuadForm n)
noncomputable instance (n : ℕ) : Group (PinGroup n) :=
  inferInstanceAs (Group (cliffordFullCover (pinQuadForm n)))
noncomputable instance (n : ℕ) : TopologicalSpace (PinGroup n) :=
  inferInstanceAs (TopologicalSpace (cliffordFullCover (pinQuadForm n)))
instance (n : ℕ) : IsTopologicalGroup (PinGroup n) :=
  inferInstanceAs (IsTopologicalGroup (cliffordFullCover (pinQuadForm n)))
instance (n : ℕ) : T2Space (PinGroup n) :=
  inferInstanceAs (T2Space (cliffordFullCover (pinQuadForm n)))
/-- Multiplicative isomorphism `PinGroup n ≃* cliffordFullCover (pinQuadForm n)`. -/
noncomputable def pinGroupEquivFullCover (n : ℕ) : PinGroup n ≃* cliffordFullCover (pinQuadForm n)
  := MulEquiv.refl _
private noncomputable def pinVal {n : ℕ} (g : PinGroup n) : CliffordAlgebra (pinQuadForm n) :=
  g.1.1.1
private lemma pinVal_one (n : ℕ) : pinVal (1 : PinGroup n) = 1 := rfl
private lemma pinVal_mul {n : ℕ} (g h : PinGroup n) : pinVal (g * h) = pinVal g * pinVal h := rfl
private lemma pinGroup_ext {n : ℕ} {g h : PinGroup n} (heq : pinVal g = pinVal h) : g = h :=
  Subtype.ext (Subtype.ext (Units.ext heq))
instance (n : ℕ) : SecondCountableTopology (PinGroup n) := by
  let A := CliffordAlgebra (pinQuadForm n); let eA := TauCeti.ModuleTopology.equivFunHomeomorph
    (CliffordAlgebra.basis (pinQuadForm n) (Pi.basisFun ℝ (Fin n)))
  let eProd : A × Aᵐᵒᵖ ≃ₜ (Finset (Fin n) → ℝ) × (Finset (Fin n) → ℝ) := eA.prodCongr
    (MulOpposite.opHomeomorph.symm.trans eA); have hsub : Topology.IsInducing (Subtype.val :
    PinGroup n → lipschitzGroup (pinQuadForm n)) := Topology.IsInducing.subtypeVal
  exact (eProd.isInducing.comp ((Units.isEmbedding_embedProduct (M := A)).isInducing.comp
    (Topology.IsInducing.subtypeVal.comp hsub))).secondCountableTopology
noncomputable instance (n : ℕ) : MeasurableSpace (PinGroup n) := borel (PinGroup n)
instance (n : ℕ) : BorelSpace (PinGroup n) := ⟨rfl⟩
private lemma subsingleton_pinGroup_zero : Subsingleton (PinGroup 0) :=
  let hbot := lipschitzGroup_eq_bot (Q := pinQuadForm 0); ⟨fun a b ↦ Subtype.ext (Subtype.ext
    ((Subgroup.mem_bot.mp (hbot ▸ a.1.2)).trans (Subgroup.mem_bot.mp (hbot ▸ b.1.2)).symm))⟩
/-- Central sign element `-1 ∈ Pin(n)` for `n ≥ 1` (and `1` in the trivial `n = 0` group). -/
noncomputable def pinNegOne (n : ℕ) : PinGroup n := if hn : 1 ≤ n then (pinGroupEquivFullCover
  n).symm (spinToCliffordFullCover (pinQuadForm n) (CliffordAlgebra.spinGroup.negOne (pinQuadForm n)
  (pinQuadForm_ne_zero hn))) else 1
private lemma pinVal_pinNegOne {n : ℕ} (hn : 1 ≤ n) : pinVal (pinNegOne n) = -1 := by
  rw [show pinNegOne n = (pinGroupEquivFullCover n).symm (spinToCliffordFullCover (pinQuadForm n)
    (CliffordAlgebra.spinGroup.negOne (pinQuadForm n) (pinQuadForm_ne_zero hn))) from
    dite_eq_left_of_eq_true (eq_true hn)]; change (((spinToCliffordFullCover (pinQuadForm n)
    (CliffordAlgebra.spinGroup.negOne (pinQuadForm n) (pinQuadForm_ne_zero hn)) : lipschitzGroup
    (pinQuadForm n)) : (CliffordAlgebra (pinQuadForm n))ˣ) : CliffordAlgebra (pinQuadForm n)) = -1
  simp [spinToLipschitz_apply]
/-- The central sign element `pinNegOne n` is an involution: `(-1)^2 = 1`. -/
@[simp, grind =] theorem pinNegOne_mul_self (n : ℕ) : pinNegOne n * pinNegOne n = 1 := if hn : 1 ≤ n
  then pinGroup_ext (by simp [pinVal_mul, pinVal_pinNegOne hn, pinVal_one]) else by simp [pinNegOne,
  hn]
/-- The sign element `pinNegOne n` commutes with every element of `PinGroup n`. -/
theorem pinNegOne_comm {n : ℕ} (g : PinGroup n) : g * pinNegOne n = pinNegOne n * g := if hn : 1 ≤ n
  then pinGroup_ext (by simp [pinVal_mul, pinVal_pinNegOne hn]) else by simp [pinNegOne, hn]
/-- Unit-sphere Clifford generator `c(x) = ι(x) ∈ Pin(n)` associated with `x ∈ S^{n-1}`. -/
noncomputable def pinGen {n : ℕ} (x : Sphere n) : PinGroup n :=
  let v : Fin n → ℝ := x.val.ofLp
  have hsq : CliffordAlgebra.ι (pinQuadForm n) v * CliffordAlgebra.ι (pinQuadForm n) v = 1 := by
    rw [ι_sq_scalar, pinQuadForm_ofLp_eq_norm_sq, norm_coe_sphere, one_pow, map_one]
  let u : (CliffordAlgebra (pinQuadForm n))ˣ := ⟨CliffordAlgebra.ι (pinQuadForm n) v,
    CliffordAlgebra.ι (pinQuadForm n) v, hsq, hsq⟩
  have hu_lip : u ∈ lipschitzGroup (pinQuadForm n) := Subgroup.subset_closure ⟨v, rfl⟩
  have hu_norm : cliffordNorm (pinQuadForm n) ⟨u, hu_lip⟩ = 1 := Units.ext <| algebraMap_injective
    (pinQuadForm n) <| by rw [← reverse_mul_self_eq_algebraMap_cliffordNorm]; simpa [u, reverse_ι,
      Units.val_one] using hsq
  ⟨⟨u, hu_lip⟩, (mem_cliffordFullCover_iff _ _).mpr (Or.inl hu_norm)⟩
private lemma pinVal_pinGen {n : ℕ} (x : Sphere n) : pinVal (pinGen x) = CliffordAlgebra.ι
  (pinQuadForm n) x.val.ofLp := rfl
/-- Every unit-sphere generator `pinGen x` squares to `1` in `PinGroup n`. -/
@[simp, grind =] theorem pinGen_mul_self {n : ℕ} (x : Sphere n) : pinGen x * pinGen x = 1 :=
  pinGroup_ext <| by rw [pinVal_mul, pinVal_pinGen, ι_sq_scalar, pinQuadForm_ofLp_eq_norm_sq,
    norm_coe_sphere, one_pow, map_one, pinVal_one]
/-- The generator map `pinGen : Sphere n → PinGroup n` is continuous. -/
theorem continuous_pinGen {n : ℕ} : Continuous (@pinGen n) := by
  let A := CliffordAlgebra (pinQuadForm n)
  have hι : Continuous (fun x : Sphere n ↦ CliffordAlgebra.ι (pinQuadForm n) x.val.ofLp) :=
    (continuous_ι _).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  rw [(Units.isEmbedding_embedProduct (M := A)).isInducing.continuous_iff]
  exact hι.prodMk (MulOpposite.continuous_op.comp hι)
private lemma cliffordNorm_eq_one_of_pinGroup {n : ℕ} (g : PinGroup n) : cliffordNorm (pinQuadForm
    n) g.1 = 1 := by
  let Q := pinQuadForm n; obtain ⟨l, hl_unit, hl_eq⟩ := mem_lipschitzGroup_iff_exists_list.mp g.1.2
  have hpos : 0 < (l.map Q).prod := List.prod_pos fun r hr ↦ by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr; refine pinQuadForm_posDef n v fun h0 ↦ ?_
    have hu := hl_unit v ‹_›; rw [h0, map_zero] at hu; exact not_isUnit_zero hu
  have hval : (cliffordNorm Q g.1 : ℝ) = (l.map Q).prod := algebraMap_injective Q <| by
    rw [← reverse_mul_self_eq_algebraMap_cliffordNorm, hl_eq, reverse_prod_map_ι_mul_prod_map_ι]
  rcases (mem_cliffordFullCover_iff Q g.1).mp g.2 with h1 | hneg1
  · exact h1
  · exfalso; linarith [show (cliffordNorm Q g.1 : ℝ) = -1 by simpa using congrArg Units.val hneg1]
instance (n : ℕ) : CompactSpace (PinGroup n) := by
  by_cases hn : 1 ≤ n
  · let Q := pinQuadForm n
    have : CompactSpace (spinGroup Q) := isCompact_iff_compactSpace.mp
      ((isCompact_spinGroup_iff_posDef_or_negDef Q (pinQuadForm_nondegenerate n)).mpr
        (Or.inl (pinQuadForm_posDef n)))
    have hcont : Continuous (spinToCliffordFullCover Q) :=
      Topology.IsInducing.subtypeVal.continuous_iff.mpr
        (((TauCeti.CliffordAlgebra.continuous_pinToLipschitz Q).comp
          (TauCeti.CliffordAlgebra.continuous_spinToPin Q)).congr fun x ↦ by
            simp [spinToLipschitz_apply])
    let K₀ : Set (PinGroup n) := Set.range (spinToCliffordFullCover Q)
    let g₀ : PinGroup n := pinGen ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp⟩
    have hK₀ : IsCompact K₀ := isCompact_range hcont
    have hmem_K₀ (h : PinGroup n) (heven : pinVal h ∈ evenOdd Q 0) : h ∈ K₀ :=
      ⟨⟨pinVal h, (mem_spinGroup_iff_mem_even_and_cliffordNorm_eq_one h.1).mpr
        ⟨heven, cliffordNorm_eq_one_of_pinGroup h⟩⟩,
        pinGroup_ext (by simp [pinVal, spinToLipschitz_apply])⟩
    have huniv : (Set.univ : Set (PinGroup n)) = K₀ ∪ (g₀ * ·) '' K₀ := by
      ext g; simp only [Set.mem_univ, Set.mem_union, true_iff]
      obtain ⟨p, hp⟩ := lipschitzGroup.exists_mem_evenOdd g.1.2; fin_cases p
      · exact Or.inl (hmem_K₀ g hp)
      · exact Or.inr ⟨g₀ * g, hmem_K₀ (g₀ * g) (SetLike.GradedMul.mul_mem (ι_mem_evenOdd_one Q _)
          hp), by dsimp only; rw [← mul_assoc, pinGen_mul_self, one_mul]⟩
    exact isCompact_univ_iff.mp (huniv ▸ hK₀.union (hK₀.image (continuous_const.mul continuous_id)))
  · obtain rfl : n = 0 := by omega
    have := subsingleton_pinGroup_zero; infer_instance
private noncomputable def pinQuadFormIsomMat (n : ℕ) : (pinQuadForm n).IsometryEquiv
      (toQuadraticForm' (1 : Matrix (Fin n) (Fin n) ℝ)) := { LinearEquiv.refl ℝ (Fin n → ℝ) with
    map_app' := fun v ↦ by simp [TauCeti.toQuadraticForm'_one_apply, pinQuadForm_eq_dotProduct] }
private lemma two_smulRegular_real : IsSMulRegular ℝ (2 : ℝ) := smul_right_injective ℝ two_ne_zero
/-- Continuous surjective double cover `Pin(n) →* Orth n`. -/
noncomputable def pinToOrthogonalMatrix (n : ℕ) : PinGroup n →* Matrix.orthogonalGroup (Fin n) ℝ :=
  ((TauCeti.orthogonalGroupContinuousMulEquivMatrix two_smulRegular_real (pinQuadFormIsomMat
  n)).toMonoidHom.comp (cliffordFullCoverToOrthogonal (pinQuadForm n))).comp (pinGroupEquivFullCover
  n).toMonoidHom
/-- The covering homomorphism `pinToOrthogonalMatrix n` is continuous. -/
theorem continuous_pinToOrthogonalMatrix (n : ℕ) : Continuous (pinToOrthogonalMatrix n) :=
  (TauCeti.orthogonalGroupContinuousMulEquivMatrix _ _).continuous.comp
  (((continuous_lipschitzToOrthogonal (pinQuadForm n)).comp (continuous_subtype_val : Continuous
  (Subtype.val : PinGroup n → _))).congr fun g ↦ (cliffordFullCoverToOrthogonal_apply (pinQuadForm
  n) (pinGroupEquivFullCover n g)).symm)
/-- The covering homomorphism `pinToOrthogonalMatrix n` is surjective onto `O(n)`. -/
theorem pinToOrthogonalMatrix_surjective (n : ℕ) : Function.Surjective (pinToOrthogonalMatrix n) :=
  ((TauCeti.orthogonalGroupContinuousMulEquivMatrix _ _).surjective.comp
  (cliffordFullCoverToOrthogonal_surjective (pinQuadForm_nondegenerate n)
  isSquare_or_neg_real)).comp (pinGroupEquivFullCover n).surjective
/-- Each generator `pinGen x` projects to the Householder reflection `householder x`. -/
theorem pinToOrthogonalMatrix_pinGen {n : ℕ} (x : Sphere n) : (pinToOrthogonalMatrix n (pinGen x) :
    Matrix (Fin n) (Fin n) ℝ) = householder (x : EuclideanSpace ℝ (Fin n)) := by
  let Q := pinQuadForm n; let v : Fin n → ℝ := x.val.ofLp
  have hv_sq : CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q v = 1 := by
    rw [ι_sq_scalar, pinQuadForm_ofLp_eq_norm_sq, norm_coe_sphere, one_pow, map_one]
  have hact (w : Fin n → ℝ) : (pinToOrthogonalMatrix n (pinGen x)).1 *ᵥ w =
      householder x.1 *ᵥ w := by
    have hlhs : (pinToOrthogonalMatrix n (pinGen x)).1 *ᵥ w =
        lipschitzVectorAction Q (pinGroupEquivFullCover n (pinGen x)).1 w := by
      have hm : (pinToOrthogonalMatrix n (pinGen x)).1 = LinearMap.toMatrix' ((pinQuadFormIsomMat
          n).orthogonalGroupCongr (cliffordFullCoverToOrthogonal Q
          (pinGroupEquivFullCover n (pinGen x))) : Module.End ℝ (Fin n → ℝ)) :=
        TauCeti.coe_orthogonalGroupContinuousMulEquivMatrix_apply
          two_smulRegular_real (pinQuadFormIsomMat n) _
      rw [hm, LinearMap.toMatrix'_mulVec]
      change ((pinQuadFormIsomMat n).orthogonalGroupCongr
        (cliffordFullCoverToOrthogonal Q (pinGroupEquivFullCover n (pinGen x))) :
        (Fin n → ℝ) → (Fin n → ℝ)) w = _
      rw [QuadraticMap.IsometryEquiv.coe_orthogonalGroupCongr_apply,
        cliffordFullCoverToOrthogonal_apply, coe_lipschitzToOrthogonal_apply]; rfl
    have hι : CliffordAlgebra.ι Q (lipschitzVectorAction Q (pinGroupEquivFullCover n (pinGen x)).1
        w) = CliffordAlgebra.ι Q (w - (2 * (v ⬝ᵥ w)) • v) := by
      rw [ι_lipschitzVectorAction_apply]
      change involute (CliffordAlgebra.ι Q v) * CliffordAlgebra.ι Q w * CliffordAlgebra.ι Q v = _
      have hanti := ι_mul_ι_add_swap (Q := Q) v w; rw [pinQuadForm_polar] at hanti
      rw [involute_ι, neg_mul, eq_sub_of_add_eq hanti, neg_sub, sub_mul, mul_assoc, hv_sq, mul_one,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_sub, map_smul]
    have hrhs : householder x.1 *ᵥ w = w - (2 * (v ⬝ᵥ w)) • v := by
      have heucl := congrArg WithLp.ofLp (householder_sphere_toEuclideanLin x (WithLp.toLp 2 w))
      have hin : ⟪x.1, (WithLp.toLp 2 w : Euc n)⟫_ℝ = v ⬝ᵥ w := by
        simp [PiLp.inner_apply, dotProduct, v, mul_comm]
      simpa [toLpLin_apply, hin, v] using heucl
    rw [hlhs, hrhs, ι_injective Q hι]
  ext i j; simpa [mulVec_single_one] using congrFun (hact (Pi.single j (1 : ℝ))) i
/-- For `1 ≤ n`, the kernel of the double cover `pinToOrthogonalMatrix n` is `{1, pinNegOne n}`. -/
theorem mem_ker_pinToOrthogonalMatrix_iff {n : ℕ} (hn : 1 ≤ n) (g : PinGroup n) : g ∈
    (pinToOrthogonalMatrix n).ker ↔ g = 1 ∨ g = pinNegOne n := by
  have : Nontrivial (Fin n → ℝ) := ⟨0, Pi.single ⟨0, hn⟩ (1 : ℝ), fun h ↦ (zero_ne_one : (0 : ℝ) ≠
    1) (by simpa using congrFun h ⟨0, hn⟩)⟩
  have hnsq : ¬ IsSquare (-1 : ℝ) := by rintro ⟨r, hr⟩; nlinarith
  rw [MonoidHom.mem_ker, pinToOrthogonalMatrix, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff, ←
    MonoidHom.mem_ker, mem_ker_cliffordFullCoverToOrthogonal_iff (pinQuadForm_nondegenerate n) hnsq]
  simp [pinNegOne, hn, MulEquiv.eq_symm_apply]
/-- `pinNegOne n` projects to `1` in `Orth n`. -/
@[simp, grind =] theorem pinToOrthogonalMatrix_pinNegOne (n : ℕ) : pinToOrthogonalMatrix n
  (pinNegOne n) = 1 := if hn : 1 ≤ n then MonoidHom.mem_ker.mp ((mem_ker_pinToOrthogonalMatrix_iff
  hn _).mpr (Or.inr rfl)) else by simp [pinNegOne, hn]
/-- Number of generator factors `0 ≤ k(g) ≤ n` in the decomposition of `g : PinGroup n`. -/
noncomputable def pinLen {n : ℕ} (g : PinGroup n) : Fin (n + 1) := orthHouseholderLen
  (pinToOrthogonalMatrix n g)
/-- The `j`-th unit-sphere generator direction in the decomposition of `g : PinGroup n`. -/
noncomputable def pinVec {n : ℕ} (g : PinGroup n) (j : Fin n) : Sphere n := orthHouseholderVec
  (pinToOrthogonalMatrix n g) j
private noncomputable def pinUnsignedProd {n : ℕ} (g : PinGroup n) : PinGroup n := (List.ofFn fun j
  : Fin (pinLen g).val ↦ pinGen (pinVec g ⟨j.val, by omega⟩)).prod
/-- Sign `s(g) ∈ {1, -1}` in the decomposition of `g`. -/
noncomputable def pinSign {n : ℕ} (g : PinGroup n) : ℝ := @ite ℝ (g = (List.ofFn fun j : Fin (pinLen
  g).val ↦ pinGen (pinVec g ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp (pinLen
  g).isLt)⟩)).prod) (Classical.propDecidable _) 1 (-1)
private lemma pinSign_eq_ite {n : ℕ} (g : PinGroup n) : pinSign g = @ite ℝ (g = pinUnsignedProd g)
  (Classical.propDecidable _) 1 (-1) := rfl
/-- Measurability of the decomposition length `pinLen` on `PinGroup n`. -/
theorem measurable_pinLen {n : ℕ} : Measurable (@pinLen n) := measurable_orthHouseholderLen.comp
  (continuous_pinToOrthogonalMatrix n).measurable
/-- Measurability of each generator direction `g ↦ pinVec g j` on `PinGroup n`. -/
theorem measurable_pinVec {n : ℕ} (j : Fin n) : Measurable (fun g : PinGroup n ↦ pinVec g j) :=
  (measurable_orthHouseholderVec j).comp (continuous_pinToOrthogonalMatrix n).measurable
private lemma measurable_pinUnsignedProd {n : ℕ} : Measurable (@pinUnsignedProd n) := by
  let F (c : Fin (n + 1)) (g : PinGroup n) : PinGroup n := (List.ofFn fun j : Fin c.val ↦ pinGen
    (pinVec g ⟨j.val, by omega⟩)).prod
  change Measurable (fun g ↦ F (pinLen g) g)
  exact measurable_dep_fin measurable_pinLen fun c ↦ measurable_list_prod fun j ↦
    continuous_pinGen.measurable.comp (measurable_pinVec ⟨j.val, by omega⟩)
/-- Measurability of the decomposition sign `pinSign` on `PinGroup n`. -/
theorem measurable_pinSign {n : ℕ} : Measurable (@pinSign n) := by
  have : DecidablePred (fun g : PinGroup n ↦ g = pinUnsignedProd g) :=
    fun _ ↦ Classical.propDecidable _
  exact Measurable.ite (isClosed_diagonal.measurableSet.preimage
    (measurable_id.prodMk measurable_pinUnsignedProd)) measurable_const measurable_const
/-- The decomposition sign `pinSign g` takes values in `{1, -1}`. -/
theorem pinSign_eq_one_or_neg_one {n : ℕ} (g : PinGroup n) : pinSign g = 1 ∨ pinSign g = -1 := by
  rw [pinSign_eq_ite]; split_ifs <;> simp
/-- Measurable decomposition identity for `g : PinGroup n`. -/
theorem pinDecomp_eq {n : ℕ} (g : PinGroup n) : g = (if pinSign g = 1 then 1 else pinNegOne n) *
    (List.ofFn fun j : Fin (pinLen g).val ↦ pinGen (pinVec g ⟨j.val, Nat.lt_of_lt_of_le j.isLt
    (Nat.lt_succ_iff.mp (pinLen g).isLt)⟩)).prod := by
  change g = (if pinSign g = 1 then 1 else pinNegOne n) * pinUnsignedProd g
  by_cases hg : g = pinUnsignedProd g
  · have hs : pinSign g = 1 := by rw [pinSign_eq_ite]; split_ifs; rfl
    rw [hs]; split_ifs with h1; · rw [one_mul]; exact hg
    exact (h1 rfl).elim
  · have hn : 1 ≤ n := by
      by_contra h0; obtain rfl : n = 0 := by omega
      have := subsingleton_pinGroup_zero; exact hg (Subsingleton.elim _ _)
    have himg : pinToOrthogonalMatrix n (pinUnsignedProd g) = pinToOrthogonalMatrix n g := by
      apply Subtype.ext
      have hcoe (L : List (PinGroup n)) : (pinToOrthogonalMatrix n L.prod).1 =
          (L.map fun z ↦ (pinToOrthogonalMatrix n z).1).prod := by
        induction L with | nil => simp | cons a L ih => simp [map_mul, ih]
      dsimp only [pinUnsignedProd]; rw [hcoe, List.map_ofFn]
      simpa only [Function.comp_def, pinToOrthogonalMatrix_pinGen, pinLen, pinVec] using
        (orthHouseholder_prod_eq (pinToOrthogonalMatrix n g)).symm
    have hker : g * (pinUnsignedProd g)⁻¹ ∈ (pinToOrthogonalMatrix n).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, himg, mul_inv_cancel]
    rcases (mem_ker_pinToOrthogonalMatrix_iff hn _).mp hker with h1 | hneg1
    · exact (hg (mul_inv_eq_one.mp h1)).elim
    · have hs : pinSign g = -1 := by rw [pinSign_eq_ite]; split_ifs; rfl
      rw [hs]; split_ifs with hs1; · linarith
      rw [← hneg1, inv_mul_cancel_right]
private noncomputable def pinSpinAlgHom (m : ℕ) : CliffordAlgebra (pinQuadForm (2 * m)) →ₐ[ℝ]
    MajM m :=
  CliffordAlgebra.lift (pinQuadForm (2 * m))
    ⟨{ toFun := fun v ↦ majoranaVec m (WithLp.toLp 2 v)
       map_add' := fun u v ↦ by
         simp only [majoranaVec_def, Pi.add_apply, Complex.ofReal_add, add_smul,
           Finset.sum_add_distrib]
       map_smul' := fun r v ↦ by
         change majoranaVec m (r • WithLp.toLp 2 v) = r • majoranaVec m (WithLp.toLp 2 v)
         rw [majoranaVec_smul, Complex.coe_smul] },
     fun v ↦ by
       rw [LinearMap.coe_mk, AddHom.coe_mk, majoranaVec_mul_self, ← pinQuadForm_ofLp_eq_norm_sq,
         Algebra.algebraMap_eq_smul_one, Complex.coe_smul]⟩
/-- The spin representation `Γ : Pin(2m) →* M_{2^m}(ℂ)` lifting `c(x) ↦ γ(x)`. -/
noncomputable def spinRep (m : ℕ) : PinGroup (2 * m) →* Matrix (Fin m → Bool) (Fin m → Bool) ℂ where
  toFun g := pinSpinAlgHom m (pinVal g)
  map_one' := by rw [pinVal_one, map_one]
  map_mul' g h := by rw [pinVal_mul, map_mul]
/-- The spin representation `spinRep m` is continuous on `PinGroup (2 * m)`. -/
theorem continuous_spinRep (m : ℕ) : Continuous (spinRep m) :=
  (IsModuleTopology.continuous_of_linearMap (pinSpinAlgHom m).toLinearMap).comp
  (Units.continuous_val.comp (continuous_subtype_val.comp (continuous_subtype_val : Continuous
  (Subtype.val : PinGroup (2 * m) → _))))
/-- On unit-sphere generators, `spinRep m (pinGen x) = majoranaVec m x`. -/
@[simp, grind =] theorem spinRep_pinGen {m : ℕ} (x : Sphere (2 * m)) : spinRep m (pinGen x) =
    majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))) := by
  change pinSpinAlgHom m (pinVal (pinGen x)) = _; rw [pinVal_pinGen]; simp [pinSpinAlgHom]
/-- For `1 ≤ m`, `spinRep m` maps the nontrivial kernel element `pinNegOne (2 * m)` to `-1`. -/
@[simp, grind =]
theorem spinRep_pinNegOne {m : ℕ} (hm : 1 ≤ m) : spinRep m (pinNegOne (2 * m)) = -1 := by
  change pinSpinAlgHom m (pinVal (pinNegOne (2 * m))) = -1
  rw [pinVal_pinNegOne (by omega), map_neg, map_one]
/-- Projective sign equivariance (`self-testing.tex:596`): `Γ(-g) = -Γ(g)` for `1 ≤ m`. -/
theorem spinRep_pinNegOne_mul {m : ℕ} (hm : 1 ≤ m) (g : PinGroup (2 * m)) : spinRep m (pinNegOne (2
    * m) * g) = -spinRep m g := by rw [map_mul, spinRep_pinNegOne hm, neg_one_mul]
/-- Decomposition of `spinRep m g` into `pinSign g` times the product of Majorana generators. -/
theorem spinRep_eq_pinSign_smul_prod {m : ℕ} (g : PinGroup (2 * m)) : spinRep m g = (pinSign g : ℂ)
    • (List.ofFn fun j : Fin (pinLen g).val ↦ majoranaVec m (pinVec g ⟨j.val, Nat.lt_of_lt_of_le
    j.isLt (Nat.lt_succ_iff.mp (pinLen g).isLt)⟩ : EuclideanSpace ℝ (Fin (2 * m)))).prod := by
  conv_lhs => rw [pinDecomp_eq g]
  rw [map_mul, map_list_prod, List.map_ofFn, show (List.ofFn ((spinRep m) ∘ fun j :
    Fin (pinLen g).val ↦ pinGen (pinVec g ⟨j.val, by omega⟩))).prod = (List.ofFn fun j :
    Fin (pinLen g).val ↦ majoranaVec m (pinVec g ⟨j.val, by omega⟩).1).prod by
    simp [Function.comp_def]]
  rcases pinSign_eq_one_or_neg_one g with hs | hs
  · simp [hs]
  · by_cases hm : 1 ≤ m
    · split_ifs with hs1; · linarith
      rw [spinRep_pinNegOne hm, hs, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul,
        neg_one_mul]
    · obtain rfl : m = 0 := by omega
      have := subsingleton_pinGroup_zero; have h1 : g = pinUnsignedProd g := Subsingleton.elim _ _
      rw [pinSign_eq_ite] at hs; split_ifs at hs; norm_num at hs
/-- Every value `spinRep m g` lies in `unitaryGroup (Fin m → Bool) ℂ`. -/
theorem spinRep_mem_unitaryGroup (m : ℕ) (g : PinGroup (2 * m)) : spinRep m g ∈ unitaryGroup (Fin m
    → Bool) ℂ := by
  rw [spinRep_eq_pinSign_smul_prod]
  have hprod : (List.ofFn fun j : Fin (pinLen g).val ↦ majoranaVec m (pinVec g ⟨j.val, by
      omega⟩).1).prod ∈ unitaryGroup (Fin m → Bool) ℂ :=
    Submonoid.list_prod_mem _ fun _ hM ↦ by
      obtain ⟨_, hj⟩ := List.mem_ofFn.mp hM; exact hj ▸ majoranaVec_mem_unitaryGroup m _
  rcases pinSign_eq_one_or_neg_one g with hs | hs
  · simpa [hs] using hprod
  · rw [hs, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, mem_unitaryGroup_iff',
      star_eq_conjTranspose, conjTranspose_neg, neg_mul_neg, unitary_conjTranspose_mul_self hprod]
/-- The spin representation `spinRep m` of `PinGroup (2 * m)` is irreducible on `ℂ^{2^m}`. -/
theorem spinRep_isIrreducible (m : ℕ) : (matrixRepresentation (spinRep m)).IsIrreducible := by
  let z₀ : Fin m → Bool := fun _ ↦ false
  have : Nontrivial (QubitSpace m) := ⟨EuclideanSpace.single z₀ (1 : ℂ), 0, fun h ↦ (one_ne_zero :
    (1 : ℂ) ≠ 0) (by simpa [z₀] using congrFun (congrArg WithLp.ofLp h) z₀)⟩
  refine ⟨fun W ↦ or_iff_not_imp_left.mpr fun hW_ne ↦ ?_⟩
  have hinv (i : Fin (2 * m)) (v : QubitSpace m) (hv : v ∈ W.toSubmodule) : toEuclideanLin
      (majoranaMat m i) v ∈ W.toSubmodule := by
    have hact := W.apply_mem_toSubmodule (pinGen ⟨EuclideanSpace.single i (1 : ℝ), by simp⟩) hv
    change toEuclideanLin (spinRep m (pinGen _)) v ∈ W.toSubmodule at hact
    rwa [spinRep_pinGen, majoranaVec_single_one] at hact
  have hmat (i : Fin (2 * m)) (x y : Fin m → Bool) : majoranaMat m i x y = (let k : Fin m :=
    ⟨i.val / 2, by omega⟩; if i.val % 2 = 0 then if x = bitFlip k y then (jwPrefixSign k y : ℂ) else
    0 else if x = bitFlip k y then -(Complex.I * (jwPrefixSign k y : ℂ) * (bitSpin (y k) : ℂ)) else
    0) := rfl
  have happly (i : Fin (2 * m)) (v : QubitSpace m) (z : Fin m → Bool) : (toEuclideanLin (majoranaMat
      m i) v).ofLp z = (let k : Fin m := ⟨i.val / 2, by omega⟩; if i.val % 2 = 0 then (jwPrefixSign
      k z : ℂ) else Complex.I * (jwPrefixSign k z : ℂ) * (bitSpin (z k) : ℂ)) * v.ofLp (bitFlip
      ⟨i.val / 2, by omega⟩ z) := by
    let k : Fin m := ⟨i.val / 2, by omega⟩
    simp only [toLpLin_apply, mulVec, dotProduct]; rw [Finset.sum_eq_single (bitFlip k z)]
    · rw [hmat]; split_ifs with hp <;> simp [k, bitFlip_bitFlip, jwPrefixSign_bitFlip_of_le le_rfl,
        bitFlip_same, bitSpin_not]
    · intro y _ hy
      have hne : z ≠ bitFlip k y := fun h ↦ hy (by simpa using congrArg (bitFlip k) h.symm)
      rw [hmat]; simp [k, hne]
    · intro hy; exact (hy (Finset.mem_univ _)).elim
  have hproj_step (k : Fin m) (b : Bool) (v : QubitSpace m) (hv : v ∈ W.toSubmodule) : (WithLp.toLp
      2 fun z : Fin m → Bool ↦ if z k = b then v.ofLp z else 0) ∈ W.toSubmodule := by
    have hZ := W.toSubmodule.smul_mem Complex.I (hinv ⟨2 * k.val, by omega⟩ _ (hinv ⟨2 * k.val + 1,
      by omega⟩ v hv))
    have hmem := W.toSubmodule.smul_mem (2 : ℂ)⁻¹ (W.toSubmodule.add_mem hv (W.toSubmodule.smul_mem
      (bitSpin b : ℂ) hZ))
    have hk0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin m) = k := by ext; simp
    have hk1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin m) = k := by ext; simp; omega
    have hp0 : (2 * k.val) % 2 = 0 := (by simp); have hp1 : (2 * k.val + 1) % 2 = 1 := (by omega)
    have heq : (2 : ℂ)⁻¹ • (v + (bitSpin b : ℂ) • (Complex.I • toEuclideanLin (majoranaMat m ⟨2 *
        k.val, by omega⟩) (toEuclideanLin (majoranaMat m ⟨2 * k.val + 1, by omega⟩) v))) =
        WithLp.toLp 2 fun z : Fin m → Bool ↦ if z k = b then v.ofLp z else 0 := by
      ext z; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        happly, hk0, hk1, hp0, hp1, ↓reduceIte, one_ne_zero, bitFlip_bitFlip,
        jwPrefixSign_bitFlip_of_le le_rfl, bitFlip_same, bitSpin_not, Complex.ofReal_neg]
      have hsq : (jwPrefixSign k z : ℂ) * (jwPrefixSign k z : ℂ) = 1 := by
        exact_mod_cast jwPrefixSign_mul_self k z
      have hI : Complex.I * ((jwPrefixSign k z : ℂ) * (Complex.I * (jwPrefixSign k z : ℂ) *
          -(bitSpin (z k) : ℂ) * v.ofLp z)) = (bitSpin (z k) : ℂ) * v.ofLp z :=
        (by ring : _ = -(Complex.I * Complex.I) * ((jwPrefixSign k z : ℂ) *
          (jwPrefixSign k z : ℂ)) * ((bitSpin (z k) : ℂ) * v.ofLp z)).trans
          (by rw [Complex.I_mul_I, hsq]; ring)
      rw [hI]; cases z k <;> cases b <;> simp [bitSpin_false, bitSpin_true] <;> ring
    rwa [← heq]
  have hproj_finset (S : Finset (Fin m)) (x : Fin m → Bool) : ∀ v ∈ W.toSubmodule, (WithLp.toLp 2
      fun z : Fin m → Bool ↦ if ∀ k ∈ S, z k = x k then v.ofLp z else 0) ∈ W.toSubmodule := by
    induction S using Finset.cons_induction with
    | empty => intro v hv; simpa using hv
    | cons k S hk ih =>
      intro v hv; have hstep := hproj_step k (x k) _ (ih v hv)
      have heq : (WithLp.toLp 2 fun z : Fin m → Bool ↦ if z k = x k then (if ∀ j ∈ S, z j = x j then
          v.ofLp z else 0) else 0) = WithLp.toLp 2 fun z : Fin m → Bool ↦ if ∀ j ∈ Finset.cons k S
          hk, z j = x j then v.ofLp z else 0 := by ext z; by_cases hzk : z k = x k <;> simp [hzk]
      rwa [← heq]
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (fun h ↦ hW_ne
    (Subrepresentation.toSubmodule_injective h))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin m → Bool, v.ofLp x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (by ext x; exact hall x)
  have hsingle_x₀ : EuclideanSpace.single x₀ (1 : ℂ) ∈ W.toSubmodule := by
    have huniv := hproj_finset Finset.univ x₀ v hv_mem
    have heq : (WithLp.toLp 2 fun z : Fin m → Bool ↦ if ∀ k ∈ (Finset.univ : Finset (Fin m)), z k =
        x₀ k then v.ofLp z else 0) = v.ofLp x₀ • EuclideanSpace.single x₀ (1 : ℂ) := by
      ext z; simp only [Finset.mem_univ, forall_true_left, WithLp.ofLp_smul, PiLp.ofLp_single,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hzx : z = x₀
      · subst hzx; simp
      · simp [hzx, show ¬ ∀ k : Fin m, z k = x₀ k from fun h ↦ hzx (funext h)]
    rw [heq] at huniv
    simpa [smul_smul, inv_mul_cancel₀ hx₀] using W.toSubmodule.smul_mem (v.ofLp x₀)⁻¹ huniv
  have hall_flip (S : Finset (Fin m)) : EuclideanSpace.single (fun j ↦ if j ∈ S then !(x₀ j) else x₀
      j) (1 : ℂ) ∈ W.toSubmodule := by
    induction S using Finset.cons_induction with
    | empty => simpa using hsingle_x₀
    | cons k S hk ih =>
      let z : Fin m → Bool := fun j ↦ if j ∈ S then !(x₀ j) else x₀ j
      have himg : toEuclideanLin (majoranaMat m ⟨2 * k.val, by omega⟩) (EuclideanSpace.single z (1 :
          ℂ)) = (jwPrefixSign k z : ℂ) • EuclideanSpace.single (bitFlip k z) (1 : ℂ) := by
        have hk0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin m) = k := by ext; simp
        ext y; simp only [happly, hk0, Nat.mul_mod_right, ↓reduceIte, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, PiLp.ofLp_single, Pi.single_apply]
        by_cases hy : y = bitFlip k z
        · subst hy; simp [bitFlip_bitFlip, jwPrefixSign_bitFlip_of_le le_rfl]
        · simp [hy, show bitFlip k y ≠ z from fun h ↦ hy (by simpa using congrArg (bitFlip k) h)]
      have hmem := W.toSubmodule.smul_mem (jwPrefixSign k z : ℂ) (hinv ⟨2 * k.val, by omega⟩ _ ih)
      have hsq : (jwPrefixSign k z : ℂ) * (jwPrefixSign k z : ℂ) = 1 := by
        exact_mod_cast jwPrefixSign_mul_self k z
      rw [himg, smul_smul, hsq, one_smul] at hmem
      have hbf : bitFlip k z = fun j ↦ if j ∈ Finset.cons k S hk then !(x₀ j) else x₀ j := by
        ext j; by_cases hjk : j = k <;> simp [z, bitFlip_same, bitFlip_ne, hk, hjk]
      exact hbf ▸ hmem
  apply Subrepresentation.toSubmodule_injective
  rw [Subrepresentation.toSubmodule_top, eq_top_iff]; intro w _
  rw [show w = ∑ y : Fin m → Bool, w.ofLp y • EuclideanSpace.single y (1 : ℂ) by
    ext z; simp [PiLp.ofLp_single, Pi.single_apply]]
  refine Submodule.sum_mem _ fun y _ ↦ W.toSubmodule.smul_mem _ ?_
  have hy_eq : y = fun j ↦ if j ∈ Finset.univ.filter (fun i ↦ y i ≠ x₀ i) then !(x₀ j) else x₀ j :=
    by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases y j <;> cases x₀ j <;>
    simp
  exact hy_eq ▸ hall_flip _
private noncomputable def pinOrthIsometryEquiv {n : ℕ} (Q : Orth n) : (pinQuadForm n).IsometryEquiv
    (pinQuadForm n) where
  toFun := Q.1.mulVec; invFun := (Q⁻¹ : Orth n).1.mulVec
  map_add' := mulVec_add _; map_smul' := mulVec_smul _
  left_inv v := by rw [mulVec_mulVec, show (Q⁻¹ : Orth n).1 * Q.1 = 1 by simp, one_mulVec]
  right_inv v := by rw [mulVec_mulVec, show Q.1 * (Q⁻¹ : Orth n).1 = 1 by simp, one_mulVec]
  map_app' v := by
    simp [pinQuadForm_eq_dotProduct, dotProduct_mulVec, vecMul_mulVec, orth_transpose_mul_self Q.2]
private noncomputable def pinOrthGroupHom {n : ℕ} (Q : Orth n) : PinGroup n →* PinGroup n where
  toFun g := ⟨(pinOrthIsometryEquiv Q).toIsometry.lipschitzGroupMap g.1, by
    rw [mem_cliffordFullCover_iff, cliffordNorm_lipschitzGroupMap]
    exact (mem_cliffordFullCover_iff _ _).mp g.2⟩
  map_one' := Subtype.ext (map_one _); map_mul' g h := Subtype.ext (map_mul _ g.1 h.1)
private lemma pinVal_pinOrthGroupHom {n : ℕ} (Q : Orth n) (g : PinGroup n) : pinVal (pinOrthGroupHom
  Q g) = CliffordAlgebra.map (pinOrthIsometryEquiv Q).toIsometry (pinVal g) :=
  QuadraticMap.Isometry.coe_lipschitzGroupMap_apply _ g.1
private lemma pinOrthGroupHom_comp {n : ℕ} (Q₁ Q₂ : Orth n) : (pinOrthGroupHom Q₁).comp
    (pinOrthGroupHom Q₂) = pinOrthGroupHom (Q₁ * Q₂) := by
  ext g; apply pinGroup_ext
  simp only [MonoidHom.comp_apply, pinVal_pinOrthGroupHom, ← AlgHom.comp_apply, map_comp_map]
  rw [show (pinOrthIsometryEquiv Q₁).toIsometry.comp (pinOrthIsometryEquiv Q₂).toIsometry =
    (pinOrthIsometryEquiv (Q₁ * Q₂)).toIsometry from QuadraticMap.Isometry.ext fun v ↦ by
      change Q₁.1 *ᵥ (Q₂.1 *ᵥ v) = (Q₁.1 * Q₂.1) *ᵥ v; rw [mulVec_mulVec]]
private lemma pinOrthGroupHom_one (n : ℕ) : pinOrthGroupHom (1 : Orth n) = MonoidHom.id (PinGroup n)
    := by
  ext g; apply pinGroup_ext; rw [pinVal_pinOrthGroupHom, MonoidHom.id_apply, show
    (pinOrthIsometryEquiv (1 : Orth n)).toIsometry = QuadraticMap.Isometry.id (pinQuadForm n) from
    QuadraticMap.Isometry.ext fun v ↦ one_mulVec v, CliffordAlgebra.map_id, AlgHom.id_apply]
/-- Rotation automorphism `α_R : PinGroup n ≃* PinGroup n` for `R ∈ SO(n)`. -/
noncomputable def pinRotAut {n : ℕ} (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) : PinGroup n ≃*
    PinGroup n :=
  let Q : Matrix.orthogonalGroup (Fin n) ℝ := ⟨R.1, R.2.1⟩
  let Qinv : Matrix.orthogonalGroup (Fin n) ℝ := ⟨(R⁻¹).1, (R⁻¹).2.1⟩
  MonoidHom.toMulEquiv (pinOrthGroupHom Q) (pinOrthGroupHom Qinv)
    (by rw [pinOrthGroupHom_comp, show Qinv * Q = 1 from Subtype.ext (congrArg Subtype.val
      (inv_mul_cancel R) : (R⁻¹).1 * R.1 = 1), pinOrthGroupHom_one])
    (by rw [pinOrthGroupHom_comp, show Q * Qinv = 1 from Subtype.ext (congrArg Subtype.val
      (mul_inv_cancel R) : R.1 * (R⁻¹).1 = 1), pinOrthGroupHom_one])
/-- `pinRotAut R` acts on sphere generators by rotating the underlying unit vector by `R`. -/
@[simp, grind =] theorem pinRotAut_pinGen {n : ℕ} (R : Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (x : Sphere n) : pinRotAut R (pinGen x) = pinGen ⟨toEuclideanLin (R : Matrix (Fin n) (Fin n)
      ℝ) (x : EuclideanSpace ℝ (Fin n)), by rw [mem_sphere_zero_iff_norm, norm_orth_toEuclideanLin
      ⟨R.1, R.2.1⟩, norm_coe_sphere]⟩ := pinGroup_ext <| by
    change pinVal (pinOrthGroupHom ⟨R.1, R.2.1⟩ (pinGen x)) = _
    rw [pinVal_pinOrthGroupHom, pinVal_pinGen, pinVal_pinGen, map_apply_ι]; rfl
/-- `pinRotAut R` fixes the central sign element `pinNegOne n`. -/
@[simp, grind =] theorem pinRotAut_pinNegOne {n : ℕ} (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    pinRotAut R (pinNegOne n) = pinNegOne n :=
  if hn : 1 ≤ n then pinGroup_ext <| by
    change pinVal (pinOrthGroupHom ⟨R.1, R.2.1⟩ (pinNegOne n)) = pinVal (pinNegOne n)
    rw [pinVal_pinOrthGroupHom, pinVal_pinNegOne hn, map_neg, map_one]
  else by simp [pinNegOne, hn]
/-- The inverse equivalence `(pinRotAut R).symm` equals `pinRotAut R⁻¹`. -/
@[simp, grind =] theorem pinRotAut_symm {n : ℕ} (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
  (pinRotAut R).symm = pinRotAut R⁻¹ := by ext g; rfl
private lemma continuous_sum_finset {X A : Type*} [TopologicalSpace X] [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] {ι : Type*} (s : Finset ι) (f : ι → X → A) (hf : ∀ i ∈
    s, Continuous (fun x ↦ f i x)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (continuous_const (y := (0 : A))).congr fun _ ↦ Finset.sum_empty.symm
  | insert a s ha ih => exact ((hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i
      (Finset.mem_insert_of_mem hi))).congr fun x ↦ (Finset.sum_insert (f := fun i ↦ f i x) ha).symm
private lemma continuous_cliffordMap_orth {n : ℕ} : Continuous (fun p : Orth n × CliffordAlgebra
    (pinQuadForm n) ↦ CliffordAlgebra.map (pinOrthIsometryEquiv p.1).toIsometry p.2) := by
  have hsingle (a : CliffordAlgebra (pinQuadForm n)) : Continuous (fun Q : Orth n ↦
      CliffordAlgebra.map (pinOrthIsometryEquiv Q).toIsometry a) := by
    induction a using CliffordAlgebra.induction with
    | algebraMap r => exact continuous_const.congr fun _ ↦ (AlgHom.commutes _ r).symm
    | ι v =>
      have hmv : Continuous (fun Q : Orth n ↦ Q.1 *ᵥ v) := continuous_pi fun i ↦
        continuous_sum_finset Finset.univ (fun j (Q : Orth n) ↦ Q.1 i j * v j) fun j _ ↦
        Continuous.mul ((continuous_apply j).comp ((continuous_apply i).comp
        continuous_subtype_val)) continuous_const
      exact ((continuous_ι (pinQuadForm n)).comp hmv).congr fun Q ↦
        (map_apply_ι (pinOrthIsometryEquiv Q).toIsometry v).symm
    | mul x y hx hy => exact (hx.mul hy).congr fun _ ↦ (map_mul _ x y).symm
    | add x y hx hy => exact (hx.add hy).congr fun _ ↦ (map_add _ x y).symm
  let B := CliffordAlgebra.basis (pinQuadForm n) (Pi.basisFun ℝ (Fin n))
  refine (continuous_sum_finset Finset.univ (fun s (p : Orth n × CliffordAlgebra (pinQuadForm n)) ↦
    B.equivFun p.2 s • CliffordAlgebra.map (pinOrthIsometryEquiv p.1).toIsometry (B s)) fun s _ ↦
    Continuous.smul ((IsModuleTopology.continuous_of_linearMap ((LinearMap.proj s).comp
    B.equivFun.toLinearMap)).comp continuous_snd) ((hsingle (B s)).comp continuous_fst)).congr fun
    ⟨Q, a⟩ ↦ ?_
  conv_rhs => rw [← B.sum_equivFun a]
  rw [map_sum]; exact (Finset.sum_congr rfl fun s _ ↦ map_smul _ _ _).symm
/-- Joint continuity of `(R, g) ↦ pinRotAut R g` on `SO(n) × Pin(n)`. -/
theorem continuous_pinRotAut {n : ℕ} : Continuous (fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ ×
    PinGroup n ↦ pinRotAut p.1 p.2) := by
  let A := CliffordAlgebra (pinQuadForm n)
  have hQ : Continuous (fun p : SOrth n × PinGroup n ↦ (⟨p.1.1, p.1.2.1⟩ : Orth n)) :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _
  have hcoe : Continuous (fun g : PinGroup n ↦ pinVal g) := Units.continuous_val.comp
    (continuous_subtype_val.comp
      (continuous_subtype_val : Continuous (Subtype.val : PinGroup n → _)))
  have hf1 := continuous_cliffordMap_orth.comp (hQ.prodMk (hcoe.comp continuous_snd))
  have hf2 := continuous_cliffordMap_orth.comp
    (hQ.prodMk ((hcoe.comp continuous_inv).comp continuous_snd))
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  rw [(Units.isEmbedding_embedProduct (M := A)).isInducing.continuous_iff]
  exact (hf1.prodMk (MulOpposite.continuous_op.comp hf2)).congr fun p ↦ Prod.ext (by simp [pinVal])
    (MulOpposite.op_inj.mpr ((pinOrthIsometryEquiv ⟨p.1.1,
    p.1.2.1⟩).toIsometry.map_lipschitzGroup_inv_coe p.2.1))
/-- Joint Borel measurability of `(R, g) ↦ pinRotAut R g` on `SO(n) × Pin(n)`. -/
theorem measurable_pinRotAut {n : ℕ} : Measurable (fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ ×
  PinGroup n ↦ pinRotAut p.1 p.2) := continuous_pinRotAut.measurable
/-- Joint continuity of `(R, g) ↦ (pinRotAut R).symm g` on `SO(n) × Pin(n)`. -/
theorem continuous_pinRotAut_symm {n : ℕ} : Continuous (fun p : Matrix.specialOrthogonalGroup (Fin
    n) ℝ × PinGroup n ↦ (pinRotAut p.1).symm p.2) :=
  (continuous_pinRotAut.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd)).congr
    fun p ↦ by simp [pinRotAut_symm]
/-- Joint Borel measurability of `(R, g) ↦ (pinRotAut R).symm g` on `SO(n) × Pin(n)`. -/
theorem measurable_pinRotAut_symm {n : ℕ} : Measurable (fun p : Matrix.specialOrthogonalGroup (Fin
  n) ℝ × PinGroup n ↦ (pinRotAut p.1).symm p.2) := continuous_pinRotAut_symm.measurable
private lemma involute_eq_of_mem_even {n : ℕ} {Q : QuadraticForm ℝ (Fin n → ℝ)} {x : CliffordAlgebra
    Q} (hx : x ∈ CliffordAlgebra.even Q) : involute x = x := by
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r => exact AlgHom.commutes involute r | add x y _ _ ihx ihy => rw [map_add, ihx, ihy]
  | ι_mul_ι_mul m₁ m₂ x _ ih => rw [map_mul, map_mul, involute_ι, involute_ι, neg_mul_neg, ih]
/-- Every rotation automorphism `pinRotAut R` (`R ∈ SO(n)`) preserves `TauCeti.haarProb`. -/
theorem pinRotAut_measurePreserving {n : ℕ} (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (pinRotAut R) (TauCeti.haarProb (PinGroup n)) (TauCeti.haarProb (PinGroup n))
    := by
  let Q := pinQuadForm n; let equivMat := TauCeti.orthogonalGroupContinuousMulEquivMatrix
    two_smulRegular_real (pinQuadFormIsomMat n)
  let Q_R : Orth n := ⟨R.1, R.2.1⟩; let g_orth := equivMat.symm Q_R
  have hg_so : g_orth ∈ QuadraticMap.specialOrthogonalWithin Q := by
    rw [QuadraticMap.mem_specialOrthogonalWithin_iff]; apply Units.ext
    rw [← QuadraticMap.orthogonalDet_apply, ← TauCeti.det_orthogonalGroupContinuousMulEquivMatrix
      two_smulRegular_real (pinQuadFormIsomMat n) g_orth]
    simpa [g_orth, equivMat, Q_R] using R.2.2
  obtain ⟨r₀, hr_orth, hr_even⟩ := (exists_cliffordFullCoverToOrthogonal_eq_and_mem_even_iff
    (pinQuadForm_nondegenerate n) isSquare_or_neg_real g_orth).mpr hg_so
  let r : PinGroup n := (pinGroupEquivFullCover n).symm r₀
  have hmap_eq (a : CliffordAlgebra Q) : CliffordAlgebra.map (pinOrthIsometryEquiv Q_R).toIsometry a
      = pinVal r * a * pinVal r⁻¹ := by
    induction a using CliffordAlgebra.induction with
    | algebraMap c => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
        smul_mul_assoc, mul_one, ← pinVal_mul, mul_inv_cancel, pinVal_one]
    | ι v =>
      rw [map_apply_ι]
      change CliffordAlgebra.ι Q (R.1 *ᵥ v) = pinVal r * CliffordAlgebra.ι Q v * pinVal r⁻¹
      have hact : lipschitzVectorAction Q r₀.1 v = R.1 *ᵥ v := by
        rw [show lipschitzVectorAction Q r₀.1 v = (g_orth : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) v by
          rw [← coe_lipschitzToOrthogonal_apply, ← cliffordFullCoverToOrthogonal_apply, hr_orth]]
        dsimp only [g_orth, equivMat]
        rw [TauCeti.orthogonalGroupContinuousMulEquivMatrix_symm_apply]; rfl
      have hr_inv : involute (pinVal r) = pinVal r := involute_eq_of_mem_even hr_even
      have hι := ι_lipschitzVectorAction_apply (Q := Q) r₀.1 v; rw [hact, show (((r₀.1 :
        (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = pinVal r) from rfl, hr_inv] at hι; exact hι
    | mul x y hx hy =>
      rw [map_mul, hx, hy]; refine (by simp only [mul_assoc] : _ = (pinVal r * x) * (pinVal r⁻¹ *
        pinVal r) * (y * pinVal r⁻¹)).trans ?_
      rw [← pinVal_mul, inv_mul_cancel, pinVal_one, mul_one]; simp only [mul_assoc]
    | add x y hx hy => rw [map_add, hx, hy, mul_add, add_mul]
  have hconj : (pinRotAut R : PinGroup n → PinGroup n) = (fun x : PinGroup n ↦ x * r⁻¹) ∘
      (fun x : PinGroup n ↦ r * x) := by
    ext g; apply pinGroup_ext; change pinVal (pinOrthGroupHom Q_R g) = pinVal (r * g * r⁻¹)
    rw [pinVal_pinOrthGroupHom, pinVal_mul, pinVal_mul, hmap_eq]
  rw [hconj]; exact (measurePreserving_mul_right (TauCeti.haarProb (PinGroup n)) r⁻¹).comp
    (measurePreserving_mul_left (TauCeti.haarProb (PinGroup n)) r)
/-- Inverse rotation automorphisms `(pinRotAut R).symm` preserve `TauCeti.haarProb (PinGroup n)`. -/
theorem pinRotAut_symm_measurePreserving {n : ℕ} (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (pinRotAut R).symm (TauCeti.haarProb (PinGroup n)) (TauCeti.haarProb (PinGroup
    n)) := by rw [pinRotAut_symm]; exact pinRotAut_measurePreserving R⁻¹
/-- Rotated decomposition identity (`self-testing.tex:659`) for `h = (pinRotAut R).symm g`. -/
theorem pinDecomp_pinRotAut_symm {n : ℕ} (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) (g : PinGroup
    n) :
    let h := (pinRotAut R).symm g
    g = (if pinSign h = 1 then 1 else pinNegOne n) * (List.ofFn fun j : Fin (pinLen h).val ↦ pinGen
      ⟨toEuclideanLin (R : Matrix (Fin n) (Fin n) ℝ) (pinVec h ⟨j.val, Nat.lt_of_lt_of_le j.isLt
        (Nat.lt_succ_iff.mp (pinLen h).isLt)⟩ : EuclideanSpace ℝ (Fin n)),
      by rw [mem_sphere_zero_iff_norm, norm_orth_toEuclideanLin ⟨R.1, R.2.1⟩,
        norm_coe_sphere]⟩).prod := by
  intro h; have hg : g = pinRotAut R h := ((pinRotAut R).apply_symm_apply g).symm
  conv_lhs => rw [hg, pinDecomp_eq h]
  rw [map_mul, map_list_prod, List.map_ofFn]; congr 1
  · split_ifs <;> [exact map_one _; exact pinRotAut_pinNegOne R]
  · refine congrArg List.prod (List.ext_getElem (by simp) fun k _ _ ↦ ?_)
    simp [Function.comp_def, pinRotAut_pinGen]
end Papers.arxiv_2610_06755
