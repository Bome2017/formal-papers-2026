module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: GunSik Min, Youshin Chung, Yujin Kang, Jun
   Heo, "Defect-Adaptive Lattice Surgery on Irregular Boundary Surface-Code Patches",
   arXiv:2604.25524, https://arxiv.org/abs/2604.25524. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25524.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Trace

/-!
# Certified Seam-Parity Synthesis, Executable Extraction, and Duality

Main algebraic and quantum-stabilizer theorems for "Defect-Adaptive Lattice Surgery on Irregular
Boundary Surface-Code Patches" (`arXiv:2604.25524`, Sections 3.2–3.4 and 4.3).

## Main results

* `Papers.arxiv_2604_25524.pauliOp_eqOn_codeSubspace_iff_add_mem_stabilizer`: two pure $P$-type
  Pauli operators act identically on `C.toStabilizerCode.codeSubspace` if and only if their binary
  sum lies in `cssPauliStabilizer C P`.
* `Papers.arxiv_2604_25524.SeamGrammar.certified_realizability`: **Theorem 1**
  (`\label{thm:certified_realizability}`, `main.tex:321-336`): within a fixed admissible seam
  grammar, physical executability on a separated CSS code is equivalent to the GF(2) synthesis
  equation Eq. (1) (`\label{eq:certified_synthesis}`, `main.tex:316`), and equivalently to
  row-space membership in `E_P.generatedBy ⊔ H_P^{sep}.generatedBy`.
* `Papers.arxiv_2604_25524.SeamGrammar.rawSelector_vecMul_rawGaugeMatrix`,
  `Papers.arxiv_2604_25524.SeamGrammar.executableParity_eq_seam_dotProduct`, and
  `Papers.arxiv_2604_25524.SeamGrammar.toLin_pauliOp_target_of_rawGauge_eigenstate`:
  gauge-level descent $\bm{\beta} = \widetilde{O}_P^\top \bm{\alpha}$ (Eqs. (3)–(5)), raw-to-seam
  parity consistency, and Pauli-frame eigenvalue extraction on separated code states.
* `Papers.arxiv_2604_25524.SeamGrammar.isExecutable_transposeXZ_iff`: exact $X \leftrightarrow Z$
  transposed-merge duality (`main.tex:310, 600, 618`).
* `Papers.arxiv_2604_25524.ancilla_repurposing_superStabilizer_commute`: support-preserving
  ancilla-defect gauge splitting and induced opposite-type super-stabilizer commutation
  (Fig. 2, `main.tex:275-294`).
* `Papers.arxiv_2604_25524.SeamGrammar.isSynthesizable_of_row_subset`: monotone realizability
  when enriching a seam grammar with additional admissible rows (e.g., fused seam super-checks).

## Source correspondence

* `main.tex`, Section 3.2 (`main.tex:275-305`), Section 3.3
  Theorem 1 (`\label{thm:certified_realizability}`, `main.tex:321-342`), Section 3.4
  (`main.tex:350-375`), and Section 4.3 (`main.tex:600-619`).
-/

public section

namespace Papers.arxiv_2604_25524

open Finset Matrix Submodule
open InformationTheory.Coding (CSSCode PauliOp QubitHilbert StabilizerCode)

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    ((-1 : ℂ) ^ (a + b).val) = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · rw [h11, ZMod.val_zero, ZMod.val_one]; norm_num

private lemma fun_zmod2_add_self {Q : Type*} (v : Q → ZMod 2) : v + v = 0 :=
  funext fun q ↦ (zmod2_add_eq_zero_iff (v q) (v q)).mpr rfl

section CodeSubspaceEquivalence

variable {mX mZ Q : Type*} [Fintype mX] [Fintype mZ] [Fintype Q] [DecidableEq Q]

/-- A pure $P$-type Pauli operator fixes every state in `C.toStabilizerCode.codeSubspace` if and
only if its binary vector belongs to `cssPauliStabilizer C P`. -/
theorem pauliOp_fixes_codeSubspace_iff_mem_stabilizer (C : CSSCode mX mZ Q)
    (P : PauliType) (w : Q → ZMod 2) :
    (∀ ψ ∈ C.toStabilizerCode.codeSubspace, (P.pauliOp w).toLin ψ = ψ) ↔
      w ∈ cssPauliStabilizer C P := by
  constructor
  · intro hfix
    let S := C.toStabilizerCode.stabilizer
    let _ : Fintype S := Fintype.ofFinite S
    let projMat : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
      ((Fintype.card S : ℂ)⁻¹) • ∑ g : S, g.1.toMatrix
    let projLin : QubitHilbert Q →ₗ[ℂ] QubitHilbert Q := Matrix.toEuclideanLin projMat
    have hlin : projLin = ((Fintype.card S : ℂ)⁻¹) • ∑ g : S, g.1.toLin := by
      simp [projLin, projMat, map_smul, map_sum, PauliOp.toLin_def]
    have hproj_mem : ∀ φ : QubitHilbert Q, projLin φ ∈ C.toStabilizerCode.codeSubspace := by
      intro φ
      rw [StabilizerCode.mem_codeSubspace_iff]
      intro R hR
      rw [hlin, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft (⟨R, hR⟩ : S)) _ _ fun g ↦ ?_
      change R.toLin (g.1.toLin φ) = (R * g.1).toLin φ
      rw [PauliOp.toLin_mul, LinearMap.comp_apply]
    have hcomp : (P.pauliOp w).toLin ∘ₗ projLin = projLin :=
      LinearMap.ext fun φ ↦ hfix (projLin φ) (hproj_mem φ)
    have hmat : (P.pauliOp w).toMatrix * projMat = projMat := by
      let b := (EuclideanSpace.basisFun (Q → ZMod 2) ℂ).toBasis
      have heq :
          (Matrix.toEuclideanLin :
            Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ ≃ₗ[ℂ] (QubitHilbert Q →ₗ[ℂ] QubitHilbert Q)) =
          Matrix.toLin b b :=
        Matrix.toEuclideanLin_eq_toLin_orthonormal (𝕜 := ℂ) (m := Q → ZMod 2) (n := Q → ZMod 2)
      apply (Matrix.toLin b b).injective
      rw [Matrix.toLin_mul b b b, ← heq]
      simpa only [PauliOp.toLin_def, projLin] using hcomp
    have hcard_eq : Fintype.card S =
        2 ^ Module.finrank (ZMod 2) C.toStabilizerCode.symplecticSubspace := by
      rw [← Nat.card_eq_fintype_card, C.toStabilizerCode.natCard_stabilizer]
    have hisProj : LinearMap.IsProj C.toStabilizerCode.codeSubspace projLin := by
      refine ⟨hproj_mem, fun ψ hψ ↦ ?_⟩
      rw [hlin, LinearMap.smul_apply, LinearMap.sum_apply]
      have hψ' := StabilizerCode.mem_codeSubspace_iff.mp hψ
      have hsum : (∑ g : S, g.1.toLin ψ) = (Fintype.card S : ℂ) • ψ := by
        rw [Finset.sum_congr rfl fun g _ ↦ hψ' g.1 g.2, Finset.sum_const, Finset.card_univ,
          Nat.cast_smul_eq_nsmul]
      rw [hsum, inv_smul_smul₀]
      rw [Nat.cast_ne_zero, hcard_eq]
      exact pow_ne_zero _ (by decide)
    have htr_proj : projMat.trace = (2 ^ C.toStabilizerCode.numLogicalQubits : ℂ) := by
      let b := (EuclideanSpace.basisFun (Q → ZMod 2) ℂ).toBasis
      have htr1 : LinearMap.trace ℂ (QubitHilbert Q) projLin =
          (Module.finrank ℂ C.toStabilizerCode.codeSubspace : ℂ) := hisProj.trace
      have htr2 : LinearMap.trace ℂ (QubitHilbert Q) projLin = projMat.trace := by
        rw [LinearMap.trace_eq_matrix_trace ℂ b]
        simp [projLin, b, Matrix.toEuclideanLin_eq_toLin_orthonormal]
      rw [← htr2, htr1, C.toStabilizerCode.finrank_codeSubspace]
      norm_cast
    have htr_prod : ((P.pauliOp w).toMatrix * projMat).trace =
        ((Fintype.card S : ℂ)⁻¹) * ∑ g : S, ((P.pauliOp w) * g.1).toMatrix.trace := by
      have hmul : (P.pauliOp w).toMatrix * projMat =
          ((Fintype.card S : ℂ)⁻¹) • ∑ g : S, ((P.pauliOp w) * g.1).toMatrix := by
        rw [Matrix.mul_smul, Matrix.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun g _ ↦ (PauliOp.toMatrix_mul (P.pauliOp w) g.1).symm
      rw [hmul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have htr_ne : (∑ g : S, ((P.pauliOp w) * g.1).toMatrix.trace) ≠ 0 := by
      intro hzero
      have h0 : (2 ^ C.toStabilizerCode.numLogicalQubits : ℂ) = 0 := by
        rw [← htr_proj, ← hmat, htr_prod, hzero, mul_zero]
      exact pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0) h0
    obtain ⟨g, _, hg_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero htr_ne
    have hxz : ((P.pauliOp w) * g.1).xVec = 0 ∧ ((P.pauliOp w) * g.1).zVec = 0 := by
      by_contra hnot
      rw [PauliOp.trace_toMatrix] at hg_ne
      simp only [hnot, ↓reduceIte] at hg_ne
      exact hg_ne rfl
    have hg_mem := (CSSCode.mem_stabilizer_toStabilizerCode_iff (C := C)).mp g.2
    cases P
    · have hwx : w = g.1.xVec := funext fun q ↦ by
        have hq := congrFun hxz.1 q
        simp only [PauliOp.xVec_mul, PauliType.pauliOp_X, PauliOp.xVec_pauliX,
          Pi.add_apply, Pi.zero_apply] at hq
        exact (zmod2_add_eq_zero_iff (w q) (g.1.xVec q)).mp hq
      rw [hwx, cssPauliStabilizer_X]
      exact hg_mem.2.1
    · have hwz : w = g.1.zVec := funext fun q ↦ by
        have hq := congrFun hxz.2 q
        simp only [PauliOp.zVec_mul, PauliType.pauliOp_Z, PauliOp.zVec_pauliZ,
          Pi.add_apply, Pi.zero_apply] at hq
        exact (zmod2_add_eq_zero_iff (w q) (g.1.zVec q)).mp hq
      rw [hwz, cssPauliStabilizer_Z]
      exact hg_mem.2.2
  · intro hw ψ hψ
    exact (StabilizerCode.mem_codeSubspace_iff.mp hψ) (P.pauliOp w)
      ((pauliOp_mem_stabilizer_iff C P w).mpr hw)

/-- Two pure $P$-type Pauli operators act identically on `C.toStabilizerCode.codeSubspace` if and
only if their binary sum lies in `cssPauliStabilizer C P`. -/
theorem pauliOp_eqOn_codeSubspace_iff_add_mem_stabilizer (C : CSSCode mX mZ Q)
    (P : PauliType) (u v : Q → ZMod 2) :
    (∀ ψ ∈ C.toStabilizerCode.codeSubspace, (P.pauliOp u).toLin ψ = (P.pauliOp v).toLin ψ) ↔
      u + v ∈ cssPauliStabilizer C P := by
  rw [← pauliOp_fixes_codeSubspace_iff_mem_stabilizer C P (u + v)]
  constructor
  · intro heq ψ hψ
    rw [PauliType.pauliOp_add, PauliType.commute_pauliOp_same P u v |>.eq,
      PauliOp.toLin_mul, LinearMap.comp_apply, heq ψ hψ, ← LinearMap.comp_apply,
      ← PauliOp.toLin_mul, PauliType.pauliOp_mul_self, PauliOp.toLin_one, LinearMap.id_apply]
  · intro hfix ψ hψ
    have huv : u = v + (u + v) := by
      rw [add_left_comm, fun_zmod2_add_self, add_zero]
    rw [huv, PauliType.pauliOp_add, PauliOp.toLin_mul, LinearMap.comp_apply, hfix ψ hψ]

/-- Eigenvalue action of a Pauli product `P.pauliProd s f` on a simultaneous eigenstate of the
factors with binary outcome bits `bits : ι → ZMod 2`. -/
theorem toLin_pauliProd_of_eigenstate {ι : Type*} (P : PauliType) (s : Finset ι)
    (f : ι → Q → ZMod 2) (bits : ι → ZMod 2) (ψ : QubitHilbert Q)
    (heig : ∀ i ∈ s, (P.pauliOp (f i)).toLin ψ = ((-1 : ℂ) ^ (bits i).val) • ψ) :
    (P.pauliProd s f).toLin ψ = ((-1 : ℂ) ^ (∑ i ∈ s, bits i).val) • ψ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [PauliType.pauliProd_empty, PauliOp.toLin_one]
  | insert a s ha ih =>
    rw [PauliType.pauliProd_insert P ha, PauliOp.toLin_mul, LinearMap.comp_apply,
      ih (fun i hi ↦ heig i (Finset.mem_insert_of_mem hi)), map_smul,
      heig a (Finset.mem_insert_self a s), smul_smul, mul_comm,
      ← neg_one_pow_zmod2_add, Finset.sum_insert ha]

end CodeSubspaceEquivalence

namespace SeamGrammar

section MainTheorems

variable {Q mSeam mSep mOpp mRaw : Type*}
  [Fintype Q] [Fintype mSeam] [Fintype mSep] [Fintype mOpp] [Fintype mRaw]

/-- Row-space membership characterization of Eq. (1) (`\label{eq:certified_synthesis}`,
`main.tex:316, 341`): a target vector is synthesizable iff it lies in the join of the row spaces
of $E_P$ and $H_P^{\mathrm{sep}}$. -/
theorem isSynthesizable_iff_mem_sup (G : SeamGrammar Q mSeam mSep mOpp mRaw)
    (target : Q → ZMod 2) :
    G.IsSynthesizable target ↔ target ∈ G.seamMatrix.generatedBy ⊔ G.sepCheck.generatedBy := by
  rw [G.isSynthesizable_iff, Submodule.mem_sup]
  constructor
  · rintro ⟨α, γ, h⟩
    exact ⟨α ᵥ* G.seamMatrix, Matrix.mem_generatedBy_iff.mpr ⟨α, rfl⟩,
      γ ᵥ* G.sepCheck, Matrix.mem_generatedBy_iff.mpr ⟨γ, rfl⟩, h⟩
  · rintro ⟨u, hu, v, hv, h⟩
    obtain ⟨α, rfl⟩ := Matrix.mem_generatedBy_iff.mp hu
    obtain ⟨γ, rfl⟩ := Matrix.mem_generatedBy_iff.mp hv
    exact ⟨α, γ, h⟩

/-- Stacked-matrix row-space characterization of Eq. (1): a target vector is synthesizable iff it
belongs to the row space of the vertically stacked matrix `Matrix.fromRows E_P H_P^{sep}`
(`main.tex:341`). -/
theorem isSynthesizable_iff_mem_fromRows (G : SeamGrammar Q mSeam mSep mOpp mRaw)
    (target : Q → ZMod 2) :
    G.IsSynthesizable target ↔ target ∈ (Matrix.fromRows G.seamMatrix G.sepCheck).generatedBy := by
  rw [G.isSynthesizable_iff, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨α, γ, h⟩
    refine ⟨Sum.elim α γ, ?_⟩
    simpa [Matrix.vecMul_fromRows] using h
  · rintro ⟨c, hc⟩
    refine ⟨c ∘ Sum.inl, c ∘ Sum.inr, ?_⟩
    have hsplit : c = Sum.elim (c ∘ Sum.inl) (c ∘ Sum.inr) := by
      ext x; cases x <;> rfl
    rw [hsplit, Matrix.vecMul_fromRows] at hc
    exact hc

/-- **Theorem 1 (Certified realizability within a fixed seam-measurement grammar)**
(`\label{thm:certified_realizability}`, `main.tex:321-342`):
For any separated pre-merge CSS code `C_sep` whose $P$-type stabilizer subspace equals
`G.sepCheck.generatedBy`, a target joint logical representative `target` is physically executable
within the fixed admissible measurement grammar `G` if and only if there exist binary selector
vectors $\bm{\alpha}$ and $\bm{\gamma}$ satisfying Eq. (1):
$$\bm{\alpha}^\top E_P \oplus \bm{\gamma}^\top H_P^{\mathrm{sep}} = \bm{\ell}.$$ -/
theorem certified_realizability {mX mZ : Type*} [Fintype mX] [Fintype mZ] [DecidableEq Q]
    (G : SeamGrammar Q mSeam mSep mOpp mRaw) (C_sep : CSSCode mX mZ Q)
    (hSep : cssPauliStabilizer C_sep G.pauliType = G.sepCheck.generatedBy)
    (target : Q → ZMod 2) :
    G.IsExecutable C_sep target ↔ G.IsSynthesizable target := by
  classical
  rw [G.isExecutable_iff, G.isSynthesizable_iff]
  constructor
  · rintro ⟨S, hS⟩
    have hEq : ∀ ψ ∈ C_sep.toStabilizerCode.codeSubspace,
        (G.pauliType.pauliOp (PauliType.indicatorVec S ᵥ* G.seamMatrix)).toLin ψ =
          (G.pauliType.pauliOp target).toLin ψ := by
      intro ψ hψ
      rw [← PauliType.pauliProd_row_eq_vecMul]
      exact hS ψ hψ
    have hmem : PauliType.indicatorVec S ᵥ* G.seamMatrix + target ∈ G.sepCheck.generatedBy := by
      rw [← hSep]
      exact (pauliOp_eqOn_codeSubspace_iff_add_mem_stabilizer C_sep G.pauliType _ _).mp hEq
    obtain ⟨γ, hγ⟩ := Matrix.mem_generatedBy_iff.mp hmem
    refine ⟨PauliType.indicatorVec S, γ, ?_⟩
    ext q
    have hq := congrFun hγ q
    simp only [Pi.add_apply] at hq ⊢
    rw [hq, ← add_assoc, (zmod2_add_eq_zero_iff _ _).mpr rfl, zero_add]
  · rintro ⟨α, γ, hEq⟩
    refine ⟨PauliType.selectorFinset α, ?_⟩
    have hmem : α ᵥ* G.seamMatrix + target ∈ cssPauliStabilizer C_sep G.pauliType := by
      rw [hSep, Matrix.mem_generatedBy_iff]
      refine ⟨γ, ?_⟩
      ext q
      have hq := congrFun hEq q
      simp only [Pi.add_apply] at hq ⊢
      rw [← hq, ← add_assoc, (zmod2_add_eq_zero_iff _ _).mpr rfl, zero_add]
    intro ψ hψ
    rw [← PauliType.pauliOp_vecMul]
    exact (pauliOp_eqOn_codeSubspace_iff_add_mem_stabilizer C_sep G.pauliType _ _).mpr hmem ψ hψ

/-- When Eq. (1) holds, the selected effective seam support differs from the target representative
solely by a separated-state same-type stabilizer (`main.tex:327-328`). -/
theorem seam_diff_target_mem_sepCheck (G : SeamGrammar Q mSeam mSep mOpp mRaw)
    {α : mSeam → ZMod 2} {γ : mSep → ZMod 2} {target : Q → ZMod 2}
    (hEq : α ᵥ* G.seamMatrix + γ ᵥ* G.sepCheck = target) :
    α ᵥ* G.seamMatrix + target ∈ G.sepCheck.generatedBy := by
  rw [Matrix.mem_generatedBy_iff]
  refine ⟨γ, ?_⟩
  ext q
  have hq := congrFun hEq q
  simp only [Pi.add_apply] at hq ⊢
  rw [← hq, ← add_assoc, (zmod2_add_eq_zero_iff _ _).mpr rfl, zero_add]

/-- Operator-level form of Eq. (1): multiplying the selected effective seam Pauli operator by the
selected separated-state stabilizer recovers the target logical Pauli operator. -/
theorem pauliOp_seam_mul_sep_eq_target (G : SeamGrammar Q mSeam mSep mOpp mRaw)
    {α : mSeam → ZMod 2} {γ : mSep → ZMod 2} {target : Q → ZMod 2}
    (hEq : α ᵥ* G.seamMatrix + γ ᵥ* G.sepCheck = target) :
    G.pauliType.pauliOp (α ᵥ* G.seamMatrix) * G.pauliType.pauliOp (γ ᵥ* G.sepCheck) =
      G.pauliType.pauliOp target := by
  rw [← PauliType.pauliOp_add, hEq]

/-- Opposite-type admissibility preservation (`main.tex:340`): any binary combination
$\bm{\alpha}^\top E_P$ of admissible effective seam rows has vanishing syndrome under all retained
opposite-type effective constraints $H_{\bar{P}}^{\mathrm{eff}}$. -/
theorem oppCheck_mulVec_seam_vecMul (G : SeamGrammar Q mSeam mSep mOpp mRaw)
    (α : mSeam → ZMod 2) :
    G.oppCheck *ᵥ (α ᵥ* G.seamMatrix) = 0 := by
  have hle : G.seamMatrix.generatedBy ≤ G.oppCheck.checkedBy :=
    Matrix.generatedBy_le_checkedBy_iff.mpr (by
      rw [← Matrix.transpose_transpose G.oppCheck, ← Matrix.transpose_mul, G.seam_comm_opp,
        Matrix.transpose_zero])
  exact Matrix.mem_checkedBy_iff.mp (hle (Matrix.mem_generatedBy_iff.mpr ⟨α, rfl⟩))

/-- Pauli-operator commutation of any selected effective seam product with every retained
opposite-type effective constraint (`main.tex:340`). -/
theorem commute_pauliOp_seam_vecMul_opp (G : SeamGrammar Q mSeam mSep mOpp mRaw)
    (α : mSeam → ZMod 2) (j : mOpp) :
    Commute (G.pauliType.pauliOp (α ᵥ* G.seamMatrix))
      (G.pauliType.opp.pauliOp (G.oppCheck.row j)) := by
  rw [PauliType.commute_pauliOp_opp_iff]
  have hj := congrFun (G.oppCheck_mulVec_seam_vecMul α) j
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hj

/-- Necessary opposite-type compatibility condition for synthesis: if separated same-type
constraints also commute with retained opposite-type constraints, then any target failing
commutation with `G.oppCheck` is provably unsynthesizable. -/
theorem not_isSynthesizable_of_oppCheck_ne_zero (G : SeamGrammar Q mSeam mSep mOpp mRaw)
    (hSepOpp : G.sepCheck * G.oppCheck.transpose = 0) {target : Q → ZMod 2}
    (hFail : G.oppCheck *ᵥ target ≠ 0) :
    ¬ G.IsSynthesizable target := by
  rw [G.isSynthesizable_iff]
  rintro ⟨α, γ, rfl⟩
  apply hFail
  have hSepChk : G.oppCheck *ᵥ (γ ᵥ* G.sepCheck) = 0 := by
    have hle : G.sepCheck.generatedBy ≤ G.oppCheck.checkedBy :=
      Matrix.generatedBy_le_checkedBy_iff.mpr (by
        rw [← Matrix.transpose_transpose G.oppCheck, ← Matrix.transpose_mul, hSepOpp,
          Matrix.transpose_zero])
    exact Matrix.mem_checkedBy_iff.mp (hle (Matrix.mem_generatedBy_iff.mpr ⟨γ, rfl⟩))
  rw [Matrix.mulVec_add, G.oppCheck_mulVec_seam_vecMul α, hSepChk, add_zero]

/-- **Gauge-outcome parity descent identity** (Eqs. (3)–(5), `main.tex:329-334, 359-364`):
evaluating the raw-outcome selector $\bm{\beta} = \widetilde{O}_P^\top \bm{\alpha}$ on any raw
gauge-outcome stream $\bm{s}_P^{[1:T]}$ yields the exact seam-level parity
$\bm{\alpha}^\top (\widetilde{O}_P \bm{s}_P^{[1:T]})$. -/
theorem executableParity_eq_seam_dotProduct (G : SeamGrammar Q mSeam mSep mOpp mRaw)
    (α : mSeam → ZMod 2) (sRaw : mRaw → ZMod 2) :
    G.executableParity α sRaw = α ⬝ᵥ G.inferredSeamOutcomes sRaw := by
  rw [G.executableParity_eq, G.rawSelector_eq, G.inferredSeamOutcomes_eq,
    ← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]

/-- **Raw-gauge operator descent identity**: the product of raw gauge operators selected by
$\bm{\beta} = \widetilde{O}_P^\top \bm{\alpha}$ has the exact binary support
$\bm{\alpha}^\top E_P$ of the selected effective seam rows (`main.tex:329, 340, 818`). -/
theorem rawSelector_vecMul_rawGaugeMatrix (G : SeamGrammar Q mSeam mSep mOpp mRaw)
    (α : mSeam → ZMod 2) :
    G.rawSelector α ᵥ* G.rawGaugeMatrix = α ᵥ* G.seamMatrix := by
  rw [G.rawSelector_eq, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
    Matrix.vecMul_vecMul, G.infer_eq]

/-- **Quantum Pauli-frame eigenvalue extraction** (Theorem 1 & Section 3.4,
`main.tex:327-335, 353-365`):
When $\bm{\alpha}^\top E_P \oplus \bm{\gamma}^\top H_P^{\mathrm{sep}} = \bm{\ell}$, on any state
$\psi$ in the separated pre-merge CSS code subspace that is a simultaneous eigenstate of the
raw gauge operators selected by $\bm{\beta} = \widetilde{O}_P^\top \bm{\alpha}$ with measured
outcome bits `sRaw`, the target joint logical operator $\mathrm{Pauli}_P(\bm{\ell})$ acts on
$\psi$ with exact eigenvalue $(-1)^{s_{\mathrm{parity}}}$, where
$s_{\mathrm{parity}} = \bm{\beta}^\top \bm{s}_P^{[1:T]}$. -/
theorem toLin_pauliOp_target_of_rawGauge_eigenstate {mX mZ : Type*} [Fintype mX] [Fintype mZ]
    [DecidableEq Q] (G : SeamGrammar Q mSeam mSep mOpp mRaw) (C_sep : CSSCode mX mZ Q)
    (hSep : cssPauliStabilizer C_sep G.pauliType = G.sepCheck.generatedBy)
    {α : mSeam → ZMod 2} {γ : mSep → ZMod 2} {target : Q → ZMod 2}
    (hEq : α ᵥ* G.seamMatrix + γ ᵥ* G.sepCheck = target)
    (sRaw : mRaw → ZMod 2) (ψ : QubitHilbert Q) (hψ : ψ ∈ C_sep.toStabilizerCode.codeSubspace)
    (heig : ∀ r : mRaw, G.rawSelector α r = 1 →
      (G.pauliType.pauliOp (G.rawGaugeMatrix.row r)).toLin ψ =
        ((-1 : ℂ) ^ (sRaw r).val) • ψ) :
    (G.pauliType.pauliOp target).toLin ψ =
      ((-1 : ℂ) ^ (G.executableParity α sRaw).val) • ψ := by
  have hmem : α ᵥ* G.seamMatrix + target ∈ cssPauliStabilizer C_sep G.pauliType := by
    rw [hSep]
    exact G.seam_diff_target_mem_sepCheck hEq
  have htarget_eq : (G.pauliType.pauliOp target).toLin ψ =
      (G.pauliType.pauliOp (α ᵥ* G.seamMatrix)).toLin ψ :=
    ((pauliOp_eqOn_codeSubspace_iff_add_mem_stabilizer C_sep G.pauliType _ _).mpr hmem ψ hψ).symm
  rw [htarget_eq, ← G.rawSelector_vecMul_rawGaugeMatrix α, PauliType.pauliOp_vecMul]
  have hprod := toLin_pauliProd_of_eigenstate G.pauliType
    (PauliType.selectorFinset (G.rawSelector α)) (fun r ↦ G.rawGaugeMatrix.row r) sRaw ψ
    (fun r hr ↦ heig r ((PauliType.mem_selectorFinset _ r).mp hr))
  rw [hprod]
  have hsum : (∑ r ∈ PauliType.selectorFinset (G.rawSelector α), sRaw r) =
      G.executableParity α sRaw := by
    rw [G.executableParity_eq, dotProduct]
    have hsub : (∑ r ∈ PauliType.selectorFinset (G.rawSelector α),
        G.rawSelector α r * sRaw r) = ∑ r : mRaw, G.rawSelector α r * sRaw r := by
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
      have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      have h0 : G.rawSelector α r = 0 :=
        (hcases _).resolve_right fun h1 ↦ hr ((PauliType.mem_selectorFinset _ r).mpr h1)
      rw [h0, zero_mul]
    rw [← hsub]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [(PauliType.mem_selectorFinset _ r).mp hr, one_mul]
  rw [hsum]

/-- Exact $X \leftrightarrow Z$ duality for algebraic synthesizability
(`main.tex:310, 600, 618`). -/
theorem isSynthesizable_transposeXZ_iff (G : SeamGrammar Q mSeam mSep mOpp mRaw)
    (target : Q → ZMod 2) :
    G.transposeXZ.IsSynthesizable target ↔ G.IsSynthesizable target := by
  simp only [isSynthesizable_iff, transposeXZ_seamMatrix, transposeXZ_sepCheck]

/-- Exact $X \leftrightarrow Z$ duality for raw selector and executable parity
(`main.tex:310, 600, 618`). -/
theorem executableParity_transposeXZ (G : SeamGrammar Q mSeam mSep mOpp mRaw)
    (α : mSeam → ZMod 2) (sRaw : mRaw → ZMod 2) :
    G.transposeXZ.executableParity α sRaw = G.executableParity α sRaw := by
  simp only [executableParity_eq, rawSelector_eq, transposeXZ_inferMap]

/-- Exact $X \leftrightarrow Z$ duality for physical executability on the transposed CSS code
`cssSwapXZ C_sep` (`main.tex:310, 600, 618`). -/
theorem isExecutable_transposeXZ_iff {mX mZ : Type*} [Fintype mX] [Fintype mZ] [DecidableEq Q]
    (G : SeamGrammar Q mSeam mSep mOpp mRaw) (C_sep : CSSCode mX mZ Q)
    (hSep : cssPauliStabilizer C_sep G.pauliType = G.sepCheck.generatedBy)
    (target : Q → ZMod 2) :
    G.transposeXZ.IsExecutable (cssSwapXZ C_sep) target ↔ G.IsExecutable C_sep target := by
  have hSepSwap : cssPauliStabilizer (cssSwapXZ C_sep) G.transposeXZ.pauliType =
      G.transposeXZ.sepCheck.generatedBy := by
    rw [transposeXZ_pauliType, transposeXZ_sepCheck, cssPauliStabilizer_cssSwapXZ,
      PauliType.opp_opp, hSep]
  rw [G.transposeXZ.certified_realizability (cssSwapXZ C_sep) hSepSwap,
    G.certified_realizability C_sep hSep, isSynthesizable_transposeXZ_iff]

/-- Monotonicity of realizability under grammar enrichment (Table 1 and Section 4.2,
`main.tex:434-455, 515-518`): if every row of a baseline seam grammar `G₁` appears among the rows
of an enriched grammar `G₂` (for example, adding fused seam super-checks to the standard seam
family) with the same separated-state constraints, then every parity synthesizable in `G₁` remains
synthesizable in `G₂`. -/
theorem isSynthesizable_of_row_subset {mSeam₁ mSeam₂ mOpp₁ mOpp₂ mRaw₁ mRaw₂ : Type*}
    [Fintype mSeam₁] [Fintype mSeam₂] [Fintype mOpp₁] [Fintype mOpp₂]
    [Fintype mRaw₁] [Fintype mRaw₂]
    (G₁ : SeamGrammar Q mSeam₁ mSep mOpp₁ mRaw₁)
    (G₂ : SeamGrammar Q mSeam₂ mSep mOpp₂ mRaw₂)
    (hSepEq : G₁.sepCheck = G₂.sepCheck)
    (hSub : ∀ i : mSeam₁, ∃ j : mSeam₂, G₂.seamMatrix.row j = G₁.seamMatrix.row i)
    {target : Q → ZMod 2} (hSyn : G₁.IsSynthesizable target) :
    G₂.IsSynthesizable target := by
  rw [isSynthesizable_iff_mem_sup] at hSyn ⊢
  have hle : G₁.seamMatrix.generatedBy ≤ G₂.seamMatrix.generatedBy := by
    rw [Matrix.generatedBy_le_iff]
    intro i
    obtain ⟨j, hj⟩ := hSub i
    rw [← hj]
    exact G₂.seamMatrix.row_mem_generatedBy j
  rw [← hSepEq]
  exact sup_le_sup_right hle _ hSyn

end MainTheorems

end SeamGrammar

section LocalMechanisms

variable {Q : Type*} [Fintype Q]

/-- **Support-preserving ancilla-defect super-stabilizer commutation** (Fig. 2,
`main.tex:264-294`):
When a missing native seam check $e$ is split into two lower-weight same-type gauges $g_1, g_2$
with $e = g_1 \oplus g_2$, and two adjacent opposite-type checks $z_1, z_2$ each anticommute with
both $g_1$ and $g_2$ ($g_i \cdot z_j = 1$ over $\mathrm{GF}(2)$), then:
1. the induced opposite-type super-stabilizer $z_1 \oplus z_2$ commutes with both $g_1$ and $g_2$
   individually as well as with $e$;
2. the reconstructed seam operator $e$ commutes with both $z_1$ and $z_2$. -/
theorem ancilla_repurposing_superStabilizer_commute (P : PauliType)
    (g₁ g₂ z₁ z₂ : Q → ZMod 2)
    (h11 : g₁ ⬝ᵥ z₁ = 1) (h12 : g₁ ⬝ᵥ z₂ = 1)
    (h21 : g₂ ⬝ᵥ z₁ = 1) (h22 : g₂ ⬝ᵥ z₂ = 1) :
    Commute (P.pauliOp g₁) (P.opp.pauliOp (z₁ + z₂)) ∧
    Commute (P.pauliOp g₂) (P.opp.pauliOp (z₁ + z₂)) ∧
    Commute (P.pauliOp (g₁ + g₂)) (P.opp.pauliOp (z₁ + z₂)) ∧
    Commute (P.pauliOp (g₁ + g₂)) (P.opp.pauliOp z₁) ∧
    Commute (P.pauliOp (g₁ + g₂)) (P.opp.pauliOp z₂) := by
  have h11_zero : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [PauliType.commute_pauliOp_opp_iff]
  · rw [dotProduct_add, h11, h12, h11_zero]
  · rw [dotProduct_add, h21, h22, h11_zero]
  · rw [add_dotProduct, dotProduct_add, dotProduct_add, h11, h12, h21, h22, h11_zero, add_zero]
  · rw [add_dotProduct, h11, h21, h11_zero]
  · rw [add_dotProduct, h12, h22, h11_zero]

/-- A fused candidate seam row that has even overlap with every retained opposite-type constraint
`oppCheck.row j` has vanishing syndrome under `oppCheck` and commutes with every retained
opposite-type Pauli operator (`main.tex:300-305, 731-749`). -/
theorem fused_seam_row_commute_of_even_overlap {mOpp : Type*} [DecidableEq Q]
    (P : PauliType) (eFused : Q → ZMod 2) (oppCheck : Matrix mOpp Q (ZMod 2))
    (heven : ∀ j : mOpp,
      Even (QuantumCoding.CSSCode.support eFused ∩
        QuantumCoding.CSSCode.support (oppCheck.row j)).card) :
    oppCheck *ᵥ eFused = 0 ∧
      ∀ j : mOpp, Commute (P.pauliOp eFused) (P.opp.pauliOp (oppCheck.row j)) := by
  have hcomm : ∀ j : mOpp, Commute (P.pauliOp eFused) (P.opp.pauliOp (oppCheck.row j)) :=
    fun j ↦ (PauliType.commute_pauliOp_opp_iff_even_inter P eFused (oppCheck.row j)).mpr (heven j)
  refine ⟨?_, hcomm⟩
  ext j
  have hj := (PauliType.commute_pauliOp_opp_iff P eFused (oppCheck.row j)).mp (hcomm j)
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hj

end LocalMechanisms

end Papers.arxiv_2604_25524
