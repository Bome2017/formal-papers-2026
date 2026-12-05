module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Yan, "Classical Verification of Quantum
   Advantage via Clifford Obfuscation", arXiv:2608.15963, https://arxiv.org/abs/2608.15963.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2608_15963.Defs
public import Papers.arxiv_2608_15963.Gates

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer-State Support Structure and Affine Representation

This module formalizes Section 5.1 and Appendix A.1 of Bin Yan, *"Classical Verification of
Quantum Advantage via Clifford Obfuscation"* (`arXiv:2608.15963`), proving that every pure
stabilizer state has a nonempty affine computational-basis support `S_C ⊆ 𝔽₂^n` of cardinality
`2^r`, uniform output probabilities `2^{-r}` on `S_C` and `0` outside, quarter-turn relative
phases `ω(z) ∈ {±1, ±i}` up to global phase, and an exact binary parity-check description
`S_C = {z : A z = b}` with `rank(A) = n - r`, together with a Clifford circuit family attaining
every support dimension `0 ≤ r ≤ n`.

## Main definitions

* `Papers.arxiv_2608_15963.zeroStabilizerCode`: the canonical maximal stabilizer code generated
  by all pure-$Z$ Pauli operators, stabilizing `|0⟩^{⊗ n}`.
* `Papers.arxiv_2608_15963.stabilizerCodeConj`: image of a stabilizer code under conjugation
  by a Clifford unitary.
* `Papers.arxiv_2608_15963.hadamardPrefix`: Clifford circuit applying Hadamard gates to the
  first `r` qubits of an `n`-qubit register.

## Main results

* `Papers.arxiv_2608_15963.ketZero_isStabilizerState`
* `Papers.arxiv_2608_15963.isStabilizerState_applyUnitary`
* `Papers.arxiv_2608_15963.isStabilizerState_applyUnitary_of_clifford`
* `Papers.arxiv_2608_15963.stabilizerState_unique_upToPhase`
* `Papers.arxiv_2608_15963.stabilizerState_affine_support_structure`
* `Papers.arxiv_2608_15963.stabilizerState_measure_apply`
* `Papers.arxiv_2608_15963.exists_clifford_support_card`

## References

* Bin Yan, *Classical Verification of Quantum Advantage via Clifford Obfuscation*,
  `arXiv:2608.15963`, Section 5.1 and Appendix A.1.
-/

public section

noncomputable section

open Complex Finset Matrix Submodule
open InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2608_15963

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod4_cases (α : ZMod 4) : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by
  revert α; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmod2_fun_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun q ↦ zmod2_add_self (x q)

private lemma zmod2_sub_eq_add {ι : Type*} (x y : ι → ZMod 2) : x - y = x + y := by
  ext q
  have h : ∀ a b : ZMod 2, a - b = a + b := by decide
  exact h (x q) (y q)

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod2_add_self, hv1]

private lemma prod_neg_one_pow_zmod2 {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (∏ a ∈ s, (-1 : ℂ) ^ (f a).val) = (-1 : ℂ) ^ (∑ a ∈ s, f a).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, neg_one_pow_zmod2_add, ih]

private lemma neg_one_pow_zmod2_inj {a b : ZMod 2}
    (h : (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val) : a = b := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [hv1] at h ⊢ <;> norm_num at h

private lemma norm_I_pow (n : ℕ) : ‖(Complex.I : ℂ) ^ n‖ = 1 := by
  simp [norm_pow]

private lemma norm_neg_one_pow (n : ℕ) : ‖(-1 : ℂ) ^ n‖ = 1 := by
  simp [norm_pow]

private lemma quarterTurn_mem (α : ZMod 4) (b : ZMod 2) :
    ((Complex.I : ℂ) ^ α.val * (-1 : ℂ) ^ b.val)⁻¹ ∈
      ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  have h1 : (1 : ZMod 4).val = 1 := by decide
  have h2 : (2 : ZMod 4).val = 2 := by decide
  have h3 : (3 : ZMod 4).val = 3 := by decide
  have hb1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod4_cases α with rfl | rfl | rfl | rfl <;>
    rcases zmod2_cases b with rfl | rfl
  · simp
  · simp [hb1]
  · simp [h1]
  · simp [h1, hb1]
  · simp [h2]
  · simp [h2, hb1]
  · simp [h3, pow_succ]
  · simp [h3, hb1, pow_succ]

/-! ### 1. Stabilizer codes under Clifford unitaries and uniqueness up to phase -/

section StabilizerClifford

/-- The maximal stabilizer code generated by all pure-$Z$ Pauli operators `{ Z^z : z ∈ 𝔽₂^ι }`,
stabilizing the computational-basis state `|0⟩^{⊗ n}`. -/
def zeroStabilizerCode (ι : Type*) [Fintype ι] [DecidableEq ι] : StabilizerCode ι where
  stabilizer :=
    { carrier := { P | P.phase = 0 ∧ P.xVec = 0 }
      mul_mem' := by
        rintro P Q ⟨hPp, hPx⟩ ⟨hQp, hQx⟩
        refine ⟨?_, ?_⟩
        · simp [PauliOp.phase_mul, hPp, hQp, hQx]
        · simp [PauliOp.xVec_mul, hPx, hQx]
      one_mem' := ⟨rfl, rfl⟩
      inv_mem' := by
        rintro P ⟨hPp, hPx⟩
        refine ⟨?_, ?_⟩
        · simp [PauliOp.phase_inv, hPp, hPx]
        · simp [PauliOp.xVec_inv, hPx] }
  comm_stabilizer := by
    rintro P Q ⟨_, hPx⟩ ⟨_, hQx⟩
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [PauliOp.symplecticVec_apply, hPx, hQx]
  negOne_notMem := by
    rintro ⟨hph, _⟩
    simp only [PauliOp.phase_negOne] at hph
    revert hph; decide

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isMaximalStabilizerCode_zeroStabilizerCode :
    IsMaximalStabilizerCode (zeroStabilizerCode ι) := by
  rw [isMaximalStabilizerCode_iff_finrank]
  let e : (ι → ZMod 2) ≃ₗ[ZMod 2] (zeroStabilizerCode ι).symplecticSubspace :=
    { toFun := fun z ↦ ⟨fun q ↦ (0, z q), by
        rw [StabilizerCode.mem_symplecticSubspace_iff]
        exact ⟨PauliOp.pauliZ z, ⟨PauliOp.phase_pauliZ z, PauliOp.xVec_pauliZ z⟩,
          by ext q <;> simp⟩⟩
      map_add' := fun z w ↦ by
        apply Subtype.ext; ext q <;> simp
      map_smul' := fun c z ↦ by
        apply Subtype.ext; ext q <;> simp
      invFun := fun v q ↦ (v.1 q).2
      left_inv := fun z ↦ rfl
      right_inv := fun v ↦ by
        apply Subtype.ext
        obtain ⟨P, ⟨_, hPx⟩, hPv⟩ :=
          (StabilizerCode.mem_symplecticSubspace_iff).mp v.2
        ext q
        · have hq := congrArg Prod.fst (congrFun hPv q)
          simp only [PauliOp.symplecticVec_apply, hPx, Pi.zero_apply] at hq
          exact hq
        · rfl }
  rw [← e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Module.finrank_self, mul_one]

/-- Coordinate action of a Pauli operator on a state vector in `QubitHilbert ι`. -/
theorem pauliOp_toLin_ofLp (P : PauliOp ι) (ψ : QubitHilbert ι) (z : ι → ZMod 2) :
    (P.toLin ψ).ofLp z =
      (Complex.I ^ P.phase.val) *
        (∏ q : ι, (-1 : ℂ) ^ (P.zVec q * (z q + P.xVec q)).val) *
        ψ.ofLp (z + P.xVec) := by
  rw [PauliOp.toLin_def]
  change (P.toMatrix *ᵥ ψ.ofLp) z = _
  rw [Matrix.mulVec, dotProduct]
  have hsingle : (∑ v : ι → ZMod 2, P.toMatrix z v * ψ.ofLp v) =
      P.toMatrix z (z + P.xVec) * ψ.ofLp (z + P.xVec) := by
    refine Finset.sum_eq_single (z + P.xVec) (fun v _ hv ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)
    have hne : z ≠ v + P.xVec := by
      intro hz
      apply hv
      rw [hz, add_assoc, zmod2_fun_add_self, add_zero]
    simp [PauliOp.toMatrix_apply, hne]
  rw [hsingle, PauliOp.toMatrix_apply]
  have hz : z = z + P.xVec + P.xVec := by
    rw [add_assoc, zmod2_fun_add_self, add_zero]
  simp [← hz]

/-- The computational basis state `|0⟩^{⊗ n}` is a pure stabilizer state (`main.tex:308`). -/
theorem ketZero_isStabilizerState : IsStabilizerState (ketZero ι) := by
  rw [isStabilizerState_iff]
  refine ⟨norm_ketZero, zeroStabilizerCode ι, isMaximalStabilizerCode_zeroStabilizerCode, ?_⟩
  rw [StabilizerCode.mem_codeSubspace_iff]
  rintro P ⟨hPp, hPx⟩
  ext z
  rw [pauliOp_toLin_ofLp]
  simp only [hPp, hPx, ZMod.val_zero, pow_zero, one_mul, add_zero, ketZero_ofLp]
  by_cases hz : z = 0
  · subst hz
    simp
  · simp [hz]

/-- Conjugation by a Clifford unitary `U` induces a group homomorphism `PauliOp ι →* PauliOp ι`. -/
private def cliffordConjPauliHom (U : QubitUnitary ι) (hU : IsClifford U) :
    PauliOp ι →* PauliOp ι where
  toFun P := ((isClifford_iff_forall_pauliOp U).mp hU P).choose
  map_one' := by
    apply PauliOp.toMatrix_injective
    have hspec := ((isClifford_iff_forall_pauliOp U).mp hU (1 : PauliOp ι)).choose_spec
    rw [← hspec, pauliConjugate_one_right, PauliOp.toMatrix_one]
  map_mul' P Q := by
    apply PauliOp.toMatrix_injective
    have hP := ((isClifford_iff_forall_pauliOp U).mp hU P).choose_spec
    have hQ := ((isClifford_iff_forall_pauliOp U).mp hU Q).choose_spec
    have hPQ := ((isClifford_iff_forall_pauliOp U).mp hU (P * Q)).choose_spec
    rw [PauliOp.toMatrix_mul, ← hPQ, ← hP, ← hQ, pauliConjugate_mul_right]

private lemma cliffordConjPauliHom_toMatrix (U : QubitUnitary ι) (hU : IsClifford U)
    (P : PauliOp ι) :
    (cliffordConjPauliHom U hU P).toMatrix = pauliConjugate U P :=
  (((isClifford_iff_forall_pauliOp U).mp hU P).choose_spec).symm

private lemma cliffordConjPauliHom_injective (U : QubitUnitary ι) (hU : IsClifford U) :
    Function.Injective (cliffordConjPauliHom U hU) := by
  intro P Q hPQ
  apply PauliOp.toMatrix_injective
  have hm : pauliConjugate U P = pauliConjugate U Q := by
    rw [← cliffordConjPauliHom_toMatrix U hU P, ← cliffordConjPauliHom_toMatrix U hU Q, hPQ]
  have hU1 := unitary_conjTranspose_mul U
  have hU2 := unitary_mul_conjTranspose U
  calc P.toMatrix
      = ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) * P.toMatrix *
          ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) := by
          rw [hU1, Matrix.one_mul, Matrix.mul_one]
    _ = (U : Matrix _ _ ℂ)ᴴ * pauliConjugate U P * (U : Matrix _ _ ℂ) := by
          simp only [pauliConjugate_eq, Matrix.mul_assoc]
    _ = (U : Matrix _ _ ℂ)ᴴ * pauliConjugate U Q * (U : Matrix _ _ ℂ) := by rw [hm]
    _ = ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) * Q.toMatrix *
          ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) := by
          simp only [pauliConjugate_eq, Matrix.mul_assoc]
    _ = Q.toMatrix := by rw [hU1, Matrix.one_mul, Matrix.mul_one]

private lemma cliffordConjPauliHom_negOne (U : QubitUnitary ι) (hU : IsClifford U) :
    cliffordConjPauliHom U hU PauliOp.negOne = PauliOp.negOne := by
  apply PauliOp.toMatrix_injective
  rw [cliffordConjPauliHom_toMatrix, pauliConjugate_eq, PauliOp.toMatrix_negOne, Matrix.mul_neg,
    Matrix.mul_one, Matrix.neg_mul, unitary_mul_conjTranspose]

/-- Image of a stabilizer code `C` under conjugation by a Clifford unitary `U`. -/
def stabilizerCodeConj (U : QubitUnitary ι) (hU : IsClifford U) (C : StabilizerCode ι) :
    StabilizerCode ι where
  stabilizer := C.stabilizer.map (cliffordConjPauliHom U hU)
  comm_stabilizer := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact (C.comm_stabilizer hP hQ).map (cliffordConjPauliHom U hU)
  negOne_notMem := by
    rintro ⟨P, hP, hneg⟩
    have hPeq : P = PauliOp.negOne :=
      cliffordConjPauliHom_injective U hU (hneg.trans (cliffordConjPauliHom_negOne U hU).symm)
    exact C.negOne_notMem (hPeq ▸ hP)

theorem isMaximalStabilizerCode_stabilizerCodeConj (U : QubitUnitary ι) (hU : IsClifford U)
    {C : StabilizerCode ι} (hC : IsMaximalStabilizerCode C) :
    IsMaximalStabilizerCode (stabilizerCodeConj U hU C) := by
  rw [isMaximalStabilizerCode_iff_finrank] at hC ⊢
  have hcard : Nat.card (stabilizerCodeConj U hU C).stabilizer = Nat.card C.stabilizer := by
    let e : C.stabilizer ≃ (stabilizerCodeConj U hU C).stabilizer :=
      Equiv.ofBijective
        (fun P ↦ ⟨cliffordConjPauliHom U hU P.1, ⟨P.1, P.2, rfl⟩⟩)
        ⟨fun P Q h ↦ Subtype.ext (cliffordConjPauliHom_injective U hU (congrArg Subtype.val h)),
          fun ⟨_, P, hP, rfl⟩ ↦ ⟨⟨P, hP⟩, rfl⟩⟩
    exact (Nat.card_congr e).symm
  rw [StabilizerCode.natCard_stabilizer, StabilizerCode.natCard_stabilizer, hC] at hcard
  exact Nat.pow_right_injective (by decide : 1 < 2) hcard

/-- Applying a Clifford unitary to a pure stabilizer state yields a pure stabilizer state. -/
theorem isStabilizerState_applyUnitary {U : QubitUnitary ι} (hU : IsClifford U)
    {ψ : QubitHilbert ι} (hψ : IsStabilizerState ψ) :
    IsStabilizerState (applyUnitary U ψ) := by
  obtain ⟨hnorm, C, hCmax, hψC⟩ := (isStabilizerState_iff ψ).mp hψ
  rw [isStabilizerState_iff]
  refine ⟨by rw [norm_applyUnitary, hnorm], stabilizerCodeConj U hU C,
    isMaximalStabilizerCode_stabilizerCodeConj U hU hCmax, ?_⟩
  rw [StabilizerCode.mem_codeSubspace_iff]
  rintro _ ⟨P, hP, rfl⟩
  have hPψ : P.toLin ψ = ψ := (StabilizerCode.mem_codeSubspace_iff).mp hψC P hP
  ext z
  rw [PauliOp.toLin_def]
  change ((cliffordConjPauliHom U hU P).toMatrix *ᵥ (applyUnitary U ψ).ofLp) z =
    (applyUnitary U ψ).ofLp z
  rw [cliffordConjPauliHom_toMatrix, pauliConjugate_eq, applyUnitary_ofLp, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]
  have hPvec : P.toMatrix *ᵥ ψ.ofLp = ψ.ofLp := by
    ext w
    have := congrArg (fun φ : QubitHilbert ι ↦ φ.ofLp w) hPψ
    simpa [PauliOp.toLin_def] using this
  rw [hPvec]

/-- Every Clifford circuit acting on `|0⟩^{⊗ n}` produces a pure stabilizer state
(`main.tex:207-208, 308`). -/
theorem isStabilizerState_applyUnitary_of_clifford {U : QubitUnitary ι} (hU : IsClifford U) :
    IsStabilizerState (applyUnitary U (ketZero ι)) :=
  isStabilizerState_applyUnitary hU ketZero_isStabilizerState

/-- **Uniqueness of Pure Stabilizer States Up to Global Phase** (`main.tex:306`):
any two unit vectors in the code subspace of a maximal stabilizer code differ by a unit complex
phase. -/
theorem stabilizerState_unique_upToPhase {C : StabilizerCode ι}
    (hC : IsMaximalStabilizerCode C) {ψ φ : QubitHilbert ι}
    (hψ : ψ ∈ C.codeSubspace) (hφ : φ ∈ C.codeSubspace)
    (hψ1 : ‖ψ‖ = 1) (hφ1 : ‖φ‖ = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ φ = u • ψ := by
  have hC0 : C.numLogicalQubits = 0 := by
    have hfr := (isMaximalStabilizerCode_iff_finrank C).mp hC
    rw [C.numLogicalQubits_def, hfr, Nat.sub_self]
  have hdim : Module.finrank ℂ C.codeSubspace = 1 := by
    rw [C.finrank_codeSubspace, hC0, pow_zero]
  let v : C.codeSubspace := ⟨ψ, hψ⟩
  let w : C.codeSubspace := ⟨φ, hφ⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    have hψ0 : ψ = 0 := congrArg Subtype.val h0
    rw [hψ0, norm_zero] at hψ1
    norm_num at hψ1
  have hspan_dim : Module.finrank ℂ (Submodule.span ℂ ({v} : Set C.codeSubspace)) = 1 :=
    finrank_span_singleton hv_ne
  have hspan_top : Submodule.span ℂ ({v} : Set C.codeSubspace) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hspan_dim.trans hdim.symm)
  have hw_mem : w ∈ Submodule.span ℂ ({v} : Set C.codeSubspace) := by
    rw [hspan_top]; exact Submodule.mem_top
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp hw_mem
  have hφ_eq : φ = u • ψ := (congrArg Subtype.val hu).symm
  have hu_norm : ‖u‖ = 1 := by
    have h := congrArg norm hφ_eq
    rw [hφ1, norm_smul, hψ1, mul_one] at h
    exact h.symm
  exact ⟨u, hu_norm, hφ_eq⟩

end StabilizerClifford

/-! ### 2. Affine support, uniform probabilities, and parity-check representation -/

section AffineSupport

private def dotBilin (ι : Type*) [Fintype ι] :
    LinearMap.BilinForm (ZMod 2) (ι → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun u v ↦ ∑ q : ι, u q * v q)
    (fun u v w ↦ by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun u v w ↦ by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum])

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma dotBilin_apply (u v : ι → ZMod 2) :
    dotBilin ι u v = ∑ q : ι, u q * v q := rfl

omit [DecidableEq ι] in
private lemma nondegenerate_dotBilin : (dotBilin ι).Nondegenerate := by
  classical
  have hleft : ∀ u : ι → ZMod 2, (∀ v, dotBilin ι u v = 0) → u = 0 := by
    intro u hu
    ext q₀
    have h1 := hu (Pi.single q₀ 1)
    rw [dotBilin_apply, Finset.sum_eq_single q₀] at h1
    · simpa using h1
    · intro q _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ q₀)).elim
  refine ⟨hleft, fun v hv ↦ hleft v fun u ↦ ?_⟩
  have hcomm : dotBilin ι v u = dotBilin ι u v :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm]; exact hv u

/-- **Stabilizer-State Affine Support, Uniform Distribution, and Parity-Check Structure**
(Section 5.1 & Appendix A.1, `main.tex:208-219, 310-336`):
For every pure stabilizer state `ψ` on `n = |ι|` qubits, there exists a nonempty affine subspace
`S ⊆ 𝔽₂^ι` of dimension `r ≤ n` such that:
1. `stateSupport ψ = S` and `|stateSupport ψ| = 2^r`;
2. there exist `A : Matrix (Fin (n - r)) ι (ZMod 2)` of rank `n - r` and `b : Fin (n - r) → ZMod 2`
   such that `z ∈ stateSupport ψ ↔ A *ᵥ z = b`;
3. `ψ = u • (√(2^r))⁻¹ • ∑_{z ∈ stateSupport ψ} ω(z) |z⟩` for some global phase `‖u‖ = 1` and
   relative phases `ω(z) ∈ {1, -1, i, -i}`;
4. `‖ψ(z)‖^2 = 2^{-r}` for `z ∈ stateSupport ψ` and `0` otherwise. -/
theorem stabilizerState_affine_support_structure {ψ : QubitHilbert ι}
    (hψ : IsStabilizerState ψ) :
    ∃ (S : AffineSubspace (ZMod 2) (ι → ZMod 2)),
      (S : Set (ι → ZMod 2)).Nonempty ∧
      (∀ z, z ∈ stateSupport ψ ↔ z ∈ S) ∧
      let r := Module.finrank (ZMod 2) S.direction
      r ≤ Fintype.card ι ∧
      (stateSupport ψ).card = 2 ^ r ∧
      (∃ (A : Matrix (Fin (Fintype.card ι - r)) ι (ZMod 2))
         (b : Fin (Fintype.card ι - r) → ZMod 2),
        A.rank = Fintype.card ι - r ∧ ∀ z, z ∈ stateSupport ψ ↔ A *ᵥ z = b) ∧
      (∃ (u : ℂ) (ω : (ι → ZMod 2) → ℂ),
        ‖u‖ = 1 ∧
        (∀ z, ω z ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) ∧
        ψ = u • ((Real.sqrt ((2 : ℝ) ^ r) : ℂ)⁻¹ •
          ∑ z ∈ stateSupport ψ, ω z • Cslib.Quantum.ket z)) ∧
      (∀ z, ‖ψ.ofLp z‖ ^ 2 = if z ∈ stateSupport ψ then ((2 : ℝ) ^ r)⁻¹ else 0) := by
  obtain ⟨hnorm, C, hCmax, hψC⟩ := (isStabilizerState_iff ψ).mp hψ
  have hCdim : Module.finrank (ZMod 2) C.symplecticSubspace = Fintype.card ι :=
    (isMaximalStabilizerCode_iff_finrank C).mp hCmax
  let projX : C.symplecticSubspace →ₗ[ZMod 2] (ι → ZMod 2) :=
    { toFun := fun v q ↦ (v.1 q).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let V_X : Submodule (ZMod 2) (ι → ZMod 2) := LinearMap.range projX
  let K_Z : Submodule (ZMod 2) (ι → ZMod 2) :=
    { carrier := { k | (fun q ↦ ((0 : ZMod 2), k q)) ∈ C.symplecticSubspace }
      add_mem' := fun {a b} ha hb ↦ by
        have hab := C.symplecticSubspace.add_mem ha hb
        have heq : (fun q ↦ ((0 : ZMod 2), (a + b) q)) =
            (fun q ↦ ((0 : ZMod 2), a q)) + (fun q ↦ ((0 : ZMod 2), b q)) := by
          ext q <;> simp
        change (fun q ↦ ((0 : ZMod 2), (a + b) q)) ∈ C.symplecticSubspace
        rw [heq]; exact hab
      zero_mem' := by
        change (fun q ↦ ((0 : ZMod 2), (0 : ι → ZMod 2) q)) ∈ C.symplecticSubspace
        exact C.symplecticSubspace.zero_mem
      smul_mem' := fun c {a} ha ↦ by
        have hca := C.symplecticSubspace.smul_mem c ha
        have heq : (fun q ↦ ((0 : ZMod 2), (c • a) q)) =
            c • (fun q ↦ ((0 : ZMod 2), a q)) := by
          ext q <;> simp
        change (fun q ↦ ((0 : ZMod 2), (c • a) q)) ∈ C.symplecticSubspace
        rw [heq]; exact hca }
  have hVX_mem : ∀ x : ι → ZMod 2, x ∈ V_X ↔ ∃ P ∈ C.stabilizer, P.xVec = x := by
    intro x
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨P, hP, hPv⟩ := (StabilizerCode.mem_symplecticSubspace_iff).mp v.2
      refine ⟨P, hP, funext fun q ↦ ?_⟩
      have hq := congrArg Prod.fst (congrFun hPv q)
      rw [PauliOp.symplecticVec_apply] at hq
      exact hq
    · rintro ⟨P, hP, rfl⟩
      exact ⟨⟨P.symplecticVec, (StabilizerCode.mem_symplecticSubspace_iff).mpr ⟨P, hP, rfl⟩⟩,
        funext fun q ↦ by simp [projX]⟩
  have hKZ_mem : ∀ k : ι → ZMod 2, k ∈ K_Z ↔ ∃ Q ∈ C.stabilizer, Q.xVec = 0 ∧ Q.zVec = k := by
    intro k
    constructor
    · intro hk
      obtain ⟨Q, hQ, hQv⟩ := (StabilizerCode.mem_symplecticSubspace_iff).mp hk
      refine ⟨Q, hQ, funext fun q ↦ ?_, funext fun q ↦ ?_⟩
      · have hq := congrArg Prod.fst (congrFun hQv q)
        rw [PauliOp.symplecticVec_apply] at hq
        exact hq
      · have hq := congrArg Prod.snd (congrFun hQv q)
        rw [PauliOp.symplecticVec_apply] at hq
        exact hq
    · rintro ⟨Q, hQ, hQx, hQz⟩
      change (fun q ↦ ((0 : ZMod 2), k q)) ∈ C.symplecticSubspace
      rw [show (fun q ↦ ((0 : ZMod 2), k q)) = Q.symplecticVec from by
        ext q <;> simp [PauliOp.symplecticVec_apply, hQx, hQz]]
      exact (StabilizerCode.mem_symplecticSubspace_iff).mpr ⟨Q, hQ, rfl⟩
  have hker_equiv : K_Z ≃ₗ[ZMod 2] LinearMap.ker projX :=
    { toFun := fun k ↦ ⟨⟨fun q ↦ (0, k.1 q), k.2⟩, rfl⟩
      map_add' := fun _ _ ↦ by apply Subtype.ext; apply Subtype.ext; ext q <;> simp
      map_smul' := fun _ _ ↦ by apply Subtype.ext; apply Subtype.ext; ext q <;> simp
      invFun := fun v ↦ ⟨fun q ↦ (v.1.1 q).2, by
        change (fun q ↦ ((0 : ZMod 2), (v.1.1 q).2)) ∈ C.symplecticSubspace
        have h0 : ∀ q, (v.1.1 q).1 = 0 := fun q ↦ congrFun v.2 q
        have heq : (fun q ↦ ((0 : ZMod 2), (v.1.1 q).2)) = v.1.1 := by
          ext q
          · exact (h0 q).symm
          · rfl
        rw [heq]; exact v.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by
        apply Subtype.ext; apply Subtype.ext; ext q
        · exact (congrFun v.2 q).symm
        · rfl }
  have hdim_add : Module.finrank (ZMod 2) V_X + Module.finrank (ZMod 2) K_Z = Fintype.card ι := by
    rw [hker_equiv.finrank_eq, LinearMap.finrank_range_add_finrank_ker projX, hCdim]
  have hVX_le_orth : V_X ≤ (dotBilin ι).orthogonal K_Z := by
    intro x hx k hk
    obtain ⟨P, hP, rfl⟩ := (hVX_mem x).mp hx
    obtain ⟨Q, hQ, hQx, rfl⟩ := (hKZ_mem k).mp hk
    have hcomm := (PauliOp.commute_iff_symplecticInner_eq_zero P Q).mp (C.comm_stabilizer hP hQ)
    rw [dotBilin_apply]
    have heq : (∑ q : ι, Q.zVec q * P.xVec q) =
        PauliOp.symplecticInner P.symplecticVec Q.symplecticVec := by
      rw [PauliOp.symplecticInner_def]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [PauliOp.symplecticVec_apply, hQx, mul_comm]
    rw [heq, hcomm]
  have hdim_orth : Module.finrank (ZMod 2) ((dotBilin ι).orthogonal K_Z) =
      Module.finrank (ZMod 2) V_X := by
    rw [(dotBilin ι).finrank_orthogonal nondegenerate_dotBilin]
    have hpi : Module.finrank (ZMod 2) (ι → ZMod 2) = Fintype.card ι := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Module.finrank_self, mul_one]
    rw [hpi]; omega
  have hVX_eq_orth : V_X = (dotBilin ι).orthogonal K_Z :=
    Submodule.eq_of_le_of_finrank_eq hVX_le_orth hdim_orth.symm
  -- Action of stabilizer elements on amplitudes
  have hstab_act : ∀ P ∈ C.stabilizer, ∀ z : ι → ZMod 2,
      ψ.ofLp z = (Complex.I ^ P.phase.val) *
        ((-1 : ℂ) ^ (∑ q : ι, P.zVec q * (z q + P.xVec q)).val) *
        ψ.ofLp (z + P.xVec) := by
    intro P hP z
    have hPψ : P.toLin ψ = ψ := (StabilizerCode.mem_codeSubspace_iff).mp hψC P hP
    have hcoord := congrArg (fun φ : QubitHilbert ι ↦ φ.ofLp z) hPψ
    rw [pauliOp_toLin_ofLp, prod_neg_one_pow_zmod2] at hcoord
    exact hcoord.symm
  have hstab_norm : ∀ P ∈ C.stabilizer, ∀ z : ι → ZMod 2,
      ‖ψ.ofLp (z + P.xVec)‖ = ‖ψ.ofLp z‖ := by
    intro P hP z
    have h := congrArg norm (hstab_act P hP z)
    rw [norm_mul, norm_mul, norm_I_pow, norm_neg_one_pow, one_mul, one_mul] at h
    exact h.symm
  have hZ_constraint : ∀ Q ∈ C.stabilizer, Q.xVec = 0 →
      ∀ z₁ ∈ stateSupport ψ, ∀ z₂ ∈ stateSupport ψ,
        dotBilin ι Q.zVec (z₁ + z₂) = 0 := by
    intro Q hQ hQx z₁ hz₁ z₂ hz₂
    have hz₁_ne : ψ.ofLp z₁ ≠ 0 := mem_stateSupport_iff.mp hz₁
    have hz₂_ne : ψ.ofLp z₂ ≠ 0 := mem_stateSupport_iff.mp hz₂
    have h1 := hstab_act Q hQ z₁
    have h2 := hstab_act Q hQ z₂
    simp only [hQx, Pi.zero_apply, add_zero] at h1 h2
    have hI_ne : (Complex.I : ℂ) ^ Q.phase.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hc1 : (Complex.I ^ Q.phase.val) * (-1 : ℂ) ^ (∑ q : ι, Q.zVec q * z₁ q).val = 1 := by
      have : ((Complex.I ^ Q.phase.val) * (-1 : ℂ) ^ (∑ q : ι, Q.zVec q * z₁ q).val) *
          ψ.ofLp z₁ = 1 * ψ.ofLp z₁ := by rw [one_mul, ← h1]
      exact mul_right_cancel₀ hz₁_ne this
    have hc2 : (Complex.I ^ Q.phase.val) * (-1 : ℂ) ^ (∑ q : ι, Q.zVec q * z₂ q).val = 1 := by
      have : ((Complex.I ^ Q.phase.val) * (-1 : ℂ) ^ (∑ q : ι, Q.zVec q * z₂ q).val) *
          ψ.ofLp z₂ = 1 * ψ.ofLp z₂ := by rw [one_mul, ← h2]
      exact mul_right_cancel₀ hz₂_ne this
    have heq_pow : (-1 : ℂ) ^ (∑ q : ι, Q.zVec q * z₁ q).val =
        (-1 : ℂ) ^ (∑ q : ι, Q.zVec q * z₂ q).val :=
      mul_left_cancel₀ hI_ne (hc1.trans hc2.symm)
    have hsum_eq : (∑ q : ι, Q.zVec q * z₁ q) = ∑ q : ι, Q.zVec q * z₂ q :=
      neg_one_pow_zmod2_inj heq_pow
    rw [dotBilin_apply]
    simp_rw [Pi.add_apply, mul_add]
    rw [Finset.sum_add_distrib, hsum_eq, zmod2_add_self]
  -- Pick a basepoint z₀ ∈ stateSupport ψ
  have hsupp_ne : (stateSupport ψ).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ψ = 0 := by
      ext z
      by_contra hz
      have hmem : z ∈ stateSupport ψ := mem_stateSupport_iff.mpr hz
      rw [hne] at hmem
      exact Finset.notMem_empty z hmem
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨z₀, hz₀⟩ := hsupp_ne
  let S : AffineSubspace (ZMod 2) (ι → ZMod 2) := AffineSubspace.mk' z₀ V_X
  have hS_dir : S.direction = V_X := AffineSubspace.direction_mk' z₀ V_X
  have hS_ne : (S : Set (ι → ZMod 2)).Nonempty := AffineSubspace.mk'_nonempty z₀ V_X
  have hmem_S_iff : ∀ z : ι → ZMod 2, z ∈ S ↔ z + z₀ ∈ V_X := by
    intro z
    rw [AffineSubspace.mem_mk', vsub_eq_sub, zmod2_sub_eq_add]
  have hsupp_iff : ∀ z : ι → ZMod 2, z ∈ stateSupport ψ ↔ z ∈ S := by
    intro z
    rw [hmem_S_iff]
    constructor
    · intro hz
      rw [hVX_eq_orth, LinearMap.BilinForm.mem_orthogonal_iff]
      intro k hk
      obtain ⟨Q, hQ, hQx, rfl⟩ := (hKZ_mem k).mp hk
      exact hZ_constraint Q hQ hQx z hz z₀ hz₀
    · intro hzV
      obtain ⟨P, hP, hPx⟩ := (hVX_mem (z + z₀)).mp hzV
      have hzeq : z₀ + P.xVec = z := by
        rw [hPx, add_comm z z₀, ← add_assoc, zmod2_fun_add_self, zero_add]
      have hnz : ‖ψ.ofLp z‖ = ‖ψ.ofLp z₀‖ := by
        rw [← hzeq, hstab_norm P hP z₀]
      rw [mem_stateSupport_iff]
      intro h0
      rw [h0, norm_zero] at hnz
      exact (mem_stateSupport_iff.mp hz₀) (norm_eq_zero.mp hnz.symm)
  -- Cardinality = 2^r
  set r : ℕ := Module.finrank (ZMod 2) S.direction with hr_def
  have hr_eq : r = Module.finrank (ZMod 2) V_X := by rw [hr_def, hS_dir]
  have hr_le : r ≤ Fintype.card ι := by omega
  have hcard_supp : (stateSupport ψ).card = 2 ^ r := by
    let eSupp : { z : ι → ZMod 2 // z ∈ stateSupport ψ } ≃ V_X :=
      { toFun := fun z ↦ ⟨z.1 + z₀, (hmem_S_iff z.1).mp ((hsupp_iff z.1).mp z.2)⟩
        invFun := fun v ↦ ⟨v.1 + z₀, (hsupp_iff (v.1 + z₀)).mpr
          ((hmem_S_iff (v.1 + z₀)).mpr
            (by rw [add_assoc, zmod2_fun_add_self, add_zero]; exact v.2))⟩
        left_inv := fun z ↦ Subtype.ext (by
          change z.1 + z₀ + z₀ = z.1
          rw [add_assoc, zmod2_fun_add_self, add_zero])
        right_inv := fun v ↦ Subtype.ext (by
          change v.1 + z₀ + z₀ = v.1
          rw [add_assoc, zmod2_fun_add_self, add_zero]) }
    have hcard_nat : Nat.card { z : ι → ZMod 2 // z ∈ stateSupport ψ } = 2 ^ r := by
      rw [Nat.card_congr eSupp,
        Nat.card_congr (Module.finBasis (ZMod 2) V_X).equivFun.toEquiv,
        Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, hr_eq]
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard_nat
    exact hcard_nat
  -- Constant amplitude norm on support: ‖ψ(z)‖^2 = 2^{-r}
  have hnorm_eq : ∀ z ∈ stateSupport ψ, ‖ψ.ofLp z‖ = ‖ψ.ofLp z₀‖ := by
    intro z hz
    have hzV : z + z₀ ∈ V_X := (hmem_S_iff z).mp ((hsupp_iff z).mp hz)
    obtain ⟨P, hP, hPx⟩ := (hVX_mem (z + z₀)).mp hzV
    have hzeq : z₀ + P.xVec = z := by
      rw [hPx, add_comm z z₀, ← add_assoc, zmod2_fun_add_self, zero_add]
    rw [← hzeq, hstab_norm P hP z₀]
  have hnorm_sq_z0 : ‖ψ.ofLp z₀‖ ^ 2 = ((2 : ℝ) ^ r)⁻¹ := by
    have hsum1 : ∑ z : ι → ZMod 2, ‖ψ.ofLp z‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hnorm, one_pow]
    have hsum2 : (∑ z : ι → ZMod 2, ‖ψ.ofLp z‖ ^ 2) =
        ∑ z ∈ stateSupport ψ, ‖ψ.ofLp z‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
      have hz0 : ψ.ofLp z = 0 := not_ne_iff.mp (fun h ↦ hz (mem_stateSupport_iff.mpr h))
      rw [hz0, norm_zero, zero_pow two_ne_zero]
    rw [hsum2] at hsum1
    have hsum3 : (∑ z ∈ stateSupport ψ, ‖ψ.ofLp z‖ ^ 2) =
        ((2 : ℝ) ^ r) * ‖ψ.ofLp z₀‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun z hz ↦ by rw [hnorm_eq z hz], Finset.sum_const,
        hcard_supp, nsmul_eq_mul]
      push_cast; rfl
    rw [hsum3] at hsum1
    have hpow_ne : ((2 : ℝ) ^ r) ≠ 0 := pow_ne_zero r two_ne_zero
    field_simp [hpow_ne]
    linarith
  have hprob : ∀ z, ‖ψ.ofLp z‖ ^ 2 = if z ∈ stateSupport ψ then ((2 : ℝ) ^ r)⁻¹ else 0 := by
    intro z
    by_cases hz : z ∈ stateSupport ψ
    · simp only [hz, ↓reduceIte, hnorm_eq z hz, hnorm_sq_z0]
    · simp only [hz, ↓reduceIte]
      have hz0 : ψ.ofLp z = 0 := not_ne_iff.mp (fun h ↦ hz (mem_stateSupport_iff.mpr h))
      rw [hz0, norm_zero, zero_pow two_ne_zero]
  -- Parity-check matrix A (rank n - r) and vector b
  have hparity : ∃ (A : Matrix (Fin (Fintype.card ι - r)) ι (ZMod 2))
      (b : Fin (Fintype.card ι - r) → ZMod 2),
      A.rank = Fintype.card ι - r ∧ ∀ z, z ∈ stateSupport ψ ↔ A *ᵥ z = b := by
    have hKZ_dim : Module.finrank (ZMod 2) K_Z = Fintype.card ι - r := by omega
    let bKZ := Module.finBasis (ZMod 2) K_Z
    let eIdx : Fin (Fintype.card ι - r) ≃ Fin (Module.finrank (ZMod 2) K_Z) :=
      finCongr hKZ_dim.symm
    let A : Matrix (Fin (Fintype.card ι - r)) ι (ZMod 2) :=
      fun i q ↦ (bKZ (eIdx i) : ι → ZMod 2) q
    let b : Fin (Fintype.card ι - r) → ZMod 2 := A *ᵥ z₀
    have hspan_row : Submodule.span (ZMod 2) (Set.range A.row) = K_Z := by
      have hrange : Set.range A.row = Set.range (fun j ↦ (bKZ j : ι → ZMod 2)) := by
        ext v
        simp only [Set.mem_range]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨eIdx i, rfl⟩
        · rintro ⟨j, rfl⟩; exact ⟨eIdx.symm j, by simp [A, Matrix.row]⟩
      rw [hrange]
      have hmap := congrArg (Submodule.map K_Z.subtype) bKZ.span_eq
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at hmap
      exact hmap
    have hrank : A.rank = Fintype.card ι - r := by
      rw [Matrix.rank_eq_finrank_span_row, hspan_row, hKZ_dim]
    refine ⟨A, b, hrank, fun z ↦ ?_⟩
    rw [hsupp_iff, hmem_S_iff, hVX_eq_orth, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro horth
      ext i
      have hrow_mem : A.row i ∈ K_Z := (bKZ (eIdx i)).2
      have hdot := horth (A.row i) hrow_mem
      rw [dotBilin_apply] at hdot
      simp_rw [Pi.add_apply, mul_add] at hdot
      rw [Finset.sum_add_distrib] at hdot
      have hzero : (A *ᵥ z) i + b i = 0 := hdot
      have h1 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      exact h1 ((A *ᵥ z) i) (b i) hzero
    · intro hAz k hk
      rw [← hspan_row] at hk
      refine Submodule.span_induction (p := fun k _ ↦ dotBilin ι k (z + z₀) = 0) ?_ ?_ ?_ ?_ hk
      · rintro _ ⟨i, rfl⟩
        rw [dotBilin_apply]
        simp_rw [Pi.add_apply, mul_add]
        rw [Finset.sum_add_distrib]
        have hi : (A *ᵥ z) i = b i := congrFun hAz i
        change (A *ᵥ z) i + b i = 0
        rw [hi, zmod2_add_self]
      · rw [map_zero (dotBilin ι), LinearMap.zero_apply]
      · intro x y _ _ hx hy
        rw [map_add (dotBilin ι) x y, LinearMap.add_apply, hx, hy, add_zero]
      · intro c x _ hx
        rw [map_smul (dotBilin ι) c x, LinearMap.smul_apply, hx, smul_zero]
  -- Exact state expansion with global phase u and quarter-turn ω(z) ∈ {±1, ±i}
  have hexp : ∃ (u : ℂ) (ω : (ι → ZMod 2) → ℂ),
      ‖u‖ = 1 ∧
      (∀ z, ω z ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) ∧
      ψ = u • ((Real.sqrt ((2 : ℝ) ^ r) : ℂ)⁻¹ •
        ∑ z ∈ stateSupport ψ, ω z • Cslib.Quantum.ket z) := by
    have hnorm_z0_pos : 0 < ‖ψ.ofLp z₀‖ := norm_pos_iff.mpr (mem_stateSupport_iff.mp hz₀)
    have hnorm_z0_eq : ‖ψ.ofLp z₀‖ = (Real.sqrt ((2 : ℝ) ^ r))⁻¹ := by
      have hsq : ‖ψ.ofLp z₀‖ ^ 2 = ((Real.sqrt ((2 : ℝ) ^ r))⁻¹) ^ 2 := by
        rw [inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r), hnorm_sq_z0]
      nlinarith [sq_nonneg (‖ψ.ofLp z₀‖ - (Real.sqrt ((2 : ℝ) ^ r))⁻¹),
        inv_nonneg.mpr (Real.sqrt_nonneg ((2 : ℝ) ^ r))]
    let u : ℂ := ψ.ofLp z₀ / (‖ψ.ofLp z₀‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hnorm_z0_pos),
        div_self (ne_of_gt hnorm_z0_pos)]
    have hz0_eq : ψ.ofLp z₀ = u * (Real.sqrt ((2 : ℝ) ^ r) : ℂ)⁻¹ := by
      have hne : (‖ψ.ofLp z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_z0_pos)
      calc ψ.ofLp z₀
          = u * (‖ψ.ofLp z₀‖ : ℂ) := (div_mul_cancel₀ _ hne).symm
        _ = u * (Real.sqrt ((2 : ℝ) ^ r) : ℂ)⁻¹ := by
            rw [hnorm_z0_eq, Complex.ofReal_inv]
    let ω : (ι → ZMod 2) → ℂ := fun z ↦
      if hz : z ∈ stateSupport ψ then
        let hV : ∃ P ∈ C.stabilizer, P.xVec = z + z₀ :=
          (hVX_mem (z + z₀)).mp ((hmem_S_iff z).mp ((hsupp_iff z).mp hz))
        let P : PauliOp ι := hV.choose
        ((Complex.I ^ P.phase.val) *
          ((-1 : ℂ) ^ (∑ q : ι, P.zVec q * (z₀ q + P.xVec q)).val))⁻¹
      else 1
    have hω_mem : ∀ z, ω z ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
      intro z
      by_cases hz : z ∈ stateSupport ψ
      · simp only [ω, hz, ↓reduceDIte]
        exact quarterTurn_mem _ _
      · simp only [ω, hz, ↓reduceDIte]
        left; rfl
    refine ⟨u, ω, hu_norm, hω_mem, ?_⟩
    ext z
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply, Cslib.Quantum.ket_apply]
    by_cases hz : z ∈ stateSupport ψ
    · have hsum_z : (∑ y ∈ stateSupport ψ, ω y * (if z = y then (1 : ℂ) else 0)) = ω z := by
        rw [Finset.sum_eq_single z]
        · simp
        · intro y _ hyz; simp [Ne.symm hyz]
        · intro h; exact (h hz).elim
      rw [hsum_z]
      have hV : ∃ P ∈ C.stabilizer, P.xVec = z + z₀ :=
        (hVX_mem (z + z₀)).mp ((hmem_S_iff z).mp ((hsupp_iff z).mp hz))
      set P : PauliOp ι := hV.choose
      have hP : P ∈ C.stabilizer := hV.choose_spec.1
      have hPx : P.xVec = z + z₀ := hV.choose_spec.2
      have hωz : ω z = ((Complex.I ^ P.phase.val) *
          ((-1 : ℂ) ^ (∑ q : ι, P.zVec q * (z₀ q + P.xVec q)).val))⁻¹ := by
        simp only [ω, hz, ↓reduceDIte, P]
      have hact := hstab_act P hP z₀
      have hzeq : z₀ + P.xVec = z := by
        rw [hPx, add_comm z z₀, ← add_assoc, zmod2_fun_add_self, zero_add]
      rw [hzeq] at hact
      set c : ℂ := (Complex.I ^ P.phase.val) *
        ((-1 : ℂ) ^ (∑ q : ι, P.zVec q * (z₀ q + P.xVec q)).val)
      have hc_ne : c ≠ 0 := by
        apply mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
        exact pow_ne_zero _ (by norm_num)
      have hψz : ψ.ofLp z = c⁻¹ * ψ.ofLp z₀ := by
        calc ψ.ofLp z = c⁻¹ * (c * ψ.ofLp z) := by rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
          _ = c⁻¹ * ψ.ofLp z₀ := by rw [← hact]
      rw [hψz, hz0_eq, hωz]
      ring
    · have hsum_z : (∑ y ∈ stateSupport ψ, ω y * (if z = y then (1 : ℂ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hne : z ≠ y := fun h ↦ hz (h ▸ hy)
        simp [hne]
      rw [hsum_z, mul_zero, mul_zero]
      exact not_ne_iff.mp (fun h ↦ hz (mem_stateSupport_iff.mpr h))
  exact ⟨S, hS_ne, hsupp_iff, hr_le, hcard_supp, hparity, hexp, hprob⟩

/-- Ideal measurement PMF of a pure stabilizer state with support size `2^r` is uniform `2^{-r}`
on `stateSupport ψ` and `0` outside (`main.tex:214-218, 325-329`). -/
theorem stabilizerState_measure_apply {ψ : QubitHilbert ι} (hψ : IsStabilizerState ψ)
    {r : ℕ} (hcard : (stateSupport ψ).card = 2 ^ r) (z : ι → ZMod 2) :
    (Cslib.Quantum.measure ψ ((isStabilizerState_iff ψ).mp hψ).1 z).toReal =
      if z ∈ stateSupport ψ then ((2 : ℝ) ^ r)⁻¹ else 0 := by
  obtain ⟨S, _, _, _, hcard', _, _, hprob⟩ := stabilizerState_affine_support_structure hψ
  have hr : Module.finrank (ZMod 2) S.direction = r :=
    Nat.pow_right_injective (by decide : 1 < 2) (hcard'.symm.trans hcard)
  rw [Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _), hprob z, hr]

end AffineSupport

/-! ### 3. Clifford circuits achieving every support dimension `0 ≤ r ≤ n` -/

section SupportDimensionControl

/-- Clifford circuit applying a Hadamard gate to every qubit `q : Fin n` with `q.1 < k`. -/
def hadamardPrefix (n : ℕ) : ℕ → QubitUnitary (Fin n)
  | 0 => 1
  | k + 1 =>
    if h : k < n then
      hadamardGate ⟨k, h⟩ * hadamardPrefix n k
    else
      hadamardPrefix n k

theorem isClifford_hadamardPrefix (n k : ℕ) : IsClifford (hadamardPrefix n k) := by
  induction k with
  | zero => exact isClifford_one
  | succ k ih =>
    rw [hadamardPrefix]
    split_ifs with h
    · exact isClifford_mul (isClifford_hadamardGate (⟨k, h⟩ : Fin n)) ih
    · exact ih

private lemma hadamardPrefix_apply_ketZero (n : ℕ) :
    ∀ k : ℕ, k ≤ n → ∀ z : Fin n → ZMod 2,
      (applyUnitary (hadamardPrefix n k) (ketZero (Fin n))).ofLp z =
        if (∀ q : Fin n, k ≤ q.1 → z q = 0) then ((Real.sqrt 2 : ℂ)⁻¹) ^ k else 0
  | 0, _, z => by
    simp only [hadamardPrefix, applyUnitary_one, ketZero_ofLp, Nat.zero_le, forall_const, pow_zero]
    have hiff : (z = 0) ↔ (∀ q : Fin n, z q = 0) := ⟨fun h q ↦ by rw [h]; rfl, fun h ↦ funext h⟩
    by_cases hz : z = 0
    · simp [hz]
    · have hnot : ¬ ∀ q : Fin n, z q = 0 := fun h ↦ hz (hiff.mpr h)
      simp [hz, hnot]
  | k + 1, hk, z => by
    have hkn : k < n := Nat.lt_of_succ_le hk
    have ih := hadamardPrefix_apply_ketZero n k (Nat.le_of_succ_le hk)
    rw [hadamardPrefix]
    simp only [hkn, ↓reduceDIte]
    rw [applyUnitary_mul, applyUnitary_hadamardGate_ofLp]
    rw [ih (Function.update z ⟨k, hkn⟩ 0), ih (Function.update z ⟨k, hkn⟩ 1)]
    have h1_not : ¬ ∀ q : Fin n, k ≤ q.1 → Function.update z ⟨k, hkn⟩ 1 q = 0 := by
      intro h
      have := h ⟨k, hkn⟩ (le_refl k)
      simp at this
    have h0_iff : (∀ q : Fin n, k ≤ q.1 → Function.update z ⟨k, hkn⟩ 0 q = 0) ↔
        (∀ q : Fin n, k + 1 ≤ q.1 → z q = 0) := by
      constructor
      · intro h q hq
        have hne : q ≠ ⟨k, hkn⟩ := by
          intro heq; subst heq; dsimp only at hq; omega
        have := h q (by omega)
        simpa [Function.update_of_ne hne] using this
      · intro h q hq
        by_cases heq : q = ⟨k, hkn⟩
        · subst heq; simp
        · have hlt : k + 1 ≤ q.1 := by
            have hval : q.1 ≠ k := fun hv ↦ heq (Fin.ext hv)
            omega
          simpa [Function.update_of_ne heq] using h q hlt
    simp only [h1_not, ↓reduceIte, mul_zero, add_zero]
    split_ifs with h1 h2 h2
    · rw [pow_succ']
    · exact (h2 (h0_iff.mp h1)).elim
    · exact (h1 (h0_iff.mpr h2)).elim
    · rw [mul_zero]

/-- **Arbitrary Support Dimension Control** (Section 5.1, `main.tex:247`):
for any `n : ℕ` and any target support dimension `r ≤ n`, there exists a Clifford unitary
`U_C : QubitUnitary (Fin n)` whose output stabilizer state `U_C |0⟩^{⊗ n}` has computational-basis
support of cardinality `2 ^ r`. -/
theorem exists_clifford_support_card (n r : ℕ) (hr : r ≤ n) :
    ∃ U : QubitUnitary (Fin n),
      IsClifford U ∧ (stateSupport (applyUnitary U (ketZero (Fin n)))).card = 2 ^ r := by
  refine ⟨hadamardPrefix n r, isClifford_hadamardPrefix n r, ?_⟩
  have hne_coeff : ((Real.sqrt 2 : ℂ)⁻¹) ^ r ≠ 0 := by
    apply pow_ne_zero
    apply inv_ne_zero
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hmem_iff : ∀ z : Fin n → ZMod 2,
      z ∈ stateSupport (applyUnitary (hadamardPrefix n r) (ketZero (Fin n))) ↔
        ∀ q : Fin n, r ≤ q.1 → z q = 0 := by
    intro z
    rw [mem_stateSupport_iff, hadamardPrefix_apply_ketZero n r hr z]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ hne_coeff⟩
    · exact ⟨fun h0 ↦ (h0 rfl).elim, fun hh ↦ (h hh).elim⟩
  let e : { z : Fin n → ZMod 2 //
        z ∈ stateSupport (applyUnitary (hadamardPrefix n r) (ketZero (Fin n))) } ≃
      (Fin r → ZMod 2) :=
    { toFun := fun z i ↦ z.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩
      invFun := fun f ↦ ⟨fun q ↦ if hq : q.1 < r then f ⟨q.1, hq⟩ else 0, by
        rw [hmem_iff]
        intro q hq
        have hnot : ¬ q.1 < r := not_lt.mpr hq
        simp [hnot]⟩
      left_inv := fun z ↦ by
        apply Subtype.ext; ext q
        by_cases hq : q.1 < r
        · simp [hq]
        · have hge : r ≤ q.1 := not_lt.mp hq
          have hz0 : z.1 q = 0 := (hmem_iff z.1).mp z.2 q hge
          simp [hq, hz0]
      right_inv := fun f ↦ by
        ext i
        simp [i.2] }
  have hcard : Fintype.card { z : Fin n → ZMod 2 //
      z ∈ stateSupport (applyUnitary (hadamardPrefix n r) (ketZero (Fin n))) } = 2 ^ r := by
    rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simpa only [Fintype.card_coe] using hcard

end SupportDimensionControl

end Papers.arxiv_2608_15963
