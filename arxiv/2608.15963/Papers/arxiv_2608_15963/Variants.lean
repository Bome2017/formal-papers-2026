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

public import Papers.arxiv_2608_15963.Defs
public import Papers.arxiv_2608_15963.Gates
public import Papers.arxiv_2608_15963.SSBStatistics
public import Papers.arxiv_2608_15963.StabilizerSupport
public import Papers.arxiv_2608_15963.UnitaryNullity

import Mathlib.Data.Finset.NoncommProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Protocol Variants and Non-Degenerate Witnesses

This module formalizes the two protocol variants from Section 5.2 (*Peaked Circuit*) and
Section 6 (*Diagonal Phase and Basis-Permutation Sandwiches*) of Bin Yan, *"Classical
Verification of Quantum Advantage via Clifford Obfuscation"* (`arXiv:2608.15963`), together with
a counterexample clarifying the distinction between preserving Pauli-$Z$ parity expectation and
preserving single-bitstring peak probability in Section 5.2, and unconditional non-degenerate
joint-hypothesis witnesses on `n = 2` qubits for the paper's main theorems.

## Main definitions

* `Papers.arxiv_2608_15963.allZPauli`: global Pauli-$Z$ parity observable `Z^{⊗ n}`.
* `Papers.arxiv_2608_15963.pauliExpectation`: expectation value `⟨ψ | P | ψ⟩`.
* `Papers.arxiv_2608_15963.tensorSingleQubit`: single-qubit gate layer `⨂_{q ∈ ι} u_q`.
* `Papers.arxiv_2608_15963.IsDiagonalPhaseUnitary`,
  `Papers.arxiv_2608_15963.IsBasisPermUnitary`,
  `Papers.arxiv_2608_15963.IsMonomialUnitary`.

## Main results

* `Papers.arxiv_2608_15963.peaked_pauliZ_expectation_preserved`: for any Clifford `U_C`, a
  single-qubit Clifford layer `U_P` maps `U_C Z^{⊗ n} U_C†` to a pure-$Z$ string `± Z^{supp}`
  preserving `|⟨Z^{⊗ n}⟩|` (`main.tex:268-274`).
* `Papers.arxiv_2608_15963.peaked_maxProb_not_preserved`: explicit Clifford family `U_C` on
  `n ≥ 1` qubits with `U_C Z^{⊗ n} U_C† = Z_0` (`U_P = 1`) sending `|0⟩^{⊗ n}` (peak `1`) to a
  state with all bitstring probabilities `≤ 2^{-(n - 1)}` (`main.tex:274-276` note).
* `Papers.arxiv_2608_15963.sandwich_output_distribution` &
  `Papers.arxiv_2608_15963.diagonal_sandwich_preserves_distribution`: monomial/diagonal phase
  sandwiches `C₂ U_C C₁ |0⟩^{⊗ n}` yield exact (permuted) stabilizer distributions
  (`main.tex:285`).
* Non-degenerate `n = 2` joint-hypothesis witnesses:
  `witness_bellState_stabilizer_and_ssb`, `witness_tCount_hierarchy_n2`,
  `witness_brickwork_clifford_and_fidelity_zero`, `witness_diagonal_sandwich_nonClifford`.

## References

* Bin Yan, *Classical Verification of Quantum Advantage via Clifford Obfuscation*,
  `arXiv:2608.15963`, Sections 5.2 and 6.
-/

public section

noncomputable section

open Complex Finset Matrix
open InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2608_15963

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ a : ZMod 2, f a = f 0 + f 1 := by
  exact Fin.sum_univ_two f

private lemma inv_sqrt_two_mul_self_mul_two :
    ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * 2 = 1 := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  rw [← h2]
  field_simp [hs_ne]

/-! ### 1. Peaked circuit variant (Section 5.2) -/

section PeakedCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Global Pauli-$Z$ parity observable `σ_Z^{⊗ n}` (`main.tex:274`). -/
def allZPauli (ι : Type*) : PauliOp ι :=
  PauliOp.pauliZ (fun _ ↦ 1)

omit [Fintype ι] [DecidableEq ι] in
theorem allZPauli_eq : allZPauli ι = PauliOp.pauliZ (fun _ ↦ 1) := by
  rfl

/-- Quantum expectation value `⟨ψ | P | ψ⟩` of a Pauli operator `P` in state `ψ`
(`main.tex:274`). -/
def pauliExpectation (P : PauliOp ι) (ψ : QubitHilbert ι) : ℂ :=
  inner ℂ ψ (P.toLin ψ)

theorem pauliExpectation_eq (P : PauliOp ι) (ψ : QubitHilbert ι) :
    pauliExpectation P ψ = inner ℂ ψ (P.toLin ψ) := by
  rfl

private lemma toEuclideanLin_ofLp (M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (ψ : QubitHilbert ι) :
    (Matrix.toEuclideanLin M ψ).ofLp = M *ᵥ ψ.ofLp := rfl

private lemma pauliExpectation_applyUnitary_of_conj_smul {U : QubitUnitary ι} {P Q : PauliOp ι}
    {s : ℂ} (hs : ‖s‖ = 1) (hconj : pauliConjugate U P = s • Q.toMatrix) (ψ : QubitHilbert ι) :
    ‖pauliExpectation Q (applyUnitary U ψ)‖ = ‖pauliExpectation P ψ‖ := by
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hs; norm_num at hs
  have hQU : Q.toMatrix * (U : Matrix _ _ ℂ) = s⁻¹ • ((U : Matrix _ _ ℂ) * P.toMatrix) := by
    have hmul := congrArg (fun M ↦ M * (U : Matrix _ _ ℂ)) hconj
    rw [pauliConjugate_eq, Matrix.mul_assoc, Matrix.mul_assoc, unitary_conjTranspose_mul,
      Matrix.mul_one, smul_mul_assoc] at hmul
    calc Q.toMatrix * (U : Matrix _ _ ℂ)
        = s⁻¹ • (s • (Q.toMatrix * (U : Matrix _ _ ℂ))) := by
            rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
      _ = s⁻¹ • ((U : Matrix _ _ ℂ) * P.toMatrix) := by rw [← hmul]
  have hlin : Q.toLin (applyUnitary U ψ) = s⁻¹ • applyUnitary U (P.toLin ψ) := by
    ext z
    rw [PauliOp.toLin_def, toEuclideanLin_ofLp, applyUnitary_ofLp, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, applyUnitary_ofLp, PauliOp.toLin_def, toEuclideanLin_ofLp,
      Matrix.mulVec_mulVec, hQU, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_mulVec]
  rw [pauliExpectation_eq, pauliExpectation_eq, hlin, inner_smul_right, inner_applyUnitary,
    norm_mul, norm_inv, hs, inv_one, one_mul]

/-- Tensor product of a family of single-qubit unitaries `u : ι → U(2)` acting independently on
each qubit (`⨂_{q ∈ ι} u_q`). -/
def tensorSingleQubit (u : ι → Matrix.unitaryGroup (ZMod 2) ℂ) : QubitUnitary ι :=
  ⟨Matrix.of fun x y ↦ ∏ q : ι, (u q : Matrix (ZMod 2) (ZMod 2) ℂ) (x q) (y q), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext x y
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, star_prod,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun q b ↦
      (u q : Matrix (ZMod 2) (ZMod 2) ℂ) (x q) b *
        star ((u q : Matrix (ZMod 2) (ZMod 2) ℂ) (y q) b))]
    have hfactor : ∀ q : ι,
        (∑ b : ZMod 2, (u q : Matrix (ZMod 2) (ZMod 2) ℂ) (x q) b *
          star ((u q : Matrix (ZMod 2) (ZMod 2) ℂ) (y q) b)) =
          if x q = y q then 1 else 0 := fun q ↦ by
      have hu := congrFun₂ (Matrix.mem_unitaryGroup_iff.mp (u q).2) (x q) (y q)
      simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hu
    simp_rw [hfactor]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [Matrix.one_apply_ne hxy]
      obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hxy
      exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])⟩

theorem tensorSingleQubit_apply (u : ι → Matrix.unitaryGroup (ZMod 2) ℂ) (x y : ι → ZMod 2) :
    (tensorSingleQubit u : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) x y =
      ∏ q : ι, (u q : Matrix (ZMod 2) (ZMod 2) ℂ) (x q) (y q) := by
  rfl

/-- `tensorSingleQubit u` equals the unordered commuting product of single-qubit embedded gates
`∏_{q ∈ ι} embedSingleQubit q (u q)`. -/
theorem tensorSingleQubit_eq_noncommProd (u : ι → Matrix.unitaryGroup (ZMod 2) ℂ) :
    tensorSingleQubit u =
      Finset.univ.noncommProd (fun q ↦ embedSingleQubit q (u q))
        (fun q₁ _ q₂ _ hne ↦ embedSingleQubit_comm_of_ne hne (u q₁) (u q₂)) := by
  have hcomm : ∀ s : Finset ι, (s : Set ι).Pairwise
      (Function.onFun Commute fun q ↦ embedSingleQubit q (u q)) := fun _ q₁ _ q₂ _ hne ↦
    embedSingleQubit_comm_of_ne hne (u q₁) (u q₂)
  have hgen : ∀ s : Finset ι,
      tensorSingleQubit (fun q ↦ if q ∈ s then u q else 1) =
        s.noncommProd (fun q ↦ embedSingleQubit q (u q)) (hcomm s) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [Finset.noncommProd_empty]
      apply Subtype.ext; ext x y
      rw [tensorSingleQubit_apply]
      change (∏ q : ι, (1 : Matrix (ZMod 2) (ZMod 2) ℂ) (x q) (y q)) =
        (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) x y
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [Matrix.one_apply_ne hxy]
        obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hxy
        exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [Matrix.one_apply_ne hq₀])
    | insert a t hat ih =>
      rw [Finset.noncommProd_insert_of_notMem t a (fun q ↦ embedSingleQubit q (u q))
        (hcomm (insert a t)) hat, ← ih]
      apply Subtype.ext; ext x y
      rw [Submonoid.coe_mul, Matrix.mul_apply, coe_embedSingleQubit, tensorSingleQubit_apply]
      let y0 : ι → ZMod 2 := Function.update x a 0
      let y1 : ι → ZMod 2 := Function.update x a 1
      have hy01 : y0 ≠ y1 := by
        intro h; have := congrFun h a; simp [y0, y1] at this
      have hpair : (∑ v : ι → ZMod 2,
          embedSingleQubitMat a (u a : Matrix _ _ ℂ) x v *
            (tensorSingleQubit (fun q ↦ if q ∈ t then u q else 1) : Matrix _ _ ℂ) v y) =
          ∑ v ∈ ({y0, y1} : Finset (ι → ZMod 2)),
            embedSingleQubitMat a (u a : Matrix _ _ ℂ) x v *
              (tensorSingleQubit (fun q ↦ if q ∈ t then u q else 1) : Matrix _ _ ℂ) v y := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
        have hnot : ¬ (∀ j, j ≠ a → x j = v j) := by
          intro hag; apply hv
          rcases zmod2_cases (v a) with hva | hva
          · have : v = y0 := by
              ext j; by_cases hj : j = a
              · rw [hj]; simp [y0, hva]
              · simp [y0, hj, (hag j hj).symm]
            rw [this]; exact Finset.mem_insert_self _ _
          · have : v = y1 := by
              ext j; by_cases hj : j = a
              · rw [hj]; simp [y1, hva]
              · simp [y1, hj, (hag j hj).symm]
            rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rw [embedSingleQubitMat_apply_of_not_agree hnot, zero_mul]
      rw [hpair, Finset.sum_pair hy01]
      have hag0 : ∀ j, j ≠ a → x j = y0 j := fun j hj ↦ by simp [y0, hj]
      have hag1 : ∀ j, j ≠ a → x j = y1 j := fun j hj ↦ by simp [y1, hj]
      rw [embedSingleQubitMat_apply_of_agree hag0, embedSingleQubitMat_apply_of_agree hag1,
        tensorSingleQubit_apply, tensorSingleQubit_apply]
      simp only [y0, y1, Function.update_self]
      have hsplit : ∀ b : ZMod 2,
          (∏ q : ι, ((if q ∈ t then u q else 1 : Matrix.unitaryGroup (ZMod 2) ℂ) :
              Matrix _ _ ℂ) (Function.update x a b q) (y q)) =
            (if b = y a then (1 : ℂ) else 0) *
              ∏ q ∈ Finset.univ.erase a,
                ((if q ∈ insert a t then u q else 1 : Matrix.unitaryGroup (ZMod 2) ℂ) :
                  Matrix _ _ ℂ) (x q) (y q) := fun b ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        congr 1
        · simp only [hat, ↓reduceIte, Function.update_self]
          change (1 : Matrix (ZMod 2) (ZMod 2) ℂ) b (y a) = _
          simp [Matrix.one_apply]
        · refine Finset.prod_congr rfl fun q hq ↦ ?_
          have hqa : q ≠ a := (Finset.mem_erase.mp hq).1
          simp only [Function.update_of_ne hqa, Finset.mem_insert, hqa, false_or]
      rw [hsplit 0, hsplit 1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [Finset.mem_insert_self, ↓reduceIte]
      rcases zmod2_cases (y a) with hya | hya <;> simp [hya]
  simpa using hgen Finset.univ

private def localPauliMat (a b : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun u v ↦
    if u = v + a then Complex.I ^ (a * b).val * (-1 : ℂ) ^ (b * v).val else 0

omit [DecidableEq ι] in
private lemma pauliOfSymplectic_toMatrix_eq_prod (w : ι → ZMod 2 × ZMod 2)
    (x y : ι → ZMod 2) :
    (pauliOfSymplectic w).toMatrix x y =
      ∏ q : ι, localPauliMat (w q).1 (w q).2 (x q) (y q) := by
  classical
  have hxVec : (pauliOfSymplectic w).xVec = fun q ↦ (w q).1 := funext (pauliOfSymplectic_xVec w)
  have hzVec : (pauliOfSymplectic w).zVec = fun q ↦ (w q).2 := funext (pauliOfSymplectic_zVec w)
  rw [PauliOp.toMatrix_apply, pauliOfSymplectic_phase, hxVec, hzVec]
  simp only [localPauliMat, Matrix.of_apply]
  by_cases hxy : x = y + fun q ↦ (w q).1
  · subst hxy
    simp only [↓reduceIte, Pi.add_apply]
    have hI_sum : ∀ s : Finset ι,
        (Complex.I : ℂ) ^ (∑ q ∈ s, (((w q).1 * (w q).2).val : ZMod 4)).val =
          ∏ q ∈ s, Complex.I ^ ((w q).1 * (w q).2).val := by
      intro s
      have hmod : ∀ n : ℕ, (Complex.I : ℂ) ^ n = Complex.I ^ (n % 4) := fun n ↦ by
        conv_lhs => rw [← Nat.div_add_mod n 4]
        rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
      have hadd : ∀ α β : ZMod 4,
          (Complex.I : ℂ) ^ (α + β).val = Complex.I ^ α.val * Complex.I ^ β.val := fun α β ↦ by
        rw [← pow_add, hmod (α + β).val, hmod (α.val + β.val)]
        congr 1; revert α β; decide
      induction s using Finset.induction with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.prod_insert hat, hadd, ih]
        congr 1
        have hlt : ((w a).1 * (w a).2).val < 4 := lt_trans ((w a).1 * (w a).2).val_lt (by decide)
        rw [ZMod.val_natCast_of_lt hlt]
    rw [hI_sum Finset.univ, ← Finset.prod_mul_distrib]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ q₀, x q₀ ≠ y q₀ + (w q₀).1 := by
      by_contra hall; push Not at hall
      exact hxy (funext hall)
    obtain ⟨q₀, hq₀⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])

private lemma tensorSingleQubit_conj_pauliOfSymplectic
    (u : ι → Matrix.unitaryGroup (ZMod 2) ℂ) (w : ι → ZMod 2 × ZMod 2) (x y : ι → ZMod 2) :
    pauliConjugate (tensorSingleQubit u) (pauliOfSymplectic w) x y =
      ∏ q : ι,
        ((u q : Matrix (ZMod 2) (ZMod 2) ℂ) * localPauliMat (w q).1 (w q).2 *
          (u q : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) (x q) (y q) := by
  rw [congrFun₂ (pauliConjugate_eq (tensorSingleQubit u) (pauliOfSymplectic w)) x y]
  have hlhs :
      (((tensorSingleQubit u : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *
          (pauliOfSymplectic w).toMatrix) *
        (tensorSingleQubit u : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ᴴ) x y =
      ∑ v : ι → ZMod 2, ∑ t : ι → ZMod 2,
        ∏ q : ι,
          ((u q : Matrix (ZMod 2) (ZMod 2) ℂ) (x q) (t q) *
            localPauliMat (w q).1 (w q).2 (t q) (v q) *
            star ((u q : Matrix (ZMod 2) (ZMod 2) ℂ) (y q) (v q))) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorSingleQubit_apply,
      pauliOfSymplectic_toMatrix_eq_prod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [star_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [hlhs]
  have hrhs :
      (∏ q : ι, ((u q : Matrix (ZMod 2) (ZMod 2) ℂ) * localPauliMat (w q).1 (w q).2 *
        (u q : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) (x q) (y q)) =
      ∏ q : ι, ∑ b : ZMod 2, ∑ a : ZMod 2,
        ((u q : Matrix (ZMod 2) (ZMod 2) ℂ) (x q) a * localPauliMat (w q).1 (w q).2 a b *
          star ((u q : Matrix (ZMod 2) (ZMod 2) ℂ) (y q) b)) := by
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [hrhs, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.prod_sum]

private def IsLocalClifford (G : Matrix.unitaryGroup (ZMod 2) ℂ) : Prop :=
  ∀ a b : ZMod 2, ∃ (c : ℂ) (a' b' : ZMod 2), c ≠ 0 ∧
    (G : Matrix _ _ ℂ) * localPauliMat a b * (G : Matrix _ _ ℂ)ᴴ = c • localPauliMat a' b'

private lemma isClifford_tensorSingleQubit_of_local (u : ι → Matrix.unitaryGroup (ZMod 2) ℂ)
    (hu : ∀ q : ι, IsLocalClifford (u q)) :
    IsClifford (tensorSingleQubit u) := by
  rw [isClifford_iff]
  intro w
  rw [mapsToPauli_iff]
  let c : ι → ℂ := fun q ↦ (hu q (w q).1 (w q).2).choose
  let a' : ι → ZMod 2 := fun q ↦ (hu q (w q).1 (w q).2).choose_spec.choose
  let b' : ι → ZMod 2 := fun q ↦ (hu q (w q).1 (w q).2).choose_spec.choose_spec.choose
  have hc_ne : ∀ q, c q ≠ 0 := fun q ↦ (hu q (w q).1 (w q).2).choose_spec.choose_spec.choose_spec.1
  have hmat : ∀ q, (u q : Matrix _ _ ℂ) * localPauliMat (w q).1 (w q).2 * (u q : Matrix _ _ ℂ)ᴴ =
      c q • localPauliMat (a' q) (b' q) := fun q ↦
    (hu q (w q).1 (w q).2).choose_spec.choose_spec.choose_spec.2
  refine ⟨∏ q : ι, c q, fun q ↦ (a' q, b' q), Finset.prod_ne_zero_iff.mpr fun q _ ↦ hc_ne q, ?_⟩
  ext x y
  rw [tensorSingleQubit_conj_pauliOfSymplectic, Matrix.smul_apply, smul_eq_mul,
    pauliOfSymplectic_toMatrix_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [hmat q, Matrix.smul_apply, smul_eq_mul]

private lemma isClifford_embedSingleQubit_of_local (q : ι) (G : Matrix.unitaryGroup (ZMod 2) ℂ)
    (hG : IsLocalClifford G) :
    IsClifford (embedSingleQubit q G) := by
  have heq : embedSingleQubit q G = tensorSingleQubit (Function.update (fun _ ↦ 1) q G) := by
    rw [tensorSingleQubit_eq_noncommProd]
    have hrest : ∀ j ∈ (Finset.univ : Finset ι), j ≠ q →
        embedSingleQubit j
          (Function.update (fun _ : ι ↦ (1 : Matrix.unitaryGroup (ZMod 2) ℂ)) q G j) = 1 :=
      fun j _ hj ↦ by simp [Function.update_of_ne hj, map_one]
    have hcomm : ((Finset.univ : Finset ι) : Set ι).Pairwise
        (Function.onFun Commute fun j ↦ embedSingleQubit j
          (Function.update (fun _ : ι ↦ (1 : Matrix.unitaryGroup (ZMod 2) ℂ)) q G j)) :=
      fun q₁ _ q₂ _ hne ↦ embedSingleQubit_comm_of_ne hne _ _
    have hsplit := Finset.noncommProd_erase_mul Finset.univ (Finset.mem_univ q)
      (fun j ↦ embedSingleQubit j (Function.update (fun _ : ι ↦
        (1 : Matrix.unitaryGroup (ZMod 2) ℂ)) q G j)) hcomm
    have h1 : (Finset.univ.erase q).noncommProd
        (fun j ↦ embedSingleQubit j (Function.update (fun _ : ι ↦
          (1 : Matrix.unitaryGroup (ZMod 2) ℂ)) q G j))
        (fun q₁ hx q₂ hy hne ↦ hcomm (Finset.mem_of_mem_erase hx)
          (Finset.mem_of_mem_erase hy) hne) = 1 := by
      refine Finset.noncommProd_induction _ _ _ (· = 1)
        (fun _ _ ha hb ↦ by rw [ha, hb, mul_one]) rfl (fun j hj ↦ ?_)
      exact hrest j (Finset.mem_univ j) (Finset.mem_erase.mp hj).1
    rw [← hsplit, h1, one_mul, Function.update_self]
  rw [heq]
  refine isClifford_tensorSingleQubit_of_local _ fun j ↦ ?_
  by_cases hj : j = q
  · subst hj; simpa using hG
  · simp only [Function.update_of_ne hj]
    intro a b
    exact ⟨1, a, b, one_ne_zero, by simp⟩

private def localHMat : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then -1 else 1

private def localSMat : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun a ↦ if a = 0 then 1 else Complex.I

private def localHUnit : Matrix.unitaryGroup (ZMod 2) ℂ :=
  ⟨localHMat, by
    rw [Matrix.mem_unitaryGroup_iff]; ext a b
    simp only [Matrix.mul_apply, sum_zmod_two, Matrix.star_apply, localHMat, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Complex.star_def]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp only [↓reduceIte, zero_ne_one, and_false, and_true, mul_one, mul_neg, neg_mul, neg_neg,
        map_neg, map_inv₀, Complex.conj_ofReal, Matrix.one_apply_eq,
        Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero]
    · linear_combination inv_sqrt_two_mul_self_mul_two
    · ring
    · ring
    · linear_combination inv_sqrt_two_mul_self_mul_two⟩

private def localSUnit : Matrix.unitaryGroup (ZMod 2) ℂ :=
  ⟨localSMat, by
    rw [Matrix.mem_unitaryGroup_iff]; ext a b
    simp only [Matrix.mul_apply, sum_zmod_two, Matrix.star_apply, localSMat, Matrix.diagonal_apply]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp⟩

private lemma localHUnit_conj_apply (M : Matrix (ZMod 2) (ZMod 2) ℂ) (a b : ZMod 2) :
    ((localHUnit : Matrix (ZMod 2) (ZMod 2) ℂ) * M *
        (localHUnit : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) a b =
      (1 / 2 : ℂ) *
        (M 0 0 + (if b = 0 then 1 else -1) * M 0 1 +
          (if a = 0 then 1 else -1) * M 1 0 +
          (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) * M 1 1) := by
  simp only [Matrix.mul_apply, sum_zmod_two, Matrix.conjTranspose_apply, localHUnit, localHMat,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Complex.star_def]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [↓reduceIte, zero_ne_one, one_ne_zero, and_false, and_true, map_neg, map_inv₀,
      Complex.conj_ofReal, mul_one, mul_neg, neg_mul, neg_neg]
  · linear_combination (M 0 0 + M 0 1 + M 1 0 + M 1 1) / 2 * inv_sqrt_two_mul_self_mul_two
  · linear_combination (M 0 0 - M 0 1 + M 1 0 - M 1 1) / 2 * inv_sqrt_two_mul_self_mul_two
  · linear_combination (M 0 0 + M 0 1 - M 1 0 - M 1 1) / 2 * inv_sqrt_two_mul_self_mul_two
  · linear_combination (M 0 0 - M 0 1 - M 1 0 + M 1 1) / 2 * inv_sqrt_two_mul_self_mul_two

private lemma localHUnit_conj_X :
    (localHUnit : Matrix _ _ ℂ) * localPauliMat 1 0 * (localHUnit : Matrix _ _ ℂ)ᴴ =
      localPauliMat 0 1 := by
  ext a b; rw [localHUnit_conj_apply]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [localPauliMat, zmod2_val_one, zmod2_add_self] <;> ring

private lemma localHUnit_conj_Z :
    (localHUnit : Matrix _ _ ℂ) * localPauliMat 0 1 * (localHUnit : Matrix _ _ ℂ)ᴴ =
      localPauliMat 1 0 := by
  ext a b; rw [localHUnit_conj_apply]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [localPauliMat, zmod2_val_one, zmod2_add_self] <;> ring

private lemma localHUnit_conj_Y :
    (localHUnit : Matrix _ _ ℂ) * localPauliMat 1 1 * (localHUnit : Matrix _ _ ℂ)ᴴ =
      (-1 : ℂ) • localPauliMat 1 1 := by
  ext a b; rw [localHUnit_conj_apply]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [localPauliMat, zmod2_val_one, zmod2_add_self] <;> ring

private lemma localSUnit_inv_conj_Y :
    ((localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ) * localPauliMat 1 1 *
        ((localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ)ᴴ =
      localPauliMat 1 0 := by
  have hinv : ((localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ) = localSMatᴴ :=
    Matrix.UnitaryGroup.inv_apply localSUnit
  rw [hinv, Matrix.conjTranspose_conjTranspose]
  ext a b
  simp only [Matrix.mul_apply, sum_zmod_two, Matrix.conjTranspose_apply, localSMat, localPauliMat,
    Matrix.diagonal_apply, Matrix.of_apply, Complex.star_def]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod2_add_self, zmod2_val_one]

private lemma localSUnit_inv_conj_X :
    ((localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ) * localPauliMat 1 0 *
        ((localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ)ᴴ =
      (-1 : ℂ) • localPauliMat 1 1 := by
  have hinv : ((localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ) = localSMatᴴ :=
    Matrix.UnitaryGroup.inv_apply localSUnit
  rw [hinv, Matrix.conjTranspose_conjTranspose]
  ext a b
  simp only [Matrix.mul_apply, sum_zmod_two, Matrix.conjTranspose_apply, localSMat, localPauliMat,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Complex.star_def]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod2_add_self, zmod2_val_one]

private lemma localSUnit_inv_conj_Z :
    ((localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ) * localPauliMat 0 1 *
        ((localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ)ᴴ =
      localPauliMat 0 1 := by
  have hinv : ((localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ) = localSMatᴴ :=
    Matrix.UnitaryGroup.inv_apply localSUnit
  rw [hinv, Matrix.conjTranspose_conjTranspose]
  ext a b
  simp only [Matrix.mul_apply, sum_zmod_two, Matrix.conjTranspose_apply, localSMat, localPauliMat,
    Matrix.diagonal_apply, Matrix.of_apply, Complex.star_def]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod2_val_one]

private lemma localPauliMat_zero_zero : localPauliMat 0 0 = 1 := by
  ext a b
  simp only [localPauliMat, Matrix.of_apply, Matrix.one_apply, add_zero, zero_mul,
    ZMod.val_zero, pow_zero, mul_one]

private lemma isLocalClifford_one : IsLocalClifford 1 := fun a b ↦
  ⟨1, a, b, one_ne_zero, by simp⟩

private lemma isLocalClifford_localHUnit : IsLocalClifford localHUnit := by
  intro a b
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · refine ⟨1, 0, 0, one_ne_zero, ?_⟩
    rw [localPauliMat_zero_zero, Matrix.mul_one, one_smul]
    exact Matrix.mem_unitaryGroup_iff.mp localHUnit.2
  · exact ⟨1, 1, 0, one_ne_zero, by rw [one_smul]; exact localHUnit_conj_Z⟩
  · exact ⟨1, 0, 1, one_ne_zero, by rw [one_smul]; exact localHUnit_conj_X⟩
  · exact ⟨-1, 1, 1, by norm_num, localHUnit_conj_Y⟩

private lemma isLocalClifford_localH_Sinv : IsLocalClifford (localHUnit * localSUnit⁻¹) := by
  intro a b
  have hsplit : ((localHUnit * localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ) *
      localPauliMat a b *
      ((localHUnit * localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ)ᴴ =
      (localHUnit : Matrix _ _ ℂ) *
        (((localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ) * localPauliMat a b *
          ((localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ)ᴴ) *
        (localHUnit : Matrix _ _ ℂ)ᴴ := by
    simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
  rw [hsplit]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · refine ⟨1, 0, 0, one_ne_zero, ?_⟩
    rw [localPauliMat_zero_zero, Matrix.mul_one, one_smul]
    have hS : ((localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) *
        ((localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (localSUnit⁻¹).2
    rw [hS, Matrix.mul_one]
    exact Matrix.mem_unitaryGroup_iff.mp localHUnit.2
  · rw [localSUnit_inv_conj_Z, localHUnit_conj_Z]
    exact ⟨1, 1, 0, one_ne_zero, by rw [one_smul]⟩
  · rw [localSUnit_inv_conj_X, mul_smul_comm, smul_mul_assoc, localHUnit_conj_Y, smul_smul]
    exact ⟨1, 1, 1, one_ne_zero, by norm_num⟩
  · rw [localSUnit_inv_conj_Y, localHUnit_conj_X]
    exact ⟨1, 0, 1, one_ne_zero, by rw [one_smul]⟩

/-- **Peaked-Circuit Pauli-$Z$ Parity Preservation** (Section 5.2, `main.tex:268-274`):
for every Clifford unitary `U_C`, there exists a single-qubit Clifford layer `U_P = ⨂_q u_q`
mapping every non-identity local factor of `U_C Z^{⊗ n} U_C†` to `Z` so that
`(U_P U_C) Z^{⊗ n} (U_P U_C)† = ± Z^{supp}` and for every state `ψ` (in particular, the output of a
shallow peaked circuit `C_shallow`),
`|⟨(U_P U_C) ψ | Z^{supp} | (U_P U_C) ψ⟩| = |⟨ψ | Z^{⊗ n} | ψ⟩|`. -/
theorem peaked_pauliZ_expectation_preserved {U_C : QubitUnitary ι} (hC : IsClifford U_C) :
    ∃ (u : ι → Matrix.unitaryGroup (ZMod 2) ℂ) (zMask : ι → ZMod 2),
      (∀ q : ι, IsClifford (embedSingleQubit q (u q))) ∧
      IsClifford (tensorSingleQubit u) ∧
      (∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        pauliConjugate (tensorSingleQubit u * U_C) (allZPauli ι) =
          s • (PauliOp.pauliZ zMask).toMatrix) ∧
      (∀ ψ : QubitHilbert ι,
        ‖pauliExpectation (PauliOp.pauliZ zMask)
            (applyUnitary (tensorSingleQubit u * U_C) ψ)‖ =
          ‖pauliExpectation (allZPauli ι) ψ‖) := by
  have hallZ_eq : allZPauli ι = pauliOfSymplectic (fun _ ↦ ((0 : ZMod 2), (1 : ZMod 2))) := by
    ext q
    · rw [allZPauli_eq, PauliOp.phase_pauliZ, pauliOfSymplectic_phase]
      simp
    · simp [allZPauli_eq, pauliOfSymplectic_xVec]
    · simp [allZPauli_eq, pauliOfSymplectic_zVec]
  have hmaps : MapsToPauli U_C (fun _ ↦ ((0 : ZMod 2), (1 : ZMod 2))) :=
    (isClifford_iff U_C).mp hC _
  obtain ⟨b, w, hUC⟩ := (mapsToPauli_iff_exists_sign U_C _).mp hmaps
  let s : ℂ := if b then -1 else 1
  have hs : s = 1 ∨ s = -1 := by cases b <;> simp [s]
  let u : ι → Matrix.unitaryGroup (ZMod 2) ℂ := fun q ↦
    if (w q).1 = 0 then 1 else if (w q).2 = 0 then localHUnit else localHUnit * localSUnit⁻¹
  let zMask : ι → ZMod 2 := fun q ↦ if w q = 0 then 0 else 1
  have hu_loc : ∀ q, IsLocalClifford (u q) := fun q ↦ by
    dsimp only [u]
    split_ifs
    · exact isLocalClifford_one
    · exact isLocalClifford_localHUnit
    · exact isLocalClifford_localH_Sinv
  have hUP_single : ∀ q, IsClifford (embedSingleQubit q (u q)) := fun q ↦
    isClifford_embedSingleQubit_of_local q (u q) (hu_loc q)
  have hUP_cliff : IsClifford (tensorSingleQubit u) :=
    isClifford_tensorSingleQubit_of_local u hu_loc
  have hUP_conj : pauliConjugate (tensorSingleQubit u) (pauliOfSymplectic w) =
      (PauliOp.pauliZ zMask).toMatrix := by
    have hZ_eq : PauliOp.pauliZ zMask = pauliOfSymplectic (fun q ↦ ((0 : ZMod 2), zMask q)) := by
      ext q
      · rw [PauliOp.phase_pauliZ, pauliOfSymplectic_phase]; simp
      · simp [pauliOfSymplectic_xVec]
      · simp [pauliOfSymplectic_zVec]
    rw [hZ_eq]
    ext x y
    rw [tensorSingleQubit_conj_pauliOfSymplectic, pauliOfSymplectic_toMatrix_eq_prod]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have hloc : (u q : Matrix _ _ ℂ) * localPauliMat (w q).1 (w q).2 * (u q : Matrix _ _ ℂ)ᴴ =
        localPauliMat 0 (zMask q) := by
      dsimp only [u, zMask]
      rcases zmod2_cases (w q).1 with h1 | h1 <;> rcases zmod2_cases (w q).2 with h2 | h2
      · have hw0 : w q = 0 := Prod.ext h1 h2
        simp [hw0]
      · have hwne : w q ≠ 0 := fun h ↦ by
          have := congrArg Prod.snd h; rw [h2] at this; exact one_ne_zero this
        simp [h1, h2, hwne]
      · have hwne : w q ≠ 0 := fun h ↦ by
          have := congrArg Prod.fst h; rw [h1] at this; exact one_ne_zero this
        simp only [h1, h2, one_ne_zero, ↓reduceIte, hwne]
        exact localHUnit_conj_X
      · have hwne : w q ≠ 0 := fun h ↦ by
          have := congrArg Prod.fst h; rw [h1] at this; exact one_ne_zero this
        simp only [h1, h2, one_ne_zero, ↓reduceIte, hwne]
        have hsplit :
            ((localHUnit * localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ) *
            localPauliMat 1 1 *
            ((localHUnit * localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ)ᴴ =
            (localHUnit : Matrix _ _ ℂ) *
              (((localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ) *
                localPauliMat 1 1 *
                ((localSUnit⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix _ _ ℂ)ᴴ) *
              (localHUnit : Matrix _ _ ℂ)ᴴ := by
          simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
        rw [hsplit, localSUnit_inv_conj_Y, localHUnit_conj_X]
    rw [hloc]
  have hcomp_conj : pauliConjugate (tensorSingleQubit u * U_C) (allZPauli ι) =
      s • (PauliOp.pauliZ zMask).toMatrix := by
    rw [hallZ_eq, pauliConjugate_mul_left, hUC, mul_smul_comm, smul_mul_assoc, ← pauliConjugate_eq,
      hUP_conj]
  have hs_norm : ‖s‖ = 1 := by
    rcases hs with hs1 | hs1 <;> rw [hs1] <;> simp
  exact ⟨u, zMask, hUP_single, hUP_cliff, ⟨s, hs, hcomp_conj⟩,
    fun ψ ↦ pauliExpectation_applyUnitary_of_conj_smul hs_norm hcomp_conj ψ⟩

/-- Helper CNOT fan-in circuit `∏_{j=1}^k CNOT_{j → 0}` on `Fin n` (`n ≥ 1`). -/
private def cnotStarAux (n : ℕ) (hn : 1 ≤ n) : ℕ → QubitUnitary (Fin n)
  | 0 => 1
  | k + 1 =>
    if hk : k + 1 < n then
      cnotGate (ctrl := (⟨k + 1, hk⟩ : Fin n)) (tgt := (⟨0, hn⟩ : Fin n))
        (by intro h; exact Nat.succ_ne_zero k (congrArg Fin.val h)) *
        cnotStarAux n hn k
    else
      cnotStarAux n hn k

private lemma isClifford_cnotStarAux (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    IsClifford (cnotStarAux n hn k) := by
  induction k with
  | zero => exact isClifford_one
  | succ k ih =>
    rw [cnotStarAux]
    split_ifs with hk
    · exact isClifford_mul (isClifford_cnotGate _) ih
    · exact ih

private lemma cnotStarAux_apply_ketZero (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    applyUnitary (cnotStarAux n hn k) (ketZero (Fin n)) = ketZero (Fin n) := by
  induction k with
  | zero => exact applyUnitary_one _
  | succ k ih =>
    rw [cnotStarAux]
    split_ifs with hk
    · rw [applyUnitary_mul, ih]
      ext z
      rw [applyUnitary_cnotGate_ofLp, ketZero_ofLp, ketZero_ofLp]
      have hiff :
          Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩ + z ⟨k + 1, hk⟩) = 0 ↔ z = 0 := by
        constructor
        · intro h0
          have hk0 : z ⟨k + 1, hk⟩ = 0 := by
            have := congrFun h0 ⟨k + 1, hk⟩
            have hne : (⟨k + 1, hk⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h ↦
              Nat.succ_ne_zero k (congrArg Fin.val h)
            simpa [Function.update_of_ne hne] using this
          ext j
          by_cases hj : j = ⟨0, hn⟩
          · subst hj
            have := congrFun h0 ⟨0, hn⟩
            simpa [hk0] using this
          · have := congrFun h0 j
            simpa [Function.update_of_ne hj] using this
        · intro hz; subst hz
          ext j; by_cases hj : j = ⟨0, hn⟩ <;> simp [hj]
      by_cases hz : z = 0
      · simp [hz]
      · have hnot : Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩ + z ⟨k + 1, hk⟩) ≠ 0 :=
          fun h ↦ hz (hiff.mp h)
        simp [hz, hnot]
    · exact ih

private lemma cnotStarAux_conj_allZ (n : ℕ) (hn : 1 ≤ n) :
    ∀ k : ℕ, k < n →
      pauliConjugate (cnotStarAux n hn k) (allZPauli (Fin n)) =
        (PauliOp.pauliZ (fun q : Fin n ↦ if q.1 = 0 ∨ k < q.1 then 1 else 0)).toMatrix
  | 0, _ => by
    rw [cnotStarAux, pauliConjugate_one_left, allZPauli_eq]
    congr 2; ext q
    have h : q.1 = 0 ∨ 0 < q.1 := Nat.eq_zero_or_pos q.1
    simp [h]
  | k + 1, hk => by
    have ih := cnotStarAux_conj_allZ n hn k (Nat.lt_of_succ_lt hk)
    rw [cnotStarAux]
    simp only [hk, ↓reduceDIte]
    rw [pauliConjugate_mul_left, ih, ← pauliConjugate_eq, pauliConjugate_cnotGate_pauliZ]
    congr 2; ext q
    by_cases hq : q = ⟨k + 1, hk⟩
    · subst hq
      simp only [Function.update_self, Nat.lt_succ_self, or_true, ↓reduceIte,
        Nat.succ_ne_zero, lt_self_iff_false, or_false]
      exact zmod2_add_self 1
    · rw [Function.update_of_ne hq]
      have hval : q.1 ≠ k + 1 := fun h ↦ hq (Fin.ext h)
      have hiff : (q.1 = 0 ∨ k < q.1) ↔ (q.1 = 0 ∨ k + 1 < q.1) := by omega
      by_cases hcond : q.1 = 0 ∨ k + 1 < q.1
      · simp [hcond, hiff.mpr hcond]
      · simp [hcond, mt hiff.mp hcond]

/-- **Section 5.2 Peak-Probability Counterexample** (`main.tex:274-276` Formalization Note):
for every `n ≥ 1`, there exists a Clifford unitary `U_C` on `Fin n` such that:
1. `U_C Z^{⊗ n} U_C† = Z_0` (already a pure-$Z$ Pauli string, so the single-qubit correction layer
   is `U_P = 1`);
2. on `|0⟩^{⊗ n}` (which has peak probability `1` and `⟨Z^{⊗ n}⟩ = 1`), the output `U_C |0⟩^{⊗ n}`
   still has `⟨Z_0⟩ = 1`, yet EVERY computational-basis bitstring has measurement probability
   at most `2^{-(n - 1)}` (exponentially small for `n ≥ 2`). -/
theorem peaked_maxProb_not_preserved (n : ℕ) (hn : 1 ≤ n) :
    ∃ U_C : QubitUnitary (Fin n),
      IsClifford U_C ∧
      pauliConjugate U_C (allZPauli (Fin n)) =
        (PauliOp.pauliZ (Pi.single ⟨0, hn⟩ 1)).toMatrix ∧
      pauliExpectation (allZPauli (Fin n)) (ketZero (Fin n)) = 1 ∧
      ‖(ketZero (Fin n)).ofLp 0‖ ^ 2 = 1 ∧
      pauliExpectation (PauliOp.pauliZ (Pi.single ⟨0, hn⟩ 1))
        (applyUnitary U_C (ketZero (Fin n))) = 1 ∧
      (∀ z : Fin n → ZMod 2,
        ‖(applyUnitary U_C (ketZero (Fin n))).ofLp z‖ ^ 2 ≤ ((2 : ℝ) ^ (n - 1))⁻¹) := by
  let uTail : Fin n → Matrix.unitaryGroup (ZMod 2) ℂ := fun q ↦
    if q.1 = 0 then 1 else localHUnit
  let hadTail : QubitUnitary (Fin n) := tensorSingleQubit uTail
  let star : QubitUnitary (Fin n) := cnotStarAux n hn (n - 1)
  let U_C : QubitUnitary (Fin n) := hadTail * star
  have hhad_cliff : IsClifford hadTail := by
    refine isClifford_tensorSingleQubit_of_local uTail fun q ↦ ?_
    dsimp only [uTail]; split_ifs
    · exact isLocalClifford_one
    · exact isLocalClifford_localHUnit
  have hUC_cliff : IsClifford U_C := isClifford_mul hhad_cliff (isClifford_cnotStarAux n hn (n - 1))
  have hstar_conj : pauliConjugate star (allZPauli (Fin n)) =
      (PauliOp.pauliZ (Pi.single ⟨0, hn⟩ 1)).toMatrix := by
    have hlt : n - 1 < n := by omega
    rw [cnotStarAux_conj_allZ n hn (n - 1) hlt]
    congr 2; ext q
    by_cases hq : q = ⟨0, hn⟩
    · subst hq; simp
    · have hq0 : q.1 ≠ 0 := fun h ↦ hq (Fin.ext h)
      have hqlt : ¬ n - 1 < q.1 := by omega
      simp [hq0, hqlt, Pi.single_eq_of_ne hq]
  have hhad_conj : pauliConjugate hadTail (PauliOp.pauliZ (Pi.single ⟨0, hn⟩ 1)) =
      (PauliOp.pauliZ (Pi.single ⟨0, hn⟩ 1)).toMatrix := by
    have hZ0_eq : PauliOp.pauliZ (Pi.single (⟨0, hn⟩ : Fin n) (1 : ZMod 2)) =
        pauliOfSymplectic (fun q ↦
          ((0 : ZMod 2), (Pi.single (⟨0, hn⟩ : Fin n) (1 : ZMod 2) : Fin n → ZMod 2) q)) := by
      ext q
      · rw [PauliOp.phase_pauliZ, pauliOfSymplectic_phase]; simp
      · simp [pauliOfSymplectic_xVec]
      · simp [pauliOfSymplectic_zVec]
    rw [hZ0_eq]
    ext x y
    rw [tensorSingleQubit_conj_pauliOfSymplectic, pauliOfSymplectic_toMatrix_eq_prod]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    by_cases hq : q = ⟨0, hn⟩
    · subst hq; simp [uTail]
    · have hq0 : q.1 ≠ 0 := fun h ↦ hq (Fin.ext h)
      simp only [uTail, hq0, ↓reduceIte, Pi.single_eq_of_ne hq, localPauliMat_zero_zero,
        Matrix.mul_one]
      have hH : (localHUnit : Matrix (ZMod 2) (ZMod 2) ℂ) *
          (localHUnit : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp localHUnit.2
      rw [hH]
  have hUC_conj : pauliConjugate U_C (allZPauli (Fin n)) =
      (PauliOp.pauliZ (Pi.single ⟨0, hn⟩ 1)).toMatrix := by
    rw [pauliConjugate_mul_left, hstar_conj, ← pauliConjugate_eq, hhad_conj]
  have hexp0 : pauliExpectation (allZPauli (Fin n)) (ketZero (Fin n)) = 1 := by
    have hlin : (allZPauli (Fin n)).toLin (ketZero (Fin n)) = ketZero (Fin n) := by
      ext z
      rw [pauliOp_toLin_ofLp, allZPauli_eq, PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ,
        PauliOp.zVec_pauliZ, ZMod.val_zero, pow_zero, one_mul, add_zero, ketZero_ofLp]
      by_cases hz : z = 0
      · subst hz; simp
      · simp [hz]
    rw [pauliExpectation_eq, hlin, inner_self_eq_norm_sq_to_K, norm_ketZero]
    simp
  have hpeak0 : ‖(ketZero (Fin n)).ofLp 0‖ ^ 2 = 1 := by
    simp [ketZero_ofLp]
  have hexp_out : pauliExpectation (PauliOp.pauliZ (Pi.single ⟨0, hn⟩ 1))
      (applyUnitary U_C (ketZero (Fin n))) = 1 := by
    have hQU : (PauliOp.pauliZ (Pi.single ⟨0, hn⟩ 1)).toMatrix * (U_C : Matrix _ _ ℂ) =
        (U_C : Matrix _ _ ℂ) * (allZPauli (Fin n)).toMatrix := by
      have hmul := congrArg (fun M ↦ M * (U_C : Matrix _ _ ℂ)) hUC_conj
      rw [pauliConjugate_eq, Matrix.mul_assoc, Matrix.mul_assoc, unitary_conjTranspose_mul,
        Matrix.mul_one] at hmul
      exact hmul.symm
    have hlin : (PauliOp.pauliZ (Pi.single ⟨0, hn⟩ 1)).toLin
        (applyUnitary U_C (ketZero (Fin n))) =
        applyUnitary U_C ((allZPauli (Fin n)).toLin (ketZero (Fin n))) := by
      ext z
      rw [PauliOp.toLin_def, toEuclideanLin_ofLp, applyUnitary_ofLp, applyUnitary_ofLp,
        PauliOp.toLin_def, toEuclideanLin_ofLp, Matrix.mulVec_mulVec, hQU, Matrix.mulVec_mulVec]
    rw [pauliExpectation_eq, hlin, inner_applyUnitary, ← pauliExpectation_eq, hexp0]
  have hprob_le : ∀ z : Fin n → ZMod 2,
      ‖(applyUnitary U_C (ketZero (Fin n))).ofLp z‖ ^ 2 ≤ ((2 : ℝ) ^ (n - 1))⁻¹ := by
    intro z
    have hout : (applyUnitary U_C (ketZero (Fin n))).ofLp z =
        (hadTail : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) z 0 := by
      dsimp only [U_C]
      rw [applyUnitary_mul, cnotStarAux_apply_ketZero, applyUnitary_ofLp, Matrix.mulVec,
        dotProduct, Finset.sum_eq_single 0]
      · simp [ketZero_ofLp]
      · intro v _ hv; simp [ketZero_ofLp, hv]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hout, tensorSingleQubit_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
    have h0fac : ((uTail ⟨0, hn⟩ : Matrix (ZMod 2) (ZMod 2) ℂ) (z ⟨0, hn⟩) 0) =
        if z ⟨0, hn⟩ = 0 then 1 else 0 := by
      simp [uTail, Matrix.one_apply]
    have hrest_fac : ∀ q ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
        ((uTail q : Matrix (ZMod 2) (ZMod 2) ℂ) (z q) 0) = (Real.sqrt 2 : ℂ)⁻¹ := by
      intro q hq
      have hne : q ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hq).1
      have hq0 : q.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp [uTail, hq0, localHUnit, localHMat]
    simp only [Pi.zero_apply]
    rw [h0fac, Finset.prod_congr rfl hrest_fac, Finset.prod_const, Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    by_cases hz0 : z ⟨0, hn⟩ = 0
    · simp only [hz0, ↓reduceIte, one_mul, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow]
      rw [← pow_mul, mul_comm (n - 1) 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · simp only [hz0, ↓reduceIte, zero_mul, norm_zero, zero_pow two_ne_zero]
      positivity
  exact ⟨U_C, hUC_cliff, hUC_conj, hexp0, hpeak0, hexp_out, hprob_le⟩

end PeakedCircuit

/-! ### 2. Diagonal phase and basis-permutation sandwich (Section 6) -/

section SandwichVariant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unitary `U` is a **diagonal phase unitary** if it acts by computational-basis phases
`U |x⟩ = θ(x) |x⟩` with `‖θ(x)‖ = 1` (e.g., `T`, `R_z`, `CZ`, controlled-`R_z`)
(`main.tex:285`). -/
def IsDiagonalPhaseUnitary (U : QubitUnitary ι) : Prop :=
  ∃ θ : (ι → ZMod 2) → ℂ, (∀ x, ‖θ x‖ = 1) ∧ (U : Matrix _ _ ℂ) = Matrix.diagonal θ

theorem isDiagonalPhaseUnitary_iff (U : QubitUnitary ι) :
    IsDiagonalPhaseUnitary U ↔
      ∃ θ : (ι → ZMod 2) → ℂ, (∀ x, ‖θ x‖ = 1) ∧ (U : Matrix _ _ ℂ) = Matrix.diagonal θ := by
  rfl

/-- A unitary `U` is a **computational-basis permutation unitary** if `U |x⟩ = |σ(x)⟩` for some
bijection `σ : Equiv.Perm (ι → ZMod 2)` (e.g., `X`, `CNOT`, `Toffoli`) (`main.tex:285`). -/
def IsBasisPermUnitary (U : QubitUnitary ι) : Prop :=
  ∃ σ : Equiv.Perm (ι → ZMod 2),
    ∀ u v, (U : Matrix _ _ ℂ) u v = if u = σ v then 1 else 0

theorem isBasisPermUnitary_iff (U : QubitUnitary ι) :
    IsBasisPermUnitary U ↔
      ∃ σ : Equiv.Perm (ι → ZMod 2),
        ∀ u v, (U : Matrix _ _ ℂ) u v = if u = σ v then 1 else 0 := by
  rfl

/-- A unitary `U` is a **monomial unitary** if it combines a computational-basis permutation `σ`
and diagonal phases `θ` (`U |x⟩ = θ(x) |σ(x)⟩`), subsuming all compositions of diagonal phase
gates and computational-basis permutations (`main.tex:285`). -/
def IsMonomialUnitary (U : QubitUnitary ι) : Prop :=
  ∃ (σ : Equiv.Perm (ι → ZMod 2)) (θ : (ι → ZMod 2) → ℂ),
    (∀ x, ‖θ x‖ = 1) ∧ ∀ u v, (U : Matrix _ _ ℂ) u v = if u = σ v then θ v else 0

theorem isMonomialUnitary_iff (U : QubitUnitary ι) :
    IsMonomialUnitary U ↔
      ∃ (σ : Equiv.Perm (ι → ZMod 2)) (θ : (ι → ZMod 2) → ℂ),
        (∀ x, ‖θ x‖ = 1) ∧ ∀ u v, (U : Matrix _ _ ℂ) u v = if u = σ v then θ v else 0 := by
  rfl

theorem isMonomialUnitary_of_diagonal {U : QubitUnitary ι} (hU : IsDiagonalPhaseUnitary U) :
    IsMonomialUnitary U := by
  obtain ⟨θ, hθ, hdiag⟩ := hU
  refine ⟨Equiv.refl _, θ, hθ, fun u v ↦ ?_⟩
  rw [hdiag, Matrix.diagonal_apply]
  by_cases huv : u = v <;> simp [huv]

theorem isMonomialUnitary_of_basisPerm {U : QubitUnitary ι} (hU : IsBasisPermUnitary U) :
    IsMonomialUnitary U := by
  obtain ⟨σ, hσ⟩ := hU
  exact ⟨σ, fun _ ↦ 1, fun _ ↦ norm_one, hσ⟩

theorem isMonomialUnitary_mul {U V : QubitUnitary ι}
    (hU : IsMonomialUnitary U) (hV : IsMonomialUnitary V) :
    IsMonomialUnitary (U * V) := by
  obtain ⟨σ₁, θ₁, hθ₁, h1⟩ := hU
  obtain ⟨σ₂, θ₂, hθ₂, h2⟩ := hV
  refine ⟨σ₂.trans σ₁, fun x ↦ θ₁ (σ₂ x) * θ₂ x,
    fun x ↦ by rw [norm_mul, hθ₁, hθ₂, mul_one], fun u v ↦ ?_⟩
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  simp_rw [h1, h2]
  rw [Finset.sum_eq_single (σ₂ v)]
  · simp [Equiv.trans_apply]; rfl
  · intro w _ hw; simp [hw]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem isDiagonalPhaseUnitary_phaseTGate (q : ι) :
    IsDiagonalPhaseUnitary (phaseTGate q) := by
  refine ⟨fun x ↦ if x q = 0 then 1 else Complex.exp (Complex.I * (Real.pi / 4)), fun x ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact norm_one
    · have h : Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h]; exact Complex.norm_exp_ofReal_mul_I _
  · ext u v
    rw [phaseTGate_apply, Matrix.diagonal_apply]

theorem isDiagonalPhaseUnitary_czGate {q₁ q₂ : ι} (h : q₁ ≠ q₂) :
    IsDiagonalPhaseUnitary (czGate h) := by
  refine ⟨fun x ↦ (-1 : ℂ) ^ (x q₁ * x q₂).val, fun x ↦ by simp [norm_pow], ?_⟩
  ext u v
  rw [czGate_apply, Matrix.diagonal_apply]

theorem isBasisPermUnitary_cnotGate {ctrl tgt : ι} (h : ctrl ≠ tgt) :
    IsBasisPermUnitary (cnotGate h) := by
  let f : (ι → ZMod 2) → (ι → ZMod 2) := fun x ↦ Function.update x tgt (x tgt + x ctrl)
  have hf : Function.Involutive f := by
    intro x; ext j
    by_cases hj : j = tgt
    · rw [hj]; simp only [f, Function.update_self, Function.update_of_ne h]
      exact (by decide : ∀ a b : ZMod 2, a + b + b = a) _ _
    · simp only [f, Function.update_of_ne hj]
  refine ⟨hf.toPerm f, fun u v ↦ ?_⟩
  have hcol : ((cnotGate h : Matrix _ _ ℂ) *ᵥ (Cslib.Quantum.ket v).ofLp) u =
      (cnotGate h : Matrix _ _ ℂ) u v := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single v]
    · simp [Cslib.Quantum.ket_apply]
    · intro w _ hw; simp [Cslib.Quantum.ket_apply, hw]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hact := applyUnitary_cnotGate_ofLp h (Cslib.Quantum.ket v) u
  rw [applyUnitary_ofLp] at hact
  rw [← hcol, hact, Cslib.Quantum.ket_apply]
  have hiff : f u = v ↔ u = f v := ⟨fun heq ↦ by rw [← hf u, heq], fun heq ↦ by rw [heq, hf v]⟩
  change (if f u = v then (1 : ℂ) else 0) = if u = f v then 1 else 0
  by_cases huv : u = f v
  · simp [huv, hf v]
  · simp [huv, mt hiff.mp huv]

/-- **Monomial Sandwich Preserves Stabilizer Simulability** (Section 6, `main.tex:285`):
for any Clifford unitary `U_C` and any monomial unitaries `C₁, C₂` (subsuming all circuits built
from diagonal phase gates such as `T`/`CZ`/`R_z` and computational-basis permutations), the
measurement distribution of `C₂ U_C C₁ |0⟩^{⊗ n}` is an exact known permutation `σ₂` of the
measurement distribution of a pure stabilizer state `ψ_stab`. -/
theorem sandwich_output_distribution {C₁ U_C C₂ : QubitUnitary ι}
    (hC₁ : IsMonomialUnitary C₁) (hU : IsClifford U_C) (hC₂ : IsMonomialUnitary C₂) :
    ∃ (σ₂ : Equiv.Perm (ι → ZMod 2)) (ψ_stab : QubitHilbert ι) (hstab : IsStabilizerState ψ_stab),
      (∀ z : ι → ZMod 2,
        ‖(applyUnitary (C₂ * U_C * C₁) (ketZero ι)).ofLp z‖ ^ 2 =
          ‖ψ_stab.ofLp (σ₂.symm z)‖ ^ 2) ∧
      Cslib.Quantum.measure (applyUnitary (C₂ * U_C * C₁) (ketZero ι))
          (by rw [norm_applyUnitary, norm_ketZero]) =
        (Cslib.Quantum.measure ψ_stab ((isStabilizerState_iff ψ_stab).mp hstab).1).map σ₂ := by
  obtain ⟨σ₁, θ₁, hθ₁, h1⟩ := hC₁
  obtain ⟨σ₂, θ₂, hθ₂, h2⟩ := hC₂
  let U_shift : QubitUnitary ι := U_C * pauliToUnitary (PauliOp.pauliX (σ₁ 0))
  have hU_shift : IsClifford U_shift := isClifford_mul hU (isClifford_pauliToUnitary _)
  let ψ_stab : QubitHilbert ι := applyUnitary U_shift (ketZero ι)
  have hstab : IsStabilizerState ψ_stab := isStabilizerState_applyUnitary_of_clifford hU_shift
  have hC1_ket : applyUnitary C₁ (ketZero ι) =
      θ₁ 0 • applyUnitary (pauliToUnitary (PauliOp.pauliX (σ₁ 0))) (ketZero ι) := by
    ext z
    rw [applyUnitary_ofLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, applyUnitary_ofLp,
      coe_pauliToUnitary, Matrix.mulVec, dotProduct, Finset.sum_eq_single 0, Matrix.mulVec,
      dotProduct, Finset.sum_eq_single 0]
    · simp [ketZero_ofLp, h1, PauliOp.toMatrix_apply]
    · intro v _ hv; simp [ketZero_ofLp, hv]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro v _ hv; simp [ketZero_ofLp, hv]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hamp : ∀ z : ι → ZMod 2,
      (applyUnitary (C₂ * U_C * C₁) (ketZero ι)).ofLp z =
        (θ₂ (σ₂.symm z) * θ₁ 0) * ψ_stab.ofLp (σ₂.symm z) := by
    intro z
    rw [applyUnitary_mul, applyUnitary_mul, hC1_ket]
    have hUC_smul : applyUnitary U_C (θ₁ 0 •
        applyUnitary (pauliToUnitary (PauliOp.pauliX (σ₁ 0))) (ketZero ι)) =
        θ₁ 0 • ψ_stab := by
      ext w
      rw [applyUnitary_ofLp, WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        show ψ_stab = applyUnitary U_C
          (applyUnitary (pauliToUnitary (PauliOp.pauliX (σ₁ 0))) (ketZero ι)) from
            applyUnitary_mul U_C (pauliToUnitary (PauliOp.pauliX (σ₁ 0))) (ketZero ι),
        applyUnitary_ofLp, applyUnitary_ofLp, applyUnitary_ofLp]
    rw [hUC_smul, applyUnitary_ofLp]
    change ((C₂ : Matrix _ _ ℂ) *ᵥ (θ₁ 0 • ψ_stab).ofLp) z = _
    rw [Matrix.mulVec, dotProduct]
    simp_rw [h2, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (σ₂.symm z)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte]; ring
    · intro v _ hv
      have hne : z ≠ σ₂ v := fun h ↦ hv (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hprob : ∀ z : ι → ZMod 2,
      ‖(applyUnitary (C₂ * U_C * C₁) (ketZero ι)).ofLp z‖ ^ 2 =
        ‖ψ_stab.ofLp (σ₂.symm z)‖ ^ 2 := fun z ↦ by
    rw [hamp z, norm_mul, norm_mul, hθ₂, hθ₁, mul_one, one_mul]
  refine ⟨σ₂, ψ_stab, hstab, hprob, ?_⟩
  ext z
  rw [Cslib.Quantum.measure_apply, PMF.map_apply, tsum_eq_single (σ₂.symm z)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, Cslib.Quantum.measure_apply, hprob z]
  · intro v hv
    have hne : z ≠ σ₂ v := fun h ↦ hv (by rw [h, Equiv.symm_apply_apply])
    simp [hne]

/-- **Diagonal Phase Sandwich Preserves Exact Clifford Output Distribution**
(Section 6, `main.tex:285`): sandwiching any Clifford unitary `U_C` between arbitrary diagonal
phase unitaries `C₁, C₂` (including non-Clifford `T` and controlled-`R_z` circuits) leaves the
computational-basis measurement distribution of `|0⟩^{⊗ n}` identically unchanged. -/
theorem diagonal_sandwich_preserves_distribution {C₁ U_C C₂ : QubitUnitary ι}
    (hC₁ : IsDiagonalPhaseUnitary C₁) (hC₂ : IsDiagonalPhaseUnitary C₂) :
    (∀ z : ι → ZMod 2,
      ‖(applyUnitary (C₂ * U_C * C₁) (ketZero ι)).ofLp z‖ ^ 2 =
        ‖(applyUnitary U_C (ketZero ι)).ofLp z‖ ^ 2) ∧
    Cslib.Quantum.measure (applyUnitary (C₂ * U_C * C₁) (ketZero ι))
        (by rw [norm_applyUnitary, norm_ketZero]) =
      Cslib.Quantum.measure (applyUnitary U_C (ketZero ι))
        (by rw [norm_applyUnitary, norm_ketZero]) := by
  obtain ⟨θ₁, hθ₁, h1⟩ := hC₁
  obtain ⟨θ₂, hθ₂, h2⟩ := hC₂
  have hC1_ket : applyUnitary C₁ (ketZero ι) = θ₁ 0 • ketZero ι := by
    ext z
    rw [applyUnitary_ofLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    change ((C₁ : Matrix _ _ ℂ) *ᵥ (ketZero ι).ofLp) z = θ₁ 0 * (ketZero ι).ofLp z
    rw [h1, Matrix.mulVec_diagonal, ketZero_ofLp]
    by_cases hz : z = 0
    · subst hz; simp
    · simp [hz]
  have hprob : ∀ z : ι → ZMod 2,
      ‖(applyUnitary (C₂ * U_C * C₁) (ketZero ι)).ofLp z‖ ^ 2 =
        ‖(applyUnitary U_C (ketZero ι)).ofLp z‖ ^ 2 := by
    intro z
    rw [applyUnitary_mul, applyUnitary_mul, hC1_ket]
    have hUC_smul : applyUnitary U_C (θ₁ 0 • ketZero ι) = θ₁ 0 • applyUnitary U_C (ketZero ι) := by
      ext w
      rw [applyUnitary_ofLp, WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, applyUnitary_ofLp]
    rw [hUC_smul, applyUnitary_ofLp]
    change ‖((C₂ : Matrix _ _ ℂ) *ᵥ (θ₁ 0 • applyUnitary U_C (ketZero ι)).ofLp) z‖ ^ 2 = _
    rw [h2, Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
      norm_mul, hθ₂, hθ₁, one_mul, one_mul]
  refine ⟨hprob, ?_⟩
  ext z
  rw [Cslib.Quantum.measure_apply, Cslib.Quantum.measure_apply, hprob z]

end SandwichVariant

/-! ### 3. Unconditional non-degenerate joint-hypothesis witnesses (`n = 2`) -/

section NonVacuityWitnesses

/-- Non-degenerate `n = 2` Bell-state witness jointly instantiating
`stabilizerState_affine_support_structure`, `ssbStatistic_ideal_mean_variance`,
`ssbStatistic_uniform_codim_one`, and `ssbStatistic_depolarizing` on `N = 10` samples and
depolarizing strength `η = 1 / 4`. -/
theorem witness_bellState_stabilizer_and_ssb :
    ∃ (U_C : QubitUnitary (Fin 2)) (ψ : QubitHilbert (Fin 2)) (hψ : IsStabilizerState ψ),
      IsClifford U_C ∧
      ψ = applyUnitary U_C (ketZero (Fin 2)) ∧
      (stateSupport ψ).card = 2 ^ 1 ∧
      (∫ samples, ssbStatistic (N := 10) (stateSupport ψ) samples
        ∂(Cslib.Probability.PMF.iid
          (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → ZMod 2)) 10).toMeasure = 1 / 2) ∧
      (ProbabilityTheory.variance (ssbStatistic (N := 10) (stateSupport ψ))
        (Cslib.Probability.PMF.iid
          (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → ZMod 2)) 10).toMeasure = 1 / 40) ∧
      (∫ samples, ssbStatistic (N := 10) (stateSupport ψ) samples
        ∂(Cslib.Probability.PMF.iid
          (depolarizingPMF (Cslib.Quantum.measure ψ ((isStabilizerState_iff ψ).mp hψ).1)
            (1 / 4) (by norm_num) (by norm_num)) 10).toMeasure = 7 / 8) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let U_C : QubitUnitary (Fin 2) := cnotGate h01 * hadamardGate 0
  let ψ : QubitHilbert (Fin 2) := applyUnitary U_C (ketZero (Fin 2))
  have hUC : IsClifford U_C := isClifford_mul (isClifford_cnotGate h01) (isClifford_hadamardGate 0)
  have hψ : IsStabilizerState ψ := isStabilizerState_applyUnitary_of_clifford hUC
  have hsupp_eq : stateSupport ψ = {fun _ ↦ 0, fun _ ↦ 1} := by
    have hcoeff : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
    ext z
    rw [mem_stateSupport_iff, Finset.mem_insert, Finset.mem_singleton]
    have hval : ψ.ofLp z =
        if z 0 = z 1 then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
      simp only [ψ, U_C, applyUnitary_mul, applyUnitary_cnotGate_ofLp,
        applyUnitary_hadamardGate_ofLp, ketZero_ofLp]
      have h0_iff : Function.update (Function.update z 1 (z 1 + z 0)) 0 0 = 0 ↔ z 0 = z 1 := by
        constructor
        · intro h
          have h1 := congrFun h 1
          simp only [Function.update_of_ne h01.symm, Function.update_self, Pi.zero_apply] at h1
          exact (by decide : ∀ a b : ZMod 2, b + a = 0 → a = b) (z 0) (z 1) h1
        · intro heq; ext j
          fin_cases j
          · simp
          · simp only [Pi.zero_apply, heq]
            exact zmod2_add_self _
      have h1_ne : Function.update (Function.update z 1 (z 1 + z 0)) 0 1 ≠ 0 := by
        intro h; have := congrFun h 0; simp at this
      simp only [h1_ne, ↓reduceIte, mul_zero, add_zero]
      by_cases heq : z 0 = z 1
      · have h0 := h0_iff.mpr heq
        rw [h0]; simp [heq]
      · have h0 : Function.update (Function.update z 1 (z 1 + z 0)) 0 0 ≠ 0 :=
          mt h0_iff.mp heq
        simp only [heq, h0, ↓reduceIte, mul_zero]
    rw [hval]
    have hcases : z 0 = z 1 ↔ (z = fun _ ↦ 0) ∨ (z = fun _ ↦ 1) := by
      constructor
      · intro heq
        rcases zmod2_cases (z 0) with h0 | h0
        · left; ext j; fin_cases j <;> simp [h0, ← heq]
        · right; ext j; fin_cases j <;> simp [h0, ← heq]
      · rintro (rfl | rfl) <;> rfl
    rw [← hcases]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ hcoeff⟩
    · exact ⟨fun h0 ↦ (h0 rfl).elim, fun hh ↦ (h hh).elim⟩
  have hcard : (stateSupport ψ).card = 2 ^ 1 := by
    rw [hsupp_eq, Finset.card_pair (by intro h; have := congrFun h 0; exact zero_ne_one this)]
    rfl
  have hcodim := ssbStatistic_uniform_codim_one (ι := Fin 2)
    (by simp : 1 ≤ Fintype.card (Fin 2)) (S := stateSupport ψ) (by simpa using hcard)
    (N := 10) (by norm_num)
  have hdep := ssbStatistic_depolarizing hψ hcard (1 / 4) (by norm_num) (by norm_num)
    (N := 10) (by norm_num)
  refine ⟨U_C, ψ, hψ, hUC, rfl, hcard, hcodim.1, ?_, ?_⟩
  · rw [hcodim.2.1]; norm_num
  · rw [hdep.1]
    simp only [Fintype.card_fin]
    norm_num

/-- Non-degenerate `n = 2` witness instantiating `tCount_hierarchy`, `tCount_lower_bound`,
`unitaryStabilizerNullity_phaseTGate`, and `not_isClifford_phaseTGate`. -/
theorem witness_tCount_hierarchy_n2 :
    let U : QubitUnitary (Fin 2) := phaseTGate 0
    let C : CliffordTCircuit (Fin 2) := [CliffordTStep.tGate 0]
    ¬ IsClifford U ∧
    ImplementsUpToPhase C U ∧
    unitaryStabilizerNullity U = 1 ∧
    optimalTCount U = 1 ∧
    cliffordTCircuitTCount C = 1 := by
  intro U C
  have hnotC : ¬ IsClifford U := not_isClifford_phaseTGate (0 : Fin 2)
  have himpl : ImplementsUpToPhase C U := by
    rw [implementsUpToPhase_iff]
    refine ⟨1, norm_one, ?_⟩
    simp [C, U]
  have hnu : unitaryStabilizerNullity U = 1 := unitaryStabilizerNullity_phaseTGate (0 : Fin 2)
  have hhier := tCount_hierarchy himpl
  have htc : cliffordTCircuitTCount C = 1 := by
    simp [C]
  have hopt : optimalTCount U = 1 := by omega
  exact ⟨hnotC, himpl, hnu, hopt, htc⟩

/-- Non-degenerate `n = 2` witness instantiating `isClifford_brickworkCircuit_of_cliffordAngles`
and `fidelity_zero_clifford_not`. -/
theorem witness_brickwork_clifford_and_fidelity_zero :
    ∃ (U_C : QubitUnitary (Fin 2)),
      IsClifford U_C ∧
      unitaryStabilizerNullity U_C = 0 ∧
      unitaryFidelity U_C (U_C * pauliXGate 0) = 0 ∧
      IsClifford (U_C * pauliXGate 0) ∧
      unitaryStabilizerNullity (U_C * pauliXGate 0) = 0 := by
  let U_C : QubitUnitary (Fin 2) :=
    brickworkCircuit 2 2
      (fun _ _ ↦ ((1 : ℤ) : ℝ) * (Real.pi / 2))
      (fun _ _ ↦ ((2 : ℤ) : ℝ) * (Real.pi / 2))
      (fun _ _ ↦ ((-1 : ℤ) : ℝ) * (Real.pi / 2))
  have hC : IsClifford U_C :=
    isClifford_brickworkCircuit_of_cliffordAngles 2 2 (fun _ _ ↦ 1) (fun _ _ ↦ 2) (fun _ _ ↦ -1)
  have hfid := fidelity_zero_clifford_not U_C hC 0
  exact ⟨U_C, hC, (unitaryStabilizerNullity_eq_zero_iff U_C).mpr hC, hfid.1, hfid.2.1, hfid.2.2⟩

/-- Non-degenerate `n = 2` witness instantiating `diagonal_sandwich_preserves_distribution`
with non-Clifford `T` gates in both `C₁` and `C₂`. -/
theorem witness_diagonal_sandwich_nonClifford :
    let C₁ : QubitUnitary (Fin 2) := phaseTGate 0
    let U_C : QubitUnitary (Fin 2) := hadamardGate 0
    let C₂ : QubitUnitary (Fin 2) := phaseTGate 1
    ¬ IsClifford C₁ ∧
    ¬ IsClifford C₂ ∧
    IsDiagonalPhaseUnitary C₁ ∧
    IsDiagonalPhaseUnitary C₂ ∧
    IsClifford U_C ∧
    ∀ z : Fin 2 → ZMod 2,
      ‖(applyUnitary (C₂ * U_C * C₁) (ketZero (Fin 2))).ofLp z‖ ^ 2 =
        ‖(applyUnitary U_C (ketZero (Fin 2))).ofLp z‖ ^ 2 := by
  intro C₁ U_C C₂
  have hD1 : IsDiagonalPhaseUnitary C₁ := isDiagonalPhaseUnitary_phaseTGate 0
  have hD2 : IsDiagonalPhaseUnitary C₂ := isDiagonalPhaseUnitary_phaseTGate 1
  exact ⟨not_isClifford_phaseTGate 0, not_isClifford_phaseTGate 1, hD1, hD2,
    isClifford_hadamardGate 0, (diagonal_sandwich_preserves_distribution hD1 hD2).1⟩

end NonVacuityWitnesses

end Papers.arxiv_2608_15963
