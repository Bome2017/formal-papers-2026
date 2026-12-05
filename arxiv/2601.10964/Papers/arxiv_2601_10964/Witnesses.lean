module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. C. Papadopoulos, Ramin
   Ayanzadeh, "Stabilizer Code-Generic Universal Fault-Tolerant Quantum Computation",
   arXiv:2601.10964, https://arxiv.org/abs/2601.10964. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode
public import Papers.arxiv_2601_10964.ReedMuller15

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Stabilizer Code Benchmarks and Joint-Hypothesis Non-Vacuity Witnesses

This module constructs genuine, non-degenerate `EncodedQubit` witnesses for the benchmark quantum
error-correcting codes cited in Papadopoulos and Ayanzadeh (`arXiv:2601.10964`,
`main.tex:86, 115, 163-164, 246, 433`), proves their exact parameters `[[n, 1, d]]`, and
instantiates the main pieceable controlled-flip, intermediate-code fault-tolerance, heterogeneous
`CX`, and stabilizer-generic `T`-gate theorems with zero `sorry` and zero `native_decide`:

1. **`GSCH_{3, 5}` (`[[15, 1, 3]]`) and `GSCH_{5, 5}` (`[[25, 1, 5]]`)** (`main.tex:164`).
2. **`[[5, 1, 3]]` five-qubit non-CSS code** (`main.tex:163`), explicitly proved non-CSS with
   `numLogicalQubits = 1`, `minDist = 3`, and weight-5 logicals `X^{⊗ 5}`, `Z^{⊗ 5}`.
3. **`[[7, 1, 3]]` Steane CSS code** (`main.tex:115, 433`), reusing upstream
   `InformationTheory.steaneParityCheck`, with `numLogicalQubits = 1`, `minDist = 3`, and
   weight-3 logicals.
4. **`[[9, 1, 3]]` distance-3 rotated surface code** (`main.tex:115`), with `numLogicalQubits = 1`,
   `minDist = 3`, and weight-3 logicals.
5. **End-to-end joint-hypothesis instantiations** (combining the above with `reedMuller15Encoded`
   and `transversalTDagger15_encode` from `ReedMuller15`):
   * Pieceable transversal `CX` from `GSCH_{3, 5}` to the non-CSS `[[5, 1, 3]]` code with
     intermediate distance `≥ 3`, 1-fault correctability, and `+1` intermediate observables.
   * Heterogeneous stabilizer-generic `CX` between the `[[9, 1, 3]]` rotated surface code and the
     `[[7, 1, 3]]` Steane code via `GSCH_{3, 3}` ancillas.
   * Stabilizer-generic logical `T` gate on the non-CSS `[[5, 1, 3]]` code mediated by
     `GSCH_{3, 7}` ancillas and the `[[15, 1, 3]]` Reed–Muller helper code.

## Main definitions

* `Papers.arxiv_2601_10964.gschThreeFive`, `Papers.arxiv_2601_10964.gschFiveFive`:
  `GSCH_{3, 5}` and `GSCH_{5, 5}` ancillas.
* `Papers.arxiv_2601_10964.fiveQubitCode`, `Papers.arxiv_2601_10964.fiveQubitEncoded`:
  the `[[5, 1, 3]]` Laflamme–Miquel–Paz–Zurek non-CSS code.
* `Papers.arxiv_2601_10964.steaneStabCode`, `Papers.arxiv_2601_10964.steaneEncoded`:
  the `[[7, 1, 3]]` Steane CSS code on `InformationTheory.steaneParityCheck`.
* `Papers.arxiv_2601_10964.rotatedSurfaceCode`, `Papers.arxiv_2601_10964.rotatedSurfaceEncoded`:
  the `[[9, 1, 3]]` distance-3 rotated surface CSS code.

## Main results

* `Papers.arxiv_2601_10964.minDist_fiveQubitCode`,
  `Papers.arxiv_2601_10964.fiveQubitCode_not_pure_X_or_Z`: `[[5, 1, 3]]` parameters and non-CSS
  structure.
* `Papers.arxiv_2601_10964.minDist_steaneStabCode`,
  `Papers.arxiv_2601_10964.minDist_rotatedSurfaceCode`: exact minimum distances `3`.
* `Papers.arxiv_2601_10964.witness_pieceable_cx_gsch35_to_fiveQubit`,
  `Papers.arxiv_2601_10964.witness_heterogeneous_cx_surface9_steane7`,
  `Papers.arxiv_2601_10964.witness_generic_T_on_fiveQubit_via_RM15`: joint-hypothesis
  non-vacuity instantiations of the paper's main protocols.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_10964

open Complex Finset Matrix Submodule
open InformationTheory.Coding
open Cslib.Quantum
open scoped BigOperators

private lemma zmod2_cases_w (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma zmod2_add_self_w (x : ZMod 2) : x + x = 0 := by revert x; decide

private lemma pauliX_mul_pauliZ_of_dot_one {ι : Type*} [Fintype ι]
    {u v : ι → ZMod 2} (hdot : (∑ q : ι, v q * u q) = 1) :
    PauliOp.pauliX u * PauliOp.pauliZ v =
      PauliOp.negOne * (PauliOp.pauliZ v * PauliOp.pauliX u) := by
  apply PauliOp.ext
  · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, PauliOp.phase_pauliX,
      PauliOp.phase_pauliZ, PauliOp.zVec_pauliX, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
      PauliOp.xVec_pauliX, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero,
      Nat.cast_zero, zero_add, add_zero, hdot]
    decide
  · ext q; simp [add_comm]
  · ext q; simp [add_comm]

/-! ### 1. Concrete `GSCH_{3, 5}` (`[[15, 1, 3]]`) and `GSCH_{5, 5}` (`[[25, 1, 5]]`) -/

section ConcreteGSC

/-- `GSCH_{3, 5}` (`[[15, 1, 3]]`) ancilla used in `main.tex:164` for distance-3 codes of logical
Pauli weight `≤ 5`. -/
def gschThreeFive : EncodedQubit (Fin 3 × Fin 5) :=
  gschEncoded 3 5 (by decide) (by decide)

theorem minDist_gschThreeFive : gschThreeFive.code.minDist = 3 := by
  rw [gschThreeFive, code_gschEncoded, minDist_gscCode (by decide) (by decide)]
  decide

/-- `GSCH_{5, 5}` (`[[25, 1, 5]]`) ancilla used in `main.tex:164` for distance-5 codes. -/
def gschFiveFive : EncodedQubit (Fin 5 × Fin 5) :=
  gschEncoded 5 5 (by decide) (by decide)

theorem minDist_gschFiveFive : gschFiveFive.code.minDist = 5 := by
  rw [gschFiveFive, code_gschEncoded, minDist_gscCode (by decide) (by decide)]
  decide

end ConcreteGSC

/-! ### 2. The `[[5, 1, 3]]` Laflamme–Miquel–Paz–Zurek Non-CSS Code (`main.tex:163`) -/

section FiveQubitCode

private def fiveQubitGenX (r : Fin 4) (q : Fin 5) : ZMod 2 :=
  if q.val = r.val ∨ q.val = (r.val + 3) % 5 then 1 else 0

private def fiveQubitGenZ (r : Fin 4) (q : Fin 5) : ZMod 2 :=
  if q.val = (r.val + 1) % 5 ∨ q.val = (r.val + 2) % 5 then 1 else 0

/-- The 4 cyclic stabilizer generators `XZZXI`, `IXZZX`, `XIXZZ`, `ZXIXZ` of the `[[5, 1, 3]]`
non-CSS five-qubit code (`main.tex:163`). -/
def fiveQubitGen (r : Fin 4) : PauliOp (Fin 5) :=
  ⟨0, fiveQubitGenX r, fiveQubitGenZ r⟩

private lemma fiveQubitGen_mul_self (r : Fin 4) : fiveQubitGen r * fiveQubitGen r = 1 := by
  apply PauliOp.ext
  · simp only [PauliOp.phase_mul, PauliOp.phase_one, fiveQubitGen, fiveQubitGenX, fiveQubitGenZ]
    fin_cases r <;> decide
  · ext q
    simp only [PauliOp.xVec_mul, PauliOp.xVec_one, Pi.add_apply, Pi.zero_apply, fiveQubitGen,
      fiveQubitGenX]
    fin_cases r <;> fin_cases q <;> decide
  · ext q
    simp only [PauliOp.zVec_mul, PauliOp.zVec_one, Pi.add_apply, Pi.zero_apply, fiveQubitGen,
      fiveQubitGenZ]
    fin_cases r <;> fin_cases q <;> decide

private lemma fiveQubitGen_commute (r s : Fin 4) : Commute (fiveQubitGen r) (fiveQubitGen s) := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
  simp only [PauliOp.symplecticVec_apply, fiveQubitGen, fiveQubitGenX, fiveQubitGenZ]
  fin_cases r <;> fin_cases s <;> decide

/-- Explicit generator product `∏_{r : Fin 4} g_r^{c_r}` indexing the 16 elements of the
`[[5, 1, 3]]` stabilizer group. -/
def fiveQubitWord (c : Fin 4 → ZMod 2) : PauliOp (Fin 5) :=
  (if c 0 = 1 then fiveQubitGen 0 else 1) *
    ((if c 1 = 1 then fiveQubitGen 1 else 1) *
      ((if c 2 = 1 then fiveQubitGen 2 else 1) *
        (if c 3 = 1 then fiveQubitGen 3 else 1)))

private lemma fiveQubitWord_zero : fiveQubitWord 0 = 1 := by
  simp [fiveQubitWord]

private lemma fiveQubitWord_mul (c d : Fin 4 → ZMod 2) :
    fiveQubitWord c * fiveQubitWord d = fiveQubitWord (c + d) := by
  have hc : ∀ (r s : Fin 4) (a b : ZMod 2),
      Commute (if a = 1 then fiveQubitGen r else 1) (if b = 1 then fiveQubitGen s else 1) := by
    intro r s a b
    split_ifs
    · exact fiveQubitGen_commute r s
    · exact Commute.one_right _
    · exact Commute.one_left _
    · exact Commute.one_left _
  have hsq : ∀ (r : Fin 4) (a b : ZMod 2),
      (if a = 1 then fiveQubitGen r else 1) * (if b = 1 then fiveQubitGen r else 1) =
        if a + b = 1 then fiveQubitGen r else 1 := by
    intro r a b
    rcases zmod2_cases_w a with rfl | rfl <;> rcases zmod2_cases_w b with rfl | rfl
    · simp
    · simp
    · simp
    · simp [fiveQubitGen_mul_self, zmod2_add_self_w]
  let A0 := if c 0 = 1 then fiveQubitGen 0 else 1
  let A1 := if c 1 = 1 then fiveQubitGen 1 else 1
  let A2 := if c 2 = 1 then fiveQubitGen 2 else 1
  let A3 := if c 3 = 1 then fiveQubitGen 3 else 1
  let B0 := if d 0 = 1 then fiveQubitGen 0 else 1
  let B1 := if d 1 = 1 then fiveQubitGen 1 else 1
  let B2 := if d 2 = 1 then fiveQubitGen 2 else 1
  let B3 := if d 3 = 1 then fiveQubitGen 3 else 1
  have h10 : A1 * B0 = B0 * A1 := (hc 1 0 _ _).eq
  have h20 : A2 * B0 = B0 * A2 := (hc 2 0 _ _).eq
  have h30 : A3 * B0 = B0 * A3 := (hc 3 0 _ _).eq
  have h21 : A2 * B1 = B1 * A2 := (hc 2 1 _ _).eq
  have h31 : A3 * B1 = B1 * A3 := (hc 3 1 _ _).eq
  have h32 : A3 * B2 = B2 * A3 := (hc 3 2 _ _).eq
  change (A0 * (A1 * (A2 * A3))) * (B0 * (B1 * (B2 * B3))) = _
  have hrearr : (A0 * (A1 * (A2 * A3))) * (B0 * (B1 * (B2 * B3))) =
      (A0 * B0) * ((A1 * B1) * ((A2 * B2) * (A3 * B3))) := by
    calc (A0 * (A1 * (A2 * A3))) * (B0 * (B1 * (B2 * B3)))
        = A0 * (A1 * (A2 * ((A3 * B0) * (B1 * (B2 * B3))))) := by simp [mul_assoc]
      _ = A0 * (A1 * ((A2 * B0) * (A3 * (B1 * (B2 * B3))))) := by rw [h30]; simp [mul_assoc]
      _ = A0 * ((A1 * B0) * (A2 * (A3 * (B1 * (B2 * B3))))) := by rw [h20]; simp [mul_assoc]
      _ = (A0 * B0) * (A1 * (A2 * ((A3 * B1) * (B2 * B3)))) := by rw [h10]; simp [mul_assoc]
      _ = (A0 * B0) * (A1 * ((A2 * B1) * (A3 * (B2 * B3)))) := by rw [h31]; simp [mul_assoc]
      _ = (A0 * B0) * ((A1 * B1) * (A2 * ((A3 * B2) * B3))) := by rw [h21]; simp [mul_assoc]
      _ = (A0 * B0) * ((A1 * B1) * ((A2 * B2) * (A3 * B3))) := by rw [h32]; simp [mul_assoc]
  rw [hrearr]
  simp only [A0, A1, A2, A3, B0, B1, B2, B3, hsq, fiveQubitWord, Pi.add_apply]

private lemma fiveQubitWord_xVec (c : Fin 4 → ZMod 2) (q : Fin 5) :
    (fiveQubitWord c).xVec q =
      c 0 * fiveQubitGenX 0 q + c 1 * fiveQubitGenX 1 q +
        c 2 * fiveQubitGenX 2 q + c 3 * fiveQubitGenX 3 q := by
  rcases zmod2_cases_w (c 0) with h0 | h0 <;> rcases zmod2_cases_w (c 1) with h1 | h1 <;>
    rcases zmod2_cases_w (c 2) with h2 | h2 <;> rcases zmod2_cases_w (c 3) with h3 | h3 <;>
    simp [fiveQubitWord, fiveQubitGen, h0, h1, h2, h3, add_assoc]

private lemma fiveQubitWord_zVec (c : Fin 4 → ZMod 2) (q : Fin 5) :
    (fiveQubitWord c).zVec q =
      c 0 * fiveQubitGenZ 0 q + c 1 * fiveQubitGenZ 1 q +
        c 2 * fiveQubitGenZ 2 q + c 3 * fiveQubitGenZ 3 q := by
  rcases zmod2_cases_w (c 0) with h0 | h0 <;> rcases zmod2_cases_w (c 1) with h1 | h1 <;>
    rcases zmod2_cases_w (c 2) with h2 | h2 <;> rcases zmod2_cases_w (c 3) with h3 | h3 <;>
    simp [fiveQubitWord, fiveQubitGen, h0, h1, h2, h3, add_assoc]

private lemma fiveQubitWord_nonzero_of_ne_zero {c : Fin 4 → ZMod 2} (hc : c ≠ 0) :
    ∃ q : Fin 5, (fiveQubitWord c).xVec q ≠ 0 ∨ (fiveQubitWord c).zVec q ≠ 0 := by
  have hdec : ∀ (a0 a1 a2 a3 : ZMod 2), (a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0) →
      ∃ q : Fin 5,
        (a0 * fiveQubitGenX 0 q + a1 * fiveQubitGenX 1 q +
          a2 * fiveQubitGenX 2 q + a3 * fiveQubitGenX 3 q) ≠ 0 ∨
        (a0 * fiveQubitGenZ 0 q + a1 * fiveQubitGenZ 1 q +
          a2 * fiveQubitGenZ 2 q + a3 * fiveQubitGenZ 3 q) ≠ 0 := by
    decide
  have hne : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hc; ext r; fin_cases r <;> simp [hall]
  obtain ⟨q, hq⟩ := hdec (c 0) (c 1) (c 2) (c 3) hne
  exact ⟨q, by simpa [fiveQubitWord_xVec, fiveQubitWord_zVec] using hq⟩

private lemma fiveQubitWord_negOne (c : Fin 4 → ZMod 2) : fiveQubitWord c ≠ PauliOp.negOne := by
  intro h
  by_cases hc : c = 0
  · subst hc
    rw [fiveQubitWord_zero] at h
    have hph := congrArg PauliOp.phase h
    simp only [PauliOp.phase_one, PauliOp.phase_negOne] at hph
    exact absurd hph (by decide)
  · obtain ⟨q, hq⟩ := fiveQubitWord_nonzero_of_ne_zero hc
    rcases hq with hx | hz
    · have h0 := congrFun (congrArg PauliOp.xVec h) q
      simp only [PauliOp.xVec_negOne, Pi.zero_apply] at h0
      exact hx h0
    · have h0 := congrFun (congrArg PauliOp.zVec h) q
      simp only [PauliOp.zVec_negOne, Pi.zero_apply] at h0
      exact hz h0

/-- **The `[[5, 1, 3]]` Non-CSS Five-Qubit Stabilizer Code (`main.tex:163`)**. -/
def fiveQubitCode : StabilizerCode (Fin 5) where
  stabilizer :=
    { carrier := Set.range fiveQubitWord
      mul_mem' := by rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨c + d, (fiveQubitWord_mul c d).symm⟩
      one_mem' := ⟨0, fiveQubitWord_zero⟩
      inv_mem' := by
        rintro _ ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        symm
        apply inv_eq_of_mul_eq_one_right
        rw [fiveQubitWord_mul]
        have hcc : c + c = 0 := by ext r; exact zmod2_add_self_w _
        rw [hcc, fiveQubitWord_zero] }
  comm_stabilizer := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    rw [commute_iff_eq, fiveQubitWord_mul, fiveQubitWord_mul, add_comm]
  negOne_notMem := by
    rintro ⟨c, hc⟩
    exact fiveQubitWord_negOne c hc

theorem fiveQubitGen_mem_stabilizer (r : Fin 4) : fiveQubitGen r ∈ fiveQubitCode.stabilizer := by
  refine ⟨fun s ↦ if s = r then 1 else 0, ?_⟩
  fin_cases r <;> simp [fiveQubitWord]

/-- `fiveQubitCode` is genuinely non-CSS: its stabilizer contains `XZZXI`, which has both
nonzero `X`-support and nonzero `Z`-support. -/
theorem fiveQubitCode_not_pure_X_or_Z :
    ∃ g ∈ fiveQubitCode.stabilizer, g.xVec ≠ 0 ∧ g.zVec ≠ 0 := by
  refine ⟨fiveQubitGen 0, fiveQubitGen_mem_stabilizer 0, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [fiveQubitGen, fiveQubitGenX] at h0
  · intro h
    have h1 := congrFun h 1
    simp [fiveQubitGen, fiveQubitGenZ] at h1

private def fiveQubitSympMap : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2 × ZMod 2) where
  toFun c := (fiveQubitWord c).symplecticVec
  map_add' c d := by rw [← fiveQubitWord_mul, PauliOp.symplecticVec_mul]
  map_smul' a c := by
    rcases zmod2_cases_w a with rfl | rfl
    · simp [fiveQubitWord_zero]
    · simp

private lemma fiveQubitSympMap_injective : Function.Injective fiveQubitSympMap := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  by_contra hne
  obtain ⟨q, hq⟩ := fiveQubitWord_nonzero_of_ne_zero hne
  have hcq := congrFun hc q
  simp only [fiveQubitSympMap, LinearMap.coe_mk, AddHom.coe_mk, PauliOp.symplecticVec_apply,
    Pi.zero_apply, Prod.mk_eq_zero] at hcq
  exact hq.elim (fun h ↦ h hcq.1) (fun h ↦ h hcq.2)

theorem numLogicalQubits_fiveQubitCode : fiveQubitCode.numLogicalQubits = 1 := by
  have hrange : LinearMap.range fiveQubitSympMap = fiveQubitCode.symplecticSubspace := by
    ext v
    rw [LinearMap.mem_range, StabilizerCode.mem_symplecticSubspace_iff]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨fiveQubitWord c, ⟨c, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, rfl⟩
  rw [StabilizerCode.numLogicalQubits_def, ← hrange,
    LinearMap.finrank_range_of_inj fiveQubitSympMap_injective, Module.finrank_pi,
    Fintype.card_fin, Fintype.card_fin]

/-- Logical `X̄ = X^{⊗ 5}` of the `[[5, 1, 3]]` five-qubit code (weight `5`). -/
def fiveQubitLogX : PauliOp (Fin 5) := PauliOp.pauliX (fun _ ↦ 1)

/-- Logical `Z̄ = Z^{⊗ 5}` of the `[[5, 1, 3]]` five-qubit code (weight `5`). -/
def fiveQubitLogZ : PauliOp (Fin 5) := PauliOp.pauliZ (fun _ ↦ 1)

theorem weight_fiveQubitLogX : fiveQubitLogX.weight = 5 := by
  have hs : fiveQubitLogX.support = Finset.univ := by
    ext q; simp [PauliOp.mem_support_iff, fiveQubitLogX]
  rw [PauliOp.weight_def, hs, Finset.card_univ, Fintype.card_fin]

theorem weight_fiveQubitLogZ : fiveQubitLogZ.weight = 5 := by
  have hs : fiveQubitLogZ.support = Finset.univ := by
    ext q; simp [PauliOp.mem_support_iff, fiveQubitLogZ]
  rw [PauliOp.weight_def, hs, Finset.card_univ, Fintype.card_fin]

private lemma fiveQubit_commute_word {P : PauliOp (Fin 5)}
    (hgen : ∀ r : Fin 4, Commute (fiveQubitGen r) P) (c : Fin 4 → ZMod 2) :
    Commute (fiveQubitWord c) P := by
  have hite : ∀ (r : Fin 4), Commute (if c r = 1 then fiveQubitGen r else 1) P := fun r ↦ by
    split_ifs
    · exact hgen r
    · exact Commute.one_left P
  exact Commute.mul_left (hite 0)
    (Commute.mul_left (hite 1) (Commute.mul_left (hite 2) (hite 3)))

theorem fiveQubitLogX_mem_centralizer : fiveQubitLogX ∈ fiveQubitCode.centralizer := by
  rw [fiveQubitCode.centralizer_def, Subgroup.mem_centralizer_iff]
  rintro _ ⟨c, rfl⟩
  refine (fiveQubit_commute_word (fun r ↦ ?_) c).eq
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
  simp only [PauliOp.symplecticVec_apply, fiveQubitGen, fiveQubitGenX, fiveQubitGenZ,
    fiveQubitLogX, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, Pi.zero_apply]
  fin_cases r <;> decide

theorem fiveQubitLogZ_mem_centralizer : fiveQubitLogZ ∈ fiveQubitCode.centralizer := by
  rw [fiveQubitCode.centralizer_def, Subgroup.mem_centralizer_iff]
  rintro _ ⟨c, rfl⟩
  refine (fiveQubit_commute_word (fun r ↦ ?_) c).eq
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
  simp only [PauliOp.symplecticVec_apply, fiveQubitGen, fiveQubitGenX, fiveQubitGenZ,
    fiveQubitLogZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply]
  fin_cases r <;> decide

theorem fiveQubitLogX_mul_logZ :
    fiveQubitLogX * fiveQubitLogZ = PauliOp.negOne * (fiveQubitLogZ * fiveQubitLogX) :=
  pauliX_mul_pauliZ_of_dot_one (by decide)

/-- Canonical `EncodedQubit` realization of the `[[5, 1, 3]]` five-qubit non-CSS code. -/
def fiveQubitEncoded : EncodedQubit (Fin 5) :=
  EncodedQubit.ofLogicalPair fiveQubitCode numLogicalQubits_fiveQubitCode
    fiveQubitLogX fiveQubitLogZ fiveQubitLogX_mem_centralizer fiveQubitLogZ_mem_centralizer
    (by ext q <;> simp [fiveQubitLogX, zmod2_add_self_w])
    (by ext q <;> simp [fiveQubitLogZ, zmod2_add_self_w])
    fiveQubitLogX_mul_logZ

@[simp]
theorem code_fiveQubitEncoded : fiveQubitEncoded.code = fiveQubitCode :=
  EncodedQubit.code_ofLogicalPair ..

@[simp]
theorem logX_fiveQubitEncoded : fiveQubitEncoded.logX = fiveQubitLogX :=
  EncodedQubit.logX_ofLogicalPair ..

@[simp]
theorem logZ_fiveQubitEncoded : fiveQubitEncoded.logZ = fiveQubitLogZ :=
  EncodedQubit.logZ_ofLogicalPair ..

private lemma fiveQubit_wt1_check :
    ∀ (i : Fin 5) (x z : ZMod 2), (x, z) ≠ (0, 0) →
      ∃ r : Fin 4,
        (∑ q : Fin 5,
          (fiveQubitGenX r q * (if q = i then z else 0) +
            fiveQubitGenZ r q * (if q = i then x else 0))) ≠ 0 := by
  decide

private lemma fiveQubit_wt2_check :
    ∀ (i j : Fin 5), i < j → ∀ (x₁ z₁ x₂ z₂ : ZMod 2),
      (x₁, z₁) ≠ (0, 0) → (x₂, z₂) ≠ (0, 0) →
      ∃ r : Fin 4,
        (∑ q : Fin 5,
          (fiveQubitGenX r q * (if q = i then z₁ else if q = j then z₂ else 0) +
            fiveQubitGenZ r q * (if q = i then x₁ else if q = j then x₂ else 0))) ≠ 0 := by
  decide

/-- The `[[5, 1, 3]]` five-qubit non-CSS code has exact quantum minimum distance `3`. -/
theorem minDist_fiveQubitCode : fiveQubitCode.minDist = 3 := by
  have hge : 3 ≤ fiveQubitCode.minDist := by
    rw [fiveQubitCode.le_minDist_iff (by rw [numLogicalQubits_fiveQubitCode]; omega)]
    intro E hE
    rw [StabilizerCode.isNontrivialLogical_def] at hE
    by_contra hlt
    have hne0 : E.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hwt0 : E.weight = 0 := by rw [PauliOp.weight_def, hempty, Finset.card_empty]
      rw [PauliOp.weight_eq_zero_iff_symplecticVec_eq_zero] at hwt0
      exact hE.2 (hwt0 ▸ fiveQubitCode.symplecticSubspace.zero_mem)
    have hcard_le : E.support.card ≤ 2 := by rw [← PauliOp.weight_def]; omega
    have hcard_pos : 1 ≤ E.support.card := Finset.one_le_card.mpr hne0
    rcases Nat.lt_or_eq_of_le hcard_le with h1 | h2
    · have hS1 : E.support.card = 1 := by omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hS1
      have hi_mem : i ∈ E.support := by rw [hi]; exact Finset.mem_singleton_self i
      have hp : (E.xVec i, E.zVec i) ≠ (0, 0) := by
        intro h0
        rcases PauliOp.mem_support_iff.mp hi_mem with hx | hz
        · exact hx (congrArg Prod.fst h0)
        · exact hz (congrArg Prod.snd h0)
      obtain ⟨r, hr⟩ := fiveQubit_wt1_check i (E.xVec i) (E.zVec i) hp
      have hcomm := (StabilizerCode.mem_centralizer_iff_symplecticInner.mp hE.1)
        (fiveQubitGen r).symplecticVec
        (fiveQubitCode.mem_symplecticSubspace_iff.mpr
          ⟨fiveQubitGen r, fiveQubitGen_mem_stabilizer r, rfl⟩)
      rw [PauliOp.symplecticInner_def] at hcomm
      apply hr
      convert hcomm using 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [PauliOp.symplecticVec_apply, fiveQubitGen]
      by_cases hqi : q = i
      · subst hqi; simp
      · have hnot : q ∉ E.support := by rw [hi]; simp [hqi]
        rw [PauliOp.mem_support_iff] at hnot; push Not at hnot
        simp [hqi, hnot.1, hnot.2]
    · obtain ⟨i₀, j₀, hij₀, hij_eq₀⟩ := Finset.card_eq_two.mp h2
      have hpair : ∃ i j : Fin 5, i < j ∧ E.support = {i, j} := by
        rcases lt_or_gt_of_ne hij₀ with hlt' | hgt'
        · exact ⟨i₀, j₀, hlt', hij_eq₀⟩
        · exact ⟨j₀, i₀, hgt', by rw [hij_eq₀, Finset.pair_comm]⟩
      obtain ⟨i, j, hij, hij_eq⟩ := hpair
      have hp₁ : (E.xVec i, E.zVec i) ≠ (0, 0) := by
        intro h0
        rcases PauliOp.mem_support_iff.mp (hij_eq ▸ Finset.mem_insert_self i {j}) with hx | hz
        · exact hx (congrArg Prod.fst h0)
        · exact hz (congrArg Prod.snd h0)
      have hp₂ : (E.xVec j, E.zVec j) ≠ (0, 0) := by
        intro h0
        rcases PauliOp.mem_support_iff.mp
            (hij_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) with hx | hz
        · exact hx (congrArg Prod.fst h0)
        · exact hz (congrArg Prod.snd h0)
      obtain ⟨r, hr⟩ := fiveQubit_wt2_check i j hij (E.xVec i) (E.zVec i)
        (E.xVec j) (E.zVec j) hp₁ hp₂
      have hcomm := (StabilizerCode.mem_centralizer_iff_symplecticInner.mp hE.1)
        (fiveQubitGen r).symplecticVec
        (fiveQubitCode.mem_symplecticSubspace_iff.mpr
          ⟨fiveQubitGen r, fiveQubitGen_mem_stabilizer r, rfl⟩)
      rw [PauliOp.symplecticInner_def] at hcomm
      apply hr
      convert hcomm using 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [PauliOp.symplecticVec_apply, fiveQubitGen]
      by_cases hqi : q = i
      · subst hqi; simp
      · by_cases hqj : q = j
        · subst hqj; simp [ne_of_gt hij]
        · have hnot : q ∉ E.support := by rw [hij_eq]; simp [hqi, hqj]
          rw [PauliOp.mem_support_iff] at hnot; push Not at hnot
          simp [hqi, hqj, hnot.1, hnot.2]
  have hle : fiveQubitCode.minDist ≤ 3 := by
    let L : PauliOp (Fin 5) := fiveQubitGen 0 * fiveQubitLogX
    have hLcent : L ∈ fiveQubitCode.centralizer :=
      fiveQubitCode.centralizer.mul_mem
        (fiveQubitCode.stabilizer_le_centralizer (fiveQubitGen_mem_stabilizer 0))
        fiveQubitLogX_mem_centralizer
    have hLanti : L * fiveQubitLogZ = PauliOp.negOne * (fiveQubitLogZ * L) := by
      have hgZ : fiveQubitGen 0 * fiveQubitLogZ = fiveQubitLogZ * fiveQubitGen 0 :=
        Subgroup.mem_centralizer_iff.mp
          (fiveQubitCode.centralizer_def ▸ fiveQubitLogZ_mem_centralizer)
          (fiveQubitGen 0) (fiveQubitGen_mem_stabilizer 0)
      have hneg : fiveQubitGen 0 * PauliOp.negOne = PauliOp.negOne * fiveQubitGen 0 := by
        apply PauliOp.ext
        · simp [add_comm]
        · ext q; simp
        · ext q; simp
      calc L * fiveQubitLogZ = fiveQubitGen 0 * (fiveQubitLogX * fiveQubitLogZ) := by
            simp [L, mul_assoc]
        _ = fiveQubitGen 0 * (PauliOp.negOne * (fiveQubitLogZ * fiveQubitLogX)) := by
            rw [fiveQubitLogX_mul_logZ]
        _ = (fiveQubitGen 0 * PauliOp.negOne) * (fiveQubitLogZ * fiveQubitLogX) := by
            simp [mul_assoc]
        _ = PauliOp.negOne * ((fiveQubitGen 0 * fiveQubitLogZ) * fiveQubitLogX) := by
            rw [hneg]; simp [mul_assoc]
        _ = PauliOp.negOne * (fiveQubitLogZ * L) := by
            rw [hgZ]; simp [L, mul_assoc]
    have hLlog : fiveQubitCode.IsNontrivialLogical L :=
      isNontrivialLogical_of_anticomm hLcent fiveQubitLogZ_mem_centralizer hLanti
    have hwt : L.weight = 3 := by
      have hsupp : L.support = ({1, 2, 4} : Finset (Fin 5)) := by
        ext q
        rw [PauliOp.mem_support_iff]
        simp only [L, PauliOp.xVec_mul, PauliOp.zVec_mul, Pi.add_apply, fiveQubitGen, fiveQubitGenX,
          fiveQubitGenZ, fiveQubitLogX, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, Pi.zero_apply]
        fin_cases q <;> decide
      rw [PauliOp.weight_def, hsupp]; decide
    exact hwt ▸ fiveQubitCode.minDist_le_weight hLlog
  omega

end FiveQubitCode

/-! ### 3. The `[[7, 1, 3]]` Steane CSS Code (`main.tex:115, 433`) -/

section SteaneCode

/-- The `[[7, 1, 3]]` Steane CSS code as an `InformationTheory.Coding.CSSCode`, directly reusing
`InformationTheory.steaneParityCheck` from `PaperLib.InformationTheory.Coding.CSSCode`. -/
def steaneCSS : InformationTheory.Coding.CSSCode (Fin 3) (Fin 3) (Fin 7) where
  hX := InformationTheory.steaneParityCheck
  hZ := InformationTheory.steaneParityCheck
  orth := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- The `[[7, 1, 3]]` Steane stabilizer code. -/
def steaneStabCode : StabilizerCode (Fin 7) := steaneCSS.toStabilizerCode

private lemma rank_steaneParityCheck : InformationTheory.steaneParityCheck.rank = 3 := by
  have hle : InformationTheory.steaneParityCheck.rank ≤ 3 := by
    simpa only [Fintype.card_fin] using
      Matrix.rank_le_card_height InformationTheory.steaneParityCheck
  let e : Fin 3 ↪ Fin 7 := ⟨![0, 1, 3], by decide⟩
  have hsub : InformationTheory.steaneParityCheck.submatrix id e =
      (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hge : 3 ≤ InformationTheory.steaneParityCheck.rank := by
    have hr := Matrix.rank_submatrix_le InformationTheory.steaneParityCheck id e
    rw [hsub, Matrix.rank_one, Fintype.card_fin] at hr
    exact hr
  omega

theorem numLogicalQubits_steaneStabCode : steaneStabCode.numLogicalQubits = 1 := by
  rw [steaneStabCode, CSSCode.numLogicalQubits_toStabilizerCode]
  simp only [steaneCSS, Fintype.card_fin, rank_steaneParityCheck]

/-- Weight-3 logical `X̄ = X_0 X_1 X_2` of the Steane code. -/
def steaneLogX : PauliOp (Fin 7) :=
  PauliOp.pauliX (fun q : Fin 7 ↦ if q.val < 3 then 1 else 0)

/-- Weight-3 logical `Z̄ = Z_0 Z_1 Z_2` of the Steane code. -/
def steaneLogZ : PauliOp (Fin 7) :=
  PauliOp.pauliZ (fun q : Fin 7 ↦ if q.val < 3 then 1 else 0)

theorem weight_steaneLogX : steaneLogX.weight = 3 := by
  have hs : steaneLogX.support = ({0, 1, 2} : Finset (Fin 7)) := by
    ext q
    simp only [PauliOp.mem_support_iff, steaneLogX, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
      Pi.zero_apply]
    fin_cases q <;> decide
  rw [PauliOp.weight_def, hs]; decide

theorem weight_steaneLogZ : steaneLogZ.weight = 3 := by
  have hs : steaneLogZ.support = ({0, 1, 2} : Finset (Fin 7)) := by
    ext q
    simp only [PauliOp.mem_support_iff, steaneLogZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
      Pi.zero_apply]
    fin_cases q <;> decide
  rw [PauliOp.weight_def, hs]; decide

theorem steaneLogX_mem_centralizer : steaneLogX ∈ steaneStabCode.centralizer := by
  rw [steaneStabCode, mem_centralizer_css_iff]
  refine ⟨?_, by simp [steaneLogX]⟩
  ext i
  simp only [steaneCSS, steaneLogX, PauliOp.xVec_pauliX]
  fin_cases i <;> decide

theorem steaneLogZ_mem_centralizer : steaneLogZ ∈ steaneStabCode.centralizer := by
  rw [steaneStabCode, mem_centralizer_css_iff]
  refine ⟨by simp [steaneLogZ], ?_⟩
  ext i
  simp only [steaneCSS, steaneLogZ, PauliOp.zVec_pauliZ]
  fin_cases i <;> decide

theorem steaneLogX_mul_logZ :
    steaneLogX * steaneLogZ = PauliOp.negOne * (steaneLogZ * steaneLogX) :=
  pauliX_mul_pauliZ_of_dot_one (by decide)

/-- Canonical `EncodedQubit` realization of the `[[7, 1, 3]]` Steane CSS code. -/
def steaneEncoded : EncodedQubit (Fin 7) :=
  EncodedQubit.ofLogicalPair steaneStabCode numLogicalQubits_steaneStabCode
    steaneLogX steaneLogZ steaneLogX_mem_centralizer steaneLogZ_mem_centralizer
    (by ext q <;> simp [steaneLogX, zmod2_add_self_w])
    (by ext q <;> simp [steaneLogZ, zmod2_add_self_w])
    steaneLogX_mul_logZ

@[simp]
theorem code_steaneEncoded : steaneEncoded.code = steaneStabCode :=
  EncodedQubit.code_ofLogicalPair ..

@[simp]
theorem logX_steaneEncoded : steaneEncoded.logX = steaneLogX :=
  EncodedQubit.logX_ofLogicalPair ..

@[simp]
theorem logZ_steaneEncoded : steaneEncoded.logZ = steaneLogZ :=
  EncodedQubit.logZ_ofLogicalPair ..

/-- The `[[7, 1, 3]]` Steane CSS code has exact quantum minimum distance `3`. -/
theorem minDist_steaneStabCode : steaneStabCode.minDist = 3 := by
  have hcol0 : ∀ j : Fin 7, InformationTheory.steaneParityCheck.col j ≠ 0 := by
    intro j; fin_cases j <;> decide
  have hcolInj : Function.Injective InformationTheory.steaneParityCheck.col := by
    intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact absurd h (by decide)
  have hge : 3 ≤ steaneStabCode.minDist := by
    rw [steaneStabCode.le_minDist_iff (by rw [numLogicalQubits_steaneStabCode]; omega)]
    intro E hE
    rw [StabilizerCode.isNontrivialLogical_def] at hE
    rcases hE with ⟨hcent, hnotSymp⟩
    rw [steaneStabCode, mem_centralizer_css_iff] at hcent
    by_cases hx0 : E.xVec = 0
    · have hz0 : E.zVec ≠ 0 := by
        intro hz
        apply hnotSymp
        have hs0 : E.symplecticVec = 0 := by ext q <;> simp [hx0, hz]
        exact hs0 ▸ steaneStabCode.symplecticSubspace.zero_mem
      have h3 := min_weight_three_of_distinct_nonzero_cols InformationTheory.steaneParityCheck
        hcol0 hcolInj hz0 hcent.2
      calc 3 ≤ hammingNorm E.zVec := h3
        _ ≤ E.weight := by
            rw [PauliOp.weight_def]
            refine Finset.card_le_card fun q hq ↦ ?_
            rw [PauliOp.mem_support_iff]
            exact .inr (Finset.mem_filter.mp hq).2
    · have h3 := min_weight_three_of_distinct_nonzero_cols InformationTheory.steaneParityCheck
        hcol0 hcolInj hx0 hcent.1
      calc 3 ≤ hammingNorm E.xVec := h3
        _ ≤ E.weight := by
            rw [PauliOp.weight_def]
            refine Finset.card_le_card fun q hq ↦ ?_
            rw [PauliOp.mem_support_iff]
            exact .inl (Finset.mem_filter.mp hq).2
  have hle : steaneStabCode.minDist ≤ 3 := by
    have hlog : steaneStabCode.IsNontrivialLogical steaneLogX :=
      isNontrivialLogical_of_anticomm steaneLogX_mem_centralizer steaneLogZ_mem_centralizer
        steaneLogX_mul_logZ
    exact weight_steaneLogX ▸ steaneStabCode.minDist_le_weight hlog
  omega

end SteaneCode

/-! ### 4. The `[[9, 1, 3]]` Distance-3 Rotated Surface Code (`main.tex:115`) -/

section RotatedSurfaceCode

/-- `X`-stabilizer parity-check matrix of the `[[9, 1, 3]]` distance-3 rotated surface code on
`Fin 9`: `{1,2}`, `{0,1,3,4}`, `{4,5,7,8}`, `{6,7}`. -/
def surface9HX : Matrix (Fin 4) (Fin 9) (ZMod 2) :=
  Matrix.of ![
    ![0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0]
  ]

/-- `Z`-stabilizer parity-check matrix of the `[[9, 1, 3]]` distance-3 rotated surface code on
`Fin 9`: `{0,3}`, `{1,2,4,5}`, `{3,4,6,7}`, `{5,8}`. -/
def surface9HZ : Matrix (Fin 4) (Fin 9) (ZMod 2) :=
  Matrix.of ![
    ![1, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 1, 1, 0, 0, 0],
    ![0, 0, 0, 1, 1, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 1]
  ]

/-- The `[[9, 1, 3]]` distance-3 rotated surface CSS code (`main.tex:115`). -/
def rotatedSurfaceCSS : InformationTheory.Coding.CSSCode (Fin 4) (Fin 4) (Fin 9) where
  hX := surface9HX
  hZ := surface9HZ
  orth := by ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The `[[9, 1, 3]]` distance-3 rotated surface stabilizer code. -/
def rotatedSurfaceCode : StabilizerCode (Fin 9) := rotatedSurfaceCSS.toStabilizerCode

private lemma rank_surface9HX : surface9HX.rank = 4 := by
  have hle : surface9HX.rank ≤ 4 := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_height surface9HX
  let e : Fin 4 ↪ Fin 9 := ⟨![2, 0, 8, 6], by decide⟩
  have hsub : surface9HX.submatrix id e = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hge : 4 ≤ surface9HX.rank := by
    have hr := Matrix.rank_submatrix_le surface9HX id e
    rw [hsub, Matrix.rank_one, Fintype.card_fin] at hr
    exact hr
  omega

private lemma rank_surface9HZ : surface9HZ.rank = 4 := by
  have hle : surface9HZ.rank ≤ 4 := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_height surface9HZ
  let e : Fin 4 ↪ Fin 9 := ⟨![0, 2, 6, 8], by decide⟩
  have hsub : surface9HZ.submatrix id e = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hge : 4 ≤ surface9HZ.rank := by
    have hr := Matrix.rank_submatrix_le surface9HZ id e
    rw [hsub, Matrix.rank_one, Fintype.card_fin] at hr
    exact hr
  omega

theorem numLogicalQubits_rotatedSurfaceCode : rotatedSurfaceCode.numLogicalQubits = 1 := by
  rw [rotatedSurfaceCode, CSSCode.numLogicalQubits_toStabilizerCode]
  simp only [rotatedSurfaceCSS, Fintype.card_fin, rank_surface9HX, rank_surface9HZ]

/-- Weight-3 logical `X̄ = X_0 X_3 X_6` (left column) of the rotated surface code. -/
def surface9LogX : PauliOp (Fin 9) :=
  PauliOp.pauliX (fun q : Fin 9 ↦ if q = 0 ∨ q = 3 ∨ q = 6 then 1 else 0)

/-- Weight-3 logical `Z̄ = Z_0 Z_1 Z_2` (top row) of the rotated surface code. -/
def surface9LogZ : PauliOp (Fin 9) :=
  PauliOp.pauliZ (fun q : Fin 9 ↦ if q = 0 ∨ q = 1 ∨ q = 2 then 1 else 0)

theorem weight_surface9LogX : surface9LogX.weight = 3 := by
  have hs : surface9LogX.support = ({0, 3, 6} : Finset (Fin 9)) := by
    ext q
    simp only [PauliOp.mem_support_iff, surface9LogX, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
      Pi.zero_apply]
    fin_cases q <;> decide
  rw [PauliOp.weight_def, hs]; decide

theorem weight_surface9LogZ : surface9LogZ.weight = 3 := by
  have hs : surface9LogZ.support = ({0, 1, 2} : Finset (Fin 9)) := by
    ext q
    simp only [PauliOp.mem_support_iff, surface9LogZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
      Pi.zero_apply]
    fin_cases q <;> decide
  rw [PauliOp.weight_def, hs]; decide

theorem surface9LogX_mem_centralizer : surface9LogX ∈ rotatedSurfaceCode.centralizer := by
  rw [rotatedSurfaceCode, mem_centralizer_css_iff]
  refine ⟨?_, by simp [surface9LogX]⟩
  ext i
  simp only [rotatedSurfaceCSS, surface9LogX, PauliOp.xVec_pauliX]
  fin_cases i <;> decide

theorem surface9LogZ_mem_centralizer : surface9LogZ ∈ rotatedSurfaceCode.centralizer := by
  rw [rotatedSurfaceCode, mem_centralizer_css_iff]
  refine ⟨by simp [surface9LogZ], ?_⟩
  ext i
  simp only [rotatedSurfaceCSS, surface9LogZ, PauliOp.zVec_pauliZ]
  fin_cases i <;> decide

theorem surface9LogX_mul_logZ :
    surface9LogX * surface9LogZ = PauliOp.negOne * (surface9LogZ * surface9LogX) :=
  pauliX_mul_pauliZ_of_dot_one (by decide)

/-- Canonical `EncodedQubit` realization of the `[[9, 1, 3]]` distance-3 rotated surface code. -/
def rotatedSurfaceEncoded : EncodedQubit (Fin 9) :=
  EncodedQubit.ofLogicalPair rotatedSurfaceCode numLogicalQubits_rotatedSurfaceCode
    surface9LogX surface9LogZ surface9LogX_mem_centralizer surface9LogZ_mem_centralizer
    (by ext q <;> simp [surface9LogX, zmod2_add_self_w])
    (by ext q <;> simp [surface9LogZ, zmod2_add_self_w])
    surface9LogX_mul_logZ

@[simp]
theorem code_rotatedSurfaceEncoded : rotatedSurfaceEncoded.code = rotatedSurfaceCode :=
  EncodedQubit.code_ofLogicalPair ..

@[simp]
theorem logX_rotatedSurfaceEncoded : rotatedSurfaceEncoded.logX = surface9LogX :=
  EncodedQubit.logX_ofLogicalPair ..

@[simp]
theorem logZ_rotatedSurfaceEncoded : rotatedSurfaceEncoded.logZ = surface9LogZ :=
  EncodedQubit.logZ_ofLogicalPair ..

private lemma surface9_wt2_hz_cases :
    ∀ i j : Fin 9, i ≠ j →
      surface9HZ *ᵥ (fun q : Fin 9 ↦ if q = i ∨ q = j then 1 else 0) = 0 →
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) := by
  decide

private lemma surface9_wt2_hx_cases :
    ∀ i j : Fin 9, i ≠ j →
      surface9HX *ᵥ (fun q : Fin 9 ↦ if q = i ∨ q = j then 1 else 0) = 0 →
      (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 5 ∧ j = 8) ∨ (i = 8 ∧ j = 5) := by
  decide

private lemma surface9_wt12_in_hx {v : Fin 9 → ZMod 2} (hwt : hammingNorm v ≤ 2)
    (hker : surface9HZ *ᵥ v = 0) : v ∈ surface9HX.generatedBy := by
  let S : Finset (Fin 9) := Finset.univ.filter fun j ↦ v j ≠ 0
  have hScard : S.card ≤ 2 := hwt
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · have hv0 : v = 0 := by
      funext j
      by_contra hne
      have : j ∈ S := Finset.mem_filter.mpr ⟨mem_univ _, hne⟩
      rw [Finset.card_eq_zero.mp h0] at this
      exact Finset.notMem_empty j this
    exact hv0 ▸ surface9HX.generatedBy.zero_mem
  · rcases Nat.lt_or_eq_of_le hScard with h1 | h2
    · have hS1 : S.card = 1 := by omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hS1
      have hv_eq : v = fun q ↦ if q = i then 1 else 0 := by
        funext q
        by_cases hqi : q = i
        · subst hqi
          have hmem : q ∈ S := hi ▸ Finset.mem_singleton_self q
          simp only [↓reduceIte]
          exact (zmod2_cases_w (v q)).resolve_left (Finset.mem_filter.mp hmem).2
        · have hnot : q ∉ S := by rw [hi]; simp [hqi]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          simp [hqi, hnot]
      rw [hv_eq] at hker
      exfalso
      have hne : surface9HZ *ᵥ (fun q ↦ if q = i then (1 : ZMod 2) else 0) ≠ 0 := by
        fin_cases i <;> decide
      exact hne hker
    · obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp h2
      have hv_eq : v = fun q ↦ if q = i ∨ q = j then 1 else 0 := by
        funext q
        by_cases hq : q = i ∨ q = j
        · have hmem : q ∈ S := by rw [hij_eq]; rcases hq with rfl | rfl <;> simp
          rw [ite_eq_left hq]
          exact (zmod2_cases_w (v q)).resolve_left (Finset.mem_filter.mp hmem).2
        · have hnot : q ∉ S := by rw [hij_eq]; simp [not_or.mp hq]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          rw [ite_eq_right hq]; exact hnot
      rw [hv_eq] at hker ⊢
      have hcases := surface9_wt2_hz_cases i j hij hker
      rw [Matrix.mem_generatedBy_iff]
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨![1, 0, 0, 0], by ext q; fin_cases q <;> decide⟩
      · exact ⟨![1, 0, 0, 0], by ext q; fin_cases q <;> decide⟩
      · exact ⟨![0, 0, 0, 1], by ext q; fin_cases q <;> decide⟩
      · exact ⟨![0, 0, 0, 1], by ext q; fin_cases q <;> decide⟩

private lemma surface9_wt12_in_hz {v : Fin 9 → ZMod 2} (hwt : hammingNorm v ≤ 2)
    (hker : surface9HX *ᵥ v = 0) : v ∈ surface9HZ.generatedBy := by
  let S : Finset (Fin 9) := Finset.univ.filter fun j ↦ v j ≠ 0
  have hScard : S.card ≤ 2 := hwt
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · have hv0 : v = 0 := by
      funext j
      by_contra hne
      have : j ∈ S := Finset.mem_filter.mpr ⟨mem_univ _, hne⟩
      rw [Finset.card_eq_zero.mp h0] at this
      exact Finset.notMem_empty j this
    exact hv0 ▸ surface9HZ.generatedBy.zero_mem
  · rcases Nat.lt_or_eq_of_le hScard with h1 | h2
    · have hS1 : S.card = 1 := by omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hS1
      have hv_eq : v = fun q ↦ if q = i then 1 else 0 := by
        funext q
        by_cases hqi : q = i
        · subst hqi
          have hmem : q ∈ S := hi ▸ Finset.mem_singleton_self q
          simp only [↓reduceIte]
          exact (zmod2_cases_w (v q)).resolve_left (Finset.mem_filter.mp hmem).2
        · have hnot : q ∉ S := by rw [hi]; simp [hqi]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          simp [hqi, hnot]
      rw [hv_eq] at hker
      exfalso
      have hne : surface9HX *ᵥ (fun q ↦ if q = i then (1 : ZMod 2) else 0) ≠ 0 := by
        fin_cases i <;> decide
      exact hne hker
    · obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp h2
      have hv_eq : v = fun q ↦ if q = i ∨ q = j then 1 else 0 := by
        funext q
        by_cases hq : q = i ∨ q = j
        · have hmem : q ∈ S := by rw [hij_eq]; rcases hq with rfl | rfl <;> simp
          rw [ite_eq_left hq]
          exact (zmod2_cases_w (v q)).resolve_left (Finset.mem_filter.mp hmem).2
        · have hnot : q ∉ S := by rw [hij_eq]; simp [not_or.mp hq]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          rw [ite_eq_right hq]; exact hnot
      rw [hv_eq] at hker ⊢
      have hcases := surface9_wt2_hx_cases i j hij hker
      rw [Matrix.mem_generatedBy_iff]
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨![1, 0, 0, 0], by ext q; fin_cases q <;> decide⟩
      · exact ⟨![1, 0, 0, 0], by ext q; fin_cases q <;> decide⟩
      · exact ⟨![0, 0, 0, 1], by ext q; fin_cases q <;> decide⟩
      · exact ⟨![0, 0, 0, 1], by ext q; fin_cases q <;> decide⟩

/-- The `[[9, 1, 3]]` distance-3 rotated surface code has exact quantum minimum distance `3`. -/
theorem minDist_rotatedSurfaceCode : rotatedSurfaceCode.minDist = 3 := by
  have hge : 3 ≤ rotatedSurfaceCode.minDist := by
    rw [rotatedSurfaceCode.le_minDist_iff (by rw [numLogicalQubits_rotatedSurfaceCode]; omega)]
    intro E hE
    rw [StabilizerCode.isNontrivialLogical_def] at hE
    rcases hE with ⟨hcent, hnotSymp⟩
    rw [rotatedSurfaceCode, mem_centralizer_css_iff] at hcent
    by_contra hlt
    have hx_le : hammingNorm E.xVec ≤ 2 := by
      have : hammingNorm E.xVec ≤ E.weight := by
        rw [PauliOp.weight_def]
        refine Finset.card_le_card fun q hq ↦ ?_
        rw [PauliOp.mem_support_iff]; exact .inl (Finset.mem_filter.mp hq).2
      omega
    have hz_le : hammingNorm E.zVec ≤ 2 := by
      have : hammingNorm E.zVec ≤ E.weight := by
        rw [PauliOp.weight_def]
        refine Finset.card_le_card fun q hq ↦ ?_
        rw [PauliOp.mem_support_iff]; exact .inr (Finset.mem_filter.mp hq).2
      omega
    have hx_mem : E.xVec ∈ surface9HX.generatedBy := surface9_wt12_in_hx hx_le hcent.1
    have hz_mem : E.zVec ∈ surface9HZ.generatedBy := surface9_wt12_in_hz hz_le hcent.2
    apply hnotSymp
    refine rotatedSurfaceCode.mem_symplecticSubspace_iff.mpr ⟨⟨0, E.xVec, E.zVec⟩, ?_, by
      ext q <;> simp [PauliOp.symplecticVec_apply]⟩
    rw [rotatedSurfaceCode, CSSCode.mem_stabilizer_toStabilizerCode_iff]
    exact ⟨rfl, hx_mem, hz_mem⟩
  have hle : rotatedSurfaceCode.minDist ≤ 3 := by
    have hlog : rotatedSurfaceCode.IsNontrivialLogical surface9LogX :=
      isNontrivialLogical_of_anticomm surface9LogX_mem_centralizer surface9LogZ_mem_centralizer
        surface9LogX_mul_logZ
    exact weight_surface9LogX ▸ rotatedSurfaceCode.minDist_le_weight hlog
  omega

end RotatedSurfaceCode

/-! ### 5. Joint-Hypothesis Non-Vacuity & End-to-End Instantiations -/

section JointWitnesses

/-- **Witness 1 (`main.tex:163-164, 172-178`)**: concrete pieceable transversal `CX` from
`GSCH_{3, 5}` (`[[15, 1, 3]]`) to the non-CSS `[[5, 1, 3]]` five-qubit code, proving exact logical
`CNOT`, intermediate code distance `≥ 3`, 1-fault correctability (`t = 1`), and `+1` intermediate
observables (both untouched subregisters and odd-`b` full-subregister entangled parity). -/
theorem witness_pieceable_cx_gsch35_to_fiveQubit :
    ∃ assign : fiveQubitEncoded.logX.support ↪ Fin 5,
      (∀ Ψ, unitaryEquiv (fullControlledFlip (a := 3) (by decide) fiveQubitEncoded.logX
            fiveQubitEncoded.logX_mul_self assign)
            (encodePair gschThreeFive fiveQubitEncoded Ψ) =
          encodePair gschThreeFive fiveQubitEncoded (unitaryEquiv cnotUnitary Ψ)) ∧
      (∀ k : ℕ, 3 ≤ (intermediateCode 3 5 k (by decide) fiveQubitEncoded.code fiveQubitEncoded.logX
            fiveQubitEncoded.logX_mem_centralizer fiveQubitEncoded.logX_mul_self).minDist) ∧
      (∀ (k : ℕ) (i : Fin 3) (E₁ E₂ : PauliOp ((Fin 3 × Fin 5) ⊕ Fin 5)),
          E₁.weight ≤ 1 → E₂.weight ≤ 1 →
            ¬ (intermediateCode 3 5 k (by decide) fiveQubitEncoded.code fiveQubitEncoded.logX
                fiveQubitEncoded.logX_mem_centralizer
                fiveQubitEncoded.logX_mul_self).IsNontrivialLogical
              ((conjSubregisterCtrl i (by decide) fiveQubitEncoded.logX assign E₁)⁻¹ *
                conjSubregisterCtrl i (by decide) fiveQubitEncoded.logX assign E₂)) ∧
      (∀ (k : ℕ) (hk : k ≤ 3),
          (entangledObservableAll k fiveQubitEncoded).toLin
              (unitaryEquiv (prefixCtrlUnitary k hk (by decide) fiveQubitEncoded.logX
                  fiveQubitEncoded.logX_mul_self assign)
                (tensorState gschThreeFive.ketPlus fiveQubitEncoded.ket0)) =
            unitaryEquiv (prefixCtrlUnitary k hk (by decide) fiveQubitEncoded.logX
                fiveQubitEncoded.logX_mul_self assign)
              (tensorState gschThreeFive.ketPlus fiveQubitEncoded.ket0)) := by
  have hwtX : fiveQubitEncoded.logX.weight ≤ 5 := by
    rw [logX_fiveQubitEncoded, weight_fiveQubitLogX]
  have hwtZ : fiveQubitEncoded.logZ.weight ≤ 5 := by
    rw [logZ_fiveQubitEncoded, weight_fiveQubitLogZ]
  obtain ⟨_, _, ⟨assign, hCX, hd⟩, _⟩ :=
    physical_mediated_primitives_exist (a := 3) (b := 5) (by decide) (by decide)
      fiveQubitEncoded fiveQubitEncoded hwtZ hwtX hwtZ (by decide)
  have hmin : min (min 3 5) fiveQubitEncoded.code.minDist = 3 := by
    rw [code_fiveQubitEncoded, minDist_fiveQubitCode]; decide
  refine ⟨assign,
    hCX,
    fun k ↦ le_trans (le_of_eq hmin.symm) (hd k),
    fun k i E₁ E₂ h1 h2 ↦ fault_tolerant_correctability_intermediateCode (a := 3) (b := 5)
      (by decide) (by decide) k 1 i fiveQubitEncoded.code fiveQubitEncoded.logX
      fiveQubitEncoded.logX_mem_centralizer fiveQubitEncoded.logX_mul_self assign
      (by rw [hmin]; decide) h1 h2,
    fun k hk ↦ entangled_observableAll_stabilizes k hk (by decide) (by decide) ⟨2, rfl⟩
      fiveQubitEncoded assign⟩

/-- **Witness 2 (`main.tex:115`)**: heterogeneous stabilizer-generic `CX` between the `[[9, 1, 3]]`
rotated surface code (`D₁`) and the `[[7, 1, 3]]` Steane CSS code (`D₂`) mediated by `GSCH_{3, 3}`
ancillas, with intermediate code distance `≥ 3` on every pieceable transversal step and exact
entanglement-preserving logical `CNOT` on arbitrary entangled inputs `Ψ`. -/
theorem witness_heterogeneous_cx_surface9_steane7 :
    (∃ assign₁ : rotatedSurfaceEncoded.logZ.support ↪ Fin 3,
      (∀ Φ, unitaryEquiv (fullControlledFlip (a := 3) (by decide) rotatedSurfaceEncoded.logZ
            rotatedSurfaceEncoded.logZ_mul_self assign₁)
            (encodePair (gschEncoded 3 3 (by decide) (by decide)) rotatedSurfaceEncoded Φ) =
          encodePair (gschEncoded 3 3 (by decide) (by decide)) rotatedSurfaceEncoded
            (unitaryEquiv czUnitary Φ)) ∧
      (∀ k, 3 ≤ (intermediateCode 3 3 k (by decide) rotatedSurfaceEncoded.code
            rotatedSurfaceEncoded.logZ rotatedSurfaceEncoded.logZ_mem_centralizer
            rotatedSurfaceEncoded.logZ_mul_self).minDist)) ∧
    (∃ assign₂ : steaneEncoded.logX.support ↪ Fin 3,
      (∀ Φ, unitaryEquiv (fullControlledFlip (a := 3) (by decide) steaneEncoded.logX
            steaneEncoded.logX_mul_self assign₂)
            (encodePair (gschEncoded 3 3 (by decide) (by decide)) steaneEncoded Φ) =
          encodePair (gschEncoded 3 3 (by decide) (by decide)) steaneEncoded
            (unitaryEquiv cnotUnitary Φ)) ∧
      (∀ k, 3 ≤ (intermediateCode 3 3 k (by decide) steaneEncoded.code steaneEncoded.logX
            steaneEncoded.logX_mem_centralizer steaneEncoded.logX_mul_self).minDist)) ∧
    (∀ (Ψ : EuclideanSpace ℂ (Bool × (Bool × Bool))) (hΨ : ‖Ψ‖ = 1),
      (measure (genericControlledFlipStage1State Ψ)
            ((norm_genericControlledFlipStage1State Ψ).trans hΨ)).map Prod.fst =
          Cslib.Probability.PMF.uniformOfFintype Bool ∧
        ∀ m₁ : Bool,
          ∃ h2 : ‖genericControlledFlipStage2State true Ψ m₁‖ = 1,
            (measure (genericControlledFlipStage2State true Ψ m₁) h2).map Prod.fst =
                Cslib.Probability.PMF.uniformOfFintype Bool ∧
              ∀ m₂ : Bool,
                unitaryEquiv (onSecond (onFirst (pauliPow pauliZUnitary m₂)))
                    (postMeasure m₂ (genericControlledFlipStage2State true Ψ m₁)) =
                  unitaryEquiv (onSecond cnotUnitary) Ψ) := by
  have hZ1 : rotatedSurfaceEncoded.logZ.weight ≤ 3 := by
    rw [logZ_rotatedSurfaceEncoded, weight_surface9LogZ]
  have hX2 : steaneEncoded.logX.weight ≤ 3 := by
    rw [logX_steaneEncoded, weight_steaneLogX]
  have hZ2 : steaneEncoded.logZ.weight ≤ 3 := by
    rw [logZ_steaneEncoded, weight_steaneLogZ]
  obtain ⟨⟨a₁, hCZ1, hd1⟩, _, ⟨a₂, hCX2, hd2⟩, _⟩ :=
    physical_mediated_primitives_exist (a := 3) (b := 3) (by decide) (by decide)
      rotatedSurfaceEncoded steaneEncoded hZ1 hX2 hZ2 (le_refl 3)
  refine ⟨⟨a₁, hCZ1, fun k ↦ by
      simpa [code_rotatedSurfaceEncoded, minDist_rotatedSurfaceCode] using hd1 k⟩,
    ⟨a₂, hCX2, fun k ↦ by simpa [code_steaneEncoded, minDist_steaneStabCode] using hd2 k⟩,
    fun Ψ hΨ ↦ by simpa only [ctrlOpUnitary_true] using
      genericControlledFlipMediated_correct true Ψ hΨ⟩

/-- **Witness 3 (`main.tex:86, 95, 163, 246`)**: end-to-end stabilizer-generic logical `T` gate on
the **non-CSS** `[[5, 1, 3]]` five-qubit code via `GSCH_{3, 7}` ancillas (all physical pieceable
entangling primitives have intermediate distance `≥ 3`) and the `[[15, 1, 3]]` punctured quantum
Reed–Muller helper code with transversal `(T†)^{⊗ 15}` implementing exact logical `T`. -/
theorem witness_generic_T_on_fiveQubit_via_RM15 :
    (∃ assign₁ : fiveQubitEncoded.logZ.support ↪ Fin 7,
      (∀ Φ, unitaryEquiv (fullControlledFlip (a := 3) (by decide) fiveQubitEncoded.logZ
            fiveQubitEncoded.logZ_mul_self assign₁)
            (encodePair (gschEncoded 3 7 (by decide) (by decide)) fiveQubitEncoded Φ) =
          encodePair (gschEncoded 3 7 (by decide) (by decide)) fiveQubitEncoded
            (unitaryEquiv czUnitary Φ)) ∧
      (∀ k, 3 ≤ (intermediateCode 3 7 k (by decide) fiveQubitEncoded.code fiveQubitEncoded.logZ
            fiveQubitEncoded.logZ_mem_centralizer fiveQubitEncoded.logZ_mul_self).minDist)) ∧
    (∃ assign₂ : reedMuller15Encoded.logX.support ↪ Fin 7,
      (∀ Φ, unitaryEquiv (fullControlledFlip (a := 3) (by decide) reedMuller15Encoded.logX
            reedMuller15Encoded.logX_mul_self assign₂)
            (encodePair (gschEncoded 3 7 (by decide) (by decide)) reedMuller15Encoded Φ) =
          encodePair (gschEncoded 3 7 (by decide) (by decide)) reedMuller15Encoded
            (unitaryEquiv cnotUnitary Φ)) ∧
      (∀ k, 3 ≤ (intermediateCode 3 7 k (by decide) reedMuller15Encoded.code
            reedMuller15Encoded.logX reedMuller15Encoded.logX_mem_centralizer
            reedMuller15Encoded.logX_mul_self).minDist)) ∧
    (∀ ψ : EuclideanSpace ℂ Bool,
      unitaryEquiv transversalTDagger15 (reedMuller15Encoded.encode ψ) =
        reedMuller15Encoded.encode (unitaryEquiv phaseTUnitary ψ)) ∧
    (∀ (Ψ : EuclideanSpace ℂ (Bool × Bool)) (hΨ : ‖Ψ‖ = 1),
      (measure (genericRzMeasureState (Real.pi / 4) Ψ)
            ((norm_genericRzMeasureState (Real.pi / 4) Ψ).trans hΨ)).map Prod.fst =
          Cslib.Probability.PMF.uniformOfFintype Bool ∧
        ∀ m : Bool,
          unitaryEquiv (onSecond (pauliPow pauliZUnitary m))
              (postMeasure m (genericRzMeasureState (Real.pi / 4) Ψ)) =
            unitaryEquiv (onSecond phaseTUnitary) Ψ) := by
  have hZ1 : fiveQubitEncoded.logZ.weight ≤ 7 := by
    rw [logZ_fiveQubitEncoded, weight_fiveQubitLogZ]; decide
  have hX2 : reedMuller15Encoded.logX.weight ≤ 7 := by
    rw [logX_reedMuller15Encoded, weight_rm15LogX]
  have hZ2 : reedMuller15Encoded.logZ.weight ≤ 7 := by
    rw [logZ_reedMuller15Encoded, weight_rm15LogZ]; decide
  obtain ⟨⟨a₁, hCZ1, hd1⟩, _, ⟨a₂, hCX2, hd2⟩, _⟩ :=
    physical_mediated_primitives_exist (a := 3) (b := 7) (by decide) (by decide)
      fiveQubitEncoded reedMuller15Encoded hZ1 hX2 hZ2 (by decide)
  refine ⟨⟨a₁, hCZ1, fun k ↦ by simpa [code_fiveQubitEncoded, minDist_fiveQubitCode] using hd1 k⟩,
    ⟨a₂, hCX2, fun k ↦ by simpa [code_reedMuller15Encoded, minDist_reedMuller15Code] using hd2 k⟩,
    transversalTDagger15_encode,
    fun Ψ hΨ ↦ genericT_correct Ψ hΨ⟩

end JointWitnesses

end Papers.arxiv_2601_10964
