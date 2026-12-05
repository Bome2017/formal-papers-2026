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

public import Papers.arxiv_2601_10964.PieceableControlledFlip

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intermediate Stabilizer Code, Observables, and Partition-Distance Preservation

This module formalizes the fault-tolerance analysis of the pieceable transversal controlled-flip
circuit in Papadopoulos and Ayanzadeh (`arXiv:2601.10964`, `main.tex:157-178`):

1. **Intermediate step observables (`main.tex:166-178`)**: after `k` subregister layers on
   `|+_L⟩_{GSCH} ⊗ |0_L⟩_Q`, the `a - k` untouched subregister `X^{⊗ b}_j` observables and the
   entangled parity observable `(∏_{j < k} Z_{(j, 0)}) ⊗ Z̄_Q` (equivalently
   `(∏_{j < k} Z^{⊗ b}_j) ⊗ Z̄_Q` for odd `b`) all have deterministic eigenvalue `+1`, yielding
   `(a - k) + 1` observables.
2. **Intermediate combined stabilizer code (`main.tex:159`)**: after `k` subregister rounds, the
   combined code subspace lies in `intermediateCode k`, whose inner `Z`-stabilizers, target
   stabilizers, and non-boundary outer `X`-stabilizers are all unmodified, with only the single
   boundary outer `X`-stabilizer dressed by `P̄`, and returning identically to `GSCH ⊗ C` at
   `k = a`.
3. **Partition-distance preservation and `t`-fault correctability (`main.tex:157-162`)**: every
   nontrivial logical operator of `intermediateCode k` has ancilla weight `≥ min a b` or data
   weight `≥ C.minDist`, guaranteeing unambiguous correctability of all propagated `≤ t`-fault
   errors whenever `2 * t < min (min a b) C.minDist`.

## Main definitions

* `Papers.arxiv_2601_10964.entangledObservable`,
  `Papers.arxiv_2601_10964.entangledObservableAll`: single-qubit-per-subregister and
  full-subregister entangled parity observables after `k` subregister rounds.
* `Papers.arxiv_2601_10964.prefixXParity`: prefix `X`-parity homomorphism on `GSC_{a, b}`.
* `Papers.arxiv_2601_10964.intermediateCode`: intermediate combined stabilizer code after `k`
  subregister rounds.

## Main results

* `Papers.arxiv_2601_10964.untouched_observable_stabilizes`,
  `Papers.arxiv_2601_10964.entangled_observable_stabilizes`,
  `Papers.arxiv_2601_10964.entangled_observableAll_stabilizes`,
  `Papers.arxiv_2601_10964.card_step_observables`: intermediate `+1` observables and count.
* `Papers.arxiv_2601_10964.intermediateCode_zero`,
  `Papers.arxiv_2601_10964.intermediateCode_full`,
  `Papers.arxiv_2601_10964.modified_boundary_mem_intermediateCode`,
  `Papers.arxiv_2601_10964.unmodified_outerX_mem_intermediateCode`,
  `Papers.arxiv_2601_10964.numLogicalQubits_intermediateCode`,
  `Papers.arxiv_2601_10964.prefixCtrlUnitary_mem_intermediateCode`: intermediate stabilizer
  code evolution.
* `Papers.arxiv_2601_10964.partition_distance_intermediateCode`,
  `Papers.arxiv_2601_10964.minDist_ge_intermediateCode`,
  `Papers.arxiv_2601_10964.fault_tolerant_correctability_intermediateCode`: partition-distance
  preservation and exact `t`-fault correctability.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_10964

open Complex Finset Matrix Submodule
open InformationTheory.Coding
open Cslib.Quantum
open scoped BigOperators ComplexConjugate

private lemma zmod2_cases' (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma zmod2_add_self' (x : ZMod 2) : x + x = 0 := by revert x; decide

private lemma neg_one_pow_zmod2_add' (x y : ZMod 2) :
    (-1 : ℂ) ^ (x + y).val = (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val := by
  rcases zmod2_cases' x with rfl | rfl <;> rcases zmod2_cases' y with rfl | rfl <;>
    simp [zmod2_add_self', ZMod.val_one]

private lemma prod_neg_one_pow_val' {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (∏ x ∈ s, (-1 : ℂ) ^ (f x).val) = (-1 : ℂ) ^ (∑ x ∈ s, f x).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.prod_insert hxt, Finset.sum_insert hxt, neg_one_pow_zmod2_add', ih]

/-! ### 1. Intermediate step observables (`main.tex:166-178`) -/

section StepObservables

variable {a b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma tensorState_gschKetPlus_blockConst (ha : 0 < a) (hb : 0 < b) (Q : EncodedQubit ι)
    (y : (Fin a × Fin b) ⊕ ι → ZMod 2)
    (hy : (tensorState (gschEncoded a b ha hb).ketPlus Q.ket0).ofLp y ≠ 0) :
    ∀ m : Fin a, ∀ r : Fin b, y (.inl (m, r)) = y (.inl (m, ⟨0, hb⟩)) := by
  rw [gschEncoded_ketPlus_eq a b ha hb, tensorState_apply, gscKet0_ofLp] at hy
  by_contra hnot
  have hnot' : ¬ ∀ i r, (y ∘ Sum.inl) (i, r) = (y ∘ Sum.inl) (i, ⟨0, hb⟩) := hnot
  rw [ite_eq_right hnot', zero_mul] at hy
  exact hy rfl

/-- **Untouched-Subregister Observables (`main.tex:169-171`)**: after `k` rounds of `CX`
controlled by `GSCH` on `|+_L⟩_{GSCH} ⊗ |0_L⟩_Q`, every untouched subregister `j` (`k ≤ j.val`)
yields deterministic eigenvalue `+1` under `X^{⊗ b}_j`. -/
theorem untouched_observable_stabilizes (k : ℕ) (hk : k ≤ a) (ha : 0 < a) (hb : 0 < b)
    (Q : EncodedQubit ι) (assign : Q.logX.support ↪ Fin b) (j : Fin a) (hj : k ≤ j.val) :
    (inlPauli (ι₂ := ι) (subregisterX j)).toLin
        (unitaryEquiv (prefixCtrlUnitary k hk hb Q.logX Q.logX_mul_self assign)
          (tensorState (gschEncoded a b ha hb).ketPlus Q.ket0)) =
      unitaryEquiv (prefixCtrlUnitary k hk hb Q.logX Q.logX_mul_self assign)
        (tensorState (gschEncoded a b ha hb).ketPlus Q.ket0) := by
  have hbc := tensorState_gschKetPlus_blockConst ha hb Q
  ext x
  rw [pauliToLin_ofLp]
  simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, phase_inlPauli,
    phase_subregisterX, ZMod.val_zero, pow_zero, one_mul]
  let u : (Fin a × Fin b) ⊕ ι → ZMod 2 := (inlPauli (ι₂ := ι) (subregisterX j)).xVec
  let v₀ : (Fin a × Fin b) ⊕ ι → ZMod 2 := x + u
  have hv₀ : x = v₀ + u := by funext y; simp [v₀, add_assoc, zmod2_add_self']
  rw [Finset.sum_eq_single v₀]
  · rw [ite_eq_left hv₀]
    have hzprod : (∏ q : (Fin a × Fin b) ⊕ ι,
        (-1 : ℂ) ^ ((inlPauli (ι₂ := ι) (subregisterX j)).zVec q * v₀ q).val) = 1 := by
      refine Finset.prod_eq_one fun q _ ↦ ?_
      cases q <;> simp
    rw [hzprod, one_mul,
      prefixCtrlUnitary_apply_of_blockConst k hk hb Q.logX_mul_self assign _ hbc v₀,
      prefixCtrlUnitary_apply_of_blockConst k hk hb Q.logX_mul_self assign _ hbc x]
    have hsum_eq : (∑ m : Fin a with m.val < k, v₀ (.inl (m, ⟨0, hb⟩))) =
        ∑ m : Fin a with m.val < k, x (.inl (m, ⟨0, hb⟩)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_filter] at hm
      have hne : m ≠ j := fun h ↦ by subst h; omega
      simp [v₀, u, hne]
    rw [hsum_eq]
    have hshift : ∀ φ : QubitHilbert ι,
        (tensorState (gschEncoded a b ha hb).ketPlus φ).ofLp v₀ =
          (tensorState (gschEncoded a b ha hb).ketPlus φ).ofLp x := fun φ ↦ by
      have hlin := congrArg (fun ψ : QubitHilbert ((Fin a × Fin b) ⊕ ι) ↦ ψ.ofLp x)
        (inlPauli_toLin_tensorState (subregisterX j) (gschEncoded a b ha hb).ketPlus φ)
      rw [subregisterX_gschKetPlus a b ha hb j] at hlin
      rw [← hlin, pauliToLin_ofLp]
      simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, phase_inlPauli,
        phase_subregisterX, ZMod.val_zero, pow_zero, one_mul]
      rw [Finset.sum_eq_single v₀]
      · rw [ite_eq_left hv₀, hzprod, one_mul]
      · intro v _ hv
        have hne : x ≠ v + u := fun h ↦ hv (by
          funext y; have := congrFun h y; simp [v₀, this, add_assoc, zmod2_add_self'])
        simp [u, hne]
      · intro h; exact (h (mem_univ _)).elim
    rw [inrPauli_toLin_tensorState, hshift, hshift]
  · intro v _ hv
    have hne : x ≠ v + u := fun h ↦ hv (by
      funext y; have := congrFun h y; simp [v₀, this, add_assoc, zmod2_add_self'])
    simp [u, hne]
  · intro h; exact (h (mem_univ _)).elim

/-- Entangled parity observable `(∏_{j < k} Z_{(j, 0)}) ⊗ Z̄_Q` after `k` subregister rounds
(`main.tex:172-176`). -/
def entangledObservable (k : ℕ) (hb : 0 < b) (Q : EncodedQubit ι) :
    PauliOp ((Fin a × Fin b) ⊕ ι) :=
  inlPauli (PauliOp.pauliZ fun p : Fin a × Fin b ↦
      if p.1.val < k ∧ p.2 = ⟨0, hb⟩ then 1 else 0) * inrPauli Q.logZ

/-- Full-subregister entangled parity observable `(∏_{j < k} Z^{⊗ b}_j) ⊗ Z̄_Q` measured in the
simulations of `main.tex:172-178`. -/
def entangledObservableAll (k : ℕ) (Q : EncodedQubit ι) : PauliOp ((Fin a × Fin b) ⊕ ι) :=
  inlPauli (PauliOp.pauliZ fun p : Fin a × Fin b ↦ if p.1.val < k then 1 else 0) *
    inrPauli Q.logZ

/-- **Entangled-Subregister Observable (`main.tex:172-173`)**: after `k` rounds of `CX`
controlled by `GSCH` on `|+_L⟩_{GSCH} ⊗ |0_L⟩_Q`, the entangled parity observable
`(∏_{j < k} Z_{(j, 0)}) ⊗ Z̄_Q` has exact eigenvalue `+1`. -/
theorem entangled_observable_stabilizes (k : ℕ) (hk : k ≤ a) (ha : 0 < a) (hb : 0 < b)
    (Q : EncodedQubit ι) (assign : Q.logX.support ↪ Fin b) :
    (entangledObservable k hb Q).toLin
        (unitaryEquiv (prefixCtrlUnitary k hk hb Q.logX Q.logX_mul_self assign)
          (tensorState (gschEncoded a b ha hb).ketPlus Q.ket0)) =
      unitaryEquiv (prefixCtrlUnitary k hk hb Q.logX Q.logX_mul_self assign)
        (tensorState (gschEncoded a b ha hb).ketPlus Q.ket0) := by
  have hbc := tensorState_gschKetPlus_blockConst ha hb Q
  ext x
  rw [entangledObservable, PauliOp.toLin_mul, LinearMap.comp_apply, pauliToLin_ofLp]
  simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, phase_inlPauli,
    PauliOp.phase_pauliZ, ZMod.val_zero, pow_zero, one_mul]
  have hx0 : (inlPauli (ι₂ := ι) (PauliOp.pauliZ fun p : Fin a × Fin b ↦
      if p.1.val < k ∧ p.2 = ⟨0, hb⟩ then 1 else 0)).xVec = 0 := by
    funext y; cases y <;> simp
  rw [Finset.sum_eq_single x]
  · simp only [hx0, add_zero, ↓reduceIte, Fintype.prod_sum_type, zVec_inlPauli_inl,
      zVec_inlPauli_inr, PauliOp.zVec_pauliZ, zero_mul, ZMod.val_zero, pow_zero, prod_const_one,
      mul_one]
    have hZpref_val : (∏ p : Fin a × Fin b,
        (-1 : ℂ) ^ ((if p.1.val < k ∧ p.2 = ⟨0, hb⟩ then (1 : ZMod 2) else 0) * x (.inl p)).val) =
        (-1 : ℂ) ^ (∑ j : Fin a with j.val < k, x (.inl (j, ⟨0, hb⟩))).val := by
      rw [prod_neg_one_pow_val']
      congr 2
      rw [Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.val < k
      · rw [ite_eq_left hj, Finset.sum_eq_single (⟨0, hb⟩ : Fin b)]
        · simp [hj]
        · intro r _ hr; simp [hr]
        · intro h; exact (h (mem_univ _)).elim
      · rw [ite_eq_right hj]
        refine Finset.sum_eq_zero fun r _ ↦ by simp [hj]
    rw [hZpref_val]
    have hZdata : ((inrPauli (ι₁ := Fin a × Fin b) Q.logZ).toLin
          (unitaryEquiv (prefixCtrlUnitary k hk hb Q.logX Q.logX_mul_self assign)
            (tensorState (gschEncoded a b ha hb).ketPlus Q.ket0))).ofLp x =
        (-1 : ℂ) ^ (∑ j : Fin a with j.val < k, x (.inl (j, ⟨0, hb⟩))).val *
          (unitaryEquiv (prefixCtrlUnitary k hk hb Q.logX Q.logX_mul_self assign)
            (tensorState (gschEncoded a b ha hb).ketPlus Q.ket0)).ofLp x := by
      rw [pauliToLin_ofLp]
      simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply]
      rw [prefixCtrlUnitary_apply_of_blockConst k hk hb Q.logX_mul_self assign _ hbc x]
      have hP_inl : ∀ v, x = v + (inrPauli (ι₁ := Fin a × Fin b) Q.logZ).xVec →
          (∑ j : Fin a with j.val < k, v (.inl (j, ⟨0, hb⟩))) =
            ∑ j : Fin a with j.val < k, x (.inl (j, ⟨0, hb⟩)) := fun v hv ↦
        Finset.sum_congr rfl fun j _ ↦ by simpa using (congrFun hv (.inl (j, ⟨0, hb⟩))).symm
      rcases zmod2_cases' (∑ j : Fin a with j.val < k, x (.inl (j, ⟨0, hb⟩))) with hs | hs
      · have hsne : (∑ j : Fin a with j.val < k, x (.inl (j, ⟨0, hb⟩))) ≠ 1 := by rw [hs]; decide
        rw [ite_eq_right hsne, hs, ZMod.val_zero, pow_zero, one_mul]
        have hstep : (∑ v, (if x = v + (inrPauli (ι₁ := Fin a × Fin b) Q.logZ).xVec then
              Complex.I ^ (inrPauli (ι₁ := Fin a × Fin b) Q.logZ).phase.val *
                ∏ q, (-1 : ℂ) ^ ((inrPauli (ι₁ := Fin a × Fin b) Q.logZ).zVec q * v q).val
              else 0) *
              (unitaryEquiv (prefixCtrlUnitary k hk hb Q.logX Q.logX_mul_self assign)
                (tensorState (gschEncoded a b ha hb).ketPlus Q.ket0)).ofLp v) =
            ((inrPauli (ι₁ := Fin a × Fin b) Q.logZ).toLin
              (tensorState (gschEncoded a b ha hb).ketPlus Q.ket0)).ofLp x := by
          rw [pauliToLin_ofLp]
          simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : x = v + (inrPauli (ι₁ := Fin a × Fin b) Q.logZ).xVec
          · rw [ite_eq_left hv,
              prefixCtrlUnitary_apply_of_blockConst k hk hb Q.logX_mul_self assign _ hbc v,
              hP_inl v hv, ite_eq_right hsne]
          · simp [hv]
        rw [hstep, inrPauli_toLin_tensorState, Q.logZ_ket0]
      · rw [ite_eq_left hs, hs, ZMod.val_one, pow_one, neg_one_mul]
        have hstep : (∑ v, (if x = v + (inrPauli (ι₁ := Fin a × Fin b) Q.logZ).xVec then
              Complex.I ^ (inrPauli (ι₁ := Fin a × Fin b) Q.logZ).phase.val *
                ∏ q, (-1 : ℂ) ^ ((inrPauli (ι₁ := Fin a × Fin b) Q.logZ).zVec q * v q).val
              else 0) *
              (unitaryEquiv (prefixCtrlUnitary k hk hb Q.logX Q.logX_mul_self assign)
                (tensorState (gschEncoded a b ha hb).ketPlus Q.ket0)).ofLp v) =
            ((inrPauli (ι₁ := Fin a × Fin b) Q.logZ).toLin
              ((inrPauli (ι₁ := Fin a × Fin b) Q.logX).toLin
                (tensorState (gschEncoded a b ha hb).ketPlus Q.ket0))).ofLp x := by
          rw [pauliToLin_ofLp]
          simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : x = v + (inrPauli (ι₁ := Fin a × Fin b) Q.logZ).xVec
          · rw [ite_eq_left hv,
              prefixCtrlUnitary_apply_of_blockConst k hk hb Q.logX_mul_self assign _ hbc v,
              hP_inl v hv, ite_eq_left hs]
          · simp [hv]
        rw [hstep, inrPauli_toLin_tensorState, inrPauli_toLin_tensorState, Q.logX_ket0, Q.logZ_ket1]
        simp [tensorState_apply]
    rw [hZdata, ← mul_assoc, ← mul_pow]
    rcases zmod2_cases' (∑ j : Fin a with j.val < k, x (.inl (j, ⟨0, hb⟩))) with hs | hs <;>
      simp [hs, ZMod.val_one]
  · intro v _ hv
    have hne : x ≠ v := Ne.symm hv
    simp [hx0, hne]
  · intro h; exact (h (mem_univ _)).elim

/-- **Full-Subregister Entangled Observable Equivalence (`main.tex:172-178`)**: when `b` is odd,
measuring `Z` on all `b` qubits of every entangled subregister `j < k` together with `Z̄_Q` also
yields exact eigenvalue `+1`, matching the `Stim` simulation observables of `main.tex:172-178`. -/
theorem entangled_observableAll_stabilizes (k : ℕ) (hk : k ≤ a) (ha : 0 < a) (hb : 0 < b)
    (hodd : Odd b) (Q : EncodedQubit ι) (assign : Q.logX.support ↪ Fin b) :
    (entangledObservableAll k Q).toLin
        (unitaryEquiv (prefixCtrlUnitary k hk hb Q.logX Q.logX_mul_self assign)
          (tensorState (gschEncoded a b ha hb).ketPlus Q.ket0)) =
      unitaryEquiv (prefixCtrlUnitary k hk hb Q.logX Q.logX_mul_self assign)
        (tensorState (gschEncoded a b ha hb).ketPlus Q.ket0) := by
  have hdiff : entangledObservableAll k Q =
      inlPauli (PauliOp.pauliZ fun p : Fin a × Fin b ↦
          if p.1.val < k ∧ p.2 ≠ ⟨0, hb⟩ then 1 else 0) *
        entangledObservable k hb Q := by
    rw [entangledObservableAll, entangledObservable, ← mul_assoc, ← map_mul]
    congr 1
    apply congrArg inlPauli
    ext p
    · simp
    · simp
    · simp only [PauliOp.pauliZ_mul_pauliZ, PauliOp.zVec_pauliZ, Pi.add_apply]
      by_cases h1 : p.1.val < k <;> by_cases h2 : p.2 = ⟨0, hb⟩ <;> simp [h1, h2]
  rw [hdiff, PauliOp.toLin_mul, LinearMap.comp_apply,
    entangled_observable_stabilizes k hk ha hb Q assign]
  have hbc := tensorState_gschKetPlus_blockConst ha hb Q
  ext x
  rw [pauliToLin_ofLp]
  simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, phase_inlPauli,
    PauliOp.phase_pauliZ, ZMod.val_zero, pow_zero, one_mul]
  have hx0 : (inlPauli (ι₂ := ι) (PauliOp.pauliZ fun p : Fin a × Fin b ↦
      if p.1.val < k ∧ p.2 ≠ ⟨0, hb⟩ then 1 else 0)).xVec = 0 := by
    funext y; cases y <;> simp
  rw [Finset.sum_eq_single x]
  · simp only [hx0, add_zero, ↓reduceIte, Fintype.prod_sum_type, zVec_inlPauli_inl,
      zVec_inlPauli_inr, PauliOp.zVec_pauliZ, zero_mul, ZMod.val_zero, pow_zero, prod_const_one,
      mul_one]
    by_cases hxbc : ∀ m : Fin a, ∀ r : Fin b, x (.inl (m, r)) = x (.inl (m, ⟨0, hb⟩))
    · rw [prod_neg_one_pow_val']
      have hsum0 : (∑ p : Fin a × Fin b,
          (if p.1.val < k ∧ p.2 ≠ ⟨0, hb⟩ then (1 : ZMod 2) else 0) * x (.inl p)) = 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hm : m.val < k
        · have hconst : (∑ r : Fin b,
              (if m.val < k ∧ r ≠ ⟨0, hb⟩ then (1 : ZMod 2) else 0) * x (.inl (m, r))) =
              (∑ r : Fin b with r ≠ ⟨0, hb⟩, (1 : ZMod 2)) * x (.inl (m, ⟨0, hb⟩)) := by
            rw [Finset.sum_mul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            by_cases hr : r = ⟨0, hb⟩
            · simp [hr]
            · simp [hm, hr, hxbc m r]
          rw [hconst]
          have hcard : (Finset.univ.filter fun r : Fin b ↦ r ≠ ⟨0, hb⟩).card = b - 1 := by
            have h1 : (Finset.univ.filter fun r : Fin b ↦ r ≠ ⟨0, hb⟩) =
                Finset.univ.erase ⟨0, hb⟩ := by ext r; simp
            rw [h1, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
          rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
          obtain ⟨m', rfl⟩ := hodd
          have hev : ((2 * m' + 1 - 1 : ℕ) : ZMod 2) = 0 := by
            have : 2 * m' + 1 - 1 = 2 * m' := by omega
            rw [this]; push_cast
            have : (2 : ZMod 2) = 0 := by decide
            rw [this, zero_mul]
          rw [hev, zero_mul]
        · refine Finset.sum_eq_zero fun r _ ↦ by simp [hm]
      rw [hsum0, ZMod.val_zero, pow_zero, one_mul]
    · have hxbc' : ¬ ∀ i r, (x ∘ Sum.inl) (i, r) = (x ∘ Sum.inl) (i, ⟨0, hb⟩) := hxbc
      have hzero : (unitaryEquiv (prefixCtrlUnitary k hk hb Q.logX Q.logX_mul_self assign)
          (tensorState (gschEncoded a b ha hb).ketPlus Q.ket0)).ofLp x = 0 := by
        rw [prefixCtrlUnitary_apply_of_blockConst k hk hb Q.logX_mul_self assign _ hbc x,
          inrPauli_toLin_tensorState, tensorState_apply, tensorState_apply,
          gschEncoded_ketPlus_eq a b ha hb, gscKet0_ofLp, ite_eq_right hxbc', zero_mul, zero_mul,
          ite_self]
      rw [hzero, mul_zero]
  · intro v _ hv; simp [hx0, Ne.symm hv]
  · intro h; exact (h (mem_univ _)).elim

end StepObservables

/-- **Observable Count Formula (`main.tex:175`)**: after `k` subregister rounds (`k = i + 1`,
`0 ≤ k ≤ a`), there are `a - k` untouched-subregister observables plus `1` entangled parity
observable, totaling `a - k + 1` (= `a - i`). -/
theorem card_step_observables {a : ℕ} (k : ℕ) (hk : k ≤ a) :
    (Finset.univ.filter fun j : Fin a ↦ k ≤ j.val).card + 1 = a - k + 1 := by
  have hcompl : (Finset.univ.filter fun j : Fin a ↦ k ≤ j.val).card +
      (Finset.univ.filter fun j : Fin a ↦ ¬ k ≤ j.val).card = a := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hlt_card : (Finset.univ.filter fun j : Fin a ↦ ¬ k ≤ j.val).card = k := by
    let emb : Fin k ↪ Fin a := ⟨fun m ↦ ⟨m.val, lt_of_lt_of_le m.isLt hk⟩,
      fun m₁ m₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have himg : (Finset.univ.filter fun j : Fin a ↦ ¬ k ≤ j.val) = Finset.univ.map emb := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_map, emb]
      constructor
      · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
      · rintro ⟨m, rfl⟩; exact m.isLt
    rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

/-! ### 2. Prefix `X`-parity homomorphism and intermediate modified stabilizer code -/

section PrefixParity

variable {a b : ℕ}

/-- Prefix `X`-parity homomorphism `χ_k(S) = ∑_{j < k} S.xVec (j, 0) ∈ ZMod 2` on `GSC_{a, b}`
stabilizers. -/
def prefixXParity (k : ℕ) (hb : 0 < b) (S : PauliOp (Fin a × Fin b)) : ZMod 2 :=
  ∑ j : Fin a with j.val < k, S.xVec (j, ⟨0, hb⟩)

theorem prefixXParity_one (k : ℕ) (hb : 0 < b) :
    prefixXParity (a := a) k hb 1 = 0 := by
  simp [prefixXParity]

theorem prefixXParity_mul (k : ℕ) (hb : 0 < b) (S₁ S₂ : PauliOp (Fin a × Fin b)) :
    prefixXParity k hb (S₁ * S₂) = prefixXParity k hb S₁ + prefixXParity k hb S₂ := by
  simp [prefixXParity, Finset.sum_add_distrib]

theorem prefixXParity_inv (k : ℕ) (hb : 0 < b) (S : PauliOp (Fin a × Fin b)) :
    prefixXParity k hb S⁻¹ = prefixXParity k hb S := by
  simp [prefixXParity]

end PrefixParity

section IntermediateStabilizerCode

variable {a b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Intermediate Combined Stabilizer Code (`main.tex:159`)** after `k` subregister layers
`U_0, ..., U_{k - 1}` targeting stabilizer code `C` via involutive logical Pauli `P`:
every stabilizer of `GSCH ⊗ C` with `χ_k(S₁) = 0` is unchanged, while those with `χ_k(S₁) = 1`
(generated by the single boundary stabilizer `G_{k - 1}`) are dressed by `inrPauli P`. -/
def intermediateCode (a b k : ℕ) (hb : 0 < b) (C : StabilizerCode ι) (P : PauliOp ι)
    (hP : P ∈ C.centralizer) (hPsq : P * P = 1) : StabilizerCode ((Fin a × Fin b) ⊕ ι) where
  stabilizer :=
    { carrier := {Q | ∃ S₁ ∈ (gscCode a b).stabilizer, ∃ S₂ ∈ C.stabilizer,
        Q = inlPauli S₁ * inrPauli S₂ * (if prefixXParity k hb S₁ = 1 then inrPauli P else 1)}
      mul_mem' := by
        rintro _ _ ⟨S₁, hS₁, S₂, hS₂, rfl⟩ ⟨T₁, hT₁, T₂, hT₂, rfl⟩
        refine ⟨S₁ * T₁, (gscCode a b).stabilizer.mul_mem hS₁ hT₁,
          S₂ * T₂, C.stabilizer.mul_mem hS₂ hT₂, ?_⟩
        rw [prefixXParity_mul, map_mul, map_mul]
        have hP_T₂ : Commute (inrPauli (ι₁ := Fin a × Fin b) P) (inrPauli T₂) :=
          Commute.map (Subgroup.mem_centralizer_iff.mp (C.centralizer_def ▸ hP) T₂ hT₂).symm
            inrPauli
        have h1 : Commute (if prefixXParity k hb S₁ = 1 then inrPauli (ι₁ := Fin a × Fin b) P
            else 1) (inlPauli T₁) := by
          split_ifs
          · exact (commute_inlPauli_inrPauli T₁ P).symm
          · exact Commute.one_left _
        have h2 : Commute (if prefixXParity k hb S₁ = 1 then inrPauli (ι₁ := Fin a × Fin b) P
            else 1) (inrPauli T₂) := by
          split_ifs
          · exact hP_T₂
          · exact Commute.one_left _
        have h3 : Commute (inrPauli (ι₁ := Fin a × Fin b) S₂) (inlPauli T₁) :=
          (commute_inlPauli_inrPauli T₁ S₂).symm
        have hP_mul :
            (if prefixXParity k hb S₁ = 1 then inrPauli (ι₁ := Fin a × Fin b) P else 1) *
              (if prefixXParity k hb T₁ = 1 then inrPauli (ι₁ := Fin a × Fin b) P else 1) =
            if prefixXParity k hb S₁ + prefixXParity k hb T₁ = 1 then
              inrPauli (ι₁ := Fin a × Fin b) P
            else 1 := by
          rcases zmod2_cases' (prefixXParity k hb S₁) with hA | hA <;>
            rcases zmod2_cases' (prefixXParity k hb T₁) with hB | hB
          · simp [hA, hB]
          · simp [hA, hB]
          · simp [hA, hB]
          · simp only [hA, hB, ↓reduceIte, zmod2_add_self', show (0 : ZMod 2) ≠ 1 by decide]
            rw [← map_mul, hPsq, map_one]
        calc inlPauli S₁ * inrPauli S₂ *
                (if prefixXParity k hb S₁ = 1 then inrPauli P else 1) *
              (inlPauli T₁ * inrPauli T₂ *
                (if prefixXParity k hb T₁ = 1 then inrPauli P else 1))
            = inlPauli S₁ * inrPauli S₂ *
                ((if prefixXParity k hb S₁ = 1 then inrPauli P else 1) * inlPauli T₁) *
                inrPauli T₂ * (if prefixXParity k hb T₁ = 1 then inrPauli P else 1) := by
              simp [mul_assoc]
          _ = inlPauli S₁ * (inrPauli S₂ * inlPauli T₁) *
                ((if prefixXParity k hb S₁ = 1 then inrPauli P else 1) * inrPauli T₂) *
                (if prefixXParity k hb T₁ = 1 then inrPauli P else 1) := by
              rw [h1.eq]; simp [mul_assoc]
          _ = inlPauli S₁ * (inlPauli T₁ * inrPauli S₂) *
                (inrPauli T₂ * (if prefixXParity k hb S₁ = 1 then inrPauli P else 1)) *
                (if prefixXParity k hb T₁ = 1 then inrPauli P else 1) := by
              rw [h3.eq, h2.eq]
          _ = inlPauli S₁ * inlPauli T₁ * (inrPauli S₂ * inrPauli T₂) *
                ((if prefixXParity k hb S₁ = 1 then inrPauli P else 1) *
                  (if prefixXParity k hb T₁ = 1 then inrPauli P else 1)) := by
              simp [mul_assoc]
          _ = _ := by rw [hP_mul]
      one_mem' := ⟨1, (gscCode a b).stabilizer.one_mem, 1, C.stabilizer.one_mem, by
        simp [prefixXParity_one]⟩
      inv_mem' := by
        rintro _ ⟨S₁, hS₁, S₂, hS₂, rfl⟩
        refine ⟨S₁⁻¹, (gscCode a b).stabilizer.inv_mem hS₁, S₂⁻¹, C.stabilizer.inv_mem hS₂, ?_⟩
        rw [prefixXParity_inv, _root_.mul_inv_rev, _root_.mul_inv_rev, ← map_inv, ← map_inv]
        have hPinv : (if prefixXParity k hb S₁ = 1 then inrPauli (ι₁ := Fin a × Fin b) P
            else 1)⁻¹ =
            if prefixXParity k hb S₁ = 1 then inrPauli (ι₁ := Fin a × Fin b) P else 1 := by
          split_ifs
          · rw [← map_inv, inv_eq_of_mul_eq_one_right hPsq]
          · exact inv_one
        rw [hPinv]
        have h1 : Commute (if prefixXParity k hb S₁ = 1 then inrPauli (ι₁ := Fin a × Fin b) P
            else 1) (inrPauli S₂⁻¹) := by
          split_ifs
          · exact Commute.map
              (Subgroup.mem_centralizer_iff.mp (C.centralizer_def ▸ hP) S₂⁻¹
                (C.stabilizer.inv_mem hS₂)).symm inrPauli
          · exact Commute.one_left _
        have h2 : Commute (if prefixXParity k hb S₁ = 1 then inrPauli (ι₁ := Fin a × Fin b) P
            else 1) (inlPauli S₁⁻¹) := by
          split_ifs
          · exact (commute_inlPauli_inrPauli S₁⁻¹ P).symm
          · exact Commute.one_left _
        have h3 : Commute (inrPauli (ι₁ := Fin a × Fin b) S₂⁻¹) (inlPauli S₁⁻¹) :=
          (commute_inlPauli_inrPauli S₁⁻¹ S₂⁻¹).symm
        calc (if prefixXParity k hb S₁ = 1 then inrPauli P else 1) *
                (inrPauli S₂⁻¹ * inlPauli S₁⁻¹)
            = ((if prefixXParity k hb S₁ = 1 then inrPauli P else 1) * inrPauli S₂⁻¹) *
                inlPauli S₁⁻¹ := by rw [mul_assoc]
          _ = inrPauli S₂⁻¹ *
                ((if prefixXParity k hb S₁ = 1 then inrPauli P else 1) * inlPauli S₁⁻¹) := by
              rw [h1.eq, mul_assoc]
          _ = (inrPauli S₂⁻¹ * inlPauli S₁⁻¹) *
                (if prefixXParity k hb S₁ = 1 then inrPauli P else 1) := by
              rw [h2.eq, mul_assoc]
          _ = inlPauli S₁⁻¹ * inrPauli S₂⁻¹ *
                (if prefixXParity k hb S₁ = 1 then inrPauli P else 1) := by
              rw [h3.eq] }
  comm_stabilizer := by
    rintro _ _ ⟨S₁, hS₁, S₂, hS₂, rfl⟩ ⟨T₁, hT₁, T₂, hT₂, rfl⟩
    have hP_T₂ : Commute (inrPauli (ι₁ := Fin a × Fin b) P) (inrPauli T₂) :=
      Commute.map (Subgroup.mem_centralizer_iff.mp (C.centralizer_def ▸ hP) T₂ hT₂).symm inrPauli
    have hS₂_P : Commute (inrPauli (ι₁ := Fin a × Fin b) S₂) (inrPauli P) :=
      Commute.map (Subgroup.mem_centralizer_iff.mp (C.centralizer_def ▸ hP) S₂ hS₂) inrPauli
    refine Commute.mul_left (Commute.mul_left ?_ ?_) ?_
    · refine Commute.mul_right (Commute.mul_right
        (Commute.map ((gscCode a b).comm_stabilizer hS₁ hT₁) inlPauli)
        (commute_inlPauli_inrPauli S₁ T₂)) ?_
      split_ifs
      · exact commute_inlPauli_inrPauli S₁ P
      · exact Commute.one_right _
    · refine Commute.mul_right (Commute.mul_right
        (commute_inlPauli_inrPauli T₁ S₂).symm
        (Commute.map (C.comm_stabilizer hS₂ hT₂) inrPauli)) ?_
      split_ifs
      · exact hS₂_P
      · exact Commute.one_right _
    · refine Commute.mul_right (Commute.mul_right ?_ ?_) ?_
      · split_ifs
        · exact (commute_inlPauli_inrPauli T₁ P).symm
        · exact Commute.one_left _
      · split_ifs
        · exact hP_T₂
        · exact Commute.one_left _
      · split_ifs <;> simp [Commute.refl]
  negOne_notMem := by
    rintro ⟨S₁, hS₁, S₂, hS₂, hEq⟩
    have h0₁ : S₁.symplecticVec = 0 := by
      ext p
      · have h := congrFun (congrArg PauliOp.xVec hEq) (.inl p)
        split_ifs at h <;> simpa using h.symm
      · have h := congrFun (congrArg PauliOp.zVec hEq) (.inl p)
        split_ifs at h <;> simpa using h.symm
    have hS₁1 : S₁ = 1 := (gscCode a b).eq_one_of_symplecticVec_eq_zero hS₁ h0₁
    rw [hS₁1, prefixXParity_one] at hEq
    simp only [map_one, one_mul, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, mul_one] at hEq
    have hS₂neg : S₂ = PauliOp.negOne := by
      apply PauliOp.ext
      · have h := congrArg PauliOp.phase hEq
        simpa using h.symm
      · funext q
        have h := congrFun (congrArg PauliOp.xVec hEq) (.inr q)
        simpa using h.symm
      · funext q
        have h := congrFun (congrArg PauliOp.zVec hEq) (.inr q)
        simpa using h.symm
    exact C.negOne_notMem (hS₂neg ▸ hS₂)

theorem mem_stabilizer_intermediateCode_iff {k : ℕ} {hb : 0 < b} {C : StabilizerCode ι}
    {P : PauliOp ι} {hP : P ∈ C.centralizer} {hPsq : P * P = 1}
    {Q : PauliOp ((Fin a × Fin b) ⊕ ι)} :
    Q ∈ (intermediateCode a b k hb C P hP hPsq).stabilizer ↔
      ∃ S₁ ∈ (gscCode a b).stabilizer, ∃ S₂ ∈ C.stabilizer,
        Q = inlPauli S₁ * inrPauli S₂ * (if prefixXParity k hb S₁ = 1 then inrPauli P else 1) := by
  exact Iff.rfl

/-- Before any subregister round (`k = 0`), `intermediateCode` is the unmodified product code
`GSCH_{a, b} ⊗ C`. -/
theorem intermediateCode_zero (hb : 0 < b) (C : StabilizerCode ι) (P : PauliOp ι)
    (hP : P ∈ C.centralizer) (hPsq : P * P = 1) :
    intermediateCode a b 0 hb C P hP hPsq = prodStabilizerCode (gscCode a b) C := by
  ext Q
  simp [mem_stabilizer_intermediateCode_iff, mem_stabilizer_prodStabilizerCode_iff, prefixXParity]

/-- After all `a` subregister rounds (`k = a`), `intermediateCode` returns **identically** to the
unmodified product code `GSCH_{a, b} ⊗ C` (`main.tex:91, 159`). -/
theorem intermediateCode_full (hb : 0 < b) (C : StabilizerCode ι) (P : PauliOp ι)
    (hP : P ∈ C.centralizer) (hPsq : P * P = 1) :
    intermediateCode a b a hb C P hP hPsq = prodStabilizerCode (gscCode a b) C := by
  ext Q
  rw [mem_stabilizer_intermediateCode_iff, mem_stabilizer_prodStabilizerCode_iff]
  have hzero : ∀ S₁ ∈ (gscCode a b).stabilizer, prefixXParity a hb S₁ = 0 := fun S₁ hS₁ ↦ by
    rw [mem_stabilizer_gscCode_iff] at hS₁
    have hx : S₁.xVec ∈ (gscHX a b).generatedBy := hS₁.2.1
    have hsum := ((mem_generatedBy_gscHX_iff hb).mp hx).2
    have hall : (Finset.univ.filter fun j : Fin a ↦ j.val < a) = Finset.univ := by
      ext j; simp
    rw [prefixXParity, hall, hsum]
  constructor
  · rintro ⟨S₁, hS₁, S₂, hS₂, rfl⟩
    rw [hzero S₁ hS₁]
    exact ⟨S₁, hS₁, S₂, hS₂, by simp⟩
  · rintro ⟨S₁, hS₁, S₂, hS₂, rfl⟩
    refine ⟨S₁, hS₁, S₂, hS₂, ?_⟩
    rw [hzero S₁ hS₁]; simp

/-- Every target stabilizer `S₂ ∈ C.stabilizer` remains unmodified in `intermediateCode k`. -/
theorem inrPauli_mem_intermediateCode {k : ℕ} {hb : 0 < b} {C : StabilizerCode ι} {P : PauliOp ι}
    {hP : P ∈ C.centralizer} {hPsq : P * P = 1} {S₂ : PauliOp ι} (hS₂ : S₂ ∈ C.stabilizer) :
    inrPauli (ι₁ := Fin a × Fin b) S₂ ∈ (intermediateCode a b k hb C P hP hPsq).stabilizer :=
  mem_stabilizer_intermediateCode_iff.mpr
    ⟨1, (gscCode a b).stabilizer.one_mem, S₂, hS₂, by simp [prefixXParity_one]⟩

/-- Every inner `Z`-stabilizer of `GSCH_{a, b}` remains unmodified in `intermediateCode k`. -/
theorem innerZ_mem_intermediateCode {k : ℕ} {hb : 0 < b} {C : StabilizerCode ι} {P : PauliOp ι}
    {hP : P ∈ C.centralizer} {hPsq : P * P = 1} {z : Fin a × Fin b → ZMod 2}
    (hz : z ∈ (gscHZ a b).generatedBy) :
    inlPauli (ι₂ := ι) (PauliOp.pauliZ z) ∈ (intermediateCode a b k hb C P hP hPsq).stabilizer := by
  have hS₁ : PauliOp.pauliZ z ∈ (gscCode a b).stabilizer := by
    rw [mem_stabilizer_gscCode_iff]
    exact ⟨PauliOp.phase_pauliZ z, by simp, by simp [hz]⟩
  refine mem_stabilizer_intermediateCode_iff.mpr ⟨PauliOp.pauliZ z, hS₁, 1, C.stabilizer.one_mem,
    ?_⟩
  simp [prefixXParity]

/-- **Single Modified Boundary Stabilizer (`main.tex:159`)**: for `1 ≤ k < a`, the outer
`X`-stabilizer `X^{⊗ b}_{k - 1} X^{⊗ b}_k` crossing the boundary is modified to
`(X^{⊗ b}_{k - 1} X^{⊗ b}_k) ⊗ P`, while all other outer `X`-stabilizers remain unmodified. -/
theorem modified_boundary_mem_intermediateCode {k : ℕ} (hk1 : 1 ≤ k) (hka : k < a) (hb : 0 < b)
    (C : StabilizerCode ι) (P : PauliOp ι) (hP : P ∈ C.centralizer) (hPsq : P * P = 1) :
    inlPauli (subregisterX (b := b) ⟨k - 1, by omega⟩ * subregisterX ⟨k, hka⟩) * inrPauli P ∈
      (intermediateCode a b k hb C P hP hPsq).stabilizer := by
  let S₁ : PauliOp (Fin a × Fin b) := subregisterX ⟨k - 1, by omega⟩ * subregisterX ⟨k, hka⟩
  have hS₁ : S₁ ∈ (gscCode a b).stabilizer := subregisterX_mul_mem_stabilizer hb _ _
  have hpar : prefixXParity k hb S₁ = 1 := by
    rw [prefixXParity, Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin a)]
    · have hne : (⟨k - 1, by omega⟩ : Fin a) ≠ ⟨k, hka⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [S₁, hne]
    · intro j hj hne
      rw [Finset.mem_filter] at hj
      have hne1 : j ≠ ⟨k - 1, by omega⟩ := hne
      have hne2 : j ≠ ⟨k, hka⟩ := fun h ↦ by subst h; simp at hj
      simp [S₁, hne1, hne2]
    · intro h
      exact (h (Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)).elim
  exact mem_stabilizer_intermediateCode_iff.mpr
    ⟨S₁, hS₁, 1, C.stabilizer.one_mem, by simp only [hpar, ↓reduceIte, map_one, mul_one]; rfl⟩

/-- All non-boundary outer `X`-stabilizers `X^{⊗ b}_j X^{⊗ b}_{j + 1}` (`j + 1 ≠ k`) remain
unmodified in `intermediateCode k` (`main.tex:159`). -/
theorem unmodified_outerX_mem_intermediateCode {k : ℕ} (hb : 0 < b) (C : StabilizerCode ι)
    (P : PauliOp ι) (hP : P ∈ C.centralizer) (hPsq : P * P = 1)
    {j : ℕ} (hj : j + 1 < a) (hne : j + 1 ≠ k) :
    inlPauli (ι₂ := ι) (subregisterX (b := b) ⟨j, by omega⟩ * subregisterX ⟨j + 1, hj⟩) ∈
      (intermediateCode a b k hb C P hP hPsq).stabilizer := by
  let S₁ : PauliOp (Fin a × Fin b) := subregisterX ⟨j, by omega⟩ * subregisterX ⟨j + 1, hj⟩
  have hS₁ : S₁ ∈ (gscCode a b).stabilizer := subregisterX_mul_mem_stabilizer hb _ _
  have hpar : prefixXParity k hb S₁ = 0 := by
    rw [prefixXParity]
    by_cases hlt : j + 1 < k
    · let j0 : Fin a := ⟨j, by omega⟩
      let j1 : Fin a := ⟨j + 1, hj⟩
      have hjne : j0 ≠ j1 := fun h ↦ by have := congrArg Fin.val h; simp [j0, j1] at this
      have hsub : ({j0, j1} : Finset (Fin a)) ⊆ Finset.univ.filter (fun m : Fin a ↦ m.val < k) := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rw [Finset.mem_filter]
        rcases hm with rfl | rfl <;> exact ⟨mem_univ _, by simp [j0, j1]; omega⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hjne]
        simp [S₁, j0, j1, hjne, Ne.symm hjne, zmod2_add_self']
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        have hm1 : m ≠ ⟨j, by omega⟩ := hm.1
        have hm2 : m ≠ ⟨j + 1, hj⟩ := hm.2
        simp [S₁, hm1, hm2]
    · refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_filter] at hm
      have hne1 : m ≠ ⟨j, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : m ≠ ⟨j + 1, hj⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [S₁, hne1, hne2]
  exact mem_stabilizer_intermediateCode_iff.mpr
    ⟨S₁, hS₁, 1, C.stabilizer.one_mem, by
      simp only [hpar, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, map_one, mul_one]; rfl⟩

/-- The intermediate combined code `intermediateCode k` always encodes `1 + C.numLogicalQubits`
logical qubits (`2` logical qubits when `C.numLogicalQubits = 1`). -/
theorem numLogicalQubits_intermediateCode (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (C : StabilizerCode ι) (P : PauliOp ι) (hP : P ∈ C.centralizer) (hPsq : P * P = 1) :
    (intermediateCode a b k hb C P hP hPsq).numLogicalQubits = 1 + C.numLogicalQubits := by
  let χ : (gscCode a b).symplecticSubspace →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v ↦ ∑ j : Fin a with j.val < k, (v.1 (j, ⟨0, hb⟩)).1
      map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [Finset.mul_sum] }
  have hmem : ∀ w : (Fin a × Fin b) ⊕ ι → ZMod 2 × ZMod 2,
      w ∈ (intermediateCode a b k hb C P hP hPsq).symplecticSubspace ↔
        ∃ hu : w ∘ Sum.inl ∈ (gscCode a b).symplecticSubspace,
          w ∘ Sum.inr + χ ⟨w ∘ Sum.inl, hu⟩ • P.symplecticVec ∈ C.symplecticSubspace := by
    intro w
    rw [StabilizerCode.mem_symplecticSubspace_iff]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      obtain ⟨S₁, hS₁, S₂, hS₂, rfl⟩ := mem_stabilizer_intermediateCode_iff.mp hQ
      have hu : (inlPauli S₁ * inrPauli S₂ *
          (if prefixXParity k hb S₁ = 1 then inrPauli P else 1)).symplecticVec ∘ Sum.inl =
          S₁.symplecticVec := by
        ext p <;> split_ifs <;> simp
      have hu_mem : _ ∈ (gscCode a b).symplecticSubspace :=
        (gscCode a b).mem_symplecticSubspace_iff.mpr ⟨S₁, hS₁, hu.symm⟩
      refine ⟨hu_mem, ?_⟩
      have hχ : χ ⟨_, hu_mem⟩ = prefixXParity k hb S₁ := by
        change (∑ j : Fin a with j.val < k,
          ((inlPauli S₁ * inrPauli S₂ *
            (if prefixXParity k hb S₁ = 1 then inrPauli P else 1)).symplecticVec
              (.inl (j, ⟨0, hb⟩))).1) = _
        rw [prefixXParity]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [hχ]
      refine C.mem_symplecticSubspace_iff.mpr ⟨S₂, hS₂, ?_⟩
      ext q
      · rcases zmod2_cases' (prefixXParity k hb S₁) with h | h <;>
          simp [h, add_assoc, zmod2_add_self']
      · rcases zmod2_cases' (prefixXParity k hb S₁) with h | h <;>
          simp [h, add_assoc, zmod2_add_self']
    · rintro ⟨hu, hv⟩
      obtain ⟨S₁, hS₁, hS₁eq⟩ := (gscCode a b).mem_symplecticSubspace_iff.mp hu
      obtain ⟨S₂, hS₂, hS₂eq⟩ := C.mem_symplecticSubspace_iff.mp hv
      have hχ : prefixXParity k hb S₁ = χ ⟨w ∘ Sum.inl, hu⟩ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun hS₁eq (j, ⟨0, hb⟩))
      refine ⟨inlPauli S₁ * inrPauli S₂ * (if prefixXParity k hb S₁ = 1 then inrPauli P else 1),
        mem_stabilizer_intermediateCode_iff.mpr ⟨S₁, hS₁, S₂, hS₂, rfl⟩, ?_⟩
      ext x
      · cases x with
        | inl p =>
          have hp := congrArg Prod.fst (congrFun hS₁eq p)
          split_ifs <;> simpa using hp
        | inr q =>
          have hq := congrArg Prod.fst (congrFun hS₂eq q)
          rw [hχ]
          rcases zmod2_cases' (χ ⟨w ∘ Sum.inl, hu⟩) with h | h
          · simp only [h, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, zero_smul, add_zero] at hq ⊢
            simpa using hq
          · simp only [h, ↓reduceIte, one_smul, Pi.add_apply, Prod.fst_add,
              PauliOp.symplecticVec_apply, Function.comp_apply] at hq ⊢
            simp only [PauliOp.xVec_mul, Pi.add_apply, xVec_inlPauli_inr, zero_add,
              xVec_inrPauli_inr, hq, add_assoc, zmod2_add_self', add_zero]
      · cases x with
        | inl p =>
          have hp := congrArg Prod.snd (congrFun hS₁eq p)
          split_ifs <;> simpa using hp
        | inr q =>
          have hq := congrArg Prod.snd (congrFun hS₂eq q)
          rw [hχ]
          rcases zmod2_cases' (χ ⟨w ∘ Sum.inl, hu⟩) with h | h
          · simp only [h, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, zero_smul, add_zero] at hq ⊢
            simpa using hq
          · simp only [h, ↓reduceIte, one_smul, Pi.add_apply, Prod.snd_add,
              PauliOp.symplecticVec_apply, Function.comp_apply] at hq ⊢
            simp only [PauliOp.zVec_mul, Pi.add_apply, zVec_inlPauli_inr, zero_add,
              zVec_inrPauli_inr, hq, add_assoc, zmod2_add_self', add_zero]
  let e : (intermediateCode a b k hb C P hP hPsq).symplecticSubspace ≃ₗ[ZMod 2]
      (gscCode a b).symplecticSubspace × C.symplecticSubspace :=
    { toFun := fun w ↦
        (⟨w.1 ∘ Sum.inl, (hmem w.1).mp w.2 |>.1⟩,
          ⟨w.1 ∘ Sum.inr + χ ⟨w.1 ∘ Sum.inl, (hmem w.1).mp w.2 |>.1⟩ • P.symplecticVec,
            (hmem w.1).mp w.2 |>.2⟩)
      map_add' := fun w₁ w₂ ↦ by
        refine Prod.ext (Subtype.ext rfl) (Subtype.ext (funext fun q ↦ ?_))
        have hχadd : χ ⟨(w₁.1 + w₂.1) ∘ Sum.inl, (hmem (w₁ + w₂).1).mp (w₁ + w₂).2 |>.1⟩ =
            χ ⟨w₁.1 ∘ Sum.inl, (hmem w₁.1).mp w₁.2 |>.1⟩ +
              χ ⟨w₂.1 ∘ Sum.inl, (hmem w₂.1).mp w₂.2 |>.1⟩ := by
          exact map_add χ ⟨w₁.1 ∘ Sum.inl, (hmem w₁.1).mp w₁.2 |>.1⟩
            ⟨w₂.1 ∘ Sum.inl, (hmem w₂.1).mp w₂.2 |>.1⟩
        simp only [Submodule.coe_add, Pi.add_apply, Function.comp_apply, Prod.snd_add, hχadd]
        ext <;> dsimp <;> ring
      map_smul' := fun c w ↦ by
        refine Prod.ext (Subtype.ext rfl) (Subtype.ext (funext fun q ↦ ?_))
        have hχsmul : χ ⟨(c • w.1) ∘ Sum.inl, (hmem (c • w).1).mp (c • w).2 |>.1⟩ =
            c * χ ⟨w.1 ∘ Sum.inl, (hmem w.1).mp w.2 |>.1⟩ := by
          exact map_smul χ c ⟨w.1 ∘ Sum.inl, (hmem w.1).mp w.2 |>.1⟩
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, Prod.smul_snd, hχsmul]
        ext <;> simp <;> ring
      invFun := fun uv ↦
        ⟨Sum.elim uv.1.1 (uv.2.1 + χ uv.1 • P.symplecticVec),
          (hmem _).mpr ⟨uv.1.2, by
            have hadd : uv.2.1 + χ uv.1 • P.symplecticVec + χ uv.1 • P.symplecticVec = uv.2.1 := by
              ext q
              · simp [add_assoc, zmod2_add_self']
              · simp [add_assoc, zmod2_add_self']
            change Sum.elim uv.1.1 (uv.2.1 + χ uv.1 • P.symplecticVec) ∘ Sum.inr +
                χ uv.1 • P.symplecticVec ∈ C.symplecticSubspace
            rw [Sum.elim_comp_inr, hadd]
            exact uv.2.2⟩⟩
      left_inv := fun w ↦ Subtype.ext (funext fun x ↦ by
        cases x with
        | inl p => rfl
        | inr q =>
          ext
          · simp [add_assoc, zmod2_add_self']
          · simp [add_assoc, zmod2_add_self'])
      right_inv := fun uv ↦ by
        ext p
        · rfl
        · rfl
        · simp [add_assoc, zmod2_add_self']
        · simp [add_assoc, zmod2_add_self'] }
  have hrk : Module.finrank (ZMod 2) (intermediateCode a b k hb C P hP hPsq).symplecticSubspace =
      Module.finrank (ZMod 2) (gscCode a b).symplecticSubspace +
        Module.finrank (ZMod 2) C.symplecticSubspace := by
    rw [e.finrank_eq, Module.finrank_prod]
  have hle1 := (gscCode a b).finrank_symplecticSubspace_le_card
  have hle2 := C.finrank_symplecticSubspace_le_card
  have hk1 := numLogicalQubits_gscCode ha hb
  rw [StabilizerCode.numLogicalQubits_def] at hk1 ⊢
  rw [StabilizerCode.numLogicalQubits_def, hrk, Fintype.card_sum]
  omega

/-- **Code-Subspace Evolution (`main.tex:159`)**: after `k` subregister layers `U_0, ..., U_{k-1}`,
every encoded state of `GSCH_{a, b} ⊗ C` lies in the code subspace of `intermediateCode k`. -/
theorem prefixCtrlUnitary_mem_intermediateCode (k : ℕ) (hk : k ≤ a) (hb : 0 < b)
    (C : StabilizerCode ι) (P : PauliOp ι) (hP : P ∈ C.centralizer) (hPsq : P * P = 1)
    (assign : P.support ↪ Fin b) {Ψ : QubitHilbert ((Fin a × Fin b) ⊕ ι)}
    (hΨ : Ψ ∈ (prodStabilizerCode (gscCode a b) C).codeSubspace) :
    unitaryEquiv (prefixCtrlUnitary k hk hb P hPsq assign) Ψ ∈
      (intermediateCode a b k hb C P hP hPsq).codeSubspace := by
  have hbc : ∀ y : (Fin a × Fin b) ⊕ ι → ZMod 2, Ψ.ofLp y ≠ 0 →
      ∀ j : Fin a, ∀ r : Fin b, y (.inl (j, r)) = y (.inl (j, ⟨0, hb⟩)) := by
    intro y hy j r
    by_contra hne
    let z : Fin a × Fin b → ZMod 2 := fun p ↦
      if p = (j, r) ∨ p = (j, ⟨0, hb⟩) then 1 else 0
    have hz : z ∈ (gscHZ a b).generatedBy := by
      rw [mem_generatedBy_gscHZ_iff]
      intro m
      by_cases hm : m = j
      · subst hm
        have hr0 : r ≠ ⟨0, hb⟩ := fun h ↦ hne (by rw [h])
        have hpair : (∑ s : Fin b, z (m, s)) =
            ∑ s ∈ ({r, ⟨0, hb⟩} : Finset (Fin b)), z (m, s) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
          simp [z, hs.1, hs.2]
        rw [hpair, Finset.sum_pair hr0]
        simp [z, zmod2_add_self']
      · refine Finset.sum_eq_zero fun s _ ↦ by simp [z, hm]
    have hS : inlPauli (ι₂ := ι) (PauliOp.pauliZ z) ∈
        (prodStabilizerCode (gscCode a b) C).stabilizer :=
      inlPauli_mem_prodStabilizerCode (by
        rw [mem_stabilizer_gscCode_iff]
        exact ⟨PauliOp.phase_pauliZ z, by simp, by simp [hz]⟩)
    have hfix := congrArg (fun φ : QubitHilbert ((Fin a × Fin b) ⊕ ι) ↦ φ.ofLp y)
      ((StabilizerCode.mem_codeSubspace_iff.mp hΨ) _ hS)
    rw [pauliToLin_ofLp] at hfix
    simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, phase_inlPauli,
      PauliOp.phase_pauliZ, ZMod.val_zero, pow_zero, one_mul] at hfix
    have hx0 : (inlPauli (ι₂ := ι) (PauliOp.pauliZ z)).xVec = 0 := by
      funext w; cases w <;> simp
    rw [Finset.sum_eq_single y] at hfix
    · simp only [hx0, add_zero, ↓reduceIte, prod_neg_one_pow_val', Fintype.sum_sum_type,
        zVec_inlPauli_inl, zVec_inlPauli_inr, PauliOp.zVec_pauliZ, zero_mul, Finset.sum_const_zero,
        add_zero] at hfix
      have hdot : (∑ p : Fin a × Fin b, z p * y (.inl p)) = 1 := by
        have hr0 : r ≠ ⟨0, hb⟩ := fun h ↦ hne (by rw [h])
        have hpne : (j, r) ≠ (j, (⟨0, hb⟩ : Fin b)) := fun h ↦ hr0 (Prod.mk.inj h).2
        have hpair : (∑ p : Fin a × Fin b, z p * y (.inl p)) =
            ∑ p ∈ ({(j, r), (j, ⟨0, hb⟩)} : Finset (Fin a × Fin b)), z p * y (.inl p) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          simp [z, hp.1, hp.2]
        rw [hpair, Finset.sum_pair hpne]
        simp only [z, true_or, or_true, ↓reduceIte, one_mul]
        rcases zmod2_cases' (y (.inl (j, r))) with h1 | h1 <;>
          rcases zmod2_cases' (y (.inl (j, ⟨0, hb⟩))) with h2 | h2 <;>
          simp [h1, h2] at hne ⊢
      rw [hdot, ZMod.val_one, pow_one, neg_one_mul] at hfix
      have h2 : Ψ.ofLp y = 0 := by linear_combination -(1 / 2 : ℂ) * hfix
      exact hy h2
    · intro v _ hv; simp [hx0, Ne.symm hv]
    · intro h; exact (h (mem_univ _)).elim
  rw [StabilizerCode.mem_codeSubspace_iff]
  intro Q hQ
  obtain ⟨S₁, hS₁, S₂, hS₂, rfl⟩ := mem_stabilizer_intermediateCode_iff.mp hQ
  have hS₁_fix : (inlPauli (ι₂ := ι) S₁).toLin Ψ = Ψ :=
    (StabilizerCode.mem_codeSubspace_iff.mp hΨ) _ (inlPauli_mem_prodStabilizerCode hS₁)
  have hS₂_fix : (inrPauli (ι₁ := Fin a × Fin b) S₂).toLin Ψ = Ψ :=
    (StabilizerCode.mem_codeSubspace_iff.mp hΨ) _ (inrPauli_mem_prodStabilizerCode hS₂)
  have hS₂P : S₂ * P = P * S₂ :=
    Subgroup.mem_centralizer_iff.mp (C.centralizer_def ▸ hP) S₂ hS₂
  ext x
  rw [PauliOp.toLin_mul, PauliOp.toLin_mul, LinearMap.comp_apply, LinearMap.comp_apply]
  have hstep_inr : ∀ R : PauliOp ι, ∀ Φ : QubitHilbert ((Fin a × Fin b) ⊕ ι),
      (∀ y, Φ.ofLp y = if (∑ j : Fin a with j.val < k, y (.inl (j, ⟨0, hb⟩))) = 1 then
          ((inrPauli (ι₁ := Fin a × Fin b) P).toLin Ψ).ofLp y else Ψ.ofLp y) →
      Commute R P →
      ∀ y, ((inrPauli (ι₁ := Fin a × Fin b) R).toLin Φ).ofLp y =
        if (∑ j : Fin a with j.val < k, y (.inl (j, ⟨0, hb⟩))) = 1 then
          ((inrPauli (ι₁ := Fin a × Fin b) P).toLin
            ((inrPauli (ι₁ := Fin a × Fin b) R).toLin Ψ)).ofLp y
        else ((inrPauli (ι₁ := Fin a × Fin b) R).toLin Ψ).ofLp y := by
    intro R Φ hΦ hRP y
    rw [pauliToLin_ofLp]
    simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply]
    have hinl : ∀ v, y = v + (inrPauli (ι₁ := Fin a × Fin b) R).xVec →
        (∑ j : Fin a with j.val < k, v (.inl (j, ⟨0, hb⟩))) =
          ∑ j : Fin a with j.val < k, y (.inl (j, ⟨0, hb⟩)) := fun v hv ↦
      Finset.sum_congr rfl fun j _ ↦ by simpa using (congrFun hv (.inl (j, ⟨0, hb⟩))).symm
    by_cases hs : (∑ j : Fin a with j.val < k, y (.inl (j, ⟨0, hb⟩))) = 1
    · rw [ite_eq_left hs]
      have hcomm : (inrPauli (ι₁ := Fin a × Fin b) P).toLin
          ((inrPauli (ι₁ := Fin a × Fin b) R).toLin Ψ) =
          (inrPauli (ι₁ := Fin a × Fin b) R).toLin
            ((inrPauli (ι₁ := Fin a × Fin b) P).toLin Ψ) := by
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← PauliOp.toLin_mul,
          ← PauliOp.toLin_mul, ← map_mul, ← map_mul, hRP.eq]
      rw [hcomm, pauliToLin_ofLp]
      simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : y = v + (inrPauli (ι₁ := Fin a × Fin b) R).xVec
      · rw [ite_eq_left hv, hΦ v, hinl v hv, ite_eq_left hs]
      · simp [hv]
    · rw [ite_eq_right hs, pauliToLin_ofLp]
      simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : y = v + (inrPauli (ι₁ := Fin a × Fin b) R).xVec
      · rw [ite_eq_left hv, hΦ v, hinl v hv, ite_eq_right hs]
      · simp [hv]
  let UΨ := unitaryEquiv (prefixCtrlUnitary k hk hb P hPsq assign) Ψ
  have hUΨ : ∀ y, UΨ.ofLp y =
      if (∑ j : Fin a with j.val < k, y (.inl (j, ⟨0, hb⟩))) = 1 then
        ((inrPauli (ι₁ := Fin a × Fin b) P).toLin Ψ).ofLp y
      else Ψ.ofLp y := fun y ↦
    prefixCtrlUnitary_apply_of_blockConst k hk hb hPsq assign Ψ hbc y
  have hS₂U : ∀ y, ((inrPauli (ι₁ := Fin a × Fin b) S₂).toLin UΨ).ofLp y = UΨ.ofLp y := fun y ↦ by
    rw [hstep_inr S₂ UΨ hUΨ hS₂P, hS₂_fix, hUΨ y]
  have hRU : ∀ y, ((if prefixXParity k hb S₁ = 1 then inrPauli (ι₁ := Fin a × Fin b) P else 1).toLin
      UΨ).ofLp y =
      if (∑ j : Fin a with j.val < k, y (.inl (j, ⟨0, hb⟩))) + prefixXParity k hb S₁ = 1 then
        ((inrPauli (ι₁ := Fin a × Fin b) P).toLin Ψ).ofLp y
      else Ψ.ofLp y := by
    intro y
    rcases zmod2_cases' (prefixXParity k hb S₁) with hp | hp
    · simp only [hp, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, PauliOp.toLin_one,
        LinearMap.id_apply, add_zero]
      exact hUΨ y
    · simp only [hp, ↓reduceIte]
      rw [hstep_inr P UΨ hUΨ (Commute.refl P)]
      have hP2 : (inrPauli (ι₁ := Fin a × Fin b) P).toLin
          ((inrPauli (ι₁ := Fin a × Fin b) P).toLin Ψ) = Ψ := by
        rw [← LinearMap.comp_apply, ← PauliOp.toLin_mul, ← map_mul, hPsq, map_one,
          PauliOp.toLin_one, LinearMap.id_apply]
      rw [hP2]
      rcases zmod2_cases' (∑ j : Fin a with j.val < k, y (.inl (j, ⟨0, hb⟩))) with hs | hs <;>
        simp [hs, zmod2_add_self']
  have hS₂_RU : ((inrPauli (ι₁ := Fin a × Fin b) S₂).toLin
      ((if prefixXParity k hb S₁ = 1 then inrPauli (ι₁ := Fin a × Fin b) P else 1).toLin UΨ)) =
      (if prefixXParity k hb S₁ = 1 then inrPauli (ι₁ := Fin a × Fin b) P else 1).toLin UΨ := by
    have hcomm : Commute (inrPauli (ι₁ := Fin a × Fin b) S₂)
        (if prefixXParity k hb S₁ = 1 then inrPauli P else 1) := by
      split_ifs
      · exact Commute.map hS₂P inrPauli
      · exact Commute.one_right _
    rw [← LinearMap.comp_apply, ← PauliOp.toLin_mul, hcomm.eq, PauliOp.toLin_mul,
      LinearMap.comp_apply]
    congr 1
    ext y; exact hS₂U y
  change ((inlPauli (ι₂ := ι) S₁).toLin
      ((inrPauli (ι₁ := Fin a × Fin b) S₂).toLin
        ((if prefixXParity k hb S₁ = 1 then inrPauli P else 1).toLin UΨ))).ofLp x = UΨ.ofLp x
  rw [hS₂_RU, pauliToLin_ofLp]
  simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply]
  have hS₁_shift : ∀ v, x = v + (inlPauli (ι₂ := ι) S₁).xVec →
      (∑ j : Fin a with j.val < k, v (.inl (j, ⟨0, hb⟩))) + prefixXParity k hb S₁ =
        ∑ j : Fin a with j.val < k, x (.inl (j, ⟨0, hb⟩)) := fun v hv ↦ by
    rw [prefixXParity, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa using (congrFun hv (.inl (j, ⟨0, hb⟩))).symm
  rw [hUΨ x]
  by_cases hs : (∑ j : Fin a with j.val < k, x (.inl (j, ⟨0, hb⟩))) = 1
  · rw [ite_eq_left hs]
    have hstep : (∑ v, (if x = v + (inlPauli (ι₂ := ι) S₁).xVec then
          Complex.I ^ (inlPauli (ι₂ := ι) S₁).phase.val *
            ∏ q, (-1 : ℂ) ^ ((inlPauli (ι₂ := ι) S₁).zVec q * v q).val
          else 0) * ((if prefixXParity k hb S₁ = 1 then inrPauli P else 1).toLin UΨ).ofLp v) =
        ((inlPauli (ι₂ := ι) S₁).toLin ((inrPauli (ι₁ := Fin a × Fin b) P).toLin Ψ)).ofLp x := by
      conv_rhs => rw [pauliToLin_ofLp]
      simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : x = v + (inlPauli (ι₂ := ι) S₁).xVec
      · rw [ite_eq_left hv, hRU v, hS₁_shift v hv, ite_eq_left hs]
      · simp [hv]
    rw [hstep, ← LinearMap.comp_apply, ← PauliOp.toLin_mul,
      (commute_inlPauli_inrPauli S₁ P).eq, PauliOp.toLin_mul, LinearMap.comp_apply, hS₁_fix]
  · rw [ite_eq_right hs]
    have hstep : (∑ v, (if x = v + (inlPauli (ι₂ := ι) S₁).xVec then
          Complex.I ^ (inlPauli (ι₂ := ι) S₁).phase.val *
            ∏ q, (-1 : ℂ) ^ ((inlPauli (ι₂ := ι) S₁).zVec q * v q).val
          else 0) * ((if prefixXParity k hb S₁ = 1 then inrPauli P else 1).toLin UΨ).ofLp v) =
        ((inlPauli (ι₂ := ι) S₁).toLin Ψ).ofLp x := by
      conv_rhs => rw [pauliToLin_ofLp]
      simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : x = v + (inlPauli (ι₂ := ι) S₁).xVec
      · rw [ite_eq_left hv, hRU v, hS₁_shift v hv, ite_eq_right hs]
      · simp [hv]
    rw [hstep, hS₁_fix]

/-! ### 3. Partition-distance preservation and `t`-fault correctability (`main.tex:157-162`) -/

/-- **Partition-Distance Preservation Theorem (`main.tex:159, 162`)**: every nontrivial logical
Pauli operator `E` of the intermediate combined code `intermediateCode k` has either ancilla
weight at least `min a b` or data weight at least `C.minDist`. -/
theorem partition_distance_intermediateCode (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (C : StabilizerCode ι) (P : PauliOp ι) (hP : P ∈ C.centralizer) (hPsq : P * P = 1)
    {E : PauliOp ((Fin a × Fin b) ⊕ ι)}
    (hE : (intermediateCode a b k hb C P hP hPsq).IsNontrivialLogical E) :
    min a b ≤ (leftPart E).weight ∨ C.minDist ≤ (rightPart E).weight := by
  rw [StabilizerCode.isNontrivialLogical_def] at hE
  rcases hE with ⟨hEcent, hEnotSymp⟩
  have hRcent : rightPart E ∈ C.centralizer := by
    rw [StabilizerCode.mem_centralizer_iff_symplecticInner]
    intro v hv
    obtain ⟨S₂, hS₂, rfl⟩ := C.mem_symplecticSubspace_iff.mp hv
    have hcomm := (StabilizerCode.mem_centralizer_iff_symplecticInner.mp hEcent)
      (inrPauli (ι₁ := Fin a × Fin b) S₂).symplecticVec
      ((intermediateCode a b k hb C P hP hPsq).mem_symplecticSubspace_iff.mpr
        ⟨inrPauli S₂, inrPauli_mem_intermediateCode hS₂, rfl⟩)
    rw [PauliOp.symplecticInner_def, Fintype.sum_sum_type] at hcomm
    simpa [PauliOp.symplecticInner_def] using hcomm
  by_cases hRsymp : (rightPart E).symplecticVec ∈ C.symplecticSubspace
  · left
    have hRP_comm : PauliOp.symplecticInner P.symplecticVec (rightPart E).symplecticVec = 0 := by
      rw [PauliOp.symplecticInner_comm]
      exact (StabilizerCode.mem_centralizer_iff_symplecticInner.mp hP) _ hRsymp
    have hLcent : leftPart E ∈ (gscCode a b).centralizer := by
      rw [StabilizerCode.mem_centralizer_iff_symplecticInner]
      intro v hv
      obtain ⟨S₁, hS₁, rfl⟩ := (gscCode a b).mem_symplecticSubspace_iff.mp hv
      let Q : PauliOp ((Fin a × Fin b) ⊕ ι) :=
        inlPauli S₁ * inrPauli 1 * (if prefixXParity k hb S₁ = 1 then inrPauli P else 1)
      have hQmem : Q ∈ (intermediateCode a b k hb C P hP hPsq).stabilizer :=
        mem_stabilizer_intermediateCode_iff.mpr ⟨S₁, hS₁, 1, C.stabilizer.one_mem, rfl⟩
      have hcomm := (StabilizerCode.mem_centralizer_iff_symplecticInner.mp hEcent)
        Q.symplecticVec
        ((intermediateCode a b k hb C P hP hPsq).mem_symplecticSubspace_iff.mpr ⟨Q, hQmem, rfl⟩)
      rw [PauliOp.symplecticInner_def, Fintype.sum_sum_type] at hcomm
      have hLpart : (∑ p : Fin a × Fin b,
          ((Q.symplecticVec (.inl p)).1 * (E.symplecticVec (.inl p)).2 +
            (Q.symplecticVec (.inl p)).2 * (E.symplecticVec (.inl p)).1)) =
          PauliOp.symplecticInner S₁.symplecticVec (leftPart E).symplecticVec := by
        rw [PauliOp.symplecticInner_def]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [Q]
        split_ifs <;> simp
      have hRpart : (∑ q : ι,
          ((Q.symplecticVec (.inr q)).1 * (E.symplecticVec (.inr q)).2 +
            (Q.symplecticVec (.inr q)).2 * (E.symplecticVec (.inr q)).1)) = 0 := by
        dsimp only [Q]
        split_ifs
        · simpa [PauliOp.symplecticInner_def] using hRP_comm
        · simp
      rw [hLpart, hRpart, add_zero] at hcomm
      exact hcomm
    by_cases hLsymp : (leftPart E).symplecticVec ∈ (gscCode a b).symplecticSubspace
    · obtain ⟨S₁, hS₁, hS₁eq⟩ := (gscCode a b).mem_symplecticSubspace_iff.mp hLsymp
      obtain ⟨S₂, hS₂, hS₂eq⟩ := C.mem_symplecticSubspace_iff.mp hRsymp
      have hpar_ne : prefixXParity k hb S₁ ≠ 0 := by
        intro hpar0
        apply hEnotSymp
        refine (intermediateCode a b k hb C P hP hPsq).mem_symplecticSubspace_iff.mpr
          ⟨inlPauli S₁ * inrPauli S₂ * (if prefixXParity k hb S₁ = 1 then inrPauli P else 1),
            mem_stabilizer_intermediateCode_iff.mpr ⟨S₁, hS₁, S₂, hS₂, rfl⟩, ?_⟩
        rw [hpar0]
        simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, mul_one]
        ext x
        · cases x with
          | inl p => simpa using congrArg Prod.fst (congrFun hS₁eq p)
          | inr q => simpa using congrArg Prod.fst (congrFun hS₂eq q)
        · cases x with
          | inl p => simpa using congrArg Prod.snd (congrFun hS₁eq p)
          | inr q => simpa using congrArg Prod.snd (congrFun hS₂eq q)
      have hex : ∃ j : Fin a, S₁.xVec (j, ⟨0, hb⟩) ≠ 0 := by
        by_contra hall0; push Not at hall0
        exact hpar_ne (Finset.sum_eq_zero fun j _ ↦ hall0 j)
      obtain ⟨j₀, hj₀⟩ := hex
      rw [mem_stabilizer_gscCode_iff] at hS₁
      have hx_const : ∀ i r₁ r₂, S₁.xVec (i, r₁) = S₁.xVec (i, r₂) :=
        ((mem_generatedBy_gscHX_iff hb).mp hS₁.2.1).1
      have hsub : Finset.univ.image (fun r : Fin b ↦ (j₀, r)) ⊆ (leftPart E).support := by
        intro p hp
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp
        rw [PauliOp.mem_support_iff]
        left
        have hxeq : (leftPart E).xVec (j₀, r) = S₁.xVec (j₀, r) := by
          simpa [PauliOp.symplecticVec_apply] using
            (congrArg Prod.fst (congrFun hS₁eq (j₀, r))).symm
        rw [hxeq, hx_const j₀ r ⟨0, hb⟩]
        exact hj₀
      have hb_le : b ≤ (leftPart E).weight := by
        rw [PauliOp.weight_def]
        calc b = (Finset.univ : Finset (Fin b)).card := by simp
          _ = (Finset.univ.image (fun r : Fin b ↦ (j₀, r))).card :=
              (Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)).symm
          _ ≤ (leftPart E).support.card := Finset.card_le_card hsub
      exact le_trans (min_le_right a b) hb_le
    · have hLlog : (gscCode a b).IsNontrivialLogical (leftPart E) :=
        ((gscCode a b).isNontrivialLogical_def _).mpr ⟨hLcent, hLsymp⟩
      rw [← minDist_gscCode ha hb]
      exact (gscCode a b).minDist_le_weight hLlog
  · right
    have hRlog : C.IsNontrivialLogical (rightPart E) :=
      (C.isNontrivialLogical_def _).mpr ⟨hRcent, hRsymp⟩
    exact C.minDist_le_weight hRlog

/-- **Intermediate Code Distance Lower Bound (`main.tex:162`)**: the minimum distance of
`intermediateCode k` is at least `min (min a b) C.minDist`. -/
theorem minDist_ge_intermediateCode (ha : 0 < a) (hb : 0 < b) (k : ℕ) (C : StabilizerCode ι)
    (P : PauliOp ι) (hP : P ∈ C.centralizer) (hPsq : P * P = 1) :
    min (min a b) C.minDist ≤ (intermediateCode a b k hb C P hP hPsq).minDist := by
  have hk : 0 < (intermediateCode a b k hb C P hP hPsq).numLogicalQubits := by
    rw [numLogicalQubits_intermediateCode ha hb k C P hP hPsq]; omega
  rw [(intermediateCode a b k hb C P hP hPsq).le_minDist_iff hk]
  intro E hE
  rw [weight_eq_weight_leftPart_add_rightPart E]
  rcases partition_distance_intermediateCode ha hb k C P hP hPsq hE with hL | hR
  · exact le_trans (min_le_left _ _) (le_trans hL (Nat.le_add_right _ _))
  · exact le_trans (min_le_right _ _) (le_trans hR (Nat.le_add_left _ _))

/-- **Fault-Tolerant Correctability of Propagated `t`-Fault Errors (`main.tex:157-162`)**:
whenever `2 * t < min (min a b) C.minDist`, any two Pauli faults `E₁, E₂` of weight at most `t`
occurring immediately before subregister layer `U_i` propagate to errors `E₁', E₂'` whose
difference `(E₁')⁻¹ * E₂'` is NEVER a nontrivial logical operator of `intermediateCode k` (hence
all `≤ t`-fault errors are unambiguously correctable by QEC on the combined code). -/
theorem fault_tolerant_correctability_intermediateCode (ha : 0 < a) (hb : 0 < b) (k t : ℕ)
    (i : Fin a) (C : StabilizerCode ι) (P : PauliOp ι) (hP : P ∈ C.centralizer)
    (hPsq : P * P = 1) (assign : P.support ↪ Fin b)
    (ht : 2 * t < min (min a b) C.minDist)
    {E₁ E₂ : PauliOp ((Fin a × Fin b) ⊕ ι)} (hE₁ : E₁.weight ≤ t) (hE₂ : E₂.weight ≤ t) :
    ¬ (intermediateCode a b k hb C P hP hPsq).IsNontrivialLogical
        ((conjSubregisterCtrl i hb P assign E₁)⁻¹ * conjSubregisterCtrl i hb P assign E₂) := by
  intro hlog
  let F₁ := conjSubregisterCtrl i hb P assign E₁
  let F₂ := conjSubregisterCtrl i hb P assign E₂
  have hL1 : (leftPart F₁).weight ≤ t :=
    (weight_leftPart_conjSubregisterCtrl_le i hb P assign E₁).trans hE₁
  have hL2 : (leftPart F₂).weight ≤ t :=
    (weight_leftPart_conjSubregisterCtrl_le i hb P assign E₂).trans hE₂
  have hR1 : (rightPart F₁).weight ≤ t :=
    (weight_rightPart_conjSubregisterCtrl_le i hb P assign E₁).trans hE₁
  have hR2 : (rightPart F₂).weight ≤ t :=
    (weight_rightPart_conjSubregisterCtrl_le i hb P assign E₂).trans hE₂
  have hLdiff : (leftPart (F₁⁻¹ * F₂)).weight ≤ 2 * t := by
    have hsub :
        (leftPart (F₁⁻¹ * F₂)).support ⊆ (leftPart F₁).support ∪ (leftPart F₂).support := by
      intro p hp
      rw [PauliOp.mem_support_iff] at hp
      rw [Finset.mem_union, PauliOp.mem_support_iff, PauliOp.mem_support_iff]
      by_contra hnot; push Not at hnot
      rcases hnot with ⟨⟨h1x, h1z⟩, ⟨h2x, h2z⟩⟩
      simp only [xVec_leftPart, zVec_leftPart, Function.comp_apply] at h1x h1z h2x h2z
      simp [h1x, h1z, h2x, h2z] at hp
    simp only [PauliOp.weight_def] at hL1 hL2 ⊢
    calc (leftPart (F₁⁻¹ * F₂)).support.card
        ≤ ((leftPart F₁).support ∪ (leftPart F₂).support).card := Finset.card_le_card hsub
      _ ≤ (leftPart F₁).support.card + (leftPart F₂).support.card := Finset.card_union_le _ _
      _ ≤ 2 * t := by omega
  have hRdiff : (rightPart (F₁⁻¹ * F₂)).weight ≤ 2 * t := by
    have hsub :
        (rightPart (F₁⁻¹ * F₂)).support ⊆ (rightPart F₁).support ∪ (rightPart F₂).support := by
      intro q hq
      rw [PauliOp.mem_support_iff] at hq
      rw [Finset.mem_union, PauliOp.mem_support_iff, PauliOp.mem_support_iff]
      by_contra hnot; push Not at hnot
      rcases hnot with ⟨⟨h1x, h1z⟩, ⟨h2x, h2z⟩⟩
      simp only [xVec_rightPart, zVec_rightPart, Function.comp_apply] at h1x h1z h2x h2z
      simp [h1x, h1z, h2x, h2z] at hq
    simp only [PauliOp.weight_def] at hR1 hR2 ⊢
    calc (rightPart (F₁⁻¹ * F₂)).support.card
        ≤ ((rightPart F₁).support ∪ (rightPart F₂).support).card := Finset.card_le_card hsub
      _ ≤ (rightPart F₁).support.card + (rightPart F₂).support.card := Finset.card_union_le _ _
      _ ≤ 2 * t := by omega
  have hpart : min a b ≤ (leftPart (F₁⁻¹ * F₂)).weight ∨
      C.minDist ≤ (rightPart (F₁⁻¹ * F₂)).weight :=
    partition_distance_intermediateCode ha hb k C P hP hPsq hlog
  rcases hpart with hL | hR <;> omega

end IntermediateStabilizerCode

end Papers.arxiv_2601_10964
