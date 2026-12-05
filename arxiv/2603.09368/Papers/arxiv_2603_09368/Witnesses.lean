module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Wiesner, Anna Pappa, "Verified
   delegated quantum computation requires techniques beyond cut-and-choose", arXiv:2603.09368,
   https://arxiv.org/abs/2603.09368. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09368.GeneralTests
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Joint-Hypothesis Witnesses and Small-`N` Counterexamples

This module provides two classes of constructive witnesses for the formalization of
`arXiv:2603.09368` ("Verified delegated quantum computation requires techniques beyond
cut-and-choose" by Fabian Wiesner and Anna Pappa):

1. **Non-degenerate intended-domain joint-hypothesis witnesses**: concrete multi-qubit (`k = 2`),
   nontrivial-POVM, perfectly-correct (`ε_H = 0`) instances of Protocol 1 (`CutAndChooseProtocol`,
   `N = 1`) and Protocol 2 (`GeneralVDQCProtocol`, `N = 2`, 2-dimensional comb memory and
   2-dimensional client ancilla) jointly inhabiting every hypothesis of Theorems 1–4 and Lemma 1.
2. **Small-`N` counterexamples**: four explicit compiling disproofs (under standard Lean axioms)
   demonstrating that when the expected number of test rounds `N = ∑_{n=0}^∞ n Ω(n)` is strictly
   positive but small (`0 < N < 1/7`, `0 < N < 1/16`, `0 < N < 1/√7`, `0 < N < 1/4`), the
   always-abort protocol (`ε_H = 1`, `ε_D = 0` against all CPTP attacks) refutes the literal
   unrestricted bounds of Theorems 1–4 in `arXiv:2603.09368`, justifying the sharp lower-bound
   repairs (`1 ≤ N`, `1 ≤ N`, `2 / 3 ≤ N`, `1 / 2 ≤ N`).

## Main results

* `protocol1_joint_hypotheses_nonvacuous`: joint intended-domain non-vacuity witness for
  Protocol 1 (Theorems 1 and 2).
* `protocol2_joint_hypotheses_nonvacuous`: joint intended-domain non-vacuity witness for
  Protocol 2 (Lemma 1, Theorems 3 and 4).
* `standAlone_tradeoff_counterexample_small_N`: refutation of literal Theorem 1 at `N = 1 / 8`.
* `composable_tradeoff_counterexample_small_N`: refutation of literal Theorem 2 at `N = 1 / 20`.
* `general_standAlone_tradeoff_counterexample_small_N`: refutation of literal Theorem 3 at
  `N = 1 / 3`.
* `general_composable_tradeoff_counterexample_small_N`: refutation of literal Theorem 4 at
  `N = 1 / 5`.
-/

public section

namespace Papers.arxiv_2603_09368

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Private helper POVMs and round distributions -/

section Helpers

private theorem pureState_mul_self {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    pureState v * pureState v = pureState v := by
  have hinner : ∑ z : ι, star (v.ofLp z) * v.ofLp z = (1 : ℂ) := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hv] at h
    simpa [dotProduct] using h
  ext x y
  rw [Matrix.mul_apply]
  have hterm :
      ∑ z : ι, pureState v x z * pureState v z y =
        (v.ofLp x * star (v.ofLp y)) * ∑ z : ι, star (v.ofLp z) * v.ofLp z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [pureState_apply]
    ring
  rw [hterm, hinner, mul_one, pureState_apply]

private noncomputable def projectivePOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) : POVM Bool ι where
  effect b := if b then 1 - pureState v else pureState v
  posSemidef b := by
    cases b
    · simpa using posSemidef_pureState v
    · have hH : (1 - pureState v)ᴴ = 1 - pureState v := by
        rw [conjTranspose_sub, conjTranspose_one, (posSemidef_pureState v).isHermitian.eq]
      have hidem : (1 - pureState v)ᴴ * (1 - pureState v) = 1 - pureState v := by
        rw [hH, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
          pureState_mul_self v hv]
        abel
      change (1 - pureState v).PosSemidef
      rw [← hidem]
      exact posSemidef_conjTranspose_mul_self _
  sum_effect := by
    rw [Fintype.sum_bool]
    simp

private theorem projectivePOVM_densityProb_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    (projectivePOVM v hv).densityProb (pureState v) false = 1 := by
  simp only [POVM.densityProb, projectivePOVM, Bool.false_eq_true, ↓reduceIte,
    pureState_mul_self v hv, trace_pureState, hv]
  norm_num

private theorem projectivePOVM_nontrivial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) (hcard : 2 ≤ Fintype.card ι) :
    (projectivePOVM v hv).effect false ≠ 0 ∧ (projectivePOVM v hv).effect false ≠ 1 := by
  have htr : (pureState v).trace = 1 := by rw [trace_pureState, hv]; norm_num
  constructor
  · intro h0
    have h := congrArg Matrix.trace h0
    simp only [projectivePOVM, Bool.false_eq_true, ↓reduceIte, htr, Matrix.trace_zero] at h
    exact one_ne_zero h
  · intro h1
    have h := congrArg (fun M : Matrix ι ι ℂ => M.trace.re) h1
    simp only [projectivePOVM, Bool.false_eq_true, ↓reduceIte, htr, Complex.one_re,
      Matrix.trace_one, Complex.natCast_re] at h
    have hnat : (1 : ℕ) = Fintype.card ι := by exact_mod_cast h
    omega

private def alwaysAbortPOVM (ι : Type*) [Fintype ι] [DecidableEq ι] : POVM Bool ι where
  effect b := if b then 1 else 0
  posSemidef b := by cases b <;> simp [PosSemidef.zero, PosSemidef.one]
  sum_effect := by rw [Fintype.sum_bool]; simp

private theorem alwaysAbortPOVM_densityProb_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) :
    (alwaysAbortPOVM ι).densityProb ρ false = 0 := by
  simp [POVM.densityProb, alwaysAbortPOVM]

private def detDist (m : ℕ) (n : ℕ) : ℝ :=
  if n = m then 1 else 0

private theorem detDist_nonneg (m n : ℕ) : 0 ≤ detDist m n := by
  unfold detDist; split_ifs <;> norm_num

private theorem detDist_summable (m : ℕ) : Summable (detDist m) :=
  summable_of_ne_finset_zero (s := {m}) fun n hn => by
    have hne : n ≠ m := by simpa using hn
    simp [detDist, hne]

private theorem detDist_tsum (m : ℕ) : ∑' n : ℕ, detDist m n = 1 := by
  rw [tsum_eq_single m (fun n hn => by simp [detDist, hn])]
  simp [detDist]

private theorem detDist_expected_summable (m : ℕ) :
    Summable fun n : ℕ => (n : ℝ) * detDist m n :=
  summable_of_ne_finset_zero (s := {m}) fun n hn => by
    have hne : n ≠ m := by simpa using hn
    simp [detDist, hne]

private theorem detDist_expected_tsum (m : ℕ) :
    ∑' n : ℕ, (n : ℝ) * detDist m n = (m : ℝ) := by
  rw [tsum_eq_single m (fun n hn => by simp [detDist, hn])]
  simp [detDist]

private def twoPointDist (p : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 - p else if n = 1 then p else 0

private theorem twoPointDist_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    0 ≤ twoPointDist p n := by
  unfold twoPointDist
  split_ifs <;> linarith

private theorem twoPointDist_summable (p : ℝ) : Summable (twoPointDist p) :=
  summable_of_ne_finset_zero (s := {0, 1}) fun n hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [twoPointDist, hn.1, hn.2]

private theorem twoPointDist_tsum (p : ℝ) : ∑' n : ℕ, twoPointDist p n = 1 := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun n hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [twoPointDist, hn.1, hn.2]]
  simp [twoPointDist]

private theorem twoPointDist_expected_summable (p : ℝ) :
    Summable fun n : ℕ => (n : ℝ) * twoPointDist p n :=
  summable_of_ne_finset_zero (s := {0, 1}) fun n hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [twoPointDist, hn.1, hn.2]

private theorem twoPointDist_expected_tsum (p : ℝ) :
    ∑' n : ℕ, (n : ℝ) * twoPointDist p n = p := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun n hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [twoPointDist, hn.1, hn.2]]
  simp [twoPointDist]

private theorem isDensityMatrix_densityConj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (densityConj U.1 ρ) := by
  have h := (QuantumChannel.unitary U.1 U.2).apply_isDensityMatrix hρ
  rwa [QuantumChannel.unitary_apply, ← densityConj_apply] at h

private theorem traceDistance_idealMixture_zero_right {k : ℕ} {q : ℝ} (hq0 : 0 ≤ q)
    {ρ₁ : Matrix (QubitBasis k) (QubitBasis k) ℂ} (hρ₁ : IsDensityMatrix ρ₁)
    (ρ₂ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    traceDistance (idealMixture q ρ₁) (idealMixture 0 ρ₂) = q := by
  rw [traceDistance_idealMixture, Complex.ofReal_zero, zero_smul, sub_zero,
    abs_of_nonneg hq0]
  unfold traceDistance
  rw [sub_zero, Matrix.traceNorm_smul, traceNorm_of_isDensityMatrix hρ₁, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
  ring

private theorem bddAbove_fidelity_idealMixture {k : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ρ₁ ρ₂ : Matrix (QubitBasis k) (QubitBasis k) ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂) :
    BddAbove ((fun p : ℝ => fidelity (idealMixture q ρ₁) (idealMixture p ρ₂)) '' Set.Icc 0 1) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
  exact fidelity_le_one (isDensityMatrix_idealMixture hq0 hq1 hρ₁)
    (isDensityMatrix_idealMixture hp0 hp1 hρ₂)

private theorem bddBelow_traceDistance_idealMixture {k : ℕ} (q : ℝ)
    (ρ₁ ρ₂ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    BddBelow ((fun p : ℝ =>
      traceDistance (idealMixture q ρ₁) (idealMixture p ρ₂)) '' Set.Icc 0 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  exact traceDistance_nonneg _ _

end Helpers

/-! ### Non-degenerate joint-hypothesis witness for Protocol 1 (Theorems 1 & 2) -/

section Protocol1Witness

private noncomputable def nontrivialCutAndChooseProtocol : CutAndChooseProtocol where
  k := 2
  hk := by omega
  roundDist := detDist 1
  roundDist_nonneg := detDist_nonneg 1
  roundDist_summable := detDist_summable 1
  roundDist_tsum := detDist_tsum 1
  expectedRounds_summable := detDist_expected_summable 1
  trapUnitary _ _ := 1
  trapState _ _ := plusTensor 2
  trapState_norm _ _ := norm_plusTensor 2
  meas n := projectivePOVM (tensorPureState fun _ : Fin n => plusTensor 2)
    (by simp [norm_tensorPureState, norm_plusTensor])

private theorem nontrivialCutAndChoose_honestAccept :
    nontrivialCutAndChooseProtocol.overallAcceptProb
      (ServerAttack.honest nontrivialCutAndChooseProtocol.k) = 1 := by
  have hacc (n : ℕ) (ℓ : Fin (n + 1)) :
      nontrivialCutAndChooseProtocol.acceptProb
        (ServerAttack.honest nontrivialCutAndChooseProtocol.k) n ℓ = 1 := by
    have htest :
        nontrivialCutAndChooseProtocol.testOutput
            (ServerAttack.honest nontrivialCutAndChooseProtocol.k) n ℓ =
          pureState (tensorPureState fun _ : Fin n => plusTensor 2) := by
      change tensorMatrix (fun _ : Fin n =>
          (ServerAttack.honest 2 1).apply (pureState (plusTensor 2))) =
        pureState (tensorPureState fun _ : Fin n => plusTensor 2)
      simp_rw [ServerAttack.honest_one_plusTensor]
      exact tensorMatrix_pureState fun _ : Fin n => plusTensor 2
    change (nontrivialCutAndChooseProtocol.meas n).densityProb
        (nontrivialCutAndChooseProtocol.testOutput
          (ServerAttack.honest nontrivialCutAndChooseProtocol.k) n ℓ) false = 1
    rw [htest]
    exact projectivePOVM_densityProb_self (tensorPureState fun _ : Fin n => plusTensor 2)
      (by simp [norm_tensorPureState, norm_plusTensor])
  exact CutAndChooseProtocol.overallAcceptProb_eq_one_of_acceptProb_eq_one _ _ hacc

/-- **Joint intended-domain non-vacuity witness for Protocol 1 (Theorems 1 and 2)**:
there exists a 2-qubit (`k = 2`) `CutAndChooseProtocol` with expected test rounds `N = 1`,
genuinely nontrivial projective trap measurement (`μ(0) ≠ 0` and `μ(0) ≠ 1`), perfect honest
correctness (`ε_H = 0`), and security parameter `ε_D = 1` against all CPTP server attacks, jointly
inhabiting every hypothesis of Theorems 1 and 2. -/
theorem protocol1_joint_hypotheses_nonvacuous :
    ∃ π : CutAndChooseProtocol,
      2 ≤ π.k ∧ 1 ≤ π.expectedRounds ∧
        (π.meas 1).effect false ≠ 0 ∧ (π.meas 1).effect false ≠ 1 ∧
        π.IsStandAloneCorrect 0 ∧ π.IsStandAloneSecure 1 ∧
        π.IsComposableCorrect 0 ∧ π.IsComposableSecure 1 := by
  refine ⟨nontrivialCutAndChooseProtocol, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 1 ≤ ∑' n : ℕ, (n : ℝ) * detDist 1 n
    rw [detDist_expected_tsum 1]
    norm_num
  · have hcard : 2 ≤ Fintype.card (RegBasis 2 1) := by decide
    exact (projectivePOVM_nontrivial (tensorPureState fun _ : Fin 1 => plusTensor 2)
      (by simp [norm_tensorPureState, norm_plusTensor]) hcard).1
  · have hcard : 2 ≤ Fintype.card (RegBasis 2 1) := by decide
    exact (projectivePOVM_nontrivial (tensorPureState fun _ : Fin 1 => plusTensor 2)
      (by simp [norm_tensorPureState, norm_plusTensor]) hcard).2
  · intro ψ hψ U
    rw [nontrivialCutAndChooseProtocol.fidelity_honestOutputState hψ U,
      nontrivialCutAndChoose_honestAccept]
    norm_num
  · intro ψ hψ U A _
    have hAψ : IsDensityMatrix ((A U).apply ψ) := (A U).apply_isDensityMatrix hψ
    have hUψ : IsDensityMatrix (densityConj U.1 ψ) := isDensityMatrix_densityConj_unitary U hψ
    have hp := nontrivialCutAndChooseProtocol.overallAcceptProb_mem_Icc A
    have hle : fidelity (nontrivialCutAndChooseProtocol.outputState ψ U A)
        (idealMixture 0 (densityConj U.1 ψ)) ≤
        sSup ((fun p : ℝ => fidelity (nontrivialCutAndChooseProtocol.outputState ψ U A)
          (idealMixture p (densityConj U.1 ψ))) '' Set.Icc 0 1) :=
      le_csSup (bddAbove_fidelity_idealMixture hp.1 hp.2 hAψ hUψ)
        ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have h0 : 0 ≤ fidelity (nontrivialCutAndChooseProtocol.outputState ψ U A)
        (idealMixture 0 (densityConj U.1 ψ)) := fidelity_nonneg _ _
    linarith
  · intro ψ hψ U
    rw [nontrivialCutAndChooseProtocol.traceDistance_honestOutputState hψ U,
      nontrivialCutAndChoose_honestAccept]
    norm_num
  · intro ψ hψ U A _
    have hAψ : IsDensityMatrix ((A U).apply ψ) := (A U).apply_isDensityMatrix hψ
    have hp := nontrivialCutAndChooseProtocol.overallAcceptProb_mem_Icc A
    have hle : sInf ((fun p : ℝ =>
        traceDistance (nontrivialCutAndChooseProtocol.outputState ψ U A)
          (idealMixture p (densityConj U.1 ψ))) '' Set.Icc 0 1) ≤
        traceDistance (nontrivialCutAndChooseProtocol.outputState ψ U A)
          (idealMixture 0 (densityConj U.1 ψ)) :=
      csInf_le (bddBelow_traceDistance_idealMixture _ _ _) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have heq : traceDistance (nontrivialCutAndChooseProtocol.outputState ψ U A)
        (idealMixture 0 (densityConj U.1 ψ)) =
        nontrivialCutAndChooseProtocol.overallAcceptProb A :=
      traceDistance_idealMixture_zero_right hp.1 hAψ (densityConj U.1 ψ)
    linarith [hp.2]

end Protocol1Witness

/-! ### Non-degenerate joint-hypothesis witness for Protocol 2 (Lemma 1, Theorems 3 & 4) -/

section Protocol2Witness

/-- Isometry channel embedding `RegBasis 2 1` into `QubitBasis 2 × Fin 2` in memory state `0`. -/
private def embedMemMatrix : Matrix (QubitBasis 2 × Fin 2) (RegBasis 2 1) ℂ :=
  Matrix.of fun p f => if p.2 = 0 ∧ p.1 = f 0 then 1 else 0

private def embedMem : QuantumChannel (RegBasis 2 1) (QubitBasis 2 × Fin 2) where
  krausNum := 1
  kraus := fun _ => embedMemMatrix
  complete := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    ext f g
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [embedMemMatrix, conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (f 0)]
    · rw [Finset.sum_eq_single (0 : Fin 2)]
      · by_cases hfg : f = g
        · subst hfg; simp
        · have h0 : f 0 ≠ g 0 := fun h => hfg (funext fun i => by fin_cases i; exact h)
          simp [hfg, h0]
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      refine Finset.sum_eq_zero fun m _ => ?_
      have hne : x ≠ f 0 := hx
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Partial-trace Kraus operators discarding the 2-dimensional comb memory `Fin 2`. -/
private def traceMemMatrix (m : Fin 2) : Matrix (RegBasis 2 1) (QubitBasis 2 × Fin 2) ℂ :=
  Matrix.of fun f p => if p.2 = m ∧ p.1 = f 0 then 1 else 0

private def traceMem : QuantumChannel (QubitBasis 2 × Fin 2) (RegBasis 2 1) where
  krausNum := 2
  kraus := traceMemMatrix
  complete := by
    ext ⟨x₁, m₁⟩ ⟨x₂, m₂⟩
    rw [Matrix.sum_apply, Matrix.one_apply]
    have hterm (m : Fin 2) :
        ((traceMemMatrix m)ᴴ * traceMemMatrix m) (x₁, m₁) (x₂, m₂) =
          if m₁ = m ∧ m₂ = m ∧ x₁ = x₂ then 1 else 0 := by
      rw [Matrix.mul_apply]
      let f₁ : RegBasis 2 1 := fun _ => x₁
      rw [Finset.sum_eq_single f₁]
      · simp only [traceMemMatrix, conjTranspose_apply, Matrix.of_apply, f₁]
        by_cases h1 : m₁ = m <;> by_cases h2 : m₂ = m <;> by_cases hx : x₁ = x₂ <;>
          simp [h1, h2, hx, Ne.symm]
      · intro f _ hf
        have hne : x₁ ≠ f 0 := fun h => hf (funext fun i => by fin_cases i; exact h.symm)
        simp [traceMemMatrix, conjTranspose_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm]
    rw [Finset.sum_eq_single m₁]
    · by_cases hm : m₁ = m₂ <;> by_cases hx : x₁ = x₂ <;> simp [hm, hx, Ne.symm]
    · intro m _ hm
      have hne : m₁ ≠ m := hm.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem traceMem_zero_mul_embedMem : traceMemMatrix 0 * embedMemMatrix = 1 := by
  ext f g
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (f 0)]
  · rw [Finset.sum_eq_single (0 : Fin 2)]
    · by_cases hfg : f = g
      · subst hfg; simp [traceMemMatrix, embedMemMatrix]
      · have h0 : f 0 ≠ g 0 := fun h => hfg (funext fun i => by fin_cases i; exact h)
        simp [traceMemMatrix, embedMemMatrix, hfg, h0]
    · intro m _ hm; simp [traceMemMatrix, hm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    refine Finset.sum_eq_zero fun m _ => ?_
    simp [traceMemMatrix, hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem traceMem_one_mul_embedMem : traceMemMatrix 1 * embedMemMatrix = 0 := by
  ext f g
  rw [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
  fin_cases m <;> simp [traceMemMatrix, embedMemMatrix]

private theorem traceMem_embedMem_tensorId_apply (γ : Type*) [Fintype γ] [DecidableEq γ]
    (ρ : Matrix (RegBasis 2 1 × γ) (RegBasis 2 1 × γ) ℂ) :
    (traceMem.tensorId γ).apply ((embedMem.tensorId γ).apply ρ) = ρ := by
  have hemb : (embedMem.tensorId γ).apply ρ =
      (embedMemMatrix ⊗ₖ (1 : Matrix γ γ ℂ)) * ρ *
        (embedMemMatrix ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ := by
    change ∑ _ : Fin 1, (embedMemMatrix ⊗ₖ (1 : Matrix γ γ ℂ)) * ρ *
        (embedMemMatrix ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ = _
    simp
  have htr : (traceMem.tensorId γ).apply ((embedMem.tensorId γ).apply ρ) =
      ∑ m : Fin 2, (traceMemMatrix m ⊗ₖ (1 : Matrix γ γ ℂ)) *
        ((embedMemMatrix ⊗ₖ (1 : Matrix γ γ ℂ)) * ρ *
          (embedMemMatrix ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ) *
        (traceMemMatrix m ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ := by
    rw [hemb]
    rfl
  rw [htr, Fin.sum_univ_two]
  have hterm (m : Fin 2) :
      (traceMemMatrix m ⊗ₖ (1 : Matrix γ γ ℂ)) *
        ((embedMemMatrix ⊗ₖ (1 : Matrix γ γ ℂ)) * ρ *
          (embedMemMatrix ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ) *
        (traceMemMatrix m ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ =
      ((traceMemMatrix m * embedMemMatrix) ⊗ₖ (1 : Matrix γ γ ℂ)) * ρ *
        ((traceMemMatrix m * embedMemMatrix) ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ := by
    have hmul : (traceMemMatrix m ⊗ₖ (1 : Matrix γ γ ℂ)) *
        (embedMemMatrix ⊗ₖ (1 : Matrix γ γ ℂ)) =
        (traceMemMatrix m * embedMemMatrix) ⊗ₖ (1 : Matrix γ γ ℂ) := by
      rw [← mul_kronecker_mul, Matrix.mul_one]
    have hmulH : (embedMemMatrix ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ *
        (traceMemMatrix m ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ =
        ((traceMemMatrix m * embedMemMatrix) ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ := by
      rw [← conjTranspose_mul, hmul]
    calc
      (traceMemMatrix m ⊗ₖ (1 : Matrix γ γ ℂ)) *
          ((embedMemMatrix ⊗ₖ (1 : Matrix γ γ ℂ)) * ρ *
            (embedMemMatrix ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ) *
          (traceMemMatrix m ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ
          = ((traceMemMatrix m ⊗ₖ (1 : Matrix γ γ ℂ)) *
              (embedMemMatrix ⊗ₖ (1 : Matrix γ γ ℂ))) * ρ *
            ((embedMemMatrix ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ *
              (traceMemMatrix m ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hmul, hmulH]
  rw [hterm 0, hterm 1, traceMem_zero_mul_embedMem, traceMem_one_mul_embedMem,
    one_kronecker_one, zero_kronecker, conjTranspose_one, conjTranspose_zero]
  simp

private def tailComb :
    (n : ℕ) → QuantumComb (QubitBasis 2) n (QubitBasis 2 × Fin 2) (RegBasis 2 1)
  | 0 => QuantumComb.zero traceMem
  | n + 1 => QuantumComb.succ 2 (QuantumChannel.id (QubitBasis 2 × Fin 2)) (tailComb n)

private theorem tailComb_eval_id_tensorId_apply (γ : Type*) [Fintype γ] [DecidableEq γ] :
    ∀ (n : ℕ) (ρ : Matrix ((QubitBasis 2 × Fin 2) × γ) ((QubitBasis 2 × Fin 2) × γ) ℂ),
      (((tailComb n).eval fun _ => QuantumChannel.id (QubitBasis 2)).tensorId γ).apply ρ =
        (traceMem.tensorId γ).apply ρ
  | 0, ρ => rfl
  | n + 1, ρ => by
    simp only [tailComb, QuantumComb.eval]
    rw [QuantumChannel.tensorId_comp_apply, QuantumChannel.tensorId_comp_apply,
      QuantumChannel.tensorId_id_apply]
    have hhole :
        (((QuantumChannel.id (QubitBasis 2)).tensorId (Fin 2)).tensorId γ).apply ρ = ρ := by
      have hreidx := QuantumChannel.reindex_tensorId_tensorId_apply
        (QuantumChannel.id (QubitBasis 2)) ρ
      have hid := QuantumChannel.tensorId_id_apply (ι := QubitBasis 2) (Fin 2 × γ)
        (Matrix.reindex (Equiv.prodAssoc (QubitBasis 2) (Fin 2) γ)
          (Equiv.prodAssoc (QubitBasis 2) (Fin 2) γ) ρ)
      rw [hid] at hreidx
      exact (Equiv.apply_eq_iff_eq (Matrix.reindex (Equiv.prodAssoc (QubitBasis 2) (Fin 2) γ)
        (Equiv.prodAssoc (QubitBasis 2) (Fin 2) γ))).mp hreidx
    rw [hhole]
    exact tailComb_eval_id_tensorId_apply γ n ρ

private def nontrivialComb :
    (n : ℕ) → QuantumComb (QubitBasis 2) n (RegBasis 2 1) (RegBasis 2 1)
  | 0 => QuantumComb.zero (QuantumChannel.id (RegBasis 2 1))
  | n + 1 => QuantumComb.succ 2 embedMem (tailComb n)

private theorem nontrivialComb_eval_id_tensorId_apply (γ : Type*) [Fintype γ] [DecidableEq γ] :
    ∀ (n : ℕ) (ρ : Matrix (RegBasis 2 1 × γ) (RegBasis 2 1 × γ) ℂ),
      (((nontrivialComb n).eval fun _ => QuantumChannel.id (QubitBasis 2)).tensorId γ).apply ρ = ρ
  | 0, ρ => by
    simp only [nontrivialComb, QuantumComb.eval, QuantumChannel.tensorId_id_apply]
  | n + 1, ρ => by
    simp only [nontrivialComb, QuantumComb.eval]
    rw [QuantumChannel.tensorId_comp_apply, QuantumChannel.tensorId_comp_apply]
    have hhole :
        (((QuantumChannel.id (QubitBasis 2)).tensorId (Fin 2)).tensorId γ).apply
            ((embedMem.tensorId γ).apply ρ) =
          (embedMem.tensorId γ).apply ρ := by
      have hreidx := QuantumChannel.reindex_tensorId_tensorId_apply
        (QuantumChannel.id (QubitBasis 2)) ((embedMem.tensorId γ).apply ρ)
      have hid := QuantumChannel.tensorId_id_apply (ι := QubitBasis 2) (Fin 2 × γ)
        (Matrix.reindex (Equiv.prodAssoc (QubitBasis 2) (Fin 2) γ)
          (Equiv.prodAssoc (QubitBasis 2) (Fin 2) γ) ((embedMem.tensorId γ).apply ρ))
      rw [hid] at hreidx
      exact (Equiv.apply_eq_iff_eq (Matrix.reindex (Equiv.prodAssoc (QubitBasis 2) (Fin 2) γ)
        (Equiv.prodAssoc (QubitBasis 2) (Fin 2) γ))).mp hreidx
    rw [hhole, tailComb_eval_id_tensorId_apply, traceMem_embedMem_tensorId_apply]

/-- Nontrivial superposition test vector `|+⟩^{\otimes 2} ⊗ |+⟩` on `RegBasis 2 1 × Fin 2`. -/
private noncomputable def witnessTestVec : EuclideanSpace ℂ (RegBasis 2 1 × Fin 2) :=
  WithLp.toLp 2 fun p =>
    (plusTensor 2).ofLp (p.1 0) * ((Real.sqrt 2 : ℂ)⁻¹)

private theorem norm_witnessTestVec : ‖witnessTestVec‖ = 1 := by
  have hsq : ‖witnessTestVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hplus : ∑ f : RegBasis 2 1, ‖(plusTensor 2).ofLp (f 0)‖ ^ 2 = 1 := by
      let e : RegBasis 2 1 ≃ QubitBasis 2 :=
        { toFun := fun f => f 0
          invFun := fun x _ => x
          left_inv := fun f => funext fun i => by fin_cases i; rfl
          right_inv := fun _ => rfl }
      change ∑ f : RegBasis 2 1, ‖(plusTensor 2).ofLp (e f)‖ ^ 2 = 1
      rw [Equiv.sum_comp e (fun x => ‖(plusTensor 2).ofLp x‖ ^ 2)]
      have hn := norm_plusTensor 2
      rw [← EuclideanSpace.norm_sq_eq, hn]
      norm_num
    have hinv : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hterm (f : RegBasis 2 1) :
        ∑ _a : Fin 2, ‖(plusTensor 2).ofLp (f 0) * ((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 =
          ‖(plusTensor 2).ofLp (f 0)‖ ^ 2 := by
      simp only [norm_mul, mul_pow, hinv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    simp_rw [witnessTestVec, hterm]
    exact hplus
  nlinarith [norm_nonneg witnessTestVec]

private noncomputable def nontrivialGeneralVDQCProtocol : GeneralVDQCProtocol where
  k := 2
  hk := by omega
  roundDist := detDist 2
  roundDist_nonneg := detDist_nonneg 2
  roundDist_summable := detDist_summable 2
  roundDist_tsum := detDist_tsum 2
  expectedRounds_summable := detDist_expected_summable 2
  outputRoundDist n ℓ := if ℓ = ⟨0, Nat.succ_pos n⟩ then 1 else 0
  outputRoundDist_nonneg _ _ := by split_ifs <;> norm_num
  outputRoundDist_sum n := by
    rw [Finset.sum_ite_eq']
    simp
  numTestRegs _ _ := 1
  ancillaDim _ _ := 2
  comb n _ := nontrivialComb n
  testUnitary _ _ _ := 1
  testState _ _ := pureState witnessTestVec
  testState_isDensityMatrix _ _ := isDensityMatrix_pureState norm_witnessTestVec
  meas _ _ := projectivePOVM witnessTestVec norm_witnessTestVec

private theorem nontrivialGeneralVDQC_honestAccept :
    nontrivialGeneralVDQCProtocol.overallAcceptProb
      (ServerAttack.honest nontrivialGeneralVDQCProtocol.k) = 1 := by
  have hacc (n : ℕ) (ℓ : Fin (n + 1)) :
      nontrivialGeneralVDQCProtocol.acceptProb
        (ServerAttack.honest nontrivialGeneralVDQCProtocol.k) n ℓ = 1 := by
    have htest :
        nontrivialGeneralVDQCProtocol.testOutput
            (ServerAttack.honest nontrivialGeneralVDQCProtocol.k) n ℓ =
          pureState witnessTestVec := by
      change (((nontrivialComb n).eval fun _ => ServerAttack.honest 2 1).tensorId (Fin 2)).apply
          (pureState witnessTestVec) = pureState witnessTestVec
      simp_rw [ServerAttack.honest_one_eq_id]
      exact nontrivialComb_eval_id_tensorId_apply (Fin 2) n (pureState witnessTestVec)
    change (nontrivialGeneralVDQCProtocol.meas n ℓ).densityProb
        (nontrivialGeneralVDQCProtocol.testOutput
          (ServerAttack.honest nontrivialGeneralVDQCProtocol.k) n ℓ) false = 1
    rw [htest]
    exact projectivePOVM_densityProb_self witnessTestVec norm_witnessTestVec
  exact GeneralVDQCProtocol.overallAcceptProb_eq_one_of_acceptProb_eq_one _ _ hacc

/-- **Joint intended-domain non-vacuity witness for Protocol 2 (Lemma 1, Theorems 3 and 4)**:
there exists a 2-qubit (`k = 2`) `GeneralVDQCProtocol` with expected test rounds `N = 2` (so
`2 / 3 ≤ N` and `1 / 2 ≤ N`), 2-dimensional comb memory and 2-dimensional client ancilla,
non-uniform output-round distribution, genuinely nontrivial projective measurement (`μ(0) ≠ 0` and
`μ(0) ≠ 1`), perfect honest correctness (`ε_H = 0`), and security parameter `ε_D = 1` against all
CPTP server attacks, jointly inhabiting every hypothesis of Lemma 1 and Theorems 3 and 4. -/
theorem protocol2_joint_hypotheses_nonvacuous :
    ∃ π : GeneralVDQCProtocol,
      2 ≤ π.k ∧ 2 ≤ π.expectedRounds ∧ π.ancillaDim 2 ⟨0, by omega⟩ = 2 ∧
        (π.meas 2 ⟨0, by omega⟩).effect false ≠ 0 ∧ (π.meas 2 ⟨0, by omega⟩).effect false ≠ 1 ∧
        π.IsStandAloneCorrect 0 ∧ π.IsStandAloneSecure 1 ∧
        π.IsComposableCorrect 0 ∧ π.IsComposableSecure 1 := by
  refine ⟨nontrivialGeneralVDQCProtocol, le_rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 2 ≤ ∑' n : ℕ, (n : ℝ) * detDist 2 n
    rw [detDist_expected_tsum 2]
    norm_num
  · have hcard : 2 ≤ Fintype.card (RegBasis 2 1 × Fin 2) := by decide
    exact (projectivePOVM_nontrivial witnessTestVec norm_witnessTestVec hcard).1
  · have hcard : 2 ≤ Fintype.card (RegBasis 2 1 × Fin 2) := by decide
    exact (projectivePOVM_nontrivial witnessTestVec norm_witnessTestVec hcard).2
  · intro ψ hψ U
    rw [nontrivialGeneralVDQCProtocol.fidelity_honestOutputState hψ U,
      nontrivialGeneralVDQC_honestAccept]
    norm_num
  · intro ψ hψ U A _
    have hAψ : IsDensityMatrix ((A U).apply ψ) := (A U).apply_isDensityMatrix hψ
    have hUψ : IsDensityMatrix (densityConj U.1 ψ) := isDensityMatrix_densityConj_unitary U hψ
    have hp := nontrivialGeneralVDQCProtocol.overallAcceptProb_mem_Icc A
    have hle : fidelity (nontrivialGeneralVDQCProtocol.outputState ψ U A)
        (idealMixture 0 (densityConj U.1 ψ)) ≤
        sSup ((fun p : ℝ => fidelity (nontrivialGeneralVDQCProtocol.outputState ψ U A)
          (idealMixture p (densityConj U.1 ψ))) '' Set.Icc 0 1) :=
      le_csSup (bddAbove_fidelity_idealMixture hp.1 hp.2 hAψ hUψ)
        ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have h0 : 0 ≤ fidelity (nontrivialGeneralVDQCProtocol.outputState ψ U A)
        (idealMixture 0 (densityConj U.1 ψ)) := fidelity_nonneg _ _
    linarith
  · intro ψ hψ U
    rw [nontrivialGeneralVDQCProtocol.traceDistance_honestOutputState hψ U,
      nontrivialGeneralVDQC_honestAccept]
    norm_num
  · intro ψ hψ U A _
    have hAψ : IsDensityMatrix ((A U).apply ψ) := (A U).apply_isDensityMatrix hψ
    have hp := nontrivialGeneralVDQCProtocol.overallAcceptProb_mem_Icc A
    have hle : sInf ((fun p : ℝ =>
        traceDistance (nontrivialGeneralVDQCProtocol.outputState ψ U A)
          (idealMixture p (densityConj U.1 ψ))) '' Set.Icc 0 1) ≤
        traceDistance (nontrivialGeneralVDQCProtocol.outputState ψ U A)
          (idealMixture 0 (densityConj U.1 ψ)) :=
      csInf_le (bddBelow_traceDistance_idealMixture _ _ _) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have heq : traceDistance (nontrivialGeneralVDQCProtocol.outputState ψ U A)
        (idealMixture 0 (densityConj U.1 ψ)) =
        nontrivialGeneralVDQCProtocol.overallAcceptProb A :=
      traceDistance_idealMixture_zero_right hp.1 hAψ (densityConj U.1 ψ)
    linarith [hp.2]

end Protocol2Witness

/-! ### Small-`N` counterexamples to literal unrestricted Theorems 1–4 -/

section SmallNCounterexamples

private noncomputable def alwaysAbortCutAndChoose (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    CutAndChooseProtocol where
  k := 1
  hk := Nat.one_pos
  roundDist := twoPointDist p
  roundDist_nonneg := twoPointDist_nonneg hp0 hp1
  roundDist_summable := twoPointDist_summable p
  roundDist_tsum := twoPointDist_tsum p
  expectedRounds_summable := twoPointDist_expected_summable p
  trapUnitary _ _ := 1
  trapState _ _ := plusTensor 1
  trapState_norm _ _ := norm_plusTensor 1
  meas n := alwaysAbortPOVM (RegBasis 1 n)

private theorem alwaysAbortCutAndChoose_expectedRounds (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (alwaysAbortCutAndChoose p hp0 hp1).expectedRounds = p :=
  twoPointDist_expected_tsum p

private theorem alwaysAbortCutAndChoose_overallAcceptProb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : ServerAttack (alwaysAbortCutAndChoose p hp0 hp1).k) :
    (alwaysAbortCutAndChoose p hp0 hp1).overallAcceptProb A = 0 :=
  CutAndChooseProtocol.overallAcceptProb_eq_zero_of_acceptProb_eq_zero _ _ fun _ _ =>
    alwaysAbortPOVM_densityProb_false _

private theorem alwaysAbortCutAndChoose_standAloneCorrect (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (alwaysAbortCutAndChoose p hp0 hp1).IsStandAloneCorrect 1 := by
  intro ψ _ U
  linarith [fidelity_nonneg
    ((alwaysAbortCutAndChoose p hp0 hp1).honestOutputState ψ U)
    (embedAccept (densityConj U.1 ψ))]

private theorem alwaysAbortCutAndChoose_standAloneSecure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (alwaysAbortCutAndChoose p hp0 hp1).IsStandAloneSecure 0 := by
  intro ψ hψ U A _
  have hAψ : IsDensityMatrix ((A U).apply ψ) := (A U).apply_isDensityMatrix hψ
  have hUψ : IsDensityMatrix (densityConj U.1 ψ) := isDensityMatrix_densityConj_unitary U hψ
  have hout := (alwaysAbortCutAndChoose p hp0 hp1).outputState_eq_idealMixture_zero ψ U A
    (alwaysAbortCutAndChoose_overallAcceptProb p hp0 hp1 A)
  rw [hout]
  have hle : fidelity (idealMixture 0 ((A U).apply ψ)) (idealMixture 0 (densityConj U.1 ψ)) ≤
      sSup ((fun q : ℝ => fidelity (idealMixture 0 ((A U).apply ψ))
        (idealMixture q (densityConj U.1 ψ))) '' Set.Icc 0 1) :=
    le_csSup (bddAbove_fidelity_idealMixture le_rfl zero_le_one hAψ hUψ)
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hfid : fidelity (idealMixture 0 ((A U).apply ψ)) (idealMixture 0 (densityConj U.1 ψ)) = 1 :=
    by
    rw [fidelity_idealMixture le_rfl zero_le_one le_rfl zero_le_one hAψ.posSemidef hUψ.posSemidef]
    norm_num
  linarith

private theorem alwaysAbortCutAndChoose_composableCorrect (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (alwaysAbortCutAndChoose p hp0 hp1).IsComposableCorrect 1 := by
  intro ψ hψ U
  rw [(alwaysAbortCutAndChoose p hp0 hp1).traceDistance_honestOutputState hψ U,
    alwaysAbortCutAndChoose_overallAcceptProb p hp0 hp1
      (ServerAttack.honest (alwaysAbortCutAndChoose p hp0 hp1).k)]
  norm_num

private theorem alwaysAbortCutAndChoose_composableSecure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (alwaysAbortCutAndChoose p hp0 hp1).IsComposableSecure 0 := by
  intro ψ hψ U A _
  have hAψ : IsDensityMatrix ((A U).apply ψ) := (A U).apply_isDensityMatrix hψ
  have hout := (alwaysAbortCutAndChoose p hp0 hp1).outputState_eq_idealMixture_zero ψ U A
    (alwaysAbortCutAndChoose_overallAcceptProb p hp0 hp1 A)
  rw [hout]
  have hle : sInf ((fun q : ℝ => traceDistance (idealMixture 0 ((A U).apply ψ))
      (idealMixture q (densityConj U.1 ψ))) '' Set.Icc 0 1) ≤
      traceDistance (idealMixture 0 ((A U).apply ψ)) (idealMixture 0 (densityConj U.1 ψ)) :=
    csInf_le (bddBelow_traceDistance_idealMixture 0 _ _) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have htd : traceDistance (idealMixture 0 ((A U).apply ψ))
      (idealMixture 0 (densityConj U.1 ψ)) = 0 :=
    traceDistance_idealMixture_zero_right le_rfl hAψ (densityConj U.1 ψ)
  linarith

private noncomputable def alwaysAbortGeneralVDQC (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    GeneralVDQCProtocol where
  k := 1
  hk := Nat.one_pos
  roundDist := twoPointDist p
  roundDist_nonneg := twoPointDist_nonneg hp0 hp1
  roundDist_summable := twoPointDist_summable p
  roundDist_tsum := twoPointDist_tsum p
  expectedRounds_summable := twoPointDist_expected_summable p
  outputRoundDist n ℓ := if ℓ = ⟨0, Nat.succ_pos n⟩ then 1 else 0
  outputRoundDist_nonneg _ _ := by split_ifs <;> norm_num
  outputRoundDist_sum n := by
    rw [Finset.sum_ite_eq']
    simp
  numTestRegs _ _ := 1
  ancillaDim _ _ := 1
  comb n _ := match n with
    | 0 => QuantumComb.zero (QuantumChannel.id (RegBasis 1 1))
    | m + 1 =>
      let embed1 : QuantumChannel (RegBasis 1 1) (QubitBasis 1 × Fin 1) :=
        { krausNum := 1
          kraus := fun _ => Matrix.of fun pair f => if pair.1 = f 0 then 1 else 0
          complete := by
            simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
            ext f g
            rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
            simp only [conjTranspose_apply, Matrix.of_apply, Finset.univ_unique,
              Fin.default_eq_zero, Finset.sum_singleton]
            rw [Finset.sum_eq_single (f 0)]
            · by_cases hfg : f = g
              · subst hfg; simp
              · have h0 : f 0 ≠ g 0 := fun h => hfg (funext fun i => by fin_cases i; exact h)
                simp [hfg, h0]
            · intro x _ hx; simp [hx]
            · intro h; exact absurd (Finset.mem_univ _) h }
      let proj1 : QuantumChannel (QubitBasis 1 × Fin 1) (RegBasis 1 1) :=
        { krausNum := 1
          kraus := fun _ => Matrix.of fun f pair => if pair.1 = f 0 then 1 else 0
          complete := by
            simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
            ext ⟨x₁, m₁⟩ ⟨x₂, m₂⟩
            fin_cases m₁; fin_cases m₂
            rw [Matrix.mul_apply, Matrix.one_apply]
            let f₁ : RegBasis 1 1 := fun _ => x₁
            rw [Finset.sum_eq_single f₁]
            · by_cases hx : x₁ = x₂ <;> simp [conjTranspose_apply, f₁, hx, Ne.symm]
            · intro f _ hf
              have hne : x₁ ≠ f 0 := fun h => hf (funext fun i => by fin_cases i; exact h.symm)
              simp [conjTranspose_apply, hne]
            · intro h; exact absurd (Finset.mem_univ _) h }
      let rec tail1 : (r : ℕ) → QuantumComb (QubitBasis 1) r (QubitBasis 1 × Fin 1) (RegBasis 1 1)
        | 0 => QuantumComb.zero proj1
        | r + 1 => QuantumComb.succ 1 (QuantumChannel.id (QubitBasis 1 × Fin 1)) (tail1 r)
      QuantumComb.succ 1 embed1 (tail1 m)
  testUnitary _ _ _ := 1
  testState _ _ := pureState (ket ((fun _ => fun _ => false), (0 : Fin 1)))
  testState_isDensityMatrix _ _ := isDensityMatrix_pureState (norm_ket _)
  meas _ _ := alwaysAbortPOVM (RegBasis 1 1 × Fin 1)

private theorem alwaysAbortGeneralVDQC_expectedRounds (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (alwaysAbortGeneralVDQC p hp0 hp1).expectedRounds = p :=
  twoPointDist_expected_tsum p

private theorem alwaysAbortGeneralVDQC_overallAcceptProb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : ServerAttack (alwaysAbortGeneralVDQC p hp0 hp1).k) :
    (alwaysAbortGeneralVDQC p hp0 hp1).overallAcceptProb A = 0 :=
  GeneralVDQCProtocol.overallAcceptProb_eq_zero_of_acceptProb_eq_zero _ _ fun _ _ =>
    alwaysAbortPOVM_densityProb_false _

private theorem alwaysAbortGeneralVDQC_standAloneCorrect (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (alwaysAbortGeneralVDQC p hp0 hp1).IsStandAloneCorrect 1 := by
  intro ψ _ U
  linarith [fidelity_nonneg
    ((alwaysAbortGeneralVDQC p hp0 hp1).honestOutputState ψ U)
    (embedAccept (densityConj U.1 ψ))]

private theorem alwaysAbortGeneralVDQC_standAloneSecure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (alwaysAbortGeneralVDQC p hp0 hp1).IsStandAloneSecure 0 := by
  intro ψ hψ U A _
  have hAψ : IsDensityMatrix ((A U).apply ψ) := (A U).apply_isDensityMatrix hψ
  have hUψ : IsDensityMatrix (densityConj U.1 ψ) := isDensityMatrix_densityConj_unitary U hψ
  have hout := (alwaysAbortGeneralVDQC p hp0 hp1).outputState_eq_idealMixture_zero ψ U A
    (alwaysAbortGeneralVDQC_overallAcceptProb p hp0 hp1 A)
  rw [hout]
  have hle : fidelity (idealMixture 0 ((A U).apply ψ)) (idealMixture 0 (densityConj U.1 ψ)) ≤
      sSup ((fun q : ℝ => fidelity (idealMixture 0 ((A U).apply ψ))
        (idealMixture q (densityConj U.1 ψ))) '' Set.Icc 0 1) :=
    le_csSup (bddAbove_fidelity_idealMixture le_rfl zero_le_one hAψ hUψ)
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hfid : fidelity (idealMixture 0 ((A U).apply ψ)) (idealMixture 0 (densityConj U.1 ψ)) = 1 :=
    by
    rw [fidelity_idealMixture le_rfl zero_le_one le_rfl zero_le_one hAψ.posSemidef hUψ.posSemidef]
    norm_num
  linarith

private theorem alwaysAbortGeneralVDQC_composableCorrect (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (alwaysAbortGeneralVDQC p hp0 hp1).IsComposableCorrect 1 := by
  intro ψ hψ U
  rw [(alwaysAbortGeneralVDQC p hp0 hp1).traceDistance_honestOutputState hψ U,
    alwaysAbortGeneralVDQC_overallAcceptProb p hp0 hp1
      (ServerAttack.honest (alwaysAbortGeneralVDQC p hp0 hp1).k)]
  norm_num

private theorem alwaysAbortGeneralVDQC_composableSecure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (alwaysAbortGeneralVDQC p hp0 hp1).IsComposableSecure 0 := by
  intro ψ hψ U A _
  have hAψ : IsDensityMatrix ((A U).apply ψ) := (A U).apply_isDensityMatrix hψ
  have hout := (alwaysAbortGeneralVDQC p hp0 hp1).outputState_eq_idealMixture_zero ψ U A
    (alwaysAbortGeneralVDQC_overallAcceptProb p hp0 hp1 A)
  rw [hout]
  have hle : sInf ((fun q : ℝ => traceDistance (idealMixture 0 ((A U).apply ψ))
      (idealMixture q (densityConj U.1 ψ))) '' Set.Icc 0 1) ≤
      traceDistance (idealMixture 0 ((A U).apply ψ)) (idealMixture 0 (densityConj U.1 ψ)) :=
    csInf_le (bddBelow_traceDistance_idealMixture 0 _ _) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have htd : traceDistance (idealMixture 0 ((A U).apply ψ))
      (idealMixture 0 (densityConj U.1 ψ)) = 0 :=
    traceDistance_idealMixture_zero_right le_rfl hAψ (densityConj U.1 ψ)
  linarith

/-- **Counterexample to literal unrestricted Theorem 1** (`arXiv:2603.09368`, line 280): at `N =
1 / 8 > 0`, the always-abort Protocol 1 satisfies
`ε_H = 1` and `ε_D = 0` against all CPTP server attacks, strictly violating
`ε_H + ε_D ≥ 1 / (7 N) = 8 / 7`. -/
theorem standAlone_tradeoff_counterexample_small_N :
    ∃ π : CutAndChooseProtocol,
      0 < π.expectedRounds ∧
        π.IsStandAloneCorrect 1 ∧ π.IsStandAloneSecure 0 ∧
        (1 : ℝ) + 0 < 1 / (7 * π.expectedRounds) := by
  refine ⟨alwaysAbortCutAndChoose (1 / 8) (by norm_num) (by norm_num), ?_,
    alwaysAbortCutAndChoose_standAloneCorrect _ _ _,
    alwaysAbortCutAndChoose_standAloneSecure _ _ _, ?_⟩
  · rw [alwaysAbortCutAndChoose_expectedRounds]; norm_num
  · rw [alwaysAbortCutAndChoose_expectedRounds]; norm_num

/-- **Counterexample to literal unrestricted Theorem 2** (`arXiv:2603.09368`,
line 373): at `N = 1 / 20 > 0`, the always-abort Protocol 1 satisfies `ε_H = 1` and `ε_D = 0`
against all CPTP server attacks, strictly violating `ε_H + ε_D ≥ 1 / (4 √N) = √20 / 4 > 1`. -/
theorem composable_tradeoff_counterexample_small_N :
    ∃ π : CutAndChooseProtocol,
      0 < π.expectedRounds ∧
        π.IsComposableCorrect 1 ∧ π.IsComposableSecure 0 ∧
        (1 : ℝ) + 0 < 1 / (4 * Real.sqrt π.expectedRounds) := by
  refine ⟨alwaysAbortCutAndChoose (1 / 20) (by norm_num) (by norm_num), ?_,
    alwaysAbortCutAndChoose_composableCorrect _ _ _,
    alwaysAbortCutAndChoose_composableSecure _ _ _, ?_⟩
  · rw [alwaysAbortCutAndChoose_expectedRounds]; norm_num
  · rw [alwaysAbortCutAndChoose_expectedRounds]
    have hpos : 0 < 4 * Real.sqrt (1 / 20 : ℝ) := by positivity
    rw [add_zero, lt_div_iff₀ hpos, one_mul]
    have hsq : (4 * Real.sqrt (1 / 20 : ℝ)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 20)]
      norm_num
    nlinarith [hpos]

/-- **Counterexample to literal unrestricted Theorem 3** (`arXiv:2603.09368`, line 553): at `N =
1 / 3 > 0`, the always-abort Protocol 2 satisfies
`ε_H = 1` and `ε_D = 0` against all CPTP server attacks, strictly violating
`ε_H + ε_D ≥ 1 / (7 N²) = 9 / 7`. -/
theorem general_standAlone_tradeoff_counterexample_small_N :
    ∃ π : GeneralVDQCProtocol,
      0 < π.expectedRounds ∧
        π.IsStandAloneCorrect 1 ∧ π.IsStandAloneSecure 0 ∧
        (1 : ℝ) + 0 < 1 / (7 * π.expectedRounds ^ 2) := by
  refine ⟨alwaysAbortGeneralVDQC (1 / 3) (by norm_num) (by norm_num), ?_,
    alwaysAbortGeneralVDQC_standAloneCorrect _ _ _,
    alwaysAbortGeneralVDQC_standAloneSecure _ _ _, ?_⟩
  · rw [alwaysAbortGeneralVDQC_expectedRounds]; norm_num
  · rw [alwaysAbortGeneralVDQC_expectedRounds]; norm_num

/-- **Counterexample to literal unrestricted Theorem 4** (`arXiv:2603.09368`, Appendix A.3,
line 588): at `N = 1 / 5 > 0`, the always-abort Protocol 2 satisfies `ε_H = 1` and `ε_D = 0`
against all CPTP server attacks, strictly violating `ε_H + ε_D ≥ 1 / (4 N) = 5 / 4`. -/
theorem general_composable_tradeoff_counterexample_small_N :
    ∃ π : GeneralVDQCProtocol,
      0 < π.expectedRounds ∧
        π.IsComposableCorrect 1 ∧ π.IsComposableSecure 0 ∧
        (1 : ℝ) + 0 < 1 / (4 * π.expectedRounds) := by
  refine ⟨alwaysAbortGeneralVDQC (1 / 5) (by norm_num) (by norm_num), ?_,
    alwaysAbortGeneralVDQC_composableCorrect _ _ _,
    alwaysAbortGeneralVDQC_composableSecure _ _ _, ?_⟩
  · rw [alwaysAbortGeneralVDQC_expectedRounds]; norm_num
  · rw [alwaysAbortGeneralVDQC_expectedRounds]; norm_num

end SmallNCounterexamples

end Papers.arxiv_2603_09368
