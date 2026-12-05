module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bagherian, "Axiomatic Foundation of
   Quantum-Inspired Distance Metrics", arXiv:2603.00406 (v1), https://arxiv.org/abs/2603.00406.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2603_00406.MonotoneMetrics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Operational Interpretations of Quantum-Inspired Distances

Formalization of Maryam Bagherian's "Axiomatic Foundation of Quantum-Inspired Distance Metrics"
(`arXiv:2603.00406v1`, Subsection 4.4 and Subsection 4.7 qubit examples) under standard Lean
axioms:

1. **Optimal quantum state discrimination**: equal-prior binary POVM success probabilities
   `discrimSuccessProbMixed` and `discrimSuccessProb`, Helstrom optimality on general density
   matrices (`discrimSuccessProbMixed_le`, `exists_optimal_discrim_povm_mixed`,
   `isGreatest_discrimSuccessProbMixed`) and pure projective rays (`optDiscrimSuccessProb`,
   `state_discrimination`), together with the non-orthogonal qubit discrimination example
   (`qubitZeroRay`, `qubitAngleRay`, `fubiniStudyDist_qubitZeroRay_qubitAngleRay`,
   `optDiscrimSuccessProb_qubitZeroRay_qubitAngleRay`,
   `optDiscrimSuccessProb_qubitZeroRay_pi_div_six`).
2. **Quantum metrology and parameter estimation**: pure-state quantum Fisher information
   `quantumFisherInfo`, orthogonality of the real inner product along unit curves, exact
   second-order overlap limits (`tendsto_squared_overlap_quantumFisherInfo` and
   `tendsto_unsquared_overlap_half_quantumFisherInfo`), first-order Peano expansion `o(h²)` for
   differentiable unit-state families (`buresDistPure_sq_sub_isLittleO`), third-order `O(h³)`
   Bures–Fisher expansion for `C³` unit-state families (`quantum_metrology`,
   `quantum_metrology_unitCurveRay`, `quantum_metrology_pureStateMat`), and the qubit parameter
   estimation example (`qubitMetrologyVec`, `qubitMetrologyRay`) together with the counterexample
   for the unsquared-overlap formula.
3. **Fidelity and quantum channel discrimination**: canonical maximally entangled vector
   `maxEntangledVec`, normalized Choi state `choiState`, density-matrix and Bures–fidelity
   identities (`isDensityMatrix_choiState`, `fidelity_choiState_eq_one_sub_half_buresDist_sq`),
   and optimal pure-input fidelity lower bounds via computational-basis pinching and compactness
   (`channel_discrimination_fidelity`, `channel_discrimination_fidelity_proj`).

## Main declarations

- `Papers.arxiv-2603.00406.discrimSuccessProbMixed`, `discrimSuccessProb`, `optDiscrimSuccessProb`,
  `state_discrimination`, `qubitZeroRay`, `qubitAngleRay`,
  `optDiscrimSuccessProb_qubitZeroRay_pi_div_six`.
- `Papers.arxiv-2603.00406.quantumFisherInfo`, `tendsto_squared_overlap_quantumFisherInfo`,
  `tendsto_unsquared_overlap_half_quantumFisherInfo`, `buresDistPure_sq_sub_isLittleO`,
  `quantum_metrology`, `qubitMetrologyVec`, `qubitMetrologyRay`,
  `quantumFisherInfo_qubitMetrologyVec`, `qubitMetrologyVec_not_isBigO_literal_unsquared`.
- `Papers.arxiv-2603.00406.maxEntangledVec`, `choiState`, `isDensityMatrix_choiState`,
  `fidelity_choiState_eq_one_sub_half_buresDist_sq`, `channel_discrimination_fidelity`,
  `channel_discrimination_fidelity_proj`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.00406v1`), Subsection 4.4
(lines 1783–1875), Remark on trace distance and the Helstrom bound (lines 458–469), Illustrative
Example on quantum state discrimination (lines 551–573), and Subsection 4.7 Examples on
distinguishing non-orthogonal qubit states (lines 2134–2149) and parameter estimation in a qubit
(lines 2194–2209).

## Formalization notes

In Subsection 4.4 (`main.tex`, lines 1829, 1837, and 1841), the inline limit formula for pure-state
quantum Fisher information omits the exponent `2` on the overlap modulus
`|\langle \psi_\theta | \psi_{\theta + d\theta}\rangle|^2` (and line 1841 writes an extra square
root inside `d_B^2 = 2(1 - |\langle \psi_\theta | \psi_{\theta + d\theta}\rangle|)`). For any
differentiable unit-norm family,
`4 \lim_{h \to 0} (1 - |\langle \psi_\theta | \psi_{\theta + h}\rangle|) / h^2` equals
`(1 / 2) F_Q(\theta)` rather than `F_Q(\theta)`; on the paper's own qubit family
`\cos(\theta/2)|0\rangle + \sin(\theta/2)|1\rangle` (`main.tex`, lines 2198–2206, where the paper
records `F_Q(\theta) = 1` and `d_B^2 \approx (1/4) d\theta^2`), the unsquared limit evaluates to
`1 / 2 \ne 1` (`tendsto_unsquared_overlap_qubitMetrologyVec`) and the expansion with `1 / 2` in
place of `1` fails (`qubitMetrologyVec_not_isBigO_literal_unsquared`). In addition, a first-order
differentiable curve guarantees the `o(h^2)` Peano remainder (`buresDistPure_sq_sub_isLittleO`),
while `C^3` regularity (`ContDiff ℝ 3 ψ`) yields the `O(h^3)` remainder (`quantum_metrology`).
-/

public section

noncomputable section

open Asymptotics Filter Matrix Metric Set Topology
open scoped ComplexOrder ContDiff InnerProductSpace Kronecker MatrixOrder

namespace Papers.arxiv_2603_00406

/-! ### 1. Optimal Quantum State Discrimination and Non-Orthogonal Qubit Example -/

section StateDiscrimination

/-- Equal-prior two-state discrimination success probability
`(1 / 2) (p_ρ(true) + p_σ(false))` for a binary POVM `M : POVM ι Bool` on matrices `ρ, σ`. -/
def discrimSuccessProbMixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM ι Bool) (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (1 / 2 : ℝ) * (bornProb M ρ true + bornProb M σ false)

/-- Definitional unfolding of `discrimSuccessProbMixed`. -/
theorem discrimSuccessProbMixed_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM ι Bool) (ρ σ : Matrix ι ι ℂ) :
    discrimSuccessProbMixed M ρ σ =
      (1 / 2 : ℝ) * (bornProb M ρ true + bornProb M σ false) := by
  unfold discrimSuccessProbMixed; rfl

/-- Equal-prior pure-state discrimination success probability
`(1 / 2) (p_ψ(true) + p_φ(false))` for a binary POVM `M : POVM (Fin (n + 1)) Bool` on rays `p, q`.
-/
def discrimSuccessProb {n : ℕ}
    (M : POVM (Fin (n + 1)) Bool) (p q : TauCeti.ComplexProjectiveSpace n) : ℝ :=
  (1 / 2 : ℝ) * (bornProbPure M p true + bornProbPure M q false)

/-- Definitional unfolding of `discrimSuccessProb`. -/
theorem discrimSuccessProb_def {n : ℕ}
    (M : POVM (Fin (n + 1)) Bool) (p q : TauCeti.ComplexProjectiveSpace n) :
    discrimSuccessProb M p q =
      (1 / 2 : ℝ) * (bornProbPure M p true + bornProbPure M q false) := by
  unfold discrimSuccessProb; rfl

/-- Pure-state discrimination success probability agrees with `discrimSuccessProbMixed` on
`pureDensityMatrix p` and `pureDensityMatrix q`. -/
@[simp, grind =]
theorem discrimSuccessProb_eq_mixed {n : ℕ}
    (M : POVM (Fin (n + 1)) Bool) (p q : TauCeti.ComplexProjectiveSpace n) :
    discrimSuccessProb M p q =
      discrimSuccessProbMixed M (pureDensityMatrix p) (pureDensityMatrix q) := by
  rw [discrimSuccessProb_def, discrimSuccessProbMixed_def, bornProbPure_def, bornProbPure_def]

/-- Helstrom upper bound on mixed-state binary discrimination: for any binary `M : POVM ι Bool` and
density matrices `ρ, σ`, `discrimSuccessProbMixed M ρ σ ≤ (1 / 2) (1 + D_tr(ρ, σ))`. -/
theorem discrimSuccessProbMixed_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM ι Bool) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    discrimSuccessProbMixed M ρ σ ≤ (1 / 2 : ℝ) * (1 + traceDist ρ σ) := by
  have hsumρ := sum_bornProb_eq_one M hρ.trace
  have hsumσ := sum_bornProb_eq_one M hσ.trace
  have htv := half_sum_abs_bornProb_sub_le_traceDist M hρ.isHermitian hσ.isHermitian
  rw [Fintype.sum_bool] at hsumρ hsumσ htv
  rw [discrimSuccessProbMixed_def]
  linarith [le_abs_self (bornProb M ρ true - bornProb M σ true),
    neg_le_abs (bornProb M ρ false - bornProb M σ false)]

private lemma posEigenProj_re_trace_mul_eq_half_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℂ} (hD : D.IsHermitian) (htr0 : D.trace = 0) :
    let U : Matrix ι ι ℂ := (hD.eigenvectorUnitary : Matrix ι ι ℂ)
    let P : Matrix ι ι ℂ :=
      U * Matrix.diagonal (fun i ↦ if 0 ≤ hD.eigenvalues i then (1 : ℂ) else 0) * Uᴴ
    P.PosSemidef ∧ (1 - P).PosSemidef ∧ RCLike.re (P * D).trace = (1 / 2 : ℝ) * D.traceNorm := by
  set U : Matrix ι ι ℂ := (hD.eigenvectorUnitary : Matrix ι ι ℂ)
  set d : ι → ℂ := fun i ↦ if 0 ≤ hD.eigenvalues i then (1 : ℂ) else 0
  set P : Matrix ι ι ℂ := U * Matrix.diagonal d * Uᴴ
  have hUU1 : U * Uᴴ = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hD.eigenvectorUnitary.2
  have hUU2 : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hD.eigenvectorUnitary.2
  have hP_pos : P.PosSemidef :=
    (Matrix.PosSemidef.diagonal fun i ↦ by dsimp [d]; split_ifs <;> simp).mul_mul_conjTranspose_same
      U
  have h1P_pos : (1 - P).PosSemidef := by
    have hdiag : (1 : Matrix ι ι ℂ) - Matrix.diagonal d =
        Matrix.diagonal (fun i ↦ if 0 ≤ hD.eigenvalues i then (0 : ℂ) else 1) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, d]
      split_ifs <;> simp
    have hrew : 1 - P =
        U * Matrix.diagonal (fun i ↦ if 0 ≤ hD.eigenvalues i then (0 : ℂ) else 1) * Uᴴ := by
      calc 1 - P = U * 1 * Uᴴ - U * Matrix.diagonal d * Uᴴ := by rw [Matrix.mul_one, hUU1]
        _ = U * (1 - Matrix.diagonal d) * Uᴴ := by rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = _ := by rw [hdiag]
    rw [hrew]
    exact (Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> simp).mul_mul_conjTranspose_same U
  have hspec : D = U * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hD.spectral_theorem
  have hPD : P * D = U * Matrix.diagonal (fun i ↦ d i * (hD.eigenvalues i : ℂ)) * Uᴴ := by
    calc (U * Matrix.diagonal d * Uᴴ) * D
        = (U * Matrix.diagonal d * Uᴴ) *
            (U * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues) * Uᴴ) := by conv_lhs => rw [hspec]
      _ = U * (Matrix.diagonal d * (Uᴴ * U) *
            Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; rfl
  have htrPD : RCLike.re (P * D).trace =
      ∑ i : ι, if 0 ≤ hD.eigenvalues i then hD.eigenvalues i else 0 := by
    rw [hPD, Matrix.trace_mul_cycle, hUU2, Matrix.one_mul, Matrix.trace_diagonal, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [d]; split_ifs <;> simp
  have hsum0 : ∑ i : ι, hD.eigenvalues i = 0 := by
    have he := congrArg RCLike.re hD.trace_eq_sum_eigenvalues
    rw [htr0, map_zero, map_sum] at he
    simpa only [RCLike.ofReal_re] using he.symm
  have h2sum : 2 * (∑ i : ι, if 0 ≤ hD.eigenvalues i then hD.eigenvalues i else 0) =
      D.traceNorm := by
    rw [hD.traceNorm_eq_sum_abs_eigenvalues, Finset.mul_sum]
    calc ∑ i : ι, 2 * (if 0 ≤ hD.eigenvalues i then hD.eigenvalues i else 0)
        = ∑ i : ι, (|hD.eigenvalues i| + hD.eigenvalues i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            split_ifs with h
            · rw [abs_of_nonneg h]; ring
            · rw [abs_of_neg (lt_of_not_ge h)]; ring
      _ = ∑ i : ι, |hD.eigenvalues i| + ∑ i : ι, hD.eigenvalues i := Finset.sum_add_distrib
      _ = ∑ i : ι, |hD.eigenvalues i| := by rw [hsum0, add_zero]
  exact ⟨hP_pos, h1P_pos, by linarith⟩

/-- Existence of an optimal binary POVM achieving the Helstrom bound `(1 / 2) (1 + D_tr(ρ, σ))`
for arbitrary density matrices `ρ, σ`. -/
theorem exists_optimal_discrim_povm_mixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    ∃ M : POVM ι Bool, discrimSuccessProbMixed M ρ σ = (1 / 2 : ℝ) * (1 + traceDist ρ σ) := by
  have hD : (ρ - σ).IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  have htr0 : (ρ - σ).trace = 0 := by simp [Matrix.trace_sub, hρ.trace, hσ.trace]
  obtain ⟨hP_pos, h1P_pos, htrPD⟩ := posEigenProj_re_trace_mul_eq_half_traceNorm hD htr0
  set P : Matrix ι ι ℂ := (hD.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun i ↦ if 0 ≤ hD.eigenvalues i then (1 : ℂ) else 0) *
    (hD.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ
  let M : POVM ι Bool :=
    { effect b := if b then P else 1 - P
      posSemidef b := by cases b; exacts [h1P_pos, hP_pos]
      sum_eq_one := by simp }
  refine ⟨M, ?_⟩
  rw [discrimSuccessProbMixed_def, bornProb_def, bornProb_def]
  dsimp only [M]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, map_sub, hσ.re_trace,
    show RCLike.re (P * ρ).trace + (1 - RCLike.re (P * σ).trace) =
      1 + (RCLike.re (P * ρ).trace - RCLike.re (P * σ).trace) by ring,
    ← map_sub, ← Matrix.trace_sub, ← Matrix.mul_sub, htrPD, traceDist_def]

/-- Helstrom theorem for mixed states: `(1 / 2) (1 + D_tr(ρ, σ))` is the greatest binary POVM
equal-prior discrimination success probability between density matrices `ρ` and `σ`. -/
theorem isGreatest_discrimSuccessProbMixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    IsGreatest (Set.range fun M : POVM ι Bool ↦ discrimSuccessProbMixed M ρ σ)
      ((1 / 2 : ℝ) * (1 + traceDist ρ σ)) :=
  ⟨exists_optimal_discrim_povm_mixed hρ hσ, by
    rintro _ ⟨M, rfl⟩; exact discrimSuccessProbMixed_le M hρ hσ⟩

/-- Optimal equal-prior pure-state discrimination success probability
`P_opt(p, q) = sup_M discrimSuccessProb M p q` over all two-outcome POVMs. -/
def optDiscrimSuccessProb {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) : ℝ :=
  sSup (Set.range fun M : POVM (Fin (n + 1)) Bool ↦ discrimSuccessProb M p q)

/-- Definitional unfolding of `optDiscrimSuccessProb`. -/
theorem optDiscrimSuccessProb_def {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    optDiscrimSuccessProb p q =
      sSup (Set.range fun M : POVM (Fin (n + 1)) Bool ↦ discrimSuccessProb M p q) := by
  unfold optDiscrimSuccessProb; rfl

/-- Pure-state Helstrom upper bound: every binary POVM `M` satisfies
`discrimSuccessProb M p q ≤ (1 / 2) (1 + √(1 - F(p, q)))`. -/
theorem discrimSuccessProb_le {n : ℕ}
    (M : POVM (Fin (n + 1)) Bool) (p q : TauCeti.ComplexProjectiveSpace n) :
    discrimSuccessProb M p q ≤
      (1 / 2 : ℝ) * (1 + Real.sqrt (1 - projectiveTransitionProb p q)) := by
  rw [discrimSuccessProb_eq_mixed]
  refine (discrimSuccessProbMixed_le M (isDensityMatrix_pureDensityMatrix p)
    (isDensityMatrix_pureDensityMatrix q)).trans_eq ?_
  rw [traceDist_pureDensityMatrix, TauCeti.ComplexProjectiveSpace.chordalDist_def,
    projectiveTransitionProb_def]

/-- Exact equal-prior success probability attained by `helstromPOVM p q`. -/
theorem discrimSuccessProb_helstromPOVM {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    discrimSuccessProb (helstromPOVM p q) p q =
      (1 / 2 : ℝ) * (1 + Real.sqrt (1 - projectiveTransitionProb p q)) := by
  have hD := (isHermitian_pureDensityMatrix p).sub (isHermitian_pureDensityMatrix q)
  have htr0 : (pureDensityMatrix p - pureDensityMatrix q).trace = 0 := by
    simp [Matrix.trace_sub, trace_pureDensityMatrix]
  obtain ⟨_, _, htrPD⟩ := posEigenProj_re_trace_mul_eq_half_traceNorm hD htr0
  have hqsum := sum_bornProbPure_eq_one (helstromPOVM p q) q
  rw [Fintype.sum_bool] at hqsum
  have hdiff : bornProbPure (helstromPOVM p q) p true -
      bornProbPure (helstromPOVM p q) q true =
      (1 / 2 : ℝ) * (pureDensityMatrix p - pureDensityMatrix q).traceNorm := by
    rw [bornProbPure_def, bornProbPure_def, bornProb_def, bornProb_def, helstromPOVM_def]
    dsimp only
    simp only [↓reduceIte, ← map_sub, ← Matrix.trace_sub, ← Matrix.mul_sub, helstromProj_def]
    exact htrPD
  have htd : (1 / 2 : ℝ) * (pureDensityMatrix p - pureDensityMatrix q).traceNorm =
      Real.sqrt (1 - projectiveTransitionProb p q) := by
    have h1 := traceDist_pureDensityMatrix p q
    rwa [traceDist_def, TauCeti.ComplexProjectiveSpace.chordalDist_def,
      ← projectiveTransitionProb_def] at h1
  rw [discrimSuccessProb_def]
  linarith

/-- Nonemptiness of the range of pure-state binary POVM success probabilities. -/
theorem range_discrimSuccessProb_nonempty {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    (Set.range fun M : POVM (Fin (n + 1)) Bool ↦ discrimSuccessProb M p q).Nonempty :=
  ⟨_, ⟨helstromPOVM p q, rfl⟩⟩

/-- Boundedness above of the range of pure-state binary POVM success probabilities. -/
theorem bddAbove_range_discrimSuccessProb {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    BddAbove (Set.range fun M : POVM (Fin (n + 1)) Bool ↦ discrimSuccessProb M p q) :=
  ⟨(1 / 2 : ℝ) * (1 + Real.sqrt (1 - projectiveTransitionProb p q)), by
    rintro _ ⟨M, rfl⟩; exact discrimSuccessProb_le M p q⟩

/-- **Optimal pure-state quantum discrimination**: for equal-prior pure projective rays `p, q`,
`optDiscrimSuccessProb p q` is the greatest binary-POVM success probability (attained by
`helstromPOVM p q`), equals `(1 / 2) (1 + √(1 - F(p, q))) = (1 / 2) (1 + sin d_FS(p, q))`, and
recovers the Fubini–Study distance as `d_FS(p, q) = arcsin(2 P_opt(p, q) - 1)`. -/
theorem state_discrimination {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    IsGreatest (Set.range fun M : POVM (Fin (n + 1)) Bool ↦ discrimSuccessProb M p q)
        (optDiscrimSuccessProb p q) ∧
      optDiscrimSuccessProb p q =
        (1 / 2 : ℝ) * (1 + Real.sqrt (1 - projectiveTransitionProb p q)) ∧
      optDiscrimSuccessProb p q =
        (1 / 2 : ℝ) * (1 + Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q)) ∧
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q =
        Real.arcsin (2 * optDiscrimSuccessProb p q - 1) := by
  have hgt : IsGreatest (Set.range fun M : POVM (Fin (n + 1)) Bool ↦ discrimSuccessProb M p q)
      ((1 / 2 : ℝ) * (1 + Real.sqrt (1 - projectiveTransitionProb p q))) :=
    ⟨⟨helstromPOVM p q, discrimSuccessProb_helstromPOVM p q⟩, by
      rintro _ ⟨M, rfl⟩; exact discrimSuccessProb_le M p q⟩
  have hopt : optDiscrimSuccessProb p q =
      (1 / 2 : ℝ) * (1 + Real.sqrt (1 - projectiveTransitionProb p q)) := by
    rw [optDiscrimSuccessProb_def, hgt.csSup_eq]
  have hsin : optDiscrimSuccessProb p q =
      (1 / 2 : ℝ) * (1 + Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q)) := by
    rw [hopt, projectiveTransitionProb_def, ← TauCeti.ComplexProjectiveSpace.chordalDist_def,
      TauCeti.ComplexProjectiveSpace.sin_fubiniStudyDist]
  have harcsin : TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q =
      Real.arcsin (2 * optDiscrimSuccessProb p q - 1) := by
    rw [show 2 * optDiscrimSuccessProb p q - 1 =
      Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) by linarith [hsin],
      Real.arcsin_sin]
    · linarith [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q, Real.pi_pos]
    · exact TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two p q
  exact ⟨hopt ▸ hgt, hopt, hsin, harcsin⟩

/-- Computational-basis qubit vector `|0⟩` in `EuclideanSpace ℂ (Fin 2)`. -/
def qubitZeroVec : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

/-- Definitional unfolding of `qubitZeroVec`. -/
theorem qubitZeroVec_def : qubitZeroVec = EuclideanSpace.single 0 1 := by unfold qubitZeroVec; rfl

/-- Unit norm of `qubitZeroVec`. -/
@[simp]
theorem norm_qubitZeroVec : ‖qubitZeroVec‖ = 1 := by simp [qubitZeroVec_def]

/-- Planar qubit superposition vector `cos θ |0⟩ + sin θ |1⟩` in `EuclideanSpace ℂ (Fin 2)`. -/
def qubitAngleVec (θ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  (Real.cos θ : ℂ) • EuclideanSpace.single 0 1 + (Real.sin θ : ℂ) • EuclideanSpace.single 1 1

/-- Definitional unfolding of `qubitAngleVec`. -/
theorem qubitAngleVec_def (θ : ℝ) :
    qubitAngleVec θ = (Real.cos θ : ℂ) • EuclideanSpace.single 0 1 +
      (Real.sin θ : ℂ) • EuclideanSpace.single 1 1 := by unfold qubitAngleVec; rfl

/-- Unit norm of `qubitAngleVec θ` for every real angle `θ`. -/
@[simp]
theorem norm_qubitAngleVec (θ : ℝ) : ‖qubitAngleVec θ‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, qubitAngleVec_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
    Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one, one_ne_zero, mul_zero, add_zero, zero_ne_one,
    zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp

/-- Projective ray `[|0⟩]` in `ComplexProjectiveSpace 1`. -/
def qubitZeroRay : TauCeti.ComplexProjectiveSpace 1 :=
  TauCeti.ComplexProjectiveSpace.mk 1 ⟨qubitZeroVec, mem_sphere_zero_iff_norm.mpr norm_qubitZeroVec⟩

/-- Definitional unfolding of `qubitZeroRay`. -/
theorem qubitZeroRay_def :
    qubitZeroRay = TauCeti.ComplexProjectiveSpace.mk 1
      ⟨qubitZeroVec, mem_sphere_zero_iff_norm.mpr norm_qubitZeroVec⟩ := by
  unfold qubitZeroRay; rfl

/-- Projective ray `[cos θ |0⟩ + sin θ |1⟩]` in `ComplexProjectiveSpace 1`. -/
def qubitAngleRay (θ : ℝ) : TauCeti.ComplexProjectiveSpace 1 :=
  TauCeti.ComplexProjectiveSpace.mk 1
    ⟨qubitAngleVec θ, mem_sphere_zero_iff_norm.mpr (norm_qubitAngleVec θ)⟩

/-- Definitional unfolding of `qubitAngleRay`. -/
theorem qubitAngleRay_def (θ : ℝ) :
    qubitAngleRay θ = TauCeti.ComplexProjectiveSpace.mk 1
      ⟨qubitAngleVec θ, mem_sphere_zero_iff_norm.mpr (norm_qubitAngleVec θ)⟩ := by
  unfold qubitAngleRay; rfl

/-- Overlap modulus `innerNorm qubitZeroRay (qubitAngleRay θ) = |cos θ|`. -/
theorem innerNorm_qubitZeroRay_qubitAngleRay (θ : ℝ) :
    TauCeti.ComplexProjectiveSpace.innerNorm qubitZeroRay (qubitAngleRay θ) = |Real.cos θ| := by
  rw [qubitZeroRay_def, qubitAngleRay_def, TauCeti.ComplexProjectiveSpace.innerNorm_mk]
  have hin : ⟪qubitZeroVec, qubitAngleVec θ⟫_ℂ = (Real.cos θ : ℂ) := by
    rw [qubitZeroVec_def, qubitAngleVec_def, EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single]
  rw [hin, Complex.norm_real, Real.norm_eq_abs]

/-- Exact Fubini–Study distance `d_FS([|0⟩], [cos θ |0⟩ + sin θ |1⟩]) = θ` for `θ ∈ [0, π / 2]`. -/
theorem fubiniStudyDist_qubitZeroRay_qubitAngleRay {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist qubitZeroRay (qubitAngleRay θ) = θ := by
  have hcos0 : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  rw [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_def, innerNorm_qubitZeroRay_qubitAngleRay,
    abs_of_nonneg hcos0]
  exact Real.arccos_cos hθ.1 (hθ.2.trans (half_le_self Real.pi_pos.le))

/-- Optimal discrimination success probability `(1 / 2) (1 + sin θ)` between `qubitZeroRay` and
`qubitAngleRay θ` for `θ ∈ [0, π / 2]` (hence in particular on `(0, π / 2)`). -/
theorem optDiscrimSuccessProb_qubitZeroRay_qubitAngleRay {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    optDiscrimSuccessProb qubitZeroRay (qubitAngleRay θ) = (1 / 2 : ℝ) * (1 + Real.sin θ) := by
  rw [(state_discrimination qubitZeroRay (qubitAngleRay θ)).2.2.1,
    fubiniStudyDist_qubitZeroRay_qubitAngleRay hθ]

/-- Numerical specialization at `θ = π / 6`: optimal state-discrimination success probability
between `|0⟩` and `cos(π / 6)|0⟩ + sin(π / 6)|1⟩` equals `3 / 4`. -/
theorem optDiscrimSuccessProb_qubitZeroRay_pi_div_six :
    optDiscrimSuccessProb qubitZeroRay (qubitAngleRay (Real.pi / 6)) = 3 / 4 := by
  have hmem : Real.pi / 6 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [optDiscrimSuccessProb_qubitZeroRay_qubitAngleRay hmem, Real.sin_pi_div_six]
  norm_num

end StateDiscrimination

/-! ### 2. Quantum Metrology, Qubit Parameter Estimation, and Overlap-Formula Counterexample -/

section QuantumMetrology

/-- Pure-state quantum Fisher information `F_Q(θ) = 4 (‖∂_θ ψ(θ)‖² - |⟨ψ(θ) | ∂_θ ψ(θ)⟩|²)`
of a state-vector curve `ψ : ℝ → EuclideanSpace ℂ ι` at parameter `θ`. -/
def quantumFisherInfo {ι : Type*} [Fintype ι]
    (ψ : ℝ → EuclideanSpace ℂ ι) (θ : ℝ) : ℝ :=
  4 * (‖deriv ψ θ‖ ^ 2 - ‖⟪ψ θ, deriv ψ θ⟫_ℂ‖ ^ 2)

/-- Definitional unfolding of `quantumFisherInfo`. -/
theorem quantumFisherInfo_def {ι : Type*} [Fintype ι]
    (ψ : ℝ → EuclideanSpace ℂ ι) (θ : ℝ) :
    quantumFisherInfo ψ θ = 4 * (‖deriv ψ θ‖ ^ 2 - ‖⟪ψ θ, deriv ψ θ⟫_ℂ‖ ^ 2) := by
  unfold quantumFisherInfo; rfl

/-- For a state curve `ψ` with derivative `ψ'` at `θ`, `quantumFisherInfo ψ θ` equals four times
`fubiniStudyTensor (ψ θ) ψ'`. -/
theorem hasDerivAt_quantumFisherInfo_eq {ι : Type*} [Fintype ι]
    {ψ : ℝ → EuclideanSpace ℂ ι} {ψ' : EuclideanSpace ℂ ι} {θ : ℝ}
    (hderiv : HasDerivAt ψ ψ' θ) :
    quantumFisherInfo ψ θ = 4 * fubiniStudyTensor (ψ θ) ψ' := by
  rw [quantumFisherInfo_def, fubiniStudyTensor_def, hderiv.deriv]

/-- For a state curve `ψ` differentiable at `θ`, `quantumFisherInfo ψ θ` equals four times
`fubiniStudyTensor (ψ θ) (deriv ψ θ)`. -/
theorem quantumFisherInfo_eq_four_mul_fubiniStudyTensor {ι : Type*} [Fintype ι]
    {ψ : ℝ → EuclideanSpace ℂ ι} {θ : ℝ} (hdiff : DifferentiableAt ℝ ψ θ) :
    quantumFisherInfo ψ θ = 4 * fubiniStudyTensor (ψ θ) (deriv ψ θ) :=
  hasDerivAt_quantumFisherInfo_eq hdiff.hasDerivAt

/-- Nonnegativity of pure-state quantum Fisher information at any differentiable unit-norm point.
-/
theorem quantumFisherInfo_nonneg {ι : Type*} [Fintype ι]
    {ψ : ℝ → EuclideanSpace ℂ ι} {θ : ℝ} (hψ : ‖ψ θ‖ = 1) (hdiff : DifferentiableAt ℝ ψ θ) :
    0 ≤ quantumFisherInfo ψ θ := by
  rw [quantumFisherInfo_eq_four_mul_fubiniStudyTensor hdiff]
  exact mul_nonneg (by norm_num) (fubiniStudyTensor_nonneg hψ (deriv ψ θ))

/-- Projective ray curve `τ ↦ [ψ(τ)]` associated with a unit-norm state-vector family. -/
def unitCurveRay {n : ℕ} (ψ : ℝ → EuclideanSpace ℂ (Fin (n + 1))) (hunit : ∀ τ, ‖ψ τ‖ = 1)
    (τ : ℝ) : TauCeti.ComplexProjectiveSpace n :=
  TauCeti.ComplexProjectiveSpace.mk n ⟨ψ τ, mem_sphere_zero_iff_norm.mpr (hunit τ)⟩

/-- Definitional unfolding of `unitCurveRay`. -/
theorem unitCurveRay_def {n : ℕ} (ψ : ℝ → EuclideanSpace ℂ (Fin (n + 1)))
    (hunit : ∀ τ, ‖ψ τ‖ = 1) (τ : ℝ) :
    unitCurveRay ψ hunit τ =
      TauCeti.ComplexProjectiveSpace.mk n ⟨ψ τ, mem_sphere_zero_iff_norm.mpr (hunit τ)⟩ := by
  unfold unitCurveRay; rfl

/-- Agreement between `unitCurveRay` and `ComplexProjectiveSpace.ofNeZero` on a unit curve. -/
theorem unitCurveRay_eq_ofNeZero {n : ℕ} (ψ : ℝ → EuclideanSpace ℂ (Fin (n + 1)))
    (hunit : ∀ τ, ‖ψ τ‖ = 1) (τ : ℝ) (hne : ψ τ ≠ 0) :
    unitCurveRay ψ hunit τ = TauCeti.ComplexProjectiveSpace.ofNeZero (ψ τ) hne := by
  rw [unitCurveRay_def, TauCeti.ComplexProjectiveSpace.ofNeZero_def]
  congr 1; ext1; simp [NormedSpace.normalize, hunit τ]

/-- Differentiating `‖ψ τ‖² = 1` forces `Re ⟨ψ θ, ψ'⟩ = 0` along any differentiable unit curve. -/
theorem re_inner_unit_hasDerivAt_eq_zero {ι : Type*} [Fintype ι]
    {ψ : ℝ → EuclideanSpace ℂ ι} {ψ' : EuclideanSpace ℂ ι} {θ : ℝ}
    (hunit : ∀ τ, ‖ψ τ‖ = 1) (hderiv : HasDerivAt ψ ψ' θ) :
    RCLike.re ⟪ψ θ, ψ'⟫_ℂ = 0 := by
  have hconst : (fun τ : ℝ ↦ ⟪ψ τ, ψ τ⟫_ℂ) = fun _ ↦ (1 : ℂ) := by
    ext τ; rw [inner_self_eq_norm_sq_to_K, hunit τ]; norm_num
  have hd1 := hderiv.inner ℂ hderiv
  rw [hconst] at hd1
  have hre := congrArg RCLike.re (hd1.unique (hasDerivAt_const θ (1 : ℂ)))
  rw [map_add, map_zero, ← inner_conj_symm ψ' (ψ θ), RCLike.conj_re] at hre
  linarith

private lemma sq_norm_complex_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma unit_one_sub_sq_inner_eq {ι : Type*} [Fintype ι]
    {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {h : ℝ} (hh : h ≠ 0) :
    (1 - ‖⟪u, v⟫_ℂ‖ ^ 2) / h ^ 2 =
      ‖h⁻¹ • (v - u)‖ ^ 2 - (h ^ 2 / 4) * ‖h⁻¹ • (v - u)‖ ^ 4 -
        (⟪u, h⁻¹ • (v - u)⟫_ℂ).im ^ 2 := by
  have hsub_sq : ‖v - u‖ ^ 2 = 2 - 2 * (⟪u, v⟫_ℂ).re := by
    have h1 := norm_sub_sq (𝕜 := ℂ) v u
    rw [hv, hu, ← inner_conj_symm v u, RCLike.conj_re, RCLike.re_to_complex] at h1
    linarith
  have hre : (⟪u, v⟫_ℂ).re = 1 - (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by linarith
  have him : (⟪u, v⟫_ℂ).im = h * (⟪u, h⁻¹ • (v - u)⟫_ℂ).im := by
    have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
    have hdiff : (⟪u, v - u⟫_ℂ).im = (⟪u, v⟫_ℂ).im := by
      rw [inner_sub_right, huu, Complex.sub_im, Complex.one_im, sub_zero]
    rw [← hdiff, ← Complex.coe_smul, inner_smul_right,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    field_simp [hh]
  have hq : ‖v - u‖ ^ 2 = h ^ 2 * ‖h⁻¹ • (v - u)‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]; field_simp [hh]
  rw [sq_norm_complex_eq_re_sq_add_im_sq, hre, him, hq]
  field_simp [hh]; ring

/-- **Exact second-order squared-overlap limit**: for any unit-norm state curve `ψ` differentiable
at `θ` with derivative `ψ'`, `4 (1 - |⟨ψ_θ | ψ_{θ + h}⟩|²) / h²` converges to
`4 (‖ψ'‖² - |⟨ψ_θ | ψ'⟩|²) = F_Q(θ)` as `h → 0` (`h ≠ 0`). -/
theorem tendsto_squared_overlap_hasDerivAt {ι : Type*} [Fintype ι]
    {ψ : ℝ → EuclideanSpace ℂ ι} {ψ' : EuclideanSpace ℂ ι} {θ : ℝ}
    (hunit : ∀ τ, ‖ψ τ‖ = 1) (hderiv : HasDerivAt ψ ψ' θ) :
    Tendsto (fun h : ℝ ↦ 4 * (1 - ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖ ^ 2) / h ^ 2) (𝓝[≠] 0)
      (𝓝 (4 * (‖ψ'‖ ^ 2 - ‖⟪ψ θ, ψ'⟫_ℂ‖ ^ 2))) := by
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (ψ (θ + h) - ψ θ)) (𝓝[≠] 0) (𝓝 ψ') :=
    hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hnorm2 : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (ψ (θ + h) - ψ θ)‖ ^ 2) (𝓝[≠] 0) (𝓝 (‖ψ'‖ ^ 2)) :=
    (continuous_norm.tendsto ψ').comp hslope |>.pow 2
  have hnorm4 : Tendsto (fun h : ℝ ↦ (h ^ 2 / 4) * ‖h⁻¹ • (ψ (θ + h) - ψ θ)‖ ^ 4)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((hid.pow 2).div_const 4).mul ((continuous_norm.tendsto ψ').comp hslope |>.pow 4)
  have him_cont : Continuous (fun w : EuclideanSpace ℂ ι ↦ (⟪ψ θ, w⟫_ℂ).im) :=
    Complex.continuous_im.comp (continuous_const.inner continuous_id)
  have him2 : Tendsto (fun h : ℝ ↦ (⟪ψ θ, h⁻¹ • (ψ (θ + h) - ψ θ)⟫_ℂ).im ^ 2)
      (𝓝[≠] 0) (𝓝 ((⟪ψ θ, ψ'⟫_ℂ).im ^ 2)) := (him_cont.tendsto ψ' |>.comp hslope).pow 2
  have him_eq : (⟪ψ θ, ψ'⟫_ℂ).im ^ 2 = ‖⟪ψ θ, ψ'⟫_ℂ‖ ^ 2 := by
    rw [sq_norm_complex_eq_re_sq_add_im_sq,
      show (⟪ψ θ, ψ'⟫_ℂ).re = 0 from re_inner_unit_hasDerivAt_eq_zero hunit hderiv]; ring
  have hbase : Tendsto
      (fun h : ℝ ↦ 4 * (‖h⁻¹ • (ψ (θ + h) - ψ θ)‖ ^ 2 -
        (h ^ 2 / 4) * ‖h⁻¹ • (ψ (θ + h) - ψ θ)‖ ^ 4 -
        (⟪ψ θ, h⁻¹ • (ψ (θ + h) - ψ θ)⟫_ℂ).im ^ 2))
      (𝓝[≠] 0) (𝓝 (4 * (‖ψ'‖ ^ 2 - ‖⟪ψ θ, ψ'⟫_ℂ‖ ^ 2))) := by
    simpa [him_eq] using tendsto_const_nhds.mul ((hnorm2.sub hnorm4).sub him2)
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [← unit_one_sub_sq_inner_eq (hunit θ) (hunit (θ + h)) hh]; ring

/-- Squared-overlap limit in terms of `quantumFisherInfo ψ θ` when `DifferentiableAt ℝ ψ θ`. -/
theorem tendsto_squared_overlap_quantumFisherInfo {ι : Type*} [Fintype ι]
    {ψ : ℝ → EuclideanSpace ℂ ι} {θ : ℝ}
    (hunit : ∀ τ, ‖ψ τ‖ = 1) (hdiff : DifferentiableAt ℝ ψ θ) :
    Tendsto (fun h : ℝ ↦ 4 * (1 - ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖ ^ 2) / h ^ 2) (𝓝[≠] 0)
      (𝓝 (quantumFisherInfo ψ θ)) := by
  rw [quantumFisherInfo_def]
  exact tendsto_squared_overlap_hasDerivAt hunit hdiff.hasDerivAt

/-- **Unsquared-overlap limit**: for any unit-norm state curve `ψ` differentiable at `θ`, the
unsquared expression `4 (1 - |⟨ψ_θ | ψ_{θ + h}⟩|) / h²` converges to `(1 / 2) F_Q(θ)`. -/
theorem tendsto_unsquared_overlap_half_quantumFisherInfo {ι : Type*} [Fintype ι]
    {ψ : ℝ → EuclideanSpace ℂ ι} {θ : ℝ}
    (hunit : ∀ τ, ‖ψ τ‖ = 1) (hdiff : DifferentiableAt ℝ ψ θ) :
    Tendsto (fun h : ℝ ↦ 4 * (1 - ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖) / h ^ 2) (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) * quantumFisherInfo ψ θ)) := by
  have hsq := tendsto_squared_overlap_quantumFisherInfo hunit hdiff
  have hadd : ContinuousAt (fun h : ℝ ↦ θ + h) 0 := continuousAt_const.add continuousAt_id
  have hψ_at : ContinuousAt (fun h : ℝ ↦ ψ (θ + h)) 0 :=
    ContinuousAt.comp (g := ψ) (f := fun h ↦ θ + h) (by simpa using hdiff.continuousAt) hadd
  have hψ_tend : Tendsto (fun h : ℝ ↦ ψ (θ + h)) (𝓝[≠] 0) (𝓝 (ψ θ)) := by
    simpa using hψ_at.tendsto.mono_left nhdsWithin_le_nhds
  have hover_cont : Continuous (fun w : EuclideanSpace ℂ ι ↦ 1 + ‖⟪ψ θ, w⟫_ℂ‖) :=
    continuous_const.add (continuous_norm.comp (continuous_const.inner continuous_id))
  have hself : 1 + ‖⟪ψ θ, ψ θ⟫_ℂ‖ = 2 := by rw [inner_self_eq_norm_sq_to_K, hunit θ]; norm_num
  have hdenom : Tendsto (fun h : ℝ ↦ (1 + ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖)⁻¹) (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
    have ht := (hover_cont.tendsto (ψ θ)).comp hψ_tend
    rw [Function.comp_def, hself] at ht
    simpa [one_div] using ht.inv₀ (by norm_num)
  refine (hdenom.mul hsq).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  have hpos : 1 + ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖ ≠ 0 := by linarith [norm_nonneg ⟪ψ θ, ψ (θ + h)⟫_ℂ]
  field_simp [hpos]; ring

/-- **First-order differentiable Bures–Fisher Peano expansion**: for any unit-norm state curve `ψ`
differentiable at `θ`, `d_B([ψ_θ], [ψ_{θ + h}])² = (1 / 4) F_Q(θ) h² + o(h²)` as `h → 0`. -/
theorem buresDistPure_sq_sub_isLittleO {n : ℕ}
    {ψ : ℝ → EuclideanSpace ℂ (Fin (n + 1))} {θ : ℝ}
    (hunit : ∀ τ, ‖ψ τ‖ = 1) (hdiff : DifferentiableAt ℝ ψ θ) :
    (fun h : ℝ ↦
      buresDistPure (unitCurveRay ψ hunit θ) (unitCurveRay ψ hunit (θ + h)) ^ 2 -
        (1 / 4 : ℝ) * quantumFisherInfo ψ θ * h ^ 2) =o[𝓝 0] (fun h ↦ h ^ 2) := by
  rw [Asymptotics.isLittleO_iff_tendsto'
    (Filter.Eventually.of_forall fun h hh ↦ by simp [sq_eq_zero_iff.mp hh])]
  have htend_ne : Tendsto (fun h : ℝ ↦
      (buresDistPure (unitCurveRay ψ hunit θ) (unitCurveRay ψ hunit (θ + h)) ^ 2 -
        (1 / 4 : ℝ) * quantumFisherInfo ψ θ * h ^ 2) / h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have huns := tendsto_unsquared_overlap_half_quantumFisherInfo hunit hdiff
    have hhalf : Tendsto (fun h : ℝ ↦
        (1 / 2 : ℝ) * (4 * (1 - ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖) / h ^ 2) -
          (1 / 4 : ℝ) * quantumFisherInfo ψ θ) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * quantumFisherInfo ψ θ) -
          (1 / 4 : ℝ) * quantumFisherInfo ψ θ = 0 := by ring
      have hsub := (tendsto_const_nhds (x := (1 / 2 : ℝ)).mul huns).sub
        (tendsto_const_nhds (x := (1 / 4 : ℝ) * quantumFisherInfo ψ θ))
      rw [h0] at hsub
      exact hsub
    refine hhalf.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hcs : ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖ ≤ 1 :=
      (norm_inner_le_norm (ψ θ) (ψ (θ + h))).trans_eq (by rw [hunit θ, hunit (θ + h), one_mul])
    rw [buresDistPure_def, unitCurveRay_def, unitCurveRay_def,
      TauCeti.ComplexProjectiveSpace.innerNorm_mk, Real.sq_sqrt (by linarith)]
    field_simp [hh]; ring
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hev := (Metric.tendsto_nhds.mp htend_ne) δ hδ
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  filter_upwards [hU] with h hhU
  by_cases hh : h = 0
  · subst hh; simpa using hδ
  · exact hsub ⟨hhU, hh⟩

private lemma second_order_isBigO_of_contDiff_three {g : ℝ → ℝ} {L : ℝ}
    (hg : ContDiff ℝ 3 g) (hg0 : g 0 = 1)
    (hlim : Tendsto (fun h : ℝ ↦ (1 - g h) / h ^ 2) (𝓝[≠] 0) (𝓝 L)) :
    (fun h : ℝ ↦ 1 - g h - L * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 3) := by
  set c₁ : ℝ := iteratedDeriv 1 g 0
  set c₂ : ℝ := (1 / 2 : ℝ) * iteratedDeriv 2 g 0
  set c₃ : ℝ := (1 / 6 : ℝ) * iteratedDeriv 3 g 0
  have ht1_tay : Tendsto (fun h : ℝ ↦ (g h - (1 + c₁ * h)) / h) (𝓝[≠] 0) (𝓝 0) := by
    have ht := (Real.taylor_tendsto (n := 1) convex_univ (mem_univ (0 : ℝ))
      (hg.of_le (by norm_num)).contDiffOn).mono_left
      (nhdsWithin_mono 0 (subset_univ ({0}ᶜ : Set ℝ)))
    refine ht.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
    rw [taylorWithinEval_succ, taylor_within_zero_eval, hg0]
    simp only [sub_zero, smul_eq_mul, Nat.factorial, Nat.cast_one, iteratedDerivWithin_univ,
      pow_one]
    dsimp [c₁]; norm_num; ring
  have ht1_lim : Tendsto (fun h : ℝ ↦ (1 - g h) / h) (𝓝[≠] 0) (𝓝 0) := by
    have hm := (tendsto_id.mono_left nhdsWithin_le_nhds).mul hlim
    rw [zero_mul] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [id_eq]; field_simp [hh]
  have hc1_zero : c₁ = 0 := by
    have hconst : Tendsto (fun _ : ℝ ↦ -c₁) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hsum := ht1_tay.add ht1_lim
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0); field_simp [hh]; ring
    linarith [tendsto_nhds_unique hconst tendsto_const_nhds]
  have ht2_tay : Tendsto (fun h : ℝ ↦ (g h - (1 + c₂ * h ^ 2)) / h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have ht := (Real.taylor_tendsto (n := 2) convex_univ (mem_univ (0 : ℝ))
      (hg.of_le (by norm_num)).contDiffOn).mono_left
      (nhdsWithin_mono 0 (subset_univ ({0}ᶜ : Set ℝ)))
    refine ht.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
    have heval2 : taylorWithinEval g 2 univ 0 h = 1 + c₁ * h + c₂ * h ^ 2 := by
      rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, hg0]
      simp only [sub_zero, smul_eq_mul, Nat.factorial, Nat.cast_one, iteratedDerivWithin_univ]
      dsimp [c₁, c₂]; norm_num; ring
    rw [heval2, hc1_zero]; ring
  have hc2_eq : c₂ = -L := by
    have hconst : Tendsto (fun _ : ℝ ↦ -c₂) (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
      have hsum := ht2_tay.add hlim
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0); field_simp [hh]; ring
    linarith [tendsto_nhds_unique hconst tendsto_const_nhds]
  have htay3 : (fun h : ℝ ↦ g h - taylorWithinEval g 3 univ 0 h) =O[𝓝 0] (fun h ↦ h ^ 3) := by
    simpa only [sub_zero] using (taylor_isLittleO_univ (x₀ := 0) (n := 3) hg).isBigO
  have hc3_O : (fun h : ℝ ↦ c₃ * h ^ 3) =O[𝓝 0] (fun h ↦ h ^ 3) :=
    (isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left c₃
  refine (htay3.add hc3_O).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards with h
  have heval : taylorWithinEval g 3 univ 0 h = 1 + c₁ * h + c₂ * h ^ 2 + c₃ * h ^ 3 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval, hg0]
    simp only [sub_zero, smul_eq_mul, Nat.factorial, Nat.cast_one, iteratedDerivWithin_univ]
    dsimp [c₁, c₂, c₃]; norm_num; ring
  rw [heval, hc1_zero, hc2_eq]; ring

/-- **Matrix-level pure-state quantum metrology (`O(h³)`)**: for any `C³` unit-norm state curve
`ψ : ℝ → EuclideanSpace ℂ ι`, `d_B(|ψ_θ⟩⟨ψ_θ|, |ψ_{θ + h}⟩⟨ψ_{θ + h}|)² = (1 / 4) F_Q(θ) h² + O(h³)`
as `h → 0`. -/
theorem quantum_metrology_pureStateMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : ℝ → EuclideanSpace ℂ ι} (hdiff : ContDiff ℝ 3 ψ) (hunit : ∀ τ, ‖ψ τ‖ = 1) (θ : ℝ) :
    (fun h : ℝ ↦
      buresDist (pureStateMat (ψ θ)) (pureStateMat (ψ (θ + h))) ^ 2 -
        (1 / 4 : ℝ) * quantumFisherInfo ψ θ * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 3) := by
  set s : ℝ → ℝ := fun h ↦ ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖
  set g : ℝ → ℝ := fun h ↦ s h ^ 2
  set L : ℝ := (1 / 4 : ℝ) * quantumFisherInfo ψ θ
  have hz : ContDiff ℝ 3 (fun h : ℝ ↦ ⟪ψ θ, ψ (θ + h)⟫_ℂ) :=
    contDiff_const.inner ℂ (hdiff.comp (contDiff_const.add contDiff_id))
  have hg_eq : g = fun h : ℝ ↦
      (Complex.reCLM ⟪ψ θ, ψ (θ + h)⟫_ℂ) ^ 2 + (Complex.imCLM ⟪ψ θ, ψ (θ + h)⟫_ℂ) ^ 2 := by
    ext h; exact sq_norm_complex_eq_re_sq_add_im_sq _
  have hg : ContDiff ℝ 3 g := by
    rw [hg_eq]
    exact ((Complex.reCLM.contDiff.comp hz).pow 2).add ((Complex.imCLM.contDiff.comp hz).pow 2)
  have hg0 : g 0 = 1 := by
    dsimp [g, s]; rw [add_zero, inner_self_eq_norm_sq_to_K, hunit θ]; norm_num
  have hlim : Tendsto (fun h : ℝ ↦ (1 - g h) / h ^ 2) (𝓝[≠] 0) (𝓝 L) := by
    have h4 := tendsto_squared_overlap_quantumFisherInfo hunit
      ((hdiff.differentiable (by norm_num)).differentiableAt (x := θ))
    refine (tendsto_const_nhds (x := (1 / 4 : ℝ)).mul h4).congr' ?_
    filter_upwards with h; dsimp [g, s]; ring
  have hg_bigO := second_order_isBigO_of_contDiff_three hg hg0 hlim
  have hid_O : (fun h : ℝ ↦ h) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    rw [mem_ball, Real.dist_eq, sub_zero] at hh; simp [Real.norm_eq_abs, hh.le]
  have h1mg_h2 : (fun h : ℝ ↦ 1 - g h) =O[𝓝 0] (fun h ↦ h ^ 2) := by
    have h3_to_2 : (fun h : ℝ ↦ h ^ 3) =O[𝓝 0] (fun h ↦ h ^ 2) :=
      (hid_O.mul (isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0))).congr'
        (Filter.Eventually.of_forall fun h ↦ by ring)
        (Filter.Eventually.of_forall fun h ↦ one_mul _)
    have hL2 : (fun h : ℝ ↦ L * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 2) :=
      (isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).const_mul_left L
    refine ((hg_bigO.trans h3_to_2).add hL2).congr' ?_ EventuallyEq.rfl
    filter_upwards with h; ring
  have hprod_O3 : (fun h : ℝ ↦ h ^ 2 * (1 - g h)) =O[𝓝 0] (fun h ↦ h ^ 3) := by
    have hh_O1 : (fun h : ℝ ↦ h ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h) :=
      (hid_O.mul (isBigO_refl (fun h : ℝ ↦ h) (𝓝 0))).congr'
        (Filter.Eventually.of_forall fun h ↦ by ring)
        (Filter.Eventually.of_forall fun h ↦ one_mul _)
    exact (hh_O1.mul h1mg_h2).congr' EventuallyEq.rfl (Filter.Eventually.of_forall fun h ↦ by ring)
  have hbnd1 : (fun h : ℝ ↦ 2 / (1 + s h)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨2, Filter.Eventually.of_forall fun h ↦ ?_⟩
    have hs0 : 0 ≤ s h := norm_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
      abs_of_pos (by positivity : 0 < 2 / (1 + s h)), div_le_iff₀ (by linarith)]
    linarith
  have hbnd2 : (fun h : ℝ ↦ L / (1 + s h) ^ 2) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨|L|, Filter.Eventually.of_forall fun h ↦ ?_⟩
    have hs0 : 0 ≤ s h := norm_nonneg _
    have h1s : 1 ≤ (1 + s h) ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_div,
      abs_of_pos (by positivity : 0 < (1 + s h) ^ 2), div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg L]
  have hmain : (fun h : ℝ ↦ (2 / (1 + s h)) * (1 - g h - L * h ^ 2) +
      (L / (1 + s h) ^ 2) * (h ^ 2 * (1 - g h))) =O[𝓝 0] (fun h ↦ h ^ 3) := by
    have ht1 : (fun h : ℝ ↦ (2 / (1 + s h)) * (1 - g h - L * h ^ 2)) =O[𝓝 0] (fun h ↦ h ^ 3) :=
      (hbnd1.mul hg_bigO).congr' EventuallyEq.rfl (Filter.Eventually.of_forall fun _ ↦ one_mul _)
    have ht2 : (fun h : ℝ ↦ (L / (1 + s h) ^ 2) * (h ^ 2 * (1 - g h))) =O[𝓝 0]
        (fun h ↦ h ^ 3) :=
      (hbnd2.mul hprod_O3).congr' EventuallyEq.rfl (Filter.Eventually.of_forall fun _ ↦ one_mul _)
    exact ht1.add ht2
  refine hmain.congr' ?_ EventuallyEq.rfl
  filter_upwards with h
  have hcs : s h ≤ 1 :=
    (norm_inner_le_norm (ψ θ) (ψ (θ + h))).trans_eq (by rw [hunit θ, hunit (θ + h), one_mul])
  have hden : 1 + s h ≠ 0 := by linarith [norm_nonneg ⟪ψ θ, ψ (θ + h)⟫_ℂ]
  rw [buresDist_pureStateMat, Real.sq_sqrt (by linarith)]
  dsimp [g]; field_simp [hden]; ring

/-- **Projective-ray quantum metrology (`O(h³)`)**: along `unitCurveRay ψ hunit`, a `C³` unit-norm
state family satisfies `d_B([ψ_θ], [ψ_{θ + h}])² = (1 / 4) F_Q(θ) h² + O(h³)` as `h → 0`. -/
theorem quantum_metrology_unitCurveRay {n : ℕ}
    {ψ : ℝ → EuclideanSpace ℂ (Fin (n + 1))} (hdiff : ContDiff ℝ 3 ψ)
    (hunit : ∀ τ, ‖ψ τ‖ = 1) (θ : ℝ) :
    (fun h : ℝ ↦
      buresDistPure (unitCurveRay ψ hunit θ) (unitCurveRay ψ hunit (θ + h)) ^ 2 -
        (1 / 4 : ℝ) * quantumFisherInfo ψ θ * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 3) := by
  refine (quantum_metrology_pureStateMat hdiff hunit θ).congr' ?_ EventuallyEq.rfl
  filter_upwards with h
  rw [← buresDist_pureDensityMatrix, unitCurveRay_def, unitCurveRay_def,
    pureDensityMatrix_mk, pureDensityMatrix_mk]

/-- **Quantum Metrology (`O(h³)` via `ComplexProjectiveSpace.ofNeZero`)**: for any `C³` unit-norm
state family `ψ : ℝ → EuclideanSpace ℂ (Fin (n + 1))`, the squared projective Bures distance
between `[ψ_θ]` and `[ψ_{θ + h}]` expands as `(1 / 4) F_Q(θ) h² + O(h³)` as `h → 0`, inducing
one-quarter of the quantum Fisher information metric on parameter space. -/
theorem quantum_metrology {n : ℕ}
    {ψ : ℝ → EuclideanSpace ℂ (Fin (n + 1))} (hdiff : ContDiff ℝ 3 ψ)
    (hunit : ∀ τ, ‖ψ τ‖ = 1) (θ : ℝ) :
    (fun h : ℝ ↦
      buresDistPure
          (TauCeti.ComplexProjectiveSpace.ofNeZero (ψ θ)
            (norm_ne_zero_iff.mp (by rw [hunit θ]; exact one_ne_zero)))
          (TauCeti.ComplexProjectiveSpace.ofNeZero (ψ (θ + h))
            (norm_ne_zero_iff.mp (by rw [hunit (θ + h)]; exact one_ne_zero))) ^ 2 -
        (1 / 4 : ℝ) * quantumFisherInfo ψ θ * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 3) := by
  refine (quantum_metrology_unitCurveRay hdiff hunit θ).congr' ?_ EventuallyEq.rfl
  filter_upwards with h
  rw [← unitCurveRay_eq_ofNeZero ψ hunit θ, ← unitCurveRay_eq_ofNeZero ψ hunit (θ + h)]

/-- Qubit parameter-estimation state family `|ψ_θ⟩ = cos(θ / 2)|0⟩ + sin(θ / 2)|1⟩` in
`EuclideanSpace ℂ (Fin 2)`. -/
def qubitMetrologyVec (θ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  (Real.cos (θ / 2) : ℂ) • EuclideanSpace.single 0 1 +
    (Real.sin (θ / 2) : ℂ) • EuclideanSpace.single 1 1

/-- Definitional unfolding of `qubitMetrologyVec`. -/
theorem qubitMetrologyVec_def (θ : ℝ) :
    qubitMetrologyVec θ = (Real.cos (θ / 2) : ℂ) • EuclideanSpace.single 0 1 +
      (Real.sin (θ / 2) : ℂ) • EuclideanSpace.single 1 1 := by unfold qubitMetrologyVec; rfl

/-- Unit norm `‖qubitMetrologyVec θ‖ = 1` for every real parameter `θ`. -/
@[simp]
theorem norm_qubitMetrologyVec (θ : ℝ) : ‖qubitMetrologyVec θ‖ = 1 := by
  have heq : qubitMetrologyVec θ = qubitAngleVec (θ / 2) := by
    rw [qubitMetrologyVec_def, qubitAngleVec_def]
  rw [heq, norm_qubitAngleVec]

/-- Smoothness (`ContDiff ℝ ∞`) of the qubit parameter-estimation curve `qubitMetrologyVec`. -/
theorem contDiff_qubitMetrologyVec : ContDiff ℝ ∞ qubitMetrologyVec := by
  have harg : ContDiff ℝ ∞ (fun θ : ℝ ↦ θ / 2) := contDiff_id.div_const 2
  exact ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp harg)).smul contDiff_const).add
    ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp harg)).smul contDiff_const)

/-- Projective ray `[cos(θ / 2)|0⟩ + sin(θ / 2)|1⟩]` of `qubitMetrologyVec θ`. -/
def qubitMetrologyRay (θ : ℝ) : TauCeti.ComplexProjectiveSpace 1 :=
  unitCurveRay qubitMetrologyVec norm_qubitMetrologyVec θ

/-- Definitional unfolding of `qubitMetrologyRay`. -/
theorem qubitMetrologyRay_def (θ : ℝ) :
    qubitMetrologyRay θ = unitCurveRay qubitMetrologyVec norm_qubitMetrologyVec θ := by
  unfold qubitMetrologyRay; rfl

private lemma hasDerivAt_qubitMetrologyVec (θ : ℝ) :
    HasDerivAt qubitMetrologyVec
      (((-Real.sin (θ / 2) / 2 : ℝ) : ℂ) • EuclideanSpace.single 0 1 +
        ((Real.cos (θ / 2) / 2 : ℝ) : ℂ) • EuclideanSpace.single 1 1) θ := by
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  have hcos_r : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) (-Real.sin (θ / 2) / 2) θ := by
    convert HasDerivAt.cos hhalf using 1; ring
  have hsin_r : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (Real.cos (θ / 2) / 2) θ := by
    convert HasDerivAt.sin hhalf using 1; ring
  have hcos_c : HasDerivAt (fun t : ℝ ↦ (Real.cos (t / 2) : ℂ))
      ((-Real.sin (θ / 2) / 2 : ℝ) : ℂ) θ :=
    (Complex.ofRealCLM.hasFDerivAt (x := Real.cos (θ / 2))).comp_hasDerivAt θ hcos_r
  have hsin_c : HasDerivAt (fun t : ℝ ↦ (Real.sin (t / 2) : ℂ))
      ((Real.cos (θ / 2) / 2 : ℝ) : ℂ) θ :=
    (Complex.ofRealCLM.hasFDerivAt (x := Real.sin (θ / 2))).comp_hasDerivAt θ hsin_r
  have hsum := (hcos_c.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).add
    (hsin_c.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)))
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (qubitMetrologyVec_def t).symm)

/-- Constant quantum Fisher information `F_Q(θ) = 1` of `qubitMetrologyVec`. -/
@[simp]
theorem quantumFisherInfo_qubitMetrologyVec (θ : ℝ) :
    quantumFisherInfo qubitMetrologyVec θ = 1 := by
  rw [quantumFisherInfo_def, (hasDerivAt_qubitMetrologyVec θ).deriv]
  set v' : EuclideanSpace ℂ (Fin 2) :=
    ((-Real.sin (θ / 2) / 2 : ℝ) : ℂ) • EuclideanSpace.single 0 1 +
      ((Real.cos (θ / 2) / 2 : ℝ) : ℂ) • EuclideanSpace.single 1 1
  have hnorm : ‖v'‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [v', PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
      Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one, one_ne_zero, mul_zero, add_zero, zero_ne_one,
      zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc (-Real.sin (θ / 2) / 2) ^ 2 + (Real.cos (θ / 2) / 2) ^ 2
        = (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) / 4 := by ring
      _ = 1 / 4 := by rw [Real.sin_sq_add_cos_sq]
  have hinner : ⟪qubitMetrologyVec θ, v'⟫_ℂ = 0 := by
    rw [qubitMetrologyVec_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp only [v', PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
      Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one, one_ne_zero, mul_zero, add_zero, zero_ne_one,
      zero_add, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [hnorm, hinner, norm_zero]; norm_num

/-- Exact squared Bures distance `d_B([ψ_θ], [ψ_{θ + h}])² = 4 sin²(h / 4)` for `|h| ≤ π` on the
qubit parameter-estimation curve. -/
theorem buresDistPure_sq_qubitMetrologyRay {θ h : ℝ} (hh : |h| ≤ Real.pi) :
    buresDistPure (qubitMetrologyRay θ) (qubitMetrologyRay (θ + h)) ^ 2 =
      4 * Real.sin (h / 4) ^ 2 := by
  have hin : ⟪qubitMetrologyVec θ, qubitMetrologyVec (θ + h)⟫_ℂ = (Real.cos (h / 2) : ℂ) := by
    rw [qubitMetrologyVec_def, qubitMetrologyVec_def, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
      Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one, one_ne_zero, mul_zero, add_zero, zero_ne_one,
      zero_add, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    have hcos := Real.cos_sub ((θ + h) / 2) (θ / 2)
    rw [show (θ + h) / 2 - θ / 2 = h / 2 by ring] at hcos
    rw [hcos]; push_cast; ring
  have habs := abs_le.mp hh
  have hcos0 : 0 ≤ Real.cos (h / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have htrig : 2 * (1 - Real.cos (h / 2)) = 4 * Real.sin (h / 4) ^ 2 := by
    have hc2 := Real.cos_two_mul (h / 4)
    rw [show 2 * (h / 4) = h / 2 by ring, Real.cos_sq'] at hc2; linarith
  rw [qubitMetrologyRay_def, qubitMetrologyRay_def, buresDistPure_def, unitCurveRay_def,
    unitCurveRay_def, TauCeti.ComplexProjectiveSpace.innerNorm_mk, hin, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hcos0, Real.sq_sqrt (by linarith [Real.cos_le_one (h / 2)])]
  exact htrig

/-- Third-order asymptotic expansion `d_B([ψ_θ], [ψ_{θ + h}])² = (1 / 4) h² + O(h³)` for the qubit
parameter-estimation family. -/
theorem buresDistPure_sq_qubitMetrologyRay_isBigO (θ : ℝ) :
    (fun h : ℝ ↦
      buresDistPure (qubitMetrologyRay θ) (qubitMetrologyRay (θ + h)) ^ 2 -
        (1 / 4 : ℝ) * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 3) := by
  have hm := quantum_metrology_unitCurveRay
    (contDiff_qubitMetrologyVec.of_le (by simp)) norm_qubitMetrologyVec θ
  refine hm.congr' ?_ EventuallyEq.rfl
  filter_upwards with h
  rw [qubitMetrologyRay_def, qubitMetrologyRay_def, quantumFisherInfo_qubitMetrologyVec, mul_one]

/-- **Counterexample to the unsquared overlap limit**: on `qubitMetrologyVec` (`F_Q(θ) = 1`), the
unsquared limit `4 (1 - |⟨ψ_θ | ψ_{θ + h}⟩|) / h²` converges to `1 / 2 ≠ 1`. -/
theorem tendsto_unsquared_overlap_qubitMetrologyVec (θ : ℝ) :
    Tendsto (fun h : ℝ ↦ 4 * (1 - ‖⟪qubitMetrologyVec θ, qubitMetrologyVec (θ + h)⟫_ℂ‖) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
  simpa only [quantumFisherInfo_qubitMetrologyVec, mul_one] using
    tendsto_unsquared_overlap_half_quantumFisherInfo norm_qubitMetrologyVec
      (hasDerivAt_qubitMetrologyVec θ).differentiableAt

/-- **Disproof of the literal unsquared-overlap metrology formula**: replacing `F_Q(θ) = 1` by the
unsquared overlap limit `1 / 2` on `qubitMetrologyRay` fails the `O(h³)` expansion at every `θ`. -/
theorem qubitMetrologyVec_not_isBigO_literal_unsquared (θ : ℝ) :
    ¬ ((fun h : ℝ ↦
      buresDistPure (qubitMetrologyRay θ) (qubitMetrologyRay (θ + h)) ^ 2 -
        (1 / 4 : ℝ) * (1 / 2 : ℝ) * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 3)) := by
  intro hbad
  have hdiff : (fun h : ℝ ↦ (1 / 8 : ℝ) * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 3) := by
    refine (hbad.sub (buresDistPure_sq_qubitMetrologyRay_isBigO θ)).congr' ?_ EventuallyEq.rfl
    filter_upwards with h; ring
  obtain ⟨c, hc_ev⟩ := hdiff.bound
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hc_ev
  let M : ℝ := max c 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  let h₀ : ℝ := min (ε / 2) (1 / (16 * M))
  have hh₀_pos : 0 < h₀ := lt_min (half_pos hε) (by positivity)
  have hh₀_lt : dist h₀ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hb := hball hh₀_lt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 / 8 : ℝ) * h₀ ^ 2),
    abs_of_pos (pow_pos hh₀_pos 3)] at hb
  have hle_M : (1 / 8 : ℝ) * h₀ ^ 2 ≤ M * h₀ ^ 3 :=
    hb.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (pow_nonneg hh₀_pos.le 3))
  have hdiv : (1 / 8 : ℝ) ≤ M * h₀ := by
    nlinarith [sq_pos_of_pos hh₀_pos, show M * h₀ ^ 3 = (M * h₀) * h₀ ^ 2 by ring]
  have hh₀_ub : M * h₀ ≤ 1 / 16 := by
    calc M * h₀ ≤ M * (1 / (16 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
      _ = 1 / 16 := by field_simp [hM_pos.ne']
  linarith

end QuantumMetrology

/-! ### 3. Fidelity and Quantum Channel Discrimination via Choi States -/

section ChannelDiscrimination

/-- Canonical maximally entangled bipartite vector `(1 / √|ι|) ∑_i |i⟩ ⊗ |i⟩` in
`EuclideanSpace ℂ (ι × ι)`. -/
def maxEntangledVec (ι : Type*) [Fintype ι] [DecidableEq ι] :
    EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun p ↦ if p.1 = p.2 then ((Real.sqrt (Fintype.card ι) : ℂ)⁻¹) else 0

/-- Definitional unfolding of `maxEntangledVec`. -/
theorem maxEntangledVec_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    maxEntangledVec ι =
      WithLp.toLp 2 fun p ↦ if p.1 = p.2 then ((Real.sqrt (Fintype.card ι) : ℂ)⁻¹) else 0 := by
  unfold maxEntangledVec; rfl

/-- Pointwise coordinate formula for `maxEntangledVec`. -/
@[simp, grind =]
theorem maxEntangledVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    maxEntangledVec ι (i, j) = if i = j then ((Real.sqrt (Fintype.card ι) : ℂ)⁻¹) else 0 := by
  unfold maxEntangledVec; rfl

/-- Unit norm `‖maxEntangledVec ι‖ = 1` over any nonempty finite index type `ι`. -/
@[simp]
theorem norm_maxEntangledVec (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ‖maxEntangledVec ι‖ = 1 := by
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hrow (i : ι) : ∑ j : ι, ‖(maxEntangledVec ι).ofLp (i, j)‖ ^ 2 =
      (Fintype.card ι : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single i]
    · simp only [maxEntangledVec, ↓reduceIte, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hcard.le]
    · intro j _ hj; simp [maxEntangledVec, hj.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hrow]; simp [hcard.ne']

/-- Normalized Choi–Jamiołkowski state `J_Φ = (id_ι ⊗ Φ)(|Ω⟩⟨Ω|)` of a linear map
`Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ`. -/
def choiState {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  ancillaLift ι Φ (pureStateMat (maxEntangledVec ι))

/-- Definitional unfolding of `choiState`. -/
theorem choiState_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    choiState Φ = ancillaLift ι Φ (pureStateMat (maxEntangledVec ι)) := by
  unfold choiState; rfl

/-- Positive semidefiniteness of `choiState Φ` for any completely positive trace-preserving map `Φ`.
-/
theorem posSemidef_choiState {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsCPTP Φ) :
    (choiState Φ).PosSemidef := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let X₀ : Matrix (Fin (Fintype.card ι) × ι) (Fin (Fintype.card ι) × ι) ℂ :=
    (pureStateMat (maxEntangledVec ι)).submatrix (Prod.map e id) (Prod.map e id)
  have hC : (ancillaLift (Fin (Fintype.card ι)) Φ X₀).PosSemidef :=
    ((isCPTP_def Φ).mp hΦ).1 (Fin (Fintype.card ι)) X₀
      ((posSemidef_pureStateMat (maxEntangledVec ι)).submatrix (Prod.map e id))
  have hsub_eq (r₁ r₂ : Fin (Fintype.card ι)) :
      X₀.submatrix (r₁, ·) (r₂, ·) =
        (pureStateMat (maxEntangledVec ι)).submatrix (e r₁, ·) (e r₂, ·) := by
    ext a b; simp [X₀]
  have heq : choiState Φ =
      (ancillaLift (Fin (Fintype.card ι)) Φ X₀).submatrix
        (Prod.map e.symm id) (Prod.map e.symm id) := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp [choiState_def, ancillaLift_def, hsub_eq]
  rw [heq]
  exact hC.submatrix _

/-- The normalized Choi state `choiState Φ` of any `IsCPTP` quantum channel on a nonempty input
system is a valid density matrix. -/
theorem isDensityMatrix_choiState {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsCPTP Φ) :
    (choiState Φ).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_choiState hΦ, ?_⟩
  have htp := ((isCPTP_def Φ).mp hΦ).2
  have htr_anc (X : Matrix (ι × ι) (ι × ι) ℂ) : (ancillaLift ι Φ X).trace = X.trace := by
    simp only [Matrix.trace, Fintype.sum_prod_type, Matrix.diag_apply, ancillaLift_def,
      Matrix.of_apply]
    calc ∑ i : ι, ∑ k : κ, Φ (X.submatrix (i, ·) (i, ·)) k k
        = ∑ i : ι, (Φ (X.submatrix (i, ·) (i, ·))).trace := rfl
      _ = ∑ i : ι, (X.submatrix (i, ·) (i, ·)).trace := Finset.sum_congr rfl fun i _ ↦ htp _
      _ = ∑ i : ι, ∑ j : ι, X (i, j) (i, j) := rfl
  rw [choiState_def, htr_anc, trace_pureStateMat, norm_maxEntangledVec]; norm_num

/-- General Bures–fidelity identity `F(ρ, σ) = (1 - (1 / 2) d_B(ρ, σ)²)²` on density matrices. -/
theorem fidelity_eq_one_sub_half_buresDist_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    fidelity ρ σ = (1 - (1 / 2 : ℝ) * buresDist ρ σ ^ 2) ^ 2 := by
  have hf1 : Real.sqrt (fidelity ρ σ) ≤ 1 := Real.sqrt_le_one.mpr (fidelity_le_one hρ hσ)
  have hsq : buresDist ρ σ ^ 2 = 2 * (1 - Real.sqrt (fidelity ρ σ)) := by
    rw [buresDist_def, Real.sq_sqrt (by linarith)]
  rw [show 1 - (1 / 2 : ℝ) * buresDist ρ σ ^ 2 = Real.sqrt (fidelity ρ σ) by linarith,
    Real.sq_sqrt (fidelity_nonneg ρ σ)]

/-- Exact Choi-state Bures–fidelity conversion
`F(J_ℰ, J_ℱ) = (1 - (1 / 2) d_B²(J_ℰ, J_ℱ))²` for `IsCPTP` quantum channels `ℰ, ℱ`. -/
theorem fidelity_choiState_eq_one_sub_half_buresDist_sq {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {ℰ ℱ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hℰ : IsCPTP ℰ) (hℱ : IsCPTP ℱ) :
    fidelity (choiState ℰ) (choiState ℱ) =
      (1 - (1 / 2 : ℝ) * buresDist (choiState ℰ) (choiState ℱ) ^ 2) ^ 2 :=
  fidelity_eq_one_sub_half_buresDist_sq (isDensityMatrix_choiState hℰ)
    (isDensityMatrix_choiState hℱ)

private def blockDiag {ι κ : Type*} [DecidableEq ι] (M : ι → Matrix κ κ ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0

private lemma blockDiag_conjTranspose {ι κ : Type*} [DecidableEq ι] (M : ι → Matrix κ κ ℂ) :
    (blockDiag M)ᴴ = blockDiag (fun i ↦ (M i)ᴴ) := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; simp only [blockDiag, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : i₁ = i₂
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma blockDiag_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M N : ι → Matrix κ κ ℂ) :
    blockDiag M * blockDiag N = blockDiag (fun i ↦ M i * N i) := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp only [blockDiag, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i₁]
  · by_cases h : i₁ = i₂
    · subst h; simp
    · simp [h]
  · intro r _ hr; simp [hr.symm]
  · intro hi; exact absurd (Finset.mem_univ i₁) hi

private lemma blockDiag_eq_sum_single_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Matrix κ κ ℂ) :
    blockDiag M = ∑ i : ι, Matrix.single i i (1 : ℂ) ⊗ₖ M i := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp only [blockDiag, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single i₁]
  · by_cases h : i₁ = i₂
    · subst h; simp
    · simp [h]
  · intro i _ hi; simp [show ¬(i = i₁ ∧ i = i₂) from fun h ↦ hi h.1]
  · intro hi; exact absurd (Finset.mem_univ i₁) hi

private lemma traceNorm_sum_le_sum {m α : Type*} [Fintype m] (s : Finset α)
    (F : α → Matrix m m ℂ) :
    (∑ a ∈ s, F a).traceNorm ≤ ∑ a ∈ s, (F a).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma posSemidef_single_kronecker {ι κ : Type*} [Finite ι] [DecidableEq ι] [Finite κ]
    (i : ι) {P : Matrix κ κ ℂ} (hP : P.PosSemidef) :
    (Matrix.single i i (1 : ℂ) ⊗ₖ P).PosSemidef := by
  cases nonempty_fintype ι; cases nonempty_fintype κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · change (Matrix.single i i (1 : ℂ) ⊗ₖ P)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, hP.isHermitian.eq]
    congr 1; ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
  · have hdot : star x ⬝ᵥ (Matrix.single i i (1 : ℂ) ⊗ₖ P) *ᵥ x =
        star (fun k ↦ x (i, k)) ⬝ᵥ P *ᵥ (fun k ↦ x (i, k)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.single_apply, Pi.star_apply]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        congr 1; rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro j _ hj
        refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
        have h0 : ∑ a : ι, ∑ b : κ, (if i = j ∧ i = a then (1 : ℂ) else 0) * P k₁ b * x (a, b) =
            0 := Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hj.symm]
        rw [h0, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hdot]; exact hP.dotProduct_mulVec_nonneg _

private lemma traceNorm_single_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (i : ι) (A : Matrix κ κ ℂ) :
    (Matrix.single i i (1 : ℂ) ⊗ₖ A).traceNorm = A.traceNorm := by
  classical
  obtain ⟨U, hU, hPA⟩ := Matrix.exists_unitary_mul_posSemidef A
  have hUK : ((1 : Matrix ι ι ℂ) ⊗ₖ U) ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU, Matrix.one_kronecker_one]
  have hmul : ((1 : Matrix ι ι ℂ) ⊗ₖ U) * (Matrix.single i i (1 : ℂ) ⊗ₖ A) =
      Matrix.single i i (1 : ℂ) ⊗ₖ (U * A) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have htr : (Matrix.single i i (1 : ℂ) ⊗ₖ (U * A)).trace = (U * A).trace := by
    rw [Matrix.trace_kronecker, show (Matrix.single i i (1 : ℂ)).trace = 1 by simp, one_mul]
  calc (Matrix.single i i (1 : ℂ) ⊗ₖ A).traceNorm
      = (((1 : Matrix ι ι ℂ) ⊗ₖ U) * (Matrix.single i i (1 : ℂ) ⊗ₖ A)).traceNorm :=
        (Matrix.traceNorm_unitary_mul ⟨_, hUK⟩ _).symm
    _ = RCLike.re (Matrix.single i i (1 : ℂ) ⊗ₖ (U * A)).trace := by
        rw [hmul, (posSemidef_single_kronecker i hPA).traceNorm_eq_re_trace]
    _ = RCLike.re (U * A).trace := by rw [htr]
    _ = A.traceNorm := by rw [← hPA.traceNorm_eq_re_trace, Matrix.traceNorm_unitary_mul ⟨U, hU⟩]

private def pinchFirstChannel (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] : KrausChannel (ι × κ) (ι × κ) ι where
  kraus r := Matrix.of fun p q ↦ if p.1 = r ∧ q.1 = r ∧ p.2 = q.2 then 1 else 0
  sum_conjTranspose_mul_eq_one := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single k₁]
        · by_cases hi : i₁ = i₂
          · subst hi; by_cases hk : k₁ = k₂ <;> simp [hk]
          · simp [hi, Ne.symm hi]
        · intro k _ hk; simp [hk]
        · intro hk; exact absurd (Finset.mem_univ k₁) hk
      · intro j _ hj; simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i₁) hi
    · intro r _ hr
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      simp [show ¬(j = r ∧ i₁ = r ∧ k = k₁) from fun h ↦ hr h.2.1.symm]
    · intro hi; exact absurd (Finset.mem_univ i₁) hi

private lemma pinchFirstChannel_choiState {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    (pinchFirstChannel ι κ).apply (choiState Φ) =
      blockDiag (fun i ↦ (Fintype.card ι : ℝ)⁻¹ •
        Φ (pureStateMat (EuclideanSpace.single i 1))) := by
  have hcard : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hsub (i : ι) : (pureStateMat (maxEntangledVec ι)).submatrix (i, ·) (i, ·) =
      (Fintype.card ι : ℝ)⁻¹ • pureStateMat (EuclideanSpace.single i 1) := by
    ext a b
    simp only [Matrix.submatrix_apply, pureStateMat_apply, maxEntangledVec_apply,
      Matrix.smul_apply, Complex.real_smul, EuclideanSpace.single, PiLp.single_apply]
    by_cases ha : i = a
    · subst ha
      by_cases hb : i = b
      · subst hb
        simp only [↓reduceIte, RCLike.star_def, map_inv₀, Complex.conj_ofReal, map_one, mul_one]
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hcard, Complex.ofReal_inv]
      · simp [hb, Ne.symm hb]
    · simp [ha, Ne.symm ha]
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  rw [KrausChannel.apply_def]
  simp only [pinchFirstChannel, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, blockDiag]
  rw [Finset.sum_eq_single i₁]
  · by_cases h12 : i₁ = i₂
    · subst h12
      rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single k₂]
        · simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single i₁]
          · rw [Finset.sum_eq_single k₁]
            · simp only [and_self, ↓reduceIte, one_mul, star_one, mul_one, choiState_def,
                ancillaLift_def, Matrix.of_apply, hsub i₁,
                RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
            · intro k _ hk; simp [hk.symm]
            · intro hk; exact absurd (Finset.mem_univ k₁) hk
          · intro j _ hj; simp [hj]
          · intro hi; exact absurd (Finset.mem_univ i₁) hi
        · intro k _ hk; simp [hk.symm]
        · intro hk; exact absurd (Finset.mem_univ k₂) hk
      · intro j _ hj; simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i₁) hi
    · simp only [h12, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      simp [show ¬(i₂ = i₁ ∧ j = i₁ ∧ k₂ = k) from fun h ↦ h12 h.1.symm]
  · intro r _ hr
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun k' _ ↦ ?_) _
    simp [show ¬(i₁ = r ∧ j' = r ∧ k₁ = k') from fun h ↦ hr h.1.symm]
  · intro hi; exact absurd (Finset.mem_univ i₁) hi

/-- Average computational-basis root-fidelity bound:
`√F(J_ℰ, J_ℱ) ≤ (1 / |ι|) ∑ i, √F(ℰ(|i⟩⟨i|), ℱ(|i⟩⟨i|))` for `IsCPTP` channels `ℰ, ℱ`. -/
theorem sqrt_fidelity_choiState_le_avg_basis {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {ℰ ℱ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hℰ : IsCPTP ℰ) (hℱ : IsCPTP ℱ) :
    Real.sqrt (fidelity (choiState ℰ) (choiState ℱ)) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        Real.sqrt (fidelity (ℰ (pureStateMat (EuclideanSpace.single i 1)))
          (ℱ (pureStateMat (EuclideanSpace.single i 1)))) := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let ρ_i : ι → Matrix κ κ ℂ := fun i ↦ ℰ (pureStateMat (EuclideanSpace.single i 1))
  let σ_i : ι → Matrix κ κ ℂ := fun i ↦ ℱ (pureStateMat (EuclideanSpace.single i 1))
  have hρ_pos (i : ι) : (ρ_i i).PosSemidef :=
    ((isPositiveTracePreserving_def ℰ).mp hℰ.to_isPositiveTracePreserving).1 _
      (posSemidef_pureStateMat _)
  have hσ_pos (i : ι) : (σ_i i).PosSemidef :=
    ((isPositiveTracePreserving_def ℱ).mp hℱ.to_isPositiveTracePreserving).1 _
      (posSemidef_pureStateMat _)
  let X : Matrix (ι × κ) (ι × κ) ℂ := blockDiag (fun i ↦ (Real.sqrt d)⁻¹ • CFC.sqrt (ρ_i i))
  let Y : Matrix (ι × κ) (ι × κ) ℂ := blockDiag (fun i ↦ (Real.sqrt d)⁻¹ • CFC.sqrt (σ_i i))
  have hXX : X * Xᴴ = (pinchFirstChannel ι κ).apply (choiState ℰ) := by
    rw [pinchFirstChannel_choiState]; dsimp [X, d, ρ_i]
    rw [blockDiag_conjTranspose, blockDiag_mul]; congr 1; ext i
    have hS := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (ρ_i i))).isHermitian
    rw [Matrix.conjTranspose_smul, star_trivial, hS.eq, smul_mul_smul_comm,
      ← mul_inv, Real.mul_self_sqrt hd_pos.le, CFC.sqrt_mul_sqrt_self _ (hρ_pos i).nonneg]
  have hYY : Y * Yᴴ = (pinchFirstChannel ι κ).apply (choiState ℱ) := by
    rw [pinchFirstChannel_choiState]; dsimp [Y, d, σ_i]
    rw [blockDiag_conjTranspose, blockDiag_mul]; congr 1; ext i
    have hT := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (σ_i i))).isHermitian
    rw [Matrix.conjTranspose_smul, star_trivial, hT.eq, smul_mul_smul_comm,
      ← mul_inv, Real.mul_self_sqrt hd_pos.le, CFC.sqrt_mul_sqrt_self _ (hσ_pos i).nonneg]
  have hXY : Xᴴ * Y = ∑ i : ι, Matrix.single i i (1 : ℂ) ⊗ₖ
      (d⁻¹ • (CFC.sqrt (ρ_i i) * CFC.sqrt (σ_i i))) := by
    dsimp [X, Y]
    rw [blockDiag_conjTranspose, blockDiag_mul, ← blockDiag_eq_sum_single_kronecker]
    congr 1; ext i
    have hS := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (ρ_i i))).isHermitian
    rw [Matrix.conjTranspose_smul, star_trivial, hS.eq, smul_mul_smul_comm,
      ← mul_inv, Real.mul_self_sqrt hd_pos.le]
  calc Real.sqrt (fidelity (choiState ℰ) (choiState ℱ))
      ≤ Real.sqrt (fidelity ((pinchFirstChannel ι κ).apply (choiState ℰ))
          ((pinchFirstChannel ι κ).apply (choiState ℱ))) :=
        sqrt_fidelity_krausChannel_ge (pinchFirstChannel ι κ)
          (posSemidef_choiState hℰ) (posSemidef_choiState hℱ)
    _ = (Xᴴ * Y).traceNorm := by rw [← hXX, ← hYY, traceNorm_conjTranspose_mul_eq_sqrt_fidelity]
    _ ≤ ∑ i : ι, (Matrix.single i i (1 : ℂ) ⊗ₖ
          (d⁻¹ • (CFC.sqrt (ρ_i i) * CFC.sqrt (σ_i i)))).traceNorm := by
        rw [hXY]; exact traceNorm_sum_le_sum Finset.univ _
    _ = d⁻¹ * ∑ i : ι, Real.sqrt (fidelity (ρ_i i) (σ_i i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [traceNorm_single_kronecker, ← Complex.coe_smul, Matrix.traceNorm_smul,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
          sqrt_fidelity_eq_traceNorm (hρ_pos i) (hσ_pos i)]

private lemma continuous_fidelity_pureStateMat_sphere {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    {ℰ ℱ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hℰ : IsCPTP ℰ) (hℱ : IsCPTP ℱ) :
    Continuous (fun ψ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦
      fidelity (ℰ (pureStateMat ψ)) (ℱ (pureStateMat ψ))) := by
  classical
  have hdensℰ (ψ : sphere (0 : EuclideanSpace ℂ ι) 1) :=
    hℰ.to_isPositiveTracePreserving.isDensityMatrix
      (isDensityMatrix_pureStateMat (norm_eq_of_mem_sphere ψ))
  have hdensℱ (ψ : sphere (0 : EuclideanSpace ℂ ι) 1) :=
    hℱ.to_isPositiveTracePreserving.isDensityMatrix
      (isDensityMatrix_pureStateMat (norm_eq_of_mem_sphere ψ))
  let g : sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ := fun ψ ↦
    buresDist (ℰ (pureStateMat ψ)) (ℱ (pureStateMat ψ))
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro ψ₀
    rw [Metric.continuousAt_iff]; intro ε hε
    have hc : Continuous (fun ψ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦
        2 * Real.sqrt (2 * (1 - ‖⟪(ψ₀ : EuclideanSpace ℂ ι), (ψ : EuclideanSpace ℂ ι)⟫_ℂ‖))) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul
        (continuous_const.sub (continuous_norm.comp
          (continuous_const.inner continuous_subtype_val)))))
    have hc0 : 2 * Real.sqrt
        (2 * (1 - ‖⟪(ψ₀ : EuclideanSpace ℂ ι), (ψ₀ : EuclideanSpace ℂ ι)⟫_ℂ‖)) = 0 := by
      rw [inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere ψ₀]; norm_num
    have hev : ∀ᶠ ψ : sphere (0 : EuclideanSpace ℂ ι) 1 in 𝓝 ψ₀,
        2 * Real.sqrt (2 * (1 - ‖⟪(ψ₀ : EuclideanSpace ℂ ι), (ψ : EuclideanSpace ℂ ι)⟫_ℂ‖)) <
          ε := by
      have ht := hc.tendsto ψ₀; rw [hc0] at ht; exact (tendsto_order.mp ht).2 ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ, fun {ψ} hψ ↦ ?_⟩
    have hbℰ := buresDist_isCPTP_le hℰ (posSemidef_pureStateMat (ψ₀ : EuclideanSpace ℂ ι))
      (posSemidef_pureStateMat ψ)
    have hbℱ := buresDist_isCPTP_le hℱ (posSemidef_pureStateMat (ψ₀ : EuclideanSpace ℂ ι))
      (posSemidef_pureStateMat ψ)
    have ht1 : g ψ₀ ≤ g ψ + 2 * buresDist (pureStateMat (ψ₀ : EuclideanSpace ℂ ι))
        (pureStateMat ψ) := by
      have ha := buresDist_triangle (hdensℰ ψ₀) (hdensℰ ψ) (hdensℱ ψ₀)
      have hb := buresDist_triangle (hdensℰ ψ) (hdensℱ ψ) (hdensℱ ψ₀)
      rw [buresDist_comm (hdensℱ ψ).posSemidef (hdensℱ ψ₀).posSemidef] at hb
      dsimp [g]; linarith
    have ht2 : g ψ ≤ g ψ₀ + 2 * buresDist (pureStateMat (ψ₀ : EuclideanSpace ℂ ι))
        (pureStateMat ψ) := by
      have ha := buresDist_triangle (hdensℰ ψ) (hdensℰ ψ₀) (hdensℱ ψ)
      have hb := buresDist_triangle (hdensℰ ψ₀) (hdensℱ ψ₀) (hdensℱ ψ)
      rw [buresDist_comm (hdensℰ ψ).posSemidef (hdensℰ ψ₀).posSemidef] at ha
      dsimp [g]; linarith
    have habs : |g ψ - g ψ₀| ≤
        2 * buresDist (pureStateMat (ψ₀ : EuclideanSpace ℂ ι)) (pureStateMat ψ) :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [buresDist_pureStateMat] at habs; rw [Real.dist_eq]
    exact habs.trans_lt (hball hψ)
  have hfid_eq : (fun ψ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦
      fidelity (ℰ (pureStateMat ψ)) (ℱ (pureStateMat ψ))) =
      fun ψ ↦ (1 - (1 / 2 : ℝ) * g ψ ^ 2) ^ 2 := by
    ext ψ; exact fidelity_eq_one_sub_half_buresDist_sq (hdensℰ ψ) (hdensℱ ψ)
  rw [hfid_eq]; fun_prop

/-- **Fidelity and quantum channel discrimination on the unit sphere**: for `IsCPTP` quantum
channels `ℰ, ℱ` on a nonempty finite-dimensional input space, the pure-input output fidelity
`ψ ↦ F(ℰ(|ψ⟩⟨ψ|), ℱ(|ψ⟩⟨ψ|))` attains its global maximum on `sphere (0 : EuclideanSpace ℂ ι) 1`,
and this maximum is bounded below by `(1 - (1 / 2) d_B²(J_ℰ, J_ℱ))²`. -/
theorem channel_discrimination_fidelity {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {ℰ ℱ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hℰ : IsCPTP ℰ) (hℱ : IsCPTP ℱ) :
    (∃ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
      (1 - (1 / 2 : ℝ) * buresDist (choiState ℰ) (choiState ℱ) ^ 2) ^ 2 ≤
        fidelity (ℰ (pureStateMat ψ)) (ℱ (pureStateMat ψ))) ∧
      IsGreatest
        (Set.range fun ψ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦
          fidelity (ℰ (pureStateMat ψ)) (ℱ (pureStateMat ψ)))
        (⨆ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
          fidelity (ℰ (pureStateMat ψ)) (ℱ (pureStateMat ψ))) ∧
      (1 - (1 / 2 : ℝ) * buresDist (choiState ℰ) (choiState ℱ) ^ 2) ^ 2 ≤
        ⨆ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
          fidelity (ℰ (pureStateMat ψ)) (ℱ (pureStateMat ψ)) := by
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun i ↦ Real.sqrt (fidelity (ℰ (pureStateMat (EuclideanSpace.single i 1)))
      (ℱ (pureStateMat (EuclideanSpace.single i 1)))))
    ⟨i₀, Finset.mem_univ i₀⟩
  have hd_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le : ∑ i : ι,
      Real.sqrt (fidelity (ℰ (pureStateMat (EuclideanSpace.single i 1)))
        (ℱ (pureStateMat (EuclideanSpace.single i 1)))) ≤
      (Fintype.card ι : ℝ) *
        Real.sqrt (fidelity (ℰ (pureStateMat (EuclideanSpace.single imax 1)))
          (ℱ (pureStateMat (EuclideanSpace.single imax 1)))) := by
    calc ∑ i : ι, Real.sqrt (fidelity (ℰ (pureStateMat (EuclideanSpace.single i 1)))
            (ℱ (pureStateMat (EuclideanSpace.single i 1))))
        ≤ ∑ _i : ι, Real.sqrt (fidelity (ℰ (pureStateMat (EuclideanSpace.single imax 1)))
            (ℱ (pureStateMat (EuclideanSpace.single imax 1)))) :=
          Finset.sum_le_sum fun i hi ↦ himax i hi
      _ = _ := by simp
  have hsqrt_le : Real.sqrt (fidelity (choiState ℰ) (choiState ℱ)) ≤
      Real.sqrt (fidelity (ℰ (pureStateMat (EuclideanSpace.single imax 1)))
        (ℱ (pureStateMat (EuclideanSpace.single imax 1)))) := by
    calc Real.sqrt (fidelity (choiState ℰ) (choiState ℱ))
        ≤ (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) *
            Real.sqrt (fidelity (ℰ (pureStateMat (EuclideanSpace.single imax 1)))
              (ℱ (pureStateMat (EuclideanSpace.single imax 1))))) :=
          (sqrt_fidelity_choiState_le_avg_basis hℰ hℱ).trans
            (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hd_pos.le))
      _ = _ := inv_mul_cancel_left₀ hd_pos.ne' _
  let ψ_wit : sphere (0 : EuclideanSpace ℂ ι) 1 := ⟨EuclideanSpace.single imax 1, by simp⟩
  have hfid_wit : (1 - (1 / 2 : ℝ) * buresDist (choiState ℰ) (choiState ℱ) ^ 2) ^ 2 ≤
      fidelity (ℰ (pureStateMat ψ_wit)) (ℱ (pureStateMat ψ_wit)) := by
    rw [← fidelity_choiState_eq_one_sub_half_buresDist_sq hℰ hℱ,
      ← Real.sq_sqrt (fidelity_nonneg (choiState ℰ) (choiState ℱ)),
      ← Real.sq_sqrt (fidelity_nonneg (ℰ (pureStateMat ψ_wit)) (ℱ (pureStateMat ψ_wit)))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have : Nonempty (sphere (0 : EuclideanSpace ℂ ι) 1) := ⟨ψ_wit⟩
  have : CompactSpace (sphere (0 : EuclideanSpace ℂ ι) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℂ ι) 1)
  let f : sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ := fun ψ ↦
    fidelity (ℰ (pureStateMat ψ)) (ℱ (pureStateMat ψ))
  obtain ⟨ψ_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_fidelity_pureStateMat_sphere hℰ hℱ).continuousOn
  have hgt_max : IsGreatest (Set.range f) (f ψ_max) :=
    ⟨⟨ψ_max, rfl⟩, by rintro _ ⟨ψ, rfl⟩; exact hmax (mem_univ ψ)⟩
  have hsup_eq : (⨆ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, f ψ) = f ψ_max := by
    rw [iSup, hgt_max.csSup_eq]
  have hgt : IsGreatest (Set.range f) (⨆ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, f ψ) :=
    hsup_eq ▸ hgt_max
  exact ⟨⟨ψ_wit, hfid_wit⟩, hgt, hfid_wit.trans (hgt.2 ⟨ψ_wit, rfl⟩)⟩

/-- **Projective-ray channel discrimination fidelity bound**: on `ComplexProjectiveSpace n`, the
pure-state output fidelity `p ↦ F(ℰ(|ψ⟩⟨ψ|), ℱ(|ψ⟩⟨ψ|))` attains its global maximum and satisfies
`max_p F(ℰ(|ψ⟩⟨ψ|), ℱ(|ψ⟩⟨ψ|)) ≥ (1 - (1 / 2) d_B²(J_ℰ, J_ℱ))²`. -/
theorem channel_discrimination_fidelity_proj {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ℰ ℱ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hℰ : IsCPTP ℰ) (hℱ : IsCPTP ℱ) :
    IsGreatest
        (Set.range fun p : TauCeti.ComplexProjectiveSpace n ↦
          fidelity (ℰ (pureDensityMatrix p)) (ℱ (pureDensityMatrix p)))
        (⨆ p : TauCeti.ComplexProjectiveSpace n,
          fidelity (ℰ (pureDensityMatrix p)) (ℱ (pureDensityMatrix p))) ∧
      (1 - (1 / 2 : ℝ) * buresDist (choiState ℰ) (choiState ℱ) ^ 2) ^ 2 ≤
        ⨆ p : TauCeti.ComplexProjectiveSpace n,
          fidelity (ℰ (pureDensityMatrix p)) (ℱ (pureDensityMatrix p)) := by
  obtain ⟨_, hgt_sph, hle_sph⟩ := channel_discrimination_fidelity hℰ hℱ
  have hrange : (Set.range fun p : TauCeti.ComplexProjectiveSpace n ↦
      fidelity (ℰ (pureDensityMatrix p)) (ℱ (pureDensityMatrix p))) =
      Set.range fun ψ : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
        fidelity (ℰ (pureStateMat ψ)) (ℱ (pureStateMat ψ)) := by
    ext y; constructor
    · rintro ⟨p, rfl⟩
      induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
      | h ψ => exact ⟨ψ, by simp only [pureDensityMatrix_mk]⟩
    · rintro ⟨ψ, rfl⟩
      exact ⟨TauCeti.ComplexProjectiveSpace.mk n ψ, by simp only [pureDensityMatrix_mk]⟩
  have hsup : (⨆ p : TauCeti.ComplexProjectiveSpace n,
      fidelity (ℰ (pureDensityMatrix p)) (ℱ (pureDensityMatrix p))) =
      ⨆ ψ : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
        fidelity (ℰ (pureStateMat ψ)) (ℱ (pureStateMat ψ)) := by
    rw [iSup, iSup, hrange]
  rw [hrange, hsup]
  exact ⟨hgt_sph, hle_sph⟩

end ChannelDiscrimination

end Papers.arxiv_2603_00406
