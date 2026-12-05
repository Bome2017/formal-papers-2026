module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyrille Yetuyetu Kesiku, Begonya
   Garcia-Zapirain, "How Quantum Circuits Actually Learn: A Causal Identification of Genuine
   Quantum Contributions", arXiv:2603.16321 (v1), https://arxiv.org/abs/2603.16321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.Consistency
public import Papers.arxiv_2603_16321.CausalDecomposition
public import Papers.arxiv_2603_16321.PairwiseTopology
public import TauCeti.LinearAlgebra.Matrix.Rank

import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Pure-State Mediator Rank Geometry and Basis-Invariant Causal Identifiability

This module formalizes the rank geometry of pure-state quantum information mediators
$(S_A, \gamma_A, L_A, I(A{:}B))$ and the identifiability and four-basis invariance of the direct
architectural effect $\tau$ and total natural indirect effect $\mathrm{NIE} = \bm{\beta}^{\top}
\bm{\alpha}$ under pure bipartite quantum states from Kesiku and Garcia-Zapirain
(`arXiv:2603.16321v1`).

## Main declarations

- **Mediator matrices & sharp rank bounds**: `pureStateMediatorMatrix`, `centeredMediatorMatrix`,
  `pairedMediatorDiffMatrix`, `augmentedMediatorMatrix`, `pureStateMediatorMatrix_rank_le_three`,
  `centeredMediatorMatrix_rank_le_two`, `pairedMediatorDiffMatrix_rank_le_two`,
  `augmentedMediatorMatrix_rank_le_three`.
- **Quantum circuit witnesses & counterexamples**: `subsystemPurity_ryCnot_pi_div_three`,
  `subsystemLinearEntropy_ryCnot_pi_div_three`, `entanglementEntropy_ryCnot_pi_div_three`,
  `three_div_four_lt_entanglementEntropy_ryCnot_pi_div_three`, `threeStateTwoQubitWitness`,
  `pureStateMediatorMatrix_threeStateTwoQubitWitness_rank`,
  `exists_pureStateMediatorMatrix_rank_three`,
  `centeredMediatorMatrix_threeStateTwoQubitWitness_rank`,
  `augmentedMediatorMatrix_threeStateTwoQubitWitness_rank`,
  `pairedMediatorDiffMatrix_twoQubitWitness_rank`, `pureStateMediatorMatrix_pairwise_rank_eq_one`,
  `centeredMediatorMatrix_pairwise_rank_eq_zero`.
- **Normal-equation identifiability & basis invariance**: `pureStateOutcomeDesign`,
  `pureStateReducedDesign`, `pureStateReparamMatrix`, `pureStateReparamRightInv`,
  `pureStateReparamMatrix_mul_rightInv`, `pureStateReparamMatrix_mulVec`,
  `pureStateOutcomeDesign_eq_mul_reparam`, `pureState_normalEq_reparam_unique`,
  `pureState_directEffect_identifiable`, `pureState_totalIndirectEffect_identifiable`,
  `PureStateMediatorBasis`, `pureStateBasisDesign`, `pureStateBasisIndirectEffect`,
  `pureStateBasisTransition`, `pureStateBasisTransitionInv`,
  `pureStateBasisDesign_eq_mul_transition`, `isUnit_det_gramMatrix_pureStateBasisDesign_iff`,
  `pureStateBasis_directEffect_invariant`, `pureStateBasis_indirectEffect_invariant`,
  `pureStateKernelVec`, `pureStateOutcomeDesign_mulVec_kernelVec`,
  `pureState_individual_beta_nonidentifiable`, `exists_pureStateReducedDesign_fullRank_witness`.

## Source correspondence

- `arXiv:2603.16321v1`, Appendix D.2, Lemma `lem:rank_deficiency` (*Mediator Rank Deficiency*):
  `pureStateMediatorMatrix`, `centeredMediatorMatrix`, `pairedMediatorDiffMatrix`,
  `augmentedMediatorMatrix`, sharp pure-state rank bounds, and two- and four-qubit witnesses.
- `arXiv:2603.16321v1`, Appendix D.2, Proposition `prop:identifiable_indirect` (*Identifiability of
  Total Indirect Effect*): `pureStateOutcomeDesign`, `pureStateReducedDesign`,
  `pureStateReparamMatrix`, `pureState_normalEq_reparam_unique`,
  `pureState_directEffect_identifiable`, `pureState_totalIndirectEffect_identifiable`,
  `PureStateMediatorBasis`, `pureStateBasis_directEffect_invariant`,
  `pureStateBasis_indirectEffect_invariant`, and `pureState_individual_beta_nonidentifiable`.

## Formalization notes

- `arXiv:2603.16321v1`, Appendix D.2, Lemma `lem:rank_deficiency` writes $\mathrm{rank}(\bm{M}) = 2$
  for pure quantum states due to $I(A{:}B) = 2 S_A$ and $L_A = 1 - \gamma_A$. Because
  $L_A = 1 - \gamma_A$ is affine ($\gamma_A + L_A = 1$) rather than homogeneous linear, the
  uncentered $m \times 4$ pure-state mediator matrix satisfies the sharp upper bound
  $\mathrm{rank}(\bm{M}) \le 3$ and attains rank $3$ on three normalized two-qubit circuit states
  (`threeStateTwoQubitWitness`), while on four-qubit `pairwise` circuit states every row is
  $(0, 1, 0, 0)$ so the uncentered rank is $1$ and the centered rank is $0$. After column-centering
  ($\widetilde{\bm{M}}$), taking paired differences ($\Delta \bm{M}$), or prepending the intercept
  column ($[\mathbf{1}, \bm{M}]$), the affine constant is absorbed and the sharp upper bounds
  $\mathrm{rank}(\widetilde{\bm{M}}) \le 2$, $\mathrm{rank}(\Delta \bm{M}) \le 2$, and
  $\mathrm{rank}([\mathbf{1}, \bm{M}]) \le 3$ hold for all normalized pure states and are attained
  on `threeStateTwoQubitWitness`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2603_16321

/-! ### Section 1: Pure-State Mediator Matrices and Sharp Rank Upper Bounds -/

section MediatorRankBounds

/-- Uncentered $m \times 4$ pure-state quantum mediator matrix with rows $M(\psi_i)$. -/
noncomputable def pureStateMediatorMatrix {ι : Type*} {n : ℕ}
    (ψ : ι → QuantumInformation.QubitSpace n) : Matrix ι (Fin 4) ℝ :=
  Matrix.of fun i k ↦ mediatorVector (ψ i) k

/-- Definitional equality for `pureStateMediatorMatrix`. -/
lemma pureStateMediatorMatrix_def {ι : Type*} {n : ℕ} (ψ : ι → QuantumInformation.QubitSpace n) :
    pureStateMediatorMatrix ψ = Matrix.of fun i k ↦ mediatorVector (ψ i) k := by rfl

@[simp, grind =] lemma pureStateMediatorMatrix_apply {ι : Type*} {n : ℕ}
    (ψ : ι → QuantumInformation.QubitSpace n) (i : ι) (k : Fin 4) :
    pureStateMediatorMatrix ψ i k = mediatorVector (ψ i) k := by rfl

/-- Column-centered $m \times 4$ quantum mediator matrix $\widetilde{\bm{M}}$ subtracting the
empirical column mean $|\iota|^{-1} \sum_{j \in \iota} M_k(\psi_j)$ from each entry. -/
noncomputable def centeredMediatorMatrix {ι : Type*} [Fintype ι] {n : ℕ}
    (ψ : ι → QuantumInformation.QubitSpace n) : Matrix ι (Fin 4) ℝ :=
  Matrix.of fun i k ↦
    mediatorVector (ψ i) k - (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, mediatorVector (ψ j) k

/-- Definitional equality for `centeredMediatorMatrix`. -/
lemma centeredMediatorMatrix_def {ι : Type*} [Fintype ι] {n : ℕ}
    (ψ : ι → QuantumInformation.QubitSpace n) :
    centeredMediatorMatrix ψ = Matrix.of fun i k ↦
      mediatorVector (ψ i) k - (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, mediatorVector (ψ j) k := by rfl

@[simp, grind =] lemma centeredMediatorMatrix_apply {ι : Type*} [Fintype ι] {n : ℕ}
    (ψ : ι → QuantumInformation.QubitSpace n) (i : ι) (k : Fin 4) :
    centeredMediatorMatrix ψ i k =
      mediatorVector (ψ i) k - (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, mediatorVector (ψ j) k := by rfl

/-- Paired mediator difference matrix $\Delta \bm{M}$ with rows $M(\psi_{1,i}) - M(\psi_{0,i})$. -/
noncomputable def pairedMediatorDiffMatrix {ι : Type*} {n : ℕ}
    (ψ₀ ψ₁ : ι → QuantumInformation.QubitSpace n) : Matrix ι (Fin 4) ℝ :=
  Matrix.of fun i k ↦ mediatorVector (ψ₁ i) k - mediatorVector (ψ₀ i) k

/-- Definitional equality for `pairedMediatorDiffMatrix`. -/
lemma pairedMediatorDiffMatrix_def {ι : Type*} {n : ℕ}
    (ψ₀ ψ₁ : ι → QuantumInformation.QubitSpace n) :
    pairedMediatorDiffMatrix ψ₀ ψ₁ =
      Matrix.of fun i k ↦ mediatorVector (ψ₁ i) k - mediatorVector (ψ₀ i) k := by rfl

@[simp, grind =] lemma pairedMediatorDiffMatrix_apply {ι : Type*} {n : ℕ}
    (ψ₀ ψ₁ : ι → QuantumInformation.QubitSpace n) (i : ι) (k : Fin 4) :
    pairedMediatorDiffMatrix ψ₀ ψ₁ i k = mediatorVector (ψ₁ i) k - mediatorVector (ψ₀ i) k := by rfl

/-- Intercept-augmented $m \times 5$ pure-state mediator matrix $[\mathbf{1}, \bm{M}]$. -/
noncomputable def augmentedMediatorMatrix {ι : Type*} {n : ℕ}
    (ψ : ι → QuantumInformation.QubitSpace n) : Matrix ι (Fin 5) ℝ :=
  Matrix.of fun i ↦ Fin.cons 1 (mediatorVector (ψ i))

/-- Definitional equality for `augmentedMediatorMatrix`. -/
lemma augmentedMediatorMatrix_def {ι : Type*} {n : ℕ} (ψ : ι → QuantumInformation.QubitSpace n) :
    augmentedMediatorMatrix ψ = Matrix.of fun i ↦ Fin.cons 1 (mediatorVector (ψ i)) := by rfl

@[simp, grind =] lemma augmentedMediatorMatrix_apply {ι : Type*} {n : ℕ}
    (ψ : ι → QuantumInformation.QubitSpace n) (i : ι) (k : Fin 5) :
    augmentedMediatorMatrix ψ i k = (Fin.cons 1 (mediatorVector (ψ i)) : Fin 5 → ℝ) k := by rfl

/-- For any family of normalized pure $n$-qubit states $\psi$, the uncentered mediator matrix
`pureStateMediatorMatrix ψ` has rank at most $3$. -/
theorem pureStateMediatorMatrix_rank_le_three {ι : Type*} {n : ℕ}
    {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i)) :
    (pureStateMediatorMatrix ψ).rank ≤ 3 := by
  rw [Matrix.rank_le_iff_exists_eq_mul]
  refine ⟨Matrix.of fun i ↦ ![1, entanglementEntropy (ψ i), subsystemPurity (ψ i)],
    Matrix.of ![![0, 0, 1, 0], ![1, 0, 0, 2], ![0, 1, -1, 0]], ?_⟩
  ext i k; rw [pureStateMediatorMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases k <;> simp [subsystemLinearEntropy_eq_one_sub_subsystemPurity,
    bipartiteMutualInfo_eq_two_mul_entanglementEntropy (hψ i), sub_eq_add_neg, mul_comm]

/-- For any finite family of normalized pure $n$-qubit states $\psi$, the column-centered mediator
matrix `centeredMediatorMatrix ψ` has rank at most $2$. -/
theorem centeredMediatorMatrix_rank_le_two {ι : Type*} [Fintype ι] {n : ℕ}
    {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i)) :
    (centeredMediatorMatrix ψ).rank ≤ 2 := by
  rw [Matrix.rank_le_iff_exists_eq_mul]
  let sBar : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, entanglementEntropy (ψ j)
  let gBar : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, subsystemPurity (ψ j)
  refine ⟨Matrix.of fun i ↦ ![entanglementEntropy (ψ i) - sBar, subsystemPurity (ψ i) - gBar],
    Matrix.of ![![1, 0, 0, 2], ![0, 1, -1, 0]], ?_⟩
  ext i k
  have hne : Nonempty ι := ⟨i⟩
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero ι _ hne)
  rw [centeredMediatorMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases k
  · simp [sBar]
  · simp [gBar]
  · simp only [Fin.reduceFinMk, mediatorVector_two,
      subsystemLinearEntropy_eq_one_sub_subsystemPurity, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, gBar]
    rw [mul_sub, inv_mul_cancel₀ hcard]; ring
  · have hsum : (∑ j : ι, bipartiteMutualInfo (ψ j)) = 2 * ∑ j : ι, entanglementEntropy (ψ j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ bipartiteMutualInfo_eq_two_mul_entanglementEntropy (hψ j)
    simp only [Fin.reduceFinMk, mediatorVector_three,
      bipartiteMutualInfo_eq_two_mul_entanglementEntropy (hψ i), hsum, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sBar]
    ring

/-- For any two families of normalized pure $n$-qubit states $\psi_0, \psi_1$, the paired mediator
difference matrix `pairedMediatorDiffMatrix ψ₀ ψ₁` has rank at most $2$. -/
theorem pairedMediatorDiffMatrix_rank_le_two {ι : Type*} {n : ℕ}
    {ψ₀ ψ₁ : ι → QuantumInformation.QubitSpace n}
    (hψ₀ : ∀ i, QuantumInformation.IsNormalizedState (ψ₀ i))
    (hψ₁ : ∀ i, QuantumInformation.IsNormalizedState (ψ₁ i)) :
    (pairedMediatorDiffMatrix ψ₀ ψ₁).rank ≤ 2 := by
  rw [Matrix.rank_le_iff_exists_eq_mul]
  refine ⟨Matrix.of fun i ↦ ![entanglementEntropy (ψ₁ i) - entanglementEntropy (ψ₀ i),
    subsystemPurity (ψ₁ i) - subsystemPurity (ψ₀ i)],
    Matrix.of ![![1, 0, 0, 2], ![0, 1, -1, 0]], ?_⟩
  ext i k; rw [pairedMediatorDiffMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases k
  · simp
  · simp
  · simp only [Fin.reduceFinMk, mediatorVector_two,
      subsystemLinearEntropy_eq_one_sub_subsystemPurity, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.reduceFinMk, mediatorVector_three,
      bipartiteMutualInfo_eq_two_mul_entanglementEntropy (hψ₀ i),
      bipartiteMutualInfo_eq_two_mul_entanglementEntropy (hψ₁ i), Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- For any family of normalized pure $n$-qubit states $\psi$, the intercept-augmented $m \times 5$
mediator matrix `augmentedMediatorMatrix ψ` has rank at most $3$. -/
theorem augmentedMediatorMatrix_rank_le_three {ι : Type*} {n : ℕ}
    {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i)) :
    (augmentedMediatorMatrix ψ).rank ≤ 3 := by
  rw [Matrix.rank_le_iff_exists_eq_mul]
  refine ⟨Matrix.of fun i ↦ ![1, entanglementEntropy (ψ i), subsystemPurity (ψ i)],
    Matrix.of ![![1, 0, 0, 1, 0], ![0, 1, 0, 0, 2], ![0, 0, 1, -1, 0]], ?_⟩
  ext i k; rw [augmentedMediatorMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases k
  · simp
  · change mediatorVector (ψ i) 0 = _; simp
  · change mediatorVector (ψ i) 1 = _; simp
  · change mediatorVector (ψ i) 2 = _
    simp [subsystemLinearEntropy_eq_one_sub_subsystemPurity, sub_eq_add_neg]
  · change mediatorVector (ψ i) 3 = _
    simp [bipartiteMutualInfo_eq_two_mul_entanglementEntropy (hψ i), mul_comm]

end MediatorRankBounds

/-! ### Section 2: Genuine Quantum Circuit Witnesses and Rank Counterexamples -/

section QuantumCircuitRankWitnesses

private lemma vonNeumannEntropy_diagonal_real {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) :
    (Matrix.diagonal fun i : α ↦ (d i : ℂ)).vonNeumannEntropy =
      ∑ i : α, Real.negMulLog (d i) := by
  set D : Matrix α α ℂ := Matrix.diagonal fun i : α ↦ (d i : ℂ)
  have hD : D.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [D]
    · simp [D, h, Ne.symm h]
  have hdiag : ∀ i : α, (cfc Real.negMulLog D) i i = (Real.negMulLog (d i) : ℂ) := by
    intro i
    let e : EuclideanSpace ℂ α := EuclideanSpace.single i 1
    have he : Matrix.toEuclideanLin D e = (d i : ℂ) • e := by
      ext j; simp [D, e, Matrix.mulVec_single, Pi.single_apply, eq_comm]
    have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.negMulLog he
    simpa [e, Matrix.mulVec_single] using congrArg (fun v : EuclideanSpace ℂ α ↦ v.ofLp i) hcfc
  rw [Matrix.vonNeumannEntropy_def, Matrix.trace]
  simp only [Matrix.diag_apply, hdiag, ← Complex.ofReal_sum, RCLike.re_to_complex,
    Complex.ofReal_re]

private def leftBitTwoEquiv : (Fin (leftQubitCount 2) → Bool) ≃ Bool where
  toFun f := f ⟨0, by simp⟩
  invFun b _ := b
  left_inv f := funext fun i ↦ by
    rw [show i = ⟨0, by simp⟩ from Fin.ext (by have := i.isLt; simp at this; omega)]
  right_inv _ := rfl

private lemma cos_sq_pi_div_six : Real.cos (Real.pi / 3 / 2) ^ 2 = 3 / 4 := by
  rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six, div_pow,
    Real.sq_sqrt (by norm_num)]; norm_num

private lemma sin_sq_pi_div_six : Real.sin (Real.pi / 3 / 2) ^ 2 = 1 / 4 := by
  rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]; norm_num

/-- Reduced subsystem purity $\gamma_A = 5 / 8$ of `ryCnotTwoQubitState (Real.pi / 3)`. -/
theorem subsystemPurity_ryCnot_pi_div_three :
    subsystemPurity (ryCnotTwoQubitState (Real.pi / 3)) = 5 / 8 := by
  rw [subsystemPurity_def, partialTraceRight_ryCnotTwoQubitState, Matrix.purity_def,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ← leftBitTwoEquiv.symm.sum_comp,
    Fintype.sum_bool]
  simp only [leftBitTwoEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte, Bool.false_eq_true,
    sin_sq_pi_div_six, cos_sq_pi_div_six]; norm_num

/-- Subsystem linear entropy $L_A = 3 / 8$ of `ryCnotTwoQubitState (Real.pi / 3)`. -/
theorem subsystemLinearEntropy_ryCnot_pi_div_three :
    subsystemLinearEntropy (ryCnotTwoQubitState (Real.pi / 3)) = 3 / 8 := by
  rw [subsystemLinearEntropy_eq_one_sub_subsystemPurity, subsystemPurity_ryCnot_pi_div_three]
  norm_num

/-- Base-$2$ entanglement entropy $S_A = 2 - \frac{3}{4}\frac{\log 3}{\log 2}$ of
`ryCnotTwoQubitState (Real.pi / 3)`. -/
theorem entanglementEntropy_ryCnot_pi_div_three :
    entanglementEntropy (ryCnotTwoQubitState (Real.pi / 3)) =
      2 - 3 / 4 * (Real.log 3 / Real.log 2) := by
  have hdiag : (bipartiteDensityMatrix (ryCnotTwoQubitState (Real.pi / 3))).partialTraceRight =
      Matrix.diagonal (fun xL : Fin (leftQubitCount 2) → Bool ↦
        (((if xL ⟨0, by simp⟩ then (1 / 4 : ℝ) else 3 / 4) : ℝ) : ℂ)) := by
    rw [partialTraceRight_ryCnotTwoQubitState, sin_sq_pi_div_six, cos_sq_pi_div_six]
    congr 1; ext xL; cases xL ⟨0, by simp⟩ <;> simp
  rw [entanglementEntropy_def, hdiag, Matrix.vonNeumannEntropyTwo_def,
    vonNeumannEntropy_diagonal_real, ← leftBitTwoEquiv.symm.sum_comp, Fintype.sum_bool]
  simp only [leftBitTwoEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte, Bool.false_eq_true,
    Real.negMulLog_def]
  have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog14 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hlog34, hlog14]; field_simp [(Real.log_pos one_lt_two).ne']; ring

/-- Strict inequality $\frac{3}{4} < S_A(\mathrm{ryCnotTwoQubitState}(\pi / 3))$ from $3^3 < 2^5$.
-/
theorem three_div_four_lt_entanglementEntropy_ryCnot_pi_div_three :
    3 / 4 < entanglementEntropy (ryCnotTwoQubitState (Real.pi / 3)) := by
  have hpow : Real.log ((3 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow; norm_num at hpow
  have hdiv : Real.log 3 / Real.log 2 < 5 / 3 := by
    rw [div_lt_div_iff₀ (Real.log_pos one_lt_two) (by norm_num)]; linarith
  rw [entanglementEntropy_ryCnot_pi_div_three]; linarith

/-- Three-state two-qubit pure circuit witness
$(|00\rangle, |\Phi^+\rangle, \mathrm{CNOT}_{0,1} R_{Y,0}(\pi / 3) |00\rangle)$. -/
noncomputable def threeStateTwoQubitWitness : Fin 3 → QuantumInformation.QubitSpace 2 :=
  ![zeroKet 2, bellCircuitState, ryCnotTwoQubitState (Real.pi / 3)]

/-- Definitional equality for `threeStateTwoQubitWitness`. -/
lemma threeStateTwoQubitWitness_def :
    threeStateTwoQubitWitness =
      ![zeroKet 2, bellCircuitState, ryCnotTwoQubitState (Real.pi / 3)] := by rfl

/-- Every state in `threeStateTwoQubitWitness` is normalized. -/
theorem isNormalizedState_threeStateTwoQubitWitness (i : Fin 3) :
    QuantumInformation.IsNormalizedState (threeStateTwoQubitWitness i) := by
  fin_cases i
  · exact isNormalizedState_zeroKet 2
  · exact isNormalizedState_bellCircuitState
  · exact isNormalizedState_ryCnotTwoQubitState (Real.pi / 3)

private lemma entanglementEntropy_zeroKet_two : entanglementEntropy (zeroKet 2) = 0 :=
  entanglementEntropy_of_isBipartiteProductState (isBipartiteProductState_zeroKet 2)

private lemma subsystemPurity_zeroKet_two : subsystemPurity (zeroKet 2) = 1 :=
  subsystemPurity_of_isBipartiteProductState (isBipartiteProductState_zeroKet 2)

private lemma subsystemLinearEntropy_zeroKet_two : subsystemLinearEntropy (zeroKet 2) = 0 :=
  subsystemLinearEntropy_of_isBipartiteProductState (isBipartiteProductState_zeroKet 2)

/-- On `threeStateTwoQubitWitness`, the uncentered $3 \times 4$ mediator matrix has rank $3$. -/
theorem pureStateMediatorMatrix_threeStateTwoQubitWitness_rank :
    (pureStateMediatorMatrix threeStateTwoQubitWitness).rank = 3 := by
  apply le_antisymm
    (pureStateMediatorMatrix_rank_le_three isNormalizedState_threeStateTwoQubitWitness)
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨Function.Embedding.refl (Fin 3), Fin.castLEEmb (by decide), ?_⟩
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Function.Embedding.refl_apply, Fin.coe_castLEEmb,
    Fin.castLE_zero, Fin.reduceCastLE, pureStateMediatorMatrix_apply, threeStateTwoQubitWitness_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mediatorVector_zero,
    mediatorVector_one, mediatorVector_two, entanglementEntropy_zeroKet_two,
    subsystemPurity_zeroKet_two, subsystemLinearEntropy_zeroKet_two,
    entanglementEntropy_bellCircuitState, subsystemPurity_bellCircuitState,
    subsystemLinearEntropy_bellCircuitState, subsystemPurity_ryCnot_pi_div_three,
    subsystemLinearEntropy_ryCnot_pi_div_three]
  linarith [three_div_four_lt_entanglementEntropy_ryCnot_pi_div_three]

/-- **Uncentered Pure-State Rank-Three Counterexample**: there exist three normalized two-qubit
circuit states whose uncentered mediator matrix has rank $3 \ne 2$. -/
theorem exists_pureStateMediatorMatrix_rank_three :
    ∃ ψ : Fin 3 → QuantumInformation.QubitSpace 2,
      (∀ i, QuantumInformation.IsNormalizedState (ψ i)) ∧
      (pureStateMediatorMatrix ψ).rank = 3 ∧ (pureStateMediatorMatrix ψ).rank ≠ 2 := by
  refine ⟨threeStateTwoQubitWitness, isNormalizedState_threeStateTwoQubitWitness,
    pureStateMediatorMatrix_threeStateTwoQubitWitness_rank, ?_⟩
  rw [pureStateMediatorMatrix_threeStateTwoQubitWitness_rank]; decide

/-- On `threeStateTwoQubitWitness`, the column-centered $3 \times 4$ mediator matrix attains the
sharp upper bound $\mathrm{rank}(\widetilde{\bm{M}}) = 2$. -/
theorem centeredMediatorMatrix_threeStateTwoQubitWitness_rank :
    (centeredMediatorMatrix threeStateTwoQubitWitness).rank = 2 := by
  apply le_antisymm
    (centeredMediatorMatrix_rank_le_two isNormalizedState_threeStateTwoQubitWitness)
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨Fin.castLEEmb (by decide), Fin.castLEEmb (by decide), ?_⟩
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Fin.coe_castLEEmb, Fin.castLE_zero, Fin.reduceCastLE,
    centeredMediatorMatrix_apply, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_three,
    threeStateTwoQubitWitness_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mediatorVector_zero, mediatorVector_one, entanglementEntropy_zeroKet_two,
    subsystemPurity_zeroKet_two, entanglementEntropy_bellCircuitState,
    subsystemPurity_bellCircuitState, subsystemPurity_ryCnot_pi_div_three]
  linarith [three_div_four_lt_entanglementEntropy_ryCnot_pi_div_three]

/-- On `threeStateTwoQubitWitness`, the intercept-augmented $3 \times 5$ mediator matrix attains
the sharp upper bound $\mathrm{rank}([\mathbf{1}, \bm{M}]) = 3$. -/
theorem augmentedMediatorMatrix_threeStateTwoQubitWitness_rank :
    (augmentedMediatorMatrix threeStateTwoQubitWitness).rank = 3 := by
  apply le_antisymm
    (augmentedMediatorMatrix_rank_le_three isNormalizedState_threeStateTwoQubitWitness)
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨Function.Embedding.refl (Fin 3), Fin.castLEEmb (by decide), ?_⟩
  rw [Matrix.det_fin_three]
  have hc1 : (1 : Fin 5) = (0 : Fin 4).succ := rfl
  have hc2 : (2 : Fin 5) = (1 : Fin 4).succ := rfl
  simp only [Matrix.submatrix_apply, Function.Embedding.refl_apply, Fin.coe_castLEEmb,
    Fin.castLE_zero, Fin.reduceCastLE, augmentedMediatorMatrix_apply, hc1, hc2, Fin.cons_zero,
    Fin.cons_succ, threeStateTwoQubitWitness_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mediatorVector_zero, mediatorVector_one, entanglementEntropy_zeroKet_two,
    subsystemPurity_zeroKet_two, entanglementEntropy_bellCircuitState,
    subsystemPurity_bellCircuitState, subsystemPurity_ryCnot_pi_div_three]
  linarith [three_div_four_lt_entanglementEntropy_ryCnot_pi_div_three]

/-- Paired two-qubit circuit states achieving $\mathrm{rank}(\Delta \bm{M}) = 2$. -/
theorem pairedMediatorDiffMatrix_twoQubitWitness_rank :
    (pairedMediatorDiffMatrix (![zeroKet 2, zeroKet 2])
      (![bellCircuitState, ryCnotTwoQubitState (Real.pi / 3)])).rank = 2 := by
  have hψ₀ : ∀ i : Fin 2, QuantumInformation.IsNormalizedState ((![zeroKet 2, zeroKet 2]) i) := by
    intro i; fin_cases i <;> exact isNormalizedState_zeroKet 2
  have hψ₁ : ∀ i : Fin 2, QuantumInformation.IsNormalizedState
      ((![bellCircuitState, ryCnotTwoQubitState (Real.pi / 3)]) i) := by
    intro i; fin_cases i
    · exact isNormalizedState_bellCircuitState
    · exact isNormalizedState_ryCnotTwoQubitState (Real.pi / 3)
  apply le_antisymm (pairedMediatorDiffMatrix_rank_le_two hψ₀ hψ₁)
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨Function.Embedding.refl (Fin 2), Fin.castLEEmb (by decide), ?_⟩
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Function.Embedding.refl_apply, Fin.coe_castLEEmb,
    Fin.castLE_zero, Fin.reduceCastLE, pairedMediatorDiffMatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mediatorVector_zero, mediatorVector_one, entanglementEntropy_zeroKet_two,
    subsystemPurity_zeroKet_two, entanglementEntropy_bellCircuitState,
    subsystemPurity_bellCircuitState, subsystemPurity_ryCnot_pi_div_three]
  linarith [three_div_four_lt_entanglementEntropy_ryCnot_pi_div_three]

/-- For any nonempty family of four-qubit `pairwise` circuit states, every row of
`pureStateMediatorMatrix` equals $(0, 1, 0, 0)$, so the uncentered mediator matrix has rank $1$. -/
theorem pureStateMediatorMatrix_pairwise_rank_eq_one {m : ℕ} {d : Fin (m + 1) → ℕ}
    {x : Fin (m + 1) → Fin 4 → ℝ} {params : (i : Fin (m + 1)) → Fin (d i) → Fin 4 → Fin 3 → ℝ}
    {ψ : Fin (m + 1) → QuantumInformation.QubitSpace 4}
    (hψ : ∀ i, ψ i = trainedCircuitState .pairwise (d i) (x i) (params i)) :
    (pureStateMediatorMatrix ψ).rank = 1 := by
  apply le_antisymm
  · rw [Matrix.rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of fun _ _ ↦ 1, Matrix.of ![![0, 1, 0, 0]], ?_⟩
    ext i k
    rw [pureStateMediatorMatrix_apply, hψ i, mediatorVector_pairwise, Matrix.mul_apply,
      Fin.sum_univ_one]
    fin_cases k <;> simp
  · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩,
      ⟨fun _ ↦ 1, fun a b _ ↦ Subsingleton.elim a b⟩, ?_⟩
    rw [Matrix.det_fin_one, Matrix.submatrix_apply]
    change pureStateMediatorMatrix ψ 0 1 ≠ 0; simp [hψ 0, subsystemPurity_pairwise_eq_one]

/-- For any family of four-qubit `pairwise` circuit states, the column-centered mediator matrix is
identically zero and therefore has rank $0$. -/
theorem centeredMediatorMatrix_pairwise_rank_eq_zero {m : ℕ} {d : Fin (m + 1) → ℕ}
    {x : Fin (m + 1) → Fin 4 → ℝ} {params : (i : Fin (m + 1)) → Fin (d i) → Fin 4 → Fin 3 → ℝ}
    {ψ : Fin (m + 1) → QuantumInformation.QubitSpace 4}
    (hψ : ∀ i, ψ i = trainedCircuitState .pairwise (d i) (x i) (params i)) :
    (centeredMediatorMatrix ψ).rank = 0 := by
  have hzero : centeredMediatorMatrix ψ = 0 := by
    ext i k
    have hcard : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [centeredMediatorMatrix_apply, Matrix.zero_apply, Fintype.card_fin]
    simp_rw [hψ, mediatorVector_pairwise]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hcard, sub_self]
  rw [hzero, Matrix.rank_zero]

end QuantumCircuitRankWitnesses

/-! ### Section 3: Outcome Design Reparameterization and Normal-Equation Identifiability -/

section NormalEquationIdentifiability

/-- Six-column pure-state outcome regression design matrix with rows
$(1, t_i, S_A(\psi_i), \gamma_A(\psi_i), L_A(\psi_i), I(A{:}B)(\psi_i))$. -/
noncomputable def pureStateOutcomeDesign {ι : Type*} {n : ℕ}
    (t : ι → ℝ) (ψ : ι → QuantumInformation.QubitSpace n) : Matrix ι (Fin 6) ℝ :=
  Matrix.of fun i ↦ ![1, t i, entanglementEntropy (ψ i), subsystemPurity (ψ i),
    subsystemLinearEntropy (ψ i), bipartiteMutualInfo (ψ i)]

/-- Definitional equality for `pureStateOutcomeDesign`. -/
lemma pureStateOutcomeDesign_def {ι : Type*} {n : ℕ}
    (t : ι → ℝ) (ψ : ι → QuantumInformation.QubitSpace n) :
    pureStateOutcomeDesign t ψ = Matrix.of fun i ↦ ![1, t i, entanglementEntropy (ψ i),
      subsystemPurity (ψ i), subsystemLinearEntropy (ψ i), bipartiteMutualInfo (ψ i)] := by rfl

@[simp, grind =] lemma pureStateOutcomeDesign_apply {ι : Type*} {n : ℕ}
    (t : ι → ℝ) (ψ : ι → QuantumInformation.QubitSpace n) (i : ι) (k : Fin 6) :
    pureStateOutcomeDesign t ψ i k = (![1, t i, entanglementEntropy (ψ i), subsystemPurity (ψ i),
      subsystemLinearEntropy (ψ i), bipartiteMutualInfo (ψ i)] : Fin 6 → ℝ) k := by rfl

/-- Four-column reduced pure-state outcome design matrix with rows
$(1, t_i, S_A(\psi_i), \gamma_A(\psi_i))$. -/
noncomputable def pureStateReducedDesign {ι : Type*} {n : ℕ}
    (t : ι → ℝ) (ψ : ι → QuantumInformation.QubitSpace n) : Matrix ι (Fin 4) ℝ :=
  Matrix.of fun i ↦ ![1, t i, entanglementEntropy (ψ i), subsystemPurity (ψ i)]

/-- Definitional equality for `pureStateReducedDesign`. -/
lemma pureStateReducedDesign_def {ι : Type*} {n : ℕ}
    (t : ι → ℝ) (ψ : ι → QuantumInformation.QubitSpace n) :
    pureStateReducedDesign t ψ =
      Matrix.of fun i ↦ ![1, t i, entanglementEntropy (ψ i), subsystemPurity (ψ i)] := by rfl

@[simp, grind =] lemma pureStateReducedDesign_apply {ι : Type*} {n : ℕ}
    (t : ι → ℝ) (ψ : ι → QuantumInformation.QubitSpace n) (i : ι) (k : Fin 4) :
    pureStateReducedDesign t ψ i k =
      (![1, t i, entanglementEntropy (ψ i), subsystemPurity (ψ i)] : Fin 4 → ℝ) k := by rfl

/-- Surjective $4 \times 6$ linear reparameterization matrix $R$ mapping $(1, t, S_A, \gamma_A)$ to
$(1, t, S_A, \gamma_A, 1 - \gamma_A, 2 S_A)$. -/
def pureStateReparamMatrix : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of ![![1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 2], ![0, 0, 0, 1, -1, 0]]

/-- Definitional equality for `pureStateReparamMatrix`. -/
lemma pureStateReparamMatrix_def :
    pureStateReparamMatrix = Matrix.of
      ![![1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 2], ![0, 0, 0, 1, -1, 0]] := by
  rfl

@[simp, grind =] lemma pureStateReparamMatrix_apply (i : Fin 4) (j : Fin 6) :
    pureStateReparamMatrix i j = (![![1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 2],
      ![0, 0, 0, 1, -1, 0]] : Fin 4 → Fin 6 → ℝ) i j := by rfl

/-- Canonical $6 \times 4$ right inverse of `pureStateReparamMatrix`. -/
def pureStateReparamRightInv : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 0],
    ![0, 0, 0, 0]]

/-- Definitional equality for `pureStateReparamRightInv`. -/
lemma pureStateReparamRightInv_def :
    pureStateReparamRightInv = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
      ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]] := by rfl

@[simp, grind =] lemma pureStateReparamRightInv_apply (i : Fin 6) (j : Fin 4) :
    pureStateReparamRightInv i j = (![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
      ![0, 0, 0, 0], ![0, 0, 0, 0]] : Fin 6 → Fin 4 → ℝ) i j := by rfl

/-- `pureStateReparamRightInv` is a right inverse of `pureStateReparamMatrix`. -/
theorem pureStateReparamMatrix_mul_rightInv :
    pureStateReparamMatrix * pureStateReparamRightInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six]

/-- Action of `pureStateReparamMatrix` on a 6-parameter outcome vector $\theta$. -/
theorem pureStateReparamMatrix_mulVec (θ : Fin 6 → ℝ) :
    pureStateReparamMatrix *ᵥ θ = ![θ 0 + θ 4, θ 1, θ 2 + 2 * θ 5, θ 3 - θ 4] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, ← sub_eq_add_neg]

/-- For normalized pure $n$-qubit states $\psi_i$, the 6-column outcome design matrix factors as
`pureStateOutcomeDesign t ψ = pureStateReducedDesign t ψ * pureStateReparamMatrix`. -/
theorem pureStateOutcomeDesign_eq_mul_reparam {ι : Type*} {n : ℕ}
    (t : ι → ℝ) {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i)) :
    pureStateOutcomeDesign t ψ = pureStateReducedDesign t ψ * pureStateReparamMatrix := by
  ext i k; rw [pureStateOutcomeDesign_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases k <;> simp [subsystemLinearEntropy_eq_one_sub_subsystemPurity,
    bipartiteMutualInfo_eq_two_mul_entanglementEntropy (hψ i), sub_eq_add_neg, mul_comm]

/-- For normalized pure $n$-qubit states, `pureStateOutcomeDesign t ψ` has rank at most $4$. -/
theorem pureStateOutcomeDesign_rank_le_four {ι : Type*} {n : ℕ}
    (t : ι → ℝ) {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i)) :
    (pureStateOutcomeDesign t ψ).rank ≤ 4 :=
  (Matrix.rank_le_iff_exists_eq_mul _ 4).mpr
    ⟨pureStateReducedDesign t ψ, pureStateReparamMatrix, pureStateOutcomeDesign_eq_mul_reparam t hψ⟩

/-- Lifting the reduced 4-column OLS estimator via `pureStateReparamRightInv` yields a global OLS
minimizer for `pureStateOutcomeDesign t ψ`. -/
theorem isMinOn_olsObjective_pureStateReparamRightInv {ι : Type*} [Fintype ι] {n : ℕ}
    {t : ι → ℝ} {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i))
    (hZ : IsUnit (ProbabilityTheory.gramMatrix (pureStateReducedDesign t ψ)).det) (y : ι → ℝ) :
    IsMinOn (ProbabilityTheory.olsObjective (pureStateOutcomeDesign t ψ) y) Set.univ
      (pureStateReparamRightInv *ᵥ
        ProbabilityTheory.multipleOlsEstimate (pureStateReducedDesign t ψ) y) := by
  rw [ProbabilityTheory.isMinOn_olsObjective_iff_normalEq,
    pureStateOutcomeDesign_eq_mul_reparam t hψ, ProbabilityTheory.gramMatrix_def,
    Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  have hmul : (pureStateReducedDesign t ψ * pureStateReparamMatrix) *ᵥ
      (pureStateReparamRightInv *ᵥ
        ProbabilityTheory.multipleOlsEstimate (pureStateReducedDesign t ψ) y) =
      pureStateReducedDesign t ψ *ᵥ
        ProbabilityTheory.multipleOlsEstimate (pureStateReducedDesign t ψ) y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, pureStateReparamMatrix_mul_rightInv, Matrix.mul_one]
  rw [hmul, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (pureStateReducedDesign t ψ)ᵀ,
    ← ProbabilityTheory.gramMatrix_def,
    ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate hZ y, Matrix.mulVec_mulVec]

/-- **Composite Parameter Uniqueness under Pure States**: when `pureStateReducedDesign t ψ` has
invertible Gram matrix, every 6-column normal-equation solution maps under `pureStateReparamMatrix`
to `multipleOlsEstimate (pureStateReducedDesign t ψ) y`. -/
theorem pureState_normalEq_reparam_unique {ι : Type*} [Fintype ι] {n : ℕ}
    {t : ι → ℝ} {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i))
    (hZ : IsUnit (ProbabilityTheory.gramMatrix (pureStateReducedDesign t ψ)).det)
    {y : ι → ℝ} {θ_hat : Fin 6 → ℝ}
    (h_norm : ProbabilityTheory.gramMatrix (pureStateOutcomeDesign t ψ) *ᵥ θ_hat =
      (pureStateOutcomeDesign t ψ)ᵀ *ᵥ y) :
    pureStateReparamMatrix *ᵥ θ_hat =
      ProbabilityTheory.multipleOlsEstimate (pureStateReducedDesign t ψ) y := by
  rw [pureStateOutcomeDesign_eq_mul_reparam t hψ] at h_norm
  exact ProbabilityTheory.mulVec_eq_multipleOlsEstimate_of_mul_rightInv
    pureStateReparamMatrix_mul_rightInv hZ h_norm

/-- **Identifiability of Direct Effect $\hat{\tau}$ under Pure States**: every 6-column
normal-equation solution `θ_hat` satisfies
`θ_hat 1 = multipleOlsEstimate (pureStateReducedDesign t ψ) y 1`, and any two global OLS minimizers
have identical coordinate `1`. -/
theorem pureState_directEffect_identifiable {ι : Type*} [Fintype ι] {n : ℕ}
    {t : ι → ℝ} {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i))
    (hZ : IsUnit (ProbabilityTheory.gramMatrix (pureStateReducedDesign t ψ)).det) (y : ι → ℝ) :
    (∀ θ_hat : Fin 6 → ℝ,
      ProbabilityTheory.gramMatrix (pureStateOutcomeDesign t ψ) *ᵥ θ_hat =
        (pureStateOutcomeDesign t ψ)ᵀ *ᵥ y →
      θ_hat 1 = ProbabilityTheory.multipleOlsEstimate (pureStateReducedDesign t ψ) y 1) ∧
    (∀ θ₁ θ₂ : Fin 6 → ℝ,
      IsMinOn (ProbabilityTheory.olsObjective (pureStateOutcomeDesign t ψ) y) Set.univ θ₁ →
      IsMinOn (ProbabilityTheory.olsObjective (pureStateOutcomeDesign t ψ) y) Set.univ θ₂ →
      θ₁ 1 = θ₂ 1) := by
  have hnorm_eq : ∀ θ_hat : Fin 6 → ℝ,
      ProbabilityTheory.gramMatrix (pureStateOutcomeDesign t ψ) *ᵥ θ_hat =
        (pureStateOutcomeDesign t ψ)ᵀ *ᵥ y →
      θ_hat 1 = ProbabilityTheory.multipleOlsEstimate (pureStateReducedDesign t ψ) y 1 := by
    intro θ_hat h_norm
    have hrep := congrFun (pureState_normalEq_reparam_unique hψ hZ h_norm) 1
    rwa [pureStateReparamMatrix_mulVec, Matrix.cons_val_one, Matrix.cons_val_zero] at hrep
  refine ⟨hnorm_eq, fun θ₁ θ₂ hmin₁ hmin₂ ↦ ?_⟩
  rw [ProbabilityTheory.isMinOn_olsObjective_iff_normalEq] at hmin₁ hmin₂
  rw [hnorm_eq θ₁ hmin₁, hnorm_eq θ₂ hmin₂]

/-- **Identifiability of Total Indirect Effect $\widehat{\mathrm{NIE}}$ under Pure States**: under
$\alpha_3 = 2 \alpha_0$ and $\alpha_2 = -\alpha_1$, every 6-column normal-equation solution `θ_hat`
(and every global OLS minimizer) yields the unique total indirect effect
$\alpha_0 \hat{\varphi}_2 + \alpha_1 \hat{\varphi}_3$. -/
theorem pureState_totalIndirectEffect_identifiable {ι : Type*} [Fintype ι] {n : ℕ}
    {t : ι → ℝ} {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i))
    (hZ : IsUnit (ProbabilityTheory.gramMatrix (pureStateReducedDesign t ψ)).det)
    (y : ι → ℝ) {α : Fin 4 → ℝ} (hMutual : α 3 = 2 * α 0) (hLinear : α 2 = -α 1) :
    (∀ θ_hat : Fin 6 → ℝ,
      ProbabilityTheory.gramMatrix (pureStateOutcomeDesign t ψ) *ᵥ θ_hat =
        (pureStateOutcomeDesign t ψ)ᵀ *ᵥ y →
      (∑ k : Fin 4, α k * θ_hat k.succ.succ) =
        α 0 * ProbabilityTheory.multipleOlsEstimate (pureStateReducedDesign t ψ) y 2 +
          α 1 * ProbabilityTheory.multipleOlsEstimate (pureStateReducedDesign t ψ) y 3) ∧
    (∀ θ₁ θ₂ : Fin 6 → ℝ,
      IsMinOn (ProbabilityTheory.olsObjective (pureStateOutcomeDesign t ψ) y) Set.univ θ₁ →
      IsMinOn (ProbabilityTheory.olsObjective (pureStateOutcomeDesign t ψ) y) Set.univ θ₂ →
      (∑ k : Fin 4, α k * θ₁ k.succ.succ) = ∑ k : Fin 4, α k * θ₂ k.succ.succ) := by
  have hnorm_eq : ∀ θ_hat : Fin 6 → ℝ,
      ProbabilityTheory.gramMatrix (pureStateOutcomeDesign t ψ) *ᵥ θ_hat =
        (pureStateOutcomeDesign t ψ)ᵀ *ᵥ y →
      (∑ k : Fin 4, α k * θ_hat k.succ.succ) =
        α 0 * ProbabilityTheory.multipleOlsEstimate (pureStateReducedDesign t ψ) y 2 +
          α 1 * ProbabilityTheory.multipleOlsEstimate (pureStateReducedDesign t ψ) y 3 := by
    intro θ_hat h_norm
    have hrep := pureState_normalEq_reparam_unique hψ hZ h_norm
    have h2 := congrFun hrep 2
    have h3 := congrFun hrep 3
    rw [pureStateReparamMatrix_mulVec] at h2 h3
    simp only [Matrix.cons_val] at h2 h3
    rw [pureState_indirectEffect_reparameterization α (fun k ↦ θ_hat k.succ.succ) hMutual hLinear,
      show ((0 : Fin 4).succ.succ : Fin 6) = 2 from rfl,
      show ((1 : Fin 4).succ.succ : Fin 6) = 3 from rfl,
      show ((2 : Fin 4).succ.succ : Fin 6) = 4 from rfl,
      show ((3 : Fin 4).succ.succ : Fin 6) = 5 from rfl, h2, h3]
  refine ⟨hnorm_eq, fun θ₁ θ₂ hmin₁ hmin₂ ↦ ?_⟩
  rw [ProbabilityTheory.isMinOn_olsObjective_iff_normalEq] at hmin₁ hmin₂
  rw [hnorm_eq θ₁ hmin₁, hnorm_eq θ₂ hmin₂]

end NormalEquationIdentifiability

/-! ### Section 4: Four-Basis Invariance and Individual-Coefficient Non-Identifiability -/

section BasisInvarianceAndKernel

/-- The four valid two-mediator pure-state bases pairing $\{S_A, I(A{:}B)\}$ with
$\{\gamma_A, L_A\}$. -/
inductive PureStateMediatorBasis
  /-- Independent basis $(S_A, \gamma_A)$ at mediator indices $(0, 1)$. -/
  | entropyPurity
  /-- Independent basis $(S_A, L_A)$ at mediator indices $(0, 2)$. -/
  | entropyLinear
  /-- Independent basis $(I(A{:}B), \gamma_A)$ at mediator indices $(3, 1)$. -/
  | mutualPurity
  /-- Independent basis $(I(A{:}B), L_A)$ at mediator indices $(3, 2)$. -/
  | mutualLinear
  deriving DecidableEq, Repr

/-- Index in `Fin 4` of the first (entropy-family) mediator in `PureStateMediatorBasis`. -/
def PureStateMediatorBasis.firstIdx : PureStateMediatorBasis → Fin 4
  | .entropyPurity | .entropyLinear => 0
  | .mutualPurity | .mutualLinear => 3

@[simp, grind =] lemma PureStateMediatorBasis.firstIdx_entropyPurity :
    PureStateMediatorBasis.entropyPurity.firstIdx = 0 := by rfl

@[simp, grind =] lemma PureStateMediatorBasis.firstIdx_entropyLinear :
    PureStateMediatorBasis.entropyLinear.firstIdx = 0 := by rfl

@[simp, grind =] lemma PureStateMediatorBasis.firstIdx_mutualPurity :
    PureStateMediatorBasis.mutualPurity.firstIdx = 3 := by rfl

@[simp, grind =] lemma PureStateMediatorBasis.firstIdx_mutualLinear :
    PureStateMediatorBasis.mutualLinear.firstIdx = 3 := by rfl

/-- Index in `Fin 4` of the second (purity-family) mediator in `PureStateMediatorBasis`. -/
def PureStateMediatorBasis.secondIdx : PureStateMediatorBasis → Fin 4
  | .entropyPurity | .mutualPurity => 1
  | .entropyLinear | .mutualLinear => 2

@[simp, grind =] lemma PureStateMediatorBasis.secondIdx_entropyPurity :
    PureStateMediatorBasis.entropyPurity.secondIdx = 1 := by rfl

@[simp, grind =] lemma PureStateMediatorBasis.secondIdx_entropyLinear :
    PureStateMediatorBasis.entropyLinear.secondIdx = 2 := by rfl

@[simp, grind =] lemma PureStateMediatorBasis.secondIdx_mutualPurity :
    PureStateMediatorBasis.mutualPurity.secondIdx = 1 := by rfl

@[simp, grind =] lemma PureStateMediatorBasis.secondIdx_mutualLinear :
    PureStateMediatorBasis.mutualLinear.secondIdx = 2 := by rfl

/-- Four-column OLS design matrix $(1, t_i, M_{i, b_1}, M_{i, b_2})$ for basis `b`. -/
noncomputable def pureStateBasisDesign {ι : Type*} {n : ℕ} (b : PureStateMediatorBasis)
    (t : ι → ℝ) (ψ : ι → QuantumInformation.QubitSpace n) : Matrix ι (Fin 4) ℝ :=
  Matrix.of fun i ↦ ![1, t i, mediatorVector (ψ i) b.firstIdx, mediatorVector (ψ i) b.secondIdx]

/-- Definitional equality for `pureStateBasisDesign`. -/
lemma pureStateBasisDesign_def {ι : Type*} {n : ℕ} (b : PureStateMediatorBasis)
    (t : ι → ℝ) (ψ : ι → QuantumInformation.QubitSpace n) :
    pureStateBasisDesign b t ψ = Matrix.of fun i ↦
      ![1, t i, mediatorVector (ψ i) b.firstIdx, mediatorVector (ψ i) b.secondIdx] := by rfl

@[simp, grind =] lemma pureStateBasisDesign_apply {ι : Type*} {n : ℕ} (b : PureStateMediatorBasis)
    (t : ι → ℝ) (ψ : ι → QuantumInformation.QubitSpace n) (i : ι) (k : Fin 4) :
    pureStateBasisDesign b t ψ i k = (![1, t i, mediatorVector (ψ i) b.firstIdx,
      mediatorVector (ψ i) b.secondIdx] : Fin 4 → ℝ) k := by rfl

/-- Two-mediator total indirect effect $\alpha_{b_1} \varphi_2 + \alpha_{b_2} \varphi_3$ in basis
`b`. -/
def pureStateBasisIndirectEffect (b : PureStateMediatorBasis) (α φ : Fin 4 → ℝ) : ℝ :=
  α b.firstIdx * φ 2 + α b.secondIdx * φ 3

/-- Definitional equality for `pureStateBasisIndirectEffect`. -/
lemma pureStateBasisIndirectEffect_def (b : PureStateMediatorBasis) (α φ : Fin 4 → ℝ) :
    pureStateBasisIndirectEffect b α φ = α b.firstIdx * φ 2 + α b.secondIdx * φ 3 := by rfl

@[simp, grind =] lemma pureStateBasisIndirectEffect_apply (b : PureStateMediatorBasis)
    (α φ : Fin 4 → ℝ) :
    pureStateBasisIndirectEffect b α φ = α b.firstIdx * φ 2 + α b.secondIdx * φ 3 := by rfl

/-- Invertible $4 \times 4$ basis-change matrix transforming `pureStateReducedDesign t ψ` into
`pureStateBasisDesign b t ψ` on normalized pure states. -/
def pureStateBasisTransition : PureStateMediatorBasis → Matrix (Fin 4) (Fin 4) ℝ
  | .entropyPurity => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  | .entropyLinear => Matrix.of ![![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]
  | .mutualPurity => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 1]]
  | .mutualLinear => Matrix.of ![![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, -1]]

@[simp, grind =] lemma pureStateBasisTransition_entropyPurity :
    pureStateBasisTransition .entropyPurity =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by rfl

@[simp, grind =] lemma pureStateBasisTransition_entropyLinear :
    pureStateBasisTransition .entropyLinear =
      Matrix.of ![![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]] := by rfl

@[simp, grind =] lemma pureStateBasisTransition_mutualPurity :
    pureStateBasisTransition .mutualPurity =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 1]] := by rfl

@[simp, grind =] lemma pureStateBasisTransition_mutualLinear :
    pureStateBasisTransition .mutualLinear =
      Matrix.of ![![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, -1]] := by rfl

/-- Explicit two-sided inverse of `pureStateBasisTransition b`. -/
noncomputable def pureStateBasisTransitionInv : PureStateMediatorBasis → Matrix (Fin 4) (Fin 4) ℝ
  | .entropyPurity => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  | .entropyLinear => Matrix.of ![![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]
  | .mutualPurity => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1 / 2, 0], ![0, 0, 0, 1]]
  | .mutualLinear => Matrix.of ![![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1 / 2, 0], ![0, 0, 0, -1]]

@[simp, grind =] lemma pureStateBasisTransitionInv_entropyPurity :
    pureStateBasisTransitionInv .entropyPurity =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by rfl

@[simp, grind =] lemma pureStateBasisTransitionInv_entropyLinear :
    pureStateBasisTransitionInv .entropyLinear =
      Matrix.of ![![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]] := by rfl

@[simp, grind =] lemma pureStateBasisTransitionInv_mutualPurity :
    pureStateBasisTransitionInv .mutualPurity =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1 / 2, 0], ![0, 0, 0, 1]] := by rfl

@[simp, grind =] lemma pureStateBasisTransitionInv_mutualLinear :
    pureStateBasisTransitionInv .mutualLinear =
      Matrix.of ![![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1 / 2, 0], ![0, 0, 0, -1]] := by rfl

/-- Right-inverse identity `pureStateBasisTransition b * pureStateBasisTransitionInv b = 1`. -/
theorem pureStateBasisTransition_mul_inv (b : PureStateMediatorBasis) :
    pureStateBasisTransition b * pureStateBasisTransitionInv b = 1 := by
  cases b <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [pureStateBasisTransition, pureStateBasisTransitionInv, Matrix.mul_apply,
      Fin.sum_univ_four])

/-- Left-inverse identity `pureStateBasisTransitionInv b * pureStateBasisTransition b = 1`. -/
theorem pureStateBasisTransitionInv_mul (b : PureStateMediatorBasis) :
    pureStateBasisTransitionInv b * pureStateBasisTransition b = 1 := by
  cases b <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [pureStateBasisTransition, pureStateBasisTransitionInv, Matrix.mul_apply,
      Fin.sum_univ_four])

/-- For normalized pure $n$-qubit states, every valid two-mediator basis design factors as
`pureStateBasisDesign b t ψ = pureStateReducedDesign t ψ * pureStateBasisTransition b`. -/
theorem pureStateBasisDesign_eq_mul_transition {ι : Type*} {n : ℕ} (b : PureStateMediatorBasis)
    (t : ι → ℝ) {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i)) :
    pureStateBasisDesign b t ψ = pureStateReducedDesign t ψ * pureStateBasisTransition b := by
  cases b <;>
    (ext i k; rw [pureStateBasisDesign_apply, Matrix.mul_apply, Fin.sum_univ_four]
     fin_cases k <;> dsimp [PureStateMediatorBasis.firstIdx, PureStateMediatorBasis.secondIdx,
       pureStateBasisTransition] <;>
     simp [subsystemLinearEntropy_eq_one_sub_subsystemPurity,
       bipartiteMutualInfo_eq_two_mul_entanglementEntropy (hψ i), sub_eq_add_neg, mul_comm])

private lemma isUnit_det_pureStateBasisTransition (b : PureStateMediatorBasis) :
    IsUnit (pureStateBasisTransition b).det := by
  refine IsUnit.of_mul_eq_one (pureStateBasisTransitionInv b).det ?_
  rw [← Matrix.det_mul, pureStateBasisTransition_mul_inv, Matrix.det_one]

/-- Gram-matrix nonsingularity is equivalent across `pureStateBasisDesign b t ψ` and
`pureStateReducedDesign t ψ` (and hence across all four valid two-mediator bases). -/
theorem isUnit_det_gramMatrix_pureStateBasisDesign_iff {ι : Type*} [Fintype ι] {n : ℕ}
    (b : PureStateMediatorBasis) (t : ι → ℝ) {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i)) :
    IsUnit (ProbabilityTheory.gramMatrix (pureStateBasisDesign b t ψ)).det ↔
      IsUnit (ProbabilityTheory.gramMatrix (pureStateReducedDesign t ψ)).det := by
  have hgram : ProbabilityTheory.gramMatrix (pureStateBasisDesign b t ψ) =
      (pureStateBasisTransition b)ᵀ * ProbabilityTheory.gramMatrix (pureStateReducedDesign t ψ) *
        pureStateBasisTransition b := by
    rw [pureStateBasisDesign_eq_mul_transition b t hψ, ProbabilityTheory.gramMatrix_def,
      ProbabilityTheory.gramMatrix_def, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, IsUnit.mul_iff, IsUnit.mul_iff]
  have hT := isUnit_det_pureStateBasisTransition b
  exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨hT, h⟩, hT⟩⟩

/-- Explicit change-of-basis formula relating the OLS parameter estimate in basis `b` to the
reduced-basis OLS estimate via `pureStateBasisTransitionInv b`. -/
theorem multipleOlsEstimate_pureStateBasisDesign_eq {ι : Type*} [Fintype ι] {n : ℕ}
    (b : PureStateMediatorBasis) {t : ι → ℝ} {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i))
    (hZ : IsUnit (ProbabilityTheory.gramMatrix (pureStateReducedDesign t ψ)).det) (y : ι → ℝ) :
    ProbabilityTheory.multipleOlsEstimate (pureStateBasisDesign b t ψ) y =
      pureStateBasisTransitionInv b *ᵥ
        ProbabilityTheory.multipleOlsEstimate (pureStateReducedDesign t ψ) y := by
  have hb := (isUnit_det_gramMatrix_pureStateBasisDesign_iff b t hψ).mpr hZ
  have hnorm := ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate hb y
  rw [pureStateBasisDesign_eq_mul_transition b t hψ] at hnorm
  have hmul := ProbabilityTheory.mulVec_eq_multipleOlsEstimate_of_mul_rightInv
    (pureStateBasisTransition_mul_inv b) hZ hnorm
  rw [← pureStateBasisDesign_eq_mul_transition b t hψ] at hmul
  rw [← hmul, Matrix.mulVec_mulVec, pureStateBasisTransitionInv_mul, Matrix.one_mulVec]

/-- **Basis Invariance of OLS Direct Effect $\hat{\tau}$**: across all four valid two-mediator
pure-state bases `b₁, b₂`, the OLS direct-effect estimator is identical and coincides with
`θ_hat 1` for every 6-column normal-equation solution `θ_hat`. -/
theorem pureStateBasis_directEffect_invariant {ι : Type*} [Fintype ι] {n : ℕ}
    {t : ι → ℝ} {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i))
    (hZ : IsUnit (ProbabilityTheory.gramMatrix (pureStateReducedDesign t ψ)).det)
    (y : ι → ℝ) (b₁ b₂ : PureStateMediatorBasis) :
    ProbabilityTheory.multipleOlsEstimate (pureStateBasisDesign b₁ t ψ) y 1 =
      ProbabilityTheory.multipleOlsEstimate (pureStateBasisDesign b₂ t ψ) y 1 ∧
    (∀ θ_hat : Fin 6 → ℝ,
      ProbabilityTheory.gramMatrix (pureStateOutcomeDesign t ψ) *ᵥ θ_hat =
        (pureStateOutcomeDesign t ψ)ᵀ *ᵥ y →
      ProbabilityTheory.multipleOlsEstimate (pureStateBasisDesign b₁ t ψ) y 1 = θ_hat 1) := by
  have hcoord : ∀ b : PureStateMediatorBasis,
      ProbabilityTheory.multipleOlsEstimate (pureStateBasisDesign b t ψ) y 1 =
        ProbabilityTheory.multipleOlsEstimate (pureStateReducedDesign t ψ) y 1 := fun b ↦ by
    rw [multipleOlsEstimate_pureStateBasisDesign_eq b hψ hZ y]
    cases b <;> simp [pureStateBasisTransitionInv, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  exact ⟨by rw [hcoord b₁, hcoord b₂], fun θ_hat hnorm ↦ by
    rw [hcoord b₁, (pureState_directEffect_identifiable hψ hZ y).1 θ_hat hnorm]⟩

/-- **Basis Invariance of OLS Total Indirect Effect $\widehat{\mathrm{NIE}}$**: under
$\alpha_3 = 2 \alpha_0$ and $\alpha_2 = -\alpha_1$, the OLS total indirect effect is invariant
across all four choices of `b : PureStateMediatorBasis` and equals
$\sum_{k=0}^3 \alpha_k \hat{\theta}_{k+2}$ for every 6-column normal-equation solution `θ_hat`. -/
theorem pureStateBasis_indirectEffect_invariant {ι : Type*} [Fintype ι] {n : ℕ}
    {t : ι → ℝ} {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i))
    (hZ : IsUnit (ProbabilityTheory.gramMatrix (pureStateReducedDesign t ψ)).det)
    (y : ι → ℝ) {α : Fin 4 → ℝ} (hMutual : α 3 = 2 * α 0) (hLinear : α 2 = -α 1)
    (b₁ b₂ : PureStateMediatorBasis) :
    pureStateBasisIndirectEffect b₁ α
        (ProbabilityTheory.multipleOlsEstimate (pureStateBasisDesign b₁ t ψ) y) =
      pureStateBasisIndirectEffect b₂ α
        (ProbabilityTheory.multipleOlsEstimate (pureStateBasisDesign b₂ t ψ) y) ∧
    (∀ θ_hat : Fin 6 → ℝ,
      ProbabilityTheory.gramMatrix (pureStateOutcomeDesign t ψ) *ᵥ θ_hat =
        (pureStateOutcomeDesign t ψ)ᵀ *ᵥ y →
      pureStateBasisIndirectEffect b₁ α
          (ProbabilityTheory.multipleOlsEstimate (pureStateBasisDesign b₁ t ψ) y) =
        ∑ k : Fin 4, α k * θ_hat k.succ.succ) := by
  have hval : ∀ b : PureStateMediatorBasis,
      pureStateBasisIndirectEffect b α
        (ProbabilityTheory.multipleOlsEstimate (pureStateBasisDesign b t ψ) y) =
        α 0 * ProbabilityTheory.multipleOlsEstimate (pureStateReducedDesign t ψ) y 2 +
          α 1 * ProbabilityTheory.multipleOlsEstimate (pureStateReducedDesign t ψ) y 3 := fun b ↦ by
    rw [multipleOlsEstimate_pureStateBasisDesign_eq b hψ hZ y, pureStateBasisIndirectEffect_def]
    cases b <;> (simp only [PureStateMediatorBasis.firstIdx, PureStateMediatorBasis.secondIdx,
      pureStateBasisTransitionInv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hMutual, hLinear]; ring)
  exact ⟨by rw [hval b₁, hval b₂], fun θ_hat hnorm ↦ by
    rw [hval b₁,
      ((pureState_totalIndirectEffect_identifiable hψ hZ y hMutual hLinear).1 θ_hat hnorm).symm]⟩

/-- Explicit two-parameter null vector $(-c_2, 0, -2 c_1, c_2, c_2, c_1) \in \mathbb{R}^6$ in the
kernel of `pureStateReparamMatrix`. -/
def pureStateKernelVec (c₁ c₂ : ℝ) : Fin 6 → ℝ := ![-c₂, 0, -2 * c₁, c₂, c₂, c₁]

/-- Definitional equality for `pureStateKernelVec`. -/
lemma pureStateKernelVec_def (c₁ c₂ : ℝ) :
    pureStateKernelVec c₁ c₂ = ![-c₂, 0, -2 * c₁, c₂, c₂, c₁] := by rfl

@[simp, grind =] lemma pureStateKernelVec_apply (c₁ c₂ : ℝ) (k : Fin 6) :
    pureStateKernelVec c₁ c₂ k = (![-c₂, 0, -2 * c₁, c₂, c₂, c₁] : Fin 6 → ℝ) k := by rfl

private lemma pureStateReparamMatrix_mulVec_kernelVec (c₁ c₂ : ℝ) :
    pureStateReparamMatrix *ᵥ pureStateKernelVec c₁ c₂ = 0 := by
  rw [pureStateReparamMatrix_mulVec]; ext i; fin_cases i <;> simp

/-- Every `pureStateKernelVec c₁ c₂` lies in the kernel of `pureStateOutcomeDesign t ψ` for
normalized pure quantum states. -/
theorem pureStateOutcomeDesign_mulVec_kernelVec {ι : Type*} {n : ℕ}
    (t : ι → ℝ) {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i)) (c₁ c₂ : ℝ) :
    pureStateOutcomeDesign t ψ *ᵥ pureStateKernelVec c₁ c₂ = 0 := by
  rw [pureStateOutcomeDesign_eq_mul_reparam t hψ, ← Matrix.mulVec_mulVec,
    pureStateReparamMatrix_mulVec_kernelVec, Matrix.mulVec_zero]

/-- **Non-Identifiability of Individual Mediator Coefficients $\beta_k$ under Pure States**: adding
`pureStateKernelVec c₁ c₂` to any global OLS minimizer `θ_hat` preserves global OLS optimality and
both the direct and total indirect effects, while shifting `θ 5` whenever $c_1 \ne 0$ and shifting
`θ 4` whenever $c_2 \ne 0$. -/
theorem pureState_individual_beta_nonidentifiable {ι : Type*} [Fintype ι] {n : ℕ}
    {t : ι → ℝ} {ψ : ι → QuantumInformation.QubitSpace n}
    (hψ : ∀ i, QuantumInformation.IsNormalizedState (ψ i))
    {y : ι → ℝ} {θ_hat : Fin 6 → ℝ}
    (hmin : IsMinOn (ProbabilityTheory.olsObjective (pureStateOutcomeDesign t ψ) y) Set.univ θ_hat)
    {α : Fin 4 → ℝ} (hMutual : α 3 = 2 * α 0) (hLinear : α 2 = -α 1) (c₁ c₂ : ℝ) :
    IsMinOn (ProbabilityTheory.olsObjective (pureStateOutcomeDesign t ψ) y) Set.univ
        (θ_hat + pureStateKernelVec c₁ c₂) ∧
      (θ_hat + pureStateKernelVec c₁ c₂) 1 = θ_hat 1 ∧
      (∑ k : Fin 4, α k * (θ_hat + pureStateKernelVec c₁ c₂) k.succ.succ) =
        (∑ k : Fin 4, α k * θ_hat k.succ.succ) ∧
      (c₁ ≠ 0 → (θ_hat + pureStateKernelVec c₁ c₂) 5 ≠ θ_hat 5) ∧
      (c₂ ≠ 0 → (θ_hat + pureStateKernelVec c₁ c₂) 4 ≠ θ_hat 4) := by
  have hobj_eq : ∀ θ : Fin 6 → ℝ,
      ProbabilityTheory.olsObjective (pureStateOutcomeDesign t ψ) y
        (θ + pureStateKernelVec c₁ c₂) =
      ProbabilityTheory.olsObjective (pureStateOutcomeDesign t ψ) y θ := fun θ ↦ by
    simp only [ProbabilityTheory.olsObjective_apply, Matrix.mulVec_add,
      pureStateOutcomeDesign_mulVec_kernelVec t hψ c₁ c₂, add_zero]
  refine ⟨fun β hβ ↦ ?_, by simp, ?_, fun hc₁ h5 ↦ ?_, fun hc₂ h4 ↦ ?_⟩
  · change ProbabilityTheory.olsObjective (pureStateOutcomeDesign t ψ) y
        (θ_hat + pureStateKernelVec c₁ c₂) ≤
      ProbabilityTheory.olsObjective (pureStateOutcomeDesign t ψ) y β
    rw [hobj_eq θ_hat]; exact hmin hβ
  · rw [Fin.sum_univ_four, Fin.sum_univ_four, hMutual, hLinear]
    simp only [Pi.add_apply, pureStateKernelVec_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.reduceSucc, Matrix.cons_val]; ring
  · simp only [Pi.add_apply, pureStateKernelVec_apply, Matrix.cons_val] at h5
    exact hc₁ (by linarith)
  · simp only [Pi.add_apply, pureStateKernelVec_apply, Matrix.cons_val] at h4
    exact hc₂ (by linarith)

/-- **Joint Full-Rank Pure-State Witness**: exhibits four normalized two-qubit circuit states and a
balanced binary treatment vector $t = (0, 0, 1, 1)$ for which `pureStateReducedDesign t ψ` has
invertible Gram matrix across all four valid two-mediator bases simultaneously. -/
theorem exists_pureStateReducedDesign_fullRank_witness :
    ∃ (t : Fin 4 → ℝ) (ψ : Fin 4 → QuantumInformation.QubitSpace 2),
      (∀ i, t i = 0 ∨ t i = 1) ∧
      (∀ i, QuantumInformation.IsNormalizedState (ψ i)) ∧
      IsUnit (ProbabilityTheory.gramMatrix (pureStateReducedDesign t ψ)).det ∧
      (∀ b : PureStateMediatorBasis,
        IsUnit (ProbabilityTheory.gramMatrix (pureStateBasisDesign b t ψ)).det) := by
  let t : Fin 4 → ℝ := ![0, 0, 1, 1]
  let ψ : Fin 4 → QuantumInformation.QubitSpace 2 :=
    ![zeroKet 2, bellCircuitState, bellCircuitState, ryCnotTwoQubitState (Real.pi / 3)]
  have ht : ∀ i : Fin 4, t i = 0 ∨ t i = 1 := fun i ↦ by fin_cases i <;> simp [t]
  have hψ : ∀ i : Fin 4, QuantumInformation.IsNormalizedState (ψ i) := fun i ↦ by
    fin_cases i
    · exact isNormalizedState_zeroKet 2
    · exact isNormalizedState_bellCircuitState
    · exact isNormalizedState_bellCircuitState
    · exact isNormalizedState_ryCnotTwoQubitState (Real.pi / 3)
  have hZ : IsUnit (ProbabilityTheory.gramMatrix (pureStateReducedDesign t ψ)).det := by
    rw [ProbabilityTheory.isUnit_det_gramMatrix_iff_injective]
    intro u v huv
    let w : Fin 4 → ℝ := u - v
    have hw : pureStateReducedDesign t ψ *ᵥ w = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hw0 := congrFun hw 0; have hw1 := congrFun hw 1
    have hw2 := congrFun hw 2; have hw3 := congrFun hw 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, pureStateReducedDesign_apply,
      Pi.zero_apply, t, ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      entanglementEntropy_zeroKet_two, subsystemPurity_zeroKet_two,
      entanglementEntropy_bellCircuitState, subsystemPurity_bellCircuitState,
      subsystemPurity_ryCnot_pi_div_three] at hw0 hw1 hw2 hw3
    have hs := three_div_four_lt_entanglementEntropy_ryCnot_pi_div_three
    have hw1_0 : w 1 = 0 := by linarith
    have hw3_0 : w 3 = 0 := by nlinarith
    have h_eq : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 := ⟨by linarith, hw1_0, by linarith, hw3_0⟩
    ext j
    have hsub : w j = 0 := by fin_cases j <;> simp [h_eq.1, h_eq.2.1, h_eq.2.2.1, h_eq.2.2.2]
    exact sub_eq_zero.mp hsub
  exact ⟨t, ψ, ht, hψ, hZ, fun b ↦ (isUnit_det_gramMatrix_pureStateBasisDesign_iff b t hψ).mpr hZ⟩

end BasisInvarianceAndKernel

end Papers.arxiv_2603_16321
