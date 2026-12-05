module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Caglar Oskay, "A
   Variational Quantum Algorithm for Nonlinear Finite Element Analysis of Hyperelastic
   Materials", arXiv:2605.29181 (v2), https://arxiv.org/abs/2605.29181, DOI:
   https://doi.org/10.13140/RG.2.2.21331.75040. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29181.QuantumPrimitives
import Papers.arxiv_2605_29181.ExactSolution1D
import Papers.arxiv_2605_29181.ApproximationAndFEM
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sim et al. Hardware-Efficient Ansatz, VQA Metrics, and Section 6 Benchmarks

Concrete hardware-efficient `R_Y`/CNOT variational ansatz (`simAnsatz`, `simAnsatzState`) with
cyclic CNOT entangling ladders, VQA cost minimization and optimization stopping criteria,
displacement and gradient error metric properties, Section 4.1 and Section 6 qubit-count scaling
formulas, and Section 6.1 / Section 6.3 mesh non-vacuity witnesses under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_29181.ryRotationEquiv`, `ryLayerEquiv`, `cnotPerm`, `cnotEquiv`,
  `simEntangleEquiv`, `simAnsatz`, `simAnsatzState`, `simAnsatz_table_param_counts`,
  `appendixB_min_depth_param_threshold`: single-qubit `R_Y(θ)` gates, cyclic CNOT entanglement
  ladder, hardware-efficient orthogonal ansatz, and depth/parameter-count thresholds.
- `Papers.arxiv_2605_29181.vqaCost_le_of_isMinOn`, `not_isStoppingTriggeredAt_zero`,
  `isStoppingTriggeredAt_of_single_step`, `isStoppingTriggeredAt_of_three_steps`,
  `isStoppingTriggeredAt_const`, `relL2PercentError_nonneg`, `relL2PercentError_self`,
  `gradMaxError_nonneg`, `gradMaxError_self`, `directExpansionMaxQubits`,
  `blockEncodingCubicMaxQubits`, `sec41_blockEncoding_qubit_counts`, `benchmark_qubit_counts`,
  `sec63_postselection_ancilla_counts`: VQA optimization, stopping criteria, error metrics, qubit
  scaling, and postselection ancillas.
- `Papers.arxiv_2605_29181.sec61UniformNodes`, `sec63P2Nodes`, `sec63P1Nodes`,
  `p1IhtPenaltyEnergy_eq_two_term_of_constraint`, `sec61_benchmark_joint_nonvacuity`,
  `sec63_benchmark_joint_nonvacuity`: Section 6.1 and Section 6.3 finite element grids, nested
  refinement, and joint non-vacuity witnesses.

## Source correspondence

- `arXiv:2605.29181v2`, `main.tex`: Sections `\ref{sec:quantum_rep}` (including
  `\ref{sec:block_encode}`), `\ref{sec:VQA_for_neohookean}`, `\ref{sec:complexity}`,
  `\ref{sec:examples}`, Appendix `\ref{sec:expressivity}`, Appendix `\ref{app:penalty_formulation}`,
  and Figure `\ref{fig:VQA_outline}` (`Algorithm.pdf`).

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2605_29181

open MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Sim et al. Hardware-Efficient Ansatz -/

private def bitFlipIndex (n : ℕ) (q : Fin n) (k : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨k.val ^^^ (1 <<< q.val),
    Nat.xor_lt_two_pow k.isLt (Nat.one_shiftLeft q.val ▸ Nat.pow_lt_pow_right one_lt_two q.isLt)⟩

private theorem bitFlipIndex_involutive (n : ℕ) (q : Fin n) :
    Function.Involutive (bitFlipIndex n q) := fun k ↦ by
  ext; dsimp only [bitFlipIndex]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem testBit_bitFlipIndex (n : ℕ) (q : Fin n) (k : Fin (2 ^ n)) :
    (bitFlipIndex n q k).val.testBit q.val = !(k.val.testBit q.val) := by
  simp [bitFlipIndex, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow_self]

private noncomputable def ryLinearMap (n : ℕ) (q : Fin n) (θ : ℝ) :
    RealReg (2 ^ n) →ₗ[ℝ] RealReg (2 ^ n) where
  toFun v := WithLp.toLp 2 fun k : Fin (2 ^ n) ↦
    if k.val.testBit q.val = false then
      Real.cos (θ / 2) * v.ofLp k - Real.sin (θ / 2) * v.ofLp (bitFlipIndex n q k)
    else
      Real.sin (θ / 2) * v.ofLp (bitFlipIndex n q k) + Real.cos (θ / 2) * v.ofLp k
  map_add' u v := by
    ext k; dsimp only; by_cases h : k.val.testBit q.val = false <;> simp [h] <;> ring
  map_smul' c v := by
    ext k; dsimp only; by_cases h : k.val.testBit q.val = false <;> simp [h] <;> ring

private theorem ryLinearMap_norm_sq (n : ℕ) (q : Fin n) (θ : ℝ) (v : RealReg (2 ^ n)) :
    ‖ryLinearMap n q θ v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hcoord : ∀ k : Fin (2 ^ n), ‖(ryLinearMap n q θ v).ofLp k‖ ^ 2 =
      Real.cos (θ / 2) ^ 2 * v.ofLp k ^ 2 + Real.sin (θ / 2) ^ 2 * v.ofLp (bitFlipIndex n q k) ^ 2 +
        (if k.val.testBit q.val = false then -1 else 1) *
          (2 * Real.cos (θ / 2) * Real.sin (θ / 2) * v.ofLp k * v.ofLp (bitFlipIndex n q k)) :=
    fun k ↦ by
      dsimp only [ryLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs, sq_abs]
      split_ifs <;> ring
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp_rw [hcoord, Finset.sum_add_distrib]
  set p := (bitFlipIndex_involutive n q).toPerm (bitFlipIndex n q)
  have hflip : (∑ k : Fin (2 ^ n), Real.sin (θ / 2) ^ 2 * v.ofLp (bitFlipIndex n q k) ^ 2) =
      ∑ k : Fin (2 ^ n), Real.sin (θ / 2) ^ 2 * v.ofLp k ^ 2 :=
    Equiv.sum_comp p fun k ↦ Real.sin (θ / 2) ^ 2 * v.ofLp k ^ 2
  have hcross : (∑ k : Fin (2 ^ n), (if k.val.testBit q.val = false then (-1 : ℝ) else 1) *
      (2 * Real.cos (θ / 2) * Real.sin (θ / 2) * v.ofLp k * v.ofLp (bitFlipIndex n q k))) = 0 := by
    let g : Fin (2 ^ n) → ℝ := fun k ↦ (if k.val.testBit q.val = false then (-1 : ℝ) else 1) *
      (2 * Real.cos (θ / 2) * Real.sin (θ / 2) * v.ofLp k * v.ofLp (bitFlipIndex n q k))
    have hneg : ∀ k : Fin (2 ^ n), g (bitFlipIndex n q k) = -g k := fun k ↦ by
      dsimp only [g]
      have hkk : bitFlipIndex n q (bitFlipIndex n q k) = k := bitFlipIndex_involutive n q k
      have htb : (bitFlipIndex n q k).val.testBit q.val = !(k.val.testBit q.val) :=
        testBit_bitFlipIndex n q k
      rw [hkk, htb]
      cases h : k.val.testBit q.val <;> simp <;> ring
    have hsum_neg : (∑ k : Fin (2 ^ n), g k) = -(∑ k : Fin (2 ^ n), g k) := by
      calc (∑ k : Fin (2 ^ n), g k) = ∑ k : Fin (2 ^ n), g (p k) := (Equiv.sum_comp p g).symm
        _ = ∑ k : Fin (2 ^ n), -g k := Finset.sum_congr rfl fun k _ ↦ hneg k
        _ = -(∑ k : Fin (2 ^ n), g k) := Finset.sum_neg_distrib (f := g)
    linarith
  rw [hflip, hcross, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  calc Real.cos (θ / 2) ^ 2 * v.ofLp k ^ 2 + Real.sin (θ / 2) ^ 2 * v.ofLp k ^ 2
      = (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2) * v.ofLp k ^ 2 := by ring
    _ = v.ofLp k ^ 2 := by rw [Real.cos_sq_add_sin_sq (θ / 2), one_mul]

private theorem ryLinearMap_comp_neg (n : ℕ) (q : Fin n) (θ : ℝ) :
    (ryLinearMap n q θ).comp (ryLinearMap n q (-θ)) = LinearMap.id := by
  ext v k
  have hkk : bitFlipIndex n q (bitFlipIndex n q k) = k := bitFlipIndex_involutive n q k
  have htb : (bitFlipIndex n q k).val.testBit q.val = !(k.val.testBit q.val) :=
    testBit_bitFlipIndex n q k
  simp only [LinearMap.comp_apply, LinearMap.id_apply, ryLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk, hkk, htb, neg_div, Real.cos_neg, Real.sin_neg]
  cases k.val.testBit q.val
  · simp only [↓reduceIte, Bool.not_false, Bool.true_eq_false]
    calc _ = (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2) * v.ofLp k := by ring
      _ = v.ofLp k := by rw [Real.cos_sq_add_sin_sq (θ / 2), one_mul]
  · simp only [Bool.true_eq_false, ↓reduceIte, Bool.not_true]
    calc _ = (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2) * v.ofLp k := by ring
      _ = v.ofLp k := by rw [Real.cos_sq_add_sin_sq (θ / 2), one_mul]

/-- Single-qubit `R_Y(θ)` rotation gate on qubit `q : Fin n` acting as a real orthogonal
isometry on `RealReg (2 ^ n)`. -/
noncomputable def ryRotationEquiv (n : ℕ) (q : Fin n) (θ : ℝ) :
    RealReg (2 ^ n) ≃ₗᵢ[ℝ] RealReg (2 ^ n) :=
  LinearIsometryEquiv.ofBounds
    (LinearEquiv.ofLinearMap (ryLinearMap n q θ) (ryLinearMap n q (-θ))
      (ryLinearMap_comp_neg n q θ)
      (by simpa only [neg_neg] using ryLinearMap_comp_neg n q (-θ)))
    (fun v ↦ by
      have hsq : ‖ryLinearMap n q θ v‖ ^ 2 ≤ ‖v‖ ^ 2 := (ryLinearMap_norm_sq n q θ v).le
      exact (abs_le_of_sq_le_sq' hsq (norm_nonneg v)).2)
    (fun v ↦ by
      have hsq : ‖ryLinearMap n q (-θ) v‖ ^ 2 ≤ ‖v‖ ^ 2 := (ryLinearMap_norm_sq n q (-θ) v).le
      exact (abs_le_of_sq_le_sq' hsq (norm_nonneg v)).2)

/-- Coordinatewise action of `ryRotationEquiv n q θ` on computational basis amplitudes. -/
@[simp, grind =] theorem ryRotationEquiv_apply (n : ℕ) (q : Fin n) (θ : ℝ)
    (v : RealReg (2 ^ n)) (k : Fin (2 ^ n)) :
    (ryRotationEquiv n q θ v).ofLp k =
      if k.val.testBit q.val = false then
        Real.cos (θ / 2) * v.ofLp k - Real.sin (θ / 2) *
          v.ofLp ⟨k.val ^^^ (1 <<< q.val),
            Nat.xor_lt_two_pow k.isLt
              (Nat.one_shiftLeft q.val ▸ Nat.pow_lt_pow_right one_lt_two q.isLt)⟩
      else
        Real.sin (θ / 2) *
          v.ofLp ⟨k.val ^^^ (1 <<< q.val),
            Nat.xor_lt_two_pow k.isLt
              (Nat.one_shiftLeft q.val ▸ Nat.pow_lt_pow_right one_lt_two q.isLt)⟩ +
        Real.cos (θ / 2) * v.ofLp k := by
  rfl

/-- Applying `ryRotationEquiv n q 0` yields the identity linear isometry on `RealReg (2 ^ n)`. -/
@[simp] theorem ryRotationEquiv_zero (n : ℕ) (q : Fin n) :
    ryRotationEquiv n q 0 = LinearIsometryEquiv.refl ℝ (RealReg (2 ^ n)) := by
  ext v k
  rw [ryRotationEquiv_apply]
  simp

/-- Single-qubit `R_Y(θ)` gates preserve the Euclidean norm of every state vector in
`RealReg (2 ^ n)`. -/
theorem norm_ryRotationEquiv (n : ℕ) (q : Fin n) (θ : ℝ) (v : RealReg (2 ^ n)) :
    ‖ryRotationEquiv n q θ v‖ = ‖v‖ :=
  LinearIsometryEquiv.norm_map _ v

private theorem foldl_isometry_refl (n m : ℕ)
    (g : Fin m → (RealReg (2 ^ n) ≃ₗᵢ[ℝ] RealReg (2 ^ n)))
    (hg : ∀ i : Fin m, g i = LinearIsometryEquiv.refl ℝ (RealReg (2 ^ n))) :
    Fin.foldl m (fun acc i ↦ acc.trans (g i))
      (LinearIsometryEquiv.refl ℝ (RealReg (2 ^ n))) =
    LinearIsometryEquiv.refl ℝ (RealReg (2 ^ n)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Fin.foldl_succ, hg 0, LinearIsometryEquiv.refl_trans]
    exact ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ)

/-- Single-qubit `R_Y` rotation layer applying `ryRotationEquiv n q (φ q)` across all qubits
`q : Fin n`. -/
noncomputable def ryLayerEquiv (n : ℕ) (φ : Fin n → ℝ) : RealReg (2 ^ n) ≃ₗᵢ[ℝ] RealReg (2 ^ n) :=
  Fin.foldl n (fun acc q ↦ acc.trans (ryRotationEquiv n q (φ q)))
    (LinearIsometryEquiv.refl ℝ (RealReg (2 ^ n)))

/-- Unfolding `ryLayerEquiv n φ` as a left fold of single-qubit `R_Y` rotations. -/
theorem ryLayerEquiv_eq_foldl (n : ℕ) (φ : Fin n → ℝ) :
    ryLayerEquiv n φ =
      Fin.foldl n (fun acc q ↦ acc.trans (ryRotationEquiv n q (φ q)))
        (LinearIsometryEquiv.refl ℝ (RealReg (2 ^ n))) := by
  rfl

/-- Applying `ryLayerEquiv n φ` evaluates the folded single-qubit `R_Y` rotations on `v`. -/
@[simp, grind =] theorem ryLayerEquiv_apply (n : ℕ) (φ : Fin n → ℝ) (v : RealReg (2 ^ n)) :
    ryLayerEquiv n φ v =
      (Fin.foldl n (fun acc q ↦ acc.trans (ryRotationEquiv n q (φ q)))
        (LinearIsometryEquiv.refl ℝ (RealReg (2 ^ n)))) v := by
  rfl

/-- Applying `ryLayerEquiv n 0` yields the identity linear isometry on `RealReg (2 ^ n)`. -/
@[simp] theorem ryLayerEquiv_zero (n : ℕ) :
    ryLayerEquiv n 0 = LinearIsometryEquiv.refl ℝ (RealReg (2 ^ n)) :=
  foldl_isometry_refl n n (fun q ↦ ryRotationEquiv n q 0) (fun q ↦ ryRotationEquiv_zero n q)

private def cnotMap (n : ℕ) (ctrl targ : Fin n) (k : Fin (2 ^ n)) : Fin (2 ^ n) :=
  if decide (ctrl ≠ targ) && k.val.testBit ctrl.val then
    ⟨k.val ^^^ (1 <<< targ.val),
      Nat.xor_lt_two_pow k.isLt
        (Nat.one_shiftLeft targ.val ▸ Nat.pow_lt_pow_right one_lt_two targ.isLt)⟩
  else k

private theorem cnotMap_involutive (n : ℕ) (ctrl targ : Fin n) :
    Function.Involutive (cnotMap n ctrl targ) := fun k ↦ by
  dsimp only [cnotMap]
  by_cases hne : ctrl = targ
  · subst hne; simp
  · by_cases h : k.val.testBit ctrl.val = true
    · have htb : (k.val ^^^ (1 <<< targ.val)).testBit ctrl.val = true := by
        rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow,
          decide_eq_false (Fin.val_ne_of_ne (Ne.symm hne)), Bool.xor_false, h]
      simp only [ne_eq, hne, not_false_eq_true, decide_true, h, Bool.and_self, ↓reduceIte, htb]
      ext; dsimp only; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · have hf : k.val.testBit ctrl.val = false := Bool.eq_false_iff.mpr h
      simp [hne, hf]

/-- Basis permutation induced by a two-qubit `CNOT` gate with control `ctrl` and target `targ`
qubits on `Fin (2 ^ n)` (acting as the identity when `ctrl = targ`). -/
def cnotPerm (n : ℕ) (ctrl targ : Fin n) : Fin (2 ^ n) ≃ Fin (2 ^ n) :=
  (cnotMap_involutive n ctrl targ).toPerm (cnotMap n ctrl targ)

/-- For distinct qubits `ctrl ≠ targ`, `cnotPerm n ctrl targ` flips target bit `targ` iff control
bit `ctrl` is set. -/
@[simp] theorem cnotPerm_apply_of_ne {n : ℕ} {ctrl targ : Fin n} (hne : ctrl ≠ targ)
    (k : Fin (2 ^ n)) :
    cnotPerm n ctrl targ k =
      if k.val.testBit ctrl.val then
        ⟨k.val ^^^ (1 <<< targ.val),
          Nat.xor_lt_two_pow k.isLt
            (Nat.one_shiftLeft targ.val ▸ Nat.pow_lt_pow_right one_lt_two targ.isLt)⟩
      else k := by
  change cnotMap n ctrl targ k = _
  simp [cnotMap, hne]

/-- `cnotPerm n ctrl targ` is self-inverse (`Involutive`). -/
theorem cnotPerm_involutive (n : ℕ) (ctrl targ : Fin n) :
    Function.Involutive (cnotPerm n ctrl targ) :=
  cnotMap_involutive n ctrl targ

/-- `cnotPerm n ctrl targ` fixes the all-zero computational basis index `0`. -/
@[simp] theorem cnotPerm_zero (n : ℕ) (ctrl targ : Fin n) :
    cnotPerm n ctrl targ 0 = 0 := by
  change cnotMap n ctrl targ 0 = 0
  simp [cnotMap]

/-- Two-qubit `CNOT` orthogonal gate on `RealReg (2 ^ n)` induced by `cnotPerm n ctrl targ`. -/
noncomputable def cnotEquiv (n : ℕ) (ctrl targ : Fin n) :
    RealReg (2 ^ n) ≃ₗᵢ[ℝ] RealReg (2 ^ n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (cnotPerm n ctrl targ)

/-- Coordinatewise action of `cnotEquiv n ctrl targ` on `RealReg (2 ^ n)`. -/
@[simp, grind =] theorem cnotEquiv_apply (n : ℕ) (ctrl targ : Fin n) (v : RealReg (2 ^ n))
    (k : Fin (2 ^ n)) :
    (cnotEquiv n ctrl targ v).ofLp k = v.ofLp (cnotPerm n ctrl targ k) := by
  rw [cnotEquiv, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    (cnotPerm n ctrl targ).symm_apply_eq.mpr (cnotPerm_involutive n ctrl targ k).symm]

private theorem cnotEquiv_ketBasis (n : ℕ) (ctrl targ : Fin n) (m : Fin (2 ^ n)) :
    cnotEquiv n ctrl targ (ketBasis (2 ^ n) m) =
      ketBasis (2 ^ n) (cnotPerm n ctrl targ m) := by
  ext k
  rw [cnotEquiv_apply, ketBasis_apply, ketBasis_apply]
  have hiff : cnotPerm n ctrl targ k = m ↔ k = cnotPerm n ctrl targ m :=
    ⟨fun h ↦ by rw [← h, cnotPerm_involutive], fun h ↦ by rw [h, cnotPerm_involutive]⟩
  by_cases hk : k = cnotPerm n ctrl targ m
  · subst hk; simp [hiff.mpr rfl]
  · simp [hk, mt hiff.mp hk]

/-- `cnotEquiv n ctrl targ` fixes the initial computational basis ket `|0⟩`. -/
@[simp] theorem cnotEquiv_ketBasis_zero (n : ℕ) (ctrl targ : Fin n) :
    cnotEquiv n ctrl targ (ketBasis (2 ^ n) 0) = ketBasis (2 ^ n) 0 := by
  rw [cnotEquiv_ketBasis, cnotPerm_zero]

private noncomputable def cyclicCnotStep (n : ℕ) (i : Fin n) :
    RealReg (2 ^ n) ≃ₗᵢ[ℝ] RealReg (2 ^ n) :=
  let ctrl : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Fin.pos i)⟩
  cnotEquiv n ctrl i

/-- Cyclic `CNOT` entangling ladder `(q_{n-1} → q_0), (q_0 → q_1), …, (q_{n-2} → q_{n-1})` from
Sim et al. (`Algorithm.pdf`) for `2 ≤ n`, and the identity isometry for `n < 2`. -/
noncomputable def simEntangleEquiv (n : ℕ) : RealReg (2 ^ n) ≃ₗᵢ[ℝ] RealReg (2 ^ n) :=
  if 2 ≤ n then
    Fin.foldl n (fun acc i ↦ acc.trans (cyclicCnotStep n i))
      (LinearIsometryEquiv.refl ℝ (RealReg (2 ^ n)))
  else
    LinearIsometryEquiv.refl ℝ (RealReg (2 ^ n))

/-- Unfolding `simEntangleEquiv n` for `2 ≤ n` as a left fold of cyclic CNOT gates. -/
theorem simEntangleEquiv_eq_foldl {n : ℕ} (hn : 2 ≤ n) :
    simEntangleEquiv n =
      Fin.foldl n (fun acc i ↦ acc.trans (cnotEquiv n
        ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Fin.pos i)⟩ i))
        (LinearIsometryEquiv.refl ℝ (RealReg (2 ^ n))) := by
  simp [simEntangleEquiv, hn, cyclicCnotStep]

/-- For `n < 2` qubits, `simEntangleEquiv n` is the identity isometry. -/
theorem simEntangleEquiv_of_lt_two {n : ℕ} (hn : n < 2) :
    simEntangleEquiv n = LinearIsometryEquiv.refl ℝ (RealReg (2 ^ n)) := by
  dsimp only [simEntangleEquiv]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- For `n < 2` qubits, `simEntangleEquiv n` acts as the identity on every state `v`. -/
@[simp, grind =] theorem simEntangleEquiv_apply_of_lt_two {n : ℕ} (hn : n < 2)
    (v : RealReg (2 ^ n)) : simEntangleEquiv n v = v := by
  rw [simEntangleEquiv_of_lt_two hn]; rfl

/-- Four-qubit witness verifying the exact cyclic CNOT order
`(q_3 → q_0), (q_0 → q_1), (q_1 → q_2), (q_2 → q_3)` on `|8⟩ = |1000₂⟩ ↦ |7⟩ = |0111₂⟩`. -/
theorem simEntangleEquiv_four_ketBasis_eight :
    simEntangleEquiv 4 (ketBasis 16 8) = ketBasis 16 7 := by
  rw [simEntangleEquiv_eq_foldl (by omega)]
  change (Fin.foldl 4 (fun acc i ↦ acc.trans (cnotEquiv 4
      ⟨(i.val + 4 - 1) % 4, Nat.mod_lt _ (Fin.pos i)⟩ i))
      (LinearIsometryEquiv.refl ℝ (RealReg (2 ^ 4)))) (ketBasis (2 ^ 4) 8) =
    ketBasis (2 ^ 4) 7
  rw [Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_zero]
  simp only [LinearIsometryEquiv.refl_trans, LinearIsometryEquiv.trans_apply]
  rw [cnotEquiv_ketBasis, cnotEquiv_ketBasis, cnotEquiv_ketBasis, cnotEquiv_ketBasis]
  refine congr_arg (ketBasis (2 ^ 4)) ?_
  decide

/-- The cyclic `CNOT` entangling ladder fixes the initial computational basis ket `|0⟩`. -/
@[simp] theorem simEntangleEquiv_ketBasis_zero (n : ℕ) :
    simEntangleEquiv n (ketBasis (2 ^ n) 0) = ketBasis (2 ^ n) 0 := by
  by_cases hn : 2 ≤ n
  · rw [simEntangleEquiv_eq_foldl hn]
    have hfold : ∀ (m : ℕ) (g : Fin m → (RealReg (2 ^ n) ≃ₗᵢ[ℝ] RealReg (2 ^ n)))
        (hg : ∀ i, g i (ketBasis (2 ^ n) 0) = ketBasis (2 ^ n) 0)
        (acc : RealReg (2 ^ n) ≃ₗᵢ[ℝ] RealReg (2 ^ n))
        (hacc : acc (ketBasis (2 ^ n) 0) = ketBasis (2 ^ n) 0),
        (Fin.foldl m (fun a i ↦ a.trans (g i)) acc) (ketBasis (2 ^ n) 0) =
          ketBasis (2 ^ n) 0 := by
      intro m
      induction m with
      | zero => intro _ _ acc hacc; exact hacc
      | succ m ih =>
        intro g hg acc hacc
        rw [Fin.foldl_succ]
        exact ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ) (acc.trans (g 0)) (by simp [hacc, hg 0])
    exact hfold n (cyclicCnotStep n) (fun i ↦ cnotEquiv_ketBasis_zero n _ _)
      (LinearIsometryEquiv.refl ℝ (RealReg (2 ^ n))) rfl
  · exact simEntangleEquiv_apply_of_lt_two (by omega) _

private def initLayerParams (n d : ℕ) (θ : Fin (n * (d + 1)) → ℝ) : Fin n → ℝ :=
  fun q ↦ θ ⟨q.val, by nlinarith [q.isLt]⟩

private def depthLayerParams (n d : ℕ) (θ : Fin (n * (d + 1)) → ℝ) (l : Fin d) : Fin n → ℝ :=
  fun q ↦ θ ⟨n * (l.val + 1) + q.val, by
    have h1 : n * (l.val + 1) ≤ n * d := Nat.mul_le_mul_left n l.isLt
    have h2 : n * (d + 1) = n * d + n := Nat.mul_succ n d
    omega⟩

/-- Full Sim et al. hardware-efficient ansatz `V(θ)` on `n` qubits and depth `d` parameterized by
`n * (d + 1)` `R_Y` rotation angles (`Algorithm.pdf`). -/
noncomputable def simAnsatz (n d : ℕ) (θ : Fin (n * (d + 1)) → ℝ) :
    RealReg (2 ^ n) ≃ₗᵢ[ℝ] RealReg (2 ^ n) :=
  Fin.foldl d
    (fun acc l ↦ (acc.trans (simEntangleEquiv n)).trans
      (ryLayerEquiv n (depthLayerParams n d θ l)))
    (ryLayerEquiv n (initLayerParams n d θ))

/-- Unfolding `simAnsatz n d θ` as a left fold over ansatz depth `d`. -/
theorem simAnsatz_eq_foldl (n d : ℕ) (θ : Fin (n * (d + 1)) → ℝ) :
    simAnsatz n d θ =
      Fin.foldl d
        (fun acc l ↦ (acc.trans (simEntangleEquiv n)).trans
          (ryLayerEquiv n (fun q : Fin n ↦ θ ⟨n * (l.val + 1) + q.val, by
            have h1 : n * (l.val + 1) ≤ n * d := Nat.mul_le_mul_left n l.isLt
            have h2 : n * (d + 1) = n * d + n := Nat.mul_succ n d
            omega⟩)))
        (ryLayerEquiv n (fun q : Fin n ↦ θ ⟨q.val, by nlinarith [q.isLt]⟩)) := by
  rfl

/-- At depth `d = 0`, `simAnsatz n 0 θ` reduces to the initial `R_Y` rotation layer. -/
theorem simAnsatz_zero_depth (n : ℕ) (θ : Fin (n * (0 + 1)) → ℝ) :
    simAnsatz n 0 θ = ryLayerEquiv n (fun q : Fin n ↦ θ ⟨q.val, by nlinarith [q.isLt]⟩) := by
  rfl

/-- Depth-step recurrence for `simAnsatz n (d + 1) θ`. -/
theorem simAnsatz_succ (n d : ℕ) (θ : Fin (n * (d + 1 + 1)) → ℝ) :
    simAnsatz n (d + 1) θ =
      ((simAnsatz n d (fun i ↦ θ ⟨i.val, by nlinarith [i.isLt]⟩)).trans
        (simEntangleEquiv n)).trans
        (ryLayerEquiv n (fun q : Fin n ↦
          θ ⟨n * (d + 1) + q.val, by nlinarith [q.isLt]⟩)) := by
  dsimp only [simAnsatz]
  rw [Fin.foldl_succ_last]
  rfl

/-- Unnormalized discrete amplitude vector `lam0 • simAnsatz n d θ |0⟩` prepared by the Sim et al.
ansatz and scaling parameter `lam0`. -/
noncomputable def simAnsatzState (n d : ℕ) (lam0 : ℝ) (θ : Fin (n * (d + 1)) → ℝ) :
    RealReg (2 ^ n) :=
  ansatzPrepare (simAnsatz n d) lam0 θ

/-- Definitional expansion of `simAnsatzState`. -/
theorem simAnsatzState_def (n d : ℕ) (lam0 : ℝ) (θ : Fin (n * (d + 1)) → ℝ) :
    simAnsatzState n d lam0 θ = ansatzPrepare (simAnsatz n d) lam0 θ := by
  rfl

/-- Evaluation of `simAnsatzState` as `lam0 • simAnsatz n d θ |0⟩`. -/
@[simp, grind =] theorem simAnsatzState_apply (n d : ℕ) (lam0 : ℝ) (θ : Fin (n * (d + 1)) → ℝ) :
    simAnsatzState n d lam0 θ = lam0 • simAnsatz n d θ (ketBasis (2 ^ n) 0) := by
  rw [simAnsatzState_def, ansatzPrepare_def]

/-- Applying `simAnsatz n d θ` to the initial computational basis state `|0⟩` produces a unit-norm
vector in `RealReg (2 ^ n)`. -/
theorem norm_simAnsatz_ketBasis_zero (n d : ℕ) (θ : Fin (n * (d + 1)) → ℝ) :
    ‖simAnsatz n d θ (ketBasis (2 ^ n) 0)‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map, norm_ketBasis]

/-- Applying `simAnsatz n d θ` to `|0⟩` produces a normalized quantum state. -/
theorem isNormalizedState_simAnsatz_ketBasis_zero (n d : ℕ) (θ : Fin (n * (d + 1)) → ℝ) :
    QuantumInformation.IsNormalizedState (simAnsatz n d θ (ketBasis (2 ^ n) 0)) :=
  (QuantumInformation.isNormalizedState_iff _).mpr (norm_simAnsatz_ketBasis_zero n d θ)

/-- The Euclidean norm of `simAnsatzState n d lam0 θ` equals `|lam0|`. -/
theorem norm_simAnsatzState (n d : ℕ) (lam0 : ℝ) (θ : Fin (n * (d + 1)) → ℝ) :
    ‖simAnsatzState n d lam0 θ‖ = |lam0| :=
  norm_ansatzPrepare (simAnsatz n d) lam0 θ

/-- At depth `d = 0` and zero rotation angles `θ = 0`, `simAnsatz n 0 0` is the identity isometry.
-/
theorem simAnsatz_depth_zero_zero (n : ℕ) :
    simAnsatz n 0 0 = LinearIsometryEquiv.refl ℝ (RealReg (2 ^ n)) := by
  rw [simAnsatz_zero_depth]
  have hz : (fun q : Fin n ↦ (0 : Fin (n * (0 + 1)) → ℝ) ⟨q.val, by nlinarith [q.isLt]⟩) =
      0 := rfl
  rw [hz, ryLayerEquiv_zero]

/-- At zero rotation angles `θ = 0`, increasing circuit depth by one composes `simAnsatz n d 0`
with the cyclic entangling ladder `simEntangleEquiv n`. -/
theorem simAnsatz_zero_succ (n d : ℕ) :
    simAnsatz n (d + 1) 0 = (simAnsatz n d 0).trans (simEntangleEquiv n) := by
  rw [simAnsatz_succ]
  have h1 : (fun i : Fin (n * (d + 1)) ↦ (0 : Fin (n * (d + 1 + 1)) → ℝ)
      ⟨i.val, by nlinarith [i.isLt]⟩) = 0 := rfl
  have h2 : (fun q : Fin n ↦ (0 : Fin (n * (d + 1 + 1)) → ℝ)
      ⟨n * (d + 1) + q.val, by nlinarith [q.isLt]⟩) = 0 := rfl
  rw [h1, h2, ryLayerEquiv_zero, LinearIsometryEquiv.trans_refl]

/-- At zero rotation angles `θ = 0`, `simAnsatz n d 0` fixes the initial state `|0⟩` for every
qubit count `n` and depth `d`. -/
@[simp] theorem simAnsatz_zero (n d : ℕ) :
    simAnsatz n d 0 (ketBasis (2 ^ n) 0) = ketBasis (2 ^ n) 0 := by
  induction d with
  | zero => rw [simAnsatz_depth_zero_zero]; rfl
  | succ d ih =>
    rw [simAnsatz_zero_succ, LinearIsometryEquiv.trans_apply, ih, simEntangleEquiv_ketBasis_zero]

/-- For `n < 2` qubits (where `simEntangleEquiv n = refl`), `simAnsatz n d 0` is the identity
isometry for every depth `d`. -/
theorem simAnsatz_zero_of_lt_two {n : ℕ} (hn : n < 2) (d : ℕ) :
    simAnsatz n d 0 = LinearIsometryEquiv.refl ℝ (RealReg (2 ^ n)) := by
  induction d with
  | zero => exact simAnsatz_depth_zero_zero n
  | succ d ih =>
    rw [simAnsatz_zero_succ, ih, simEntangleEquiv_of_lt_two hn, LinearIsometryEquiv.refl_trans]

/-- Verified rotation-angle counts `n * (d + 1)` and total control-parameter counts
`p = n * (d + 1) + 1` (including `lam0`) across all `(n, d)` configurations in Figure 1
(`Algorithm.pdf`), Section 6.1 (`main.tex:1229`), and `tab:P2_results` (`main.tex:1327–1366`).
-/
theorem simAnsatz_table_param_counts :
    (3 * (2 + 1) = 9 ∧ 3 * (2 + 1) + 1 = 10) ∧
    (4 * (2 + 1) = 12 ∧ 4 * (2 + 1) + 1 = 13) ∧
    (3 * (4 + 1) = 15 ∧ 3 * (4 + 1) + 1 = 16) ∧
    (4 * (4 + 1) = 20 ∧ 4 * (4 + 1) + 1 = 21) ∧
    (4 * (6 + 1) = 28 ∧ 4 * (6 + 1) + 1 = 29) ∧
    (5 * (6 + 1) = 35 ∧ 5 * (6 + 1) + 1 = 36) ∧
    (5 * (8 + 1) = 45 ∧ 5 * (8 + 1) + 1 = 46) := by
  norm_num

/-- Minimal ansatz depths `d ∈ {2, 3, 6, 10, 18}` for `n ∈ {3, 4, 5, 6, 7}` at which the total
control-parameter count `p = n * (d + 1) + 1` satisfies `2 ^ n ≤ p` while `n * d + 1 < 2 ^ n`,
matching the `10⁻⁷` threshold depths in Appendix B (`tab:combined_threshold`,
`main.tex:1877, 1881–1899`) for the Section 6.2 setup (`tab:P2_results`,
`main.tex:1327–1366`). -/
theorem appendixB_min_depth_param_threshold :
    (2 ^ 3 ≤ 3 * (2 + 1) + 1 ∧ 3 * 2 + 1 < 2 ^ 3) ∧
    (2 ^ 4 ≤ 4 * (3 + 1) + 1 ∧ 4 * 3 + 1 < 2 ^ 4) ∧
    (2 ^ 5 ≤ 5 * (6 + 1) + 1 ∧ 5 * 6 + 1 < 2 ^ 5) ∧
    (2 ^ 6 ≤ 6 * (10 + 1) + 1 ∧ 6 * 10 + 1 < 2 ^ 6) ∧
    (2 ^ 7 ≤ 7 * (18 + 1) + 1 ∧ 7 * 18 + 1 < 2 ^ 7) := by
  norm_num

/-! ### 2. VQA Optimization, Stopping Criterion, Error Metrics, and Qubit-Count Scaling -/

/-- Any global minimizer `(lam0Star, lamStar)` of `vqaCost E V` yields a prepared state whose
energy is at most `E (ansatzPrepare V lam0 lam)` for every `(lam0, lam)`. -/
theorem vqaCost_le_of_isMinOn {N m : ℕ} [NeZero N] (E : RealReg N → ℝ)
    (V : (Fin m → ℝ) → (RealReg N ≃ₗᵢ[ℝ] RealReg N)) (lam0Star : ℝ) (lamStar : Fin m → ℝ)
    (hmin : ∀ lam0 lam, vqaCost E V lam0Star lamStar ≤ vqaCost E V lam0 lam)
    (lam0 : ℝ) (lam : Fin m → ℝ) :
    E (ansatzPrepare V lam0Star lamStar) ≤ E (ansatzPrepare V lam0 lam) := by
  simpa only [vqaCost_apply] using hmin lam0 lam

/-- The cost-variation stopping criterion never triggers at initial step `k = 0`. -/
theorem not_isStoppingTriggeredAt_zero (C : ℕ → ℝ) : ¬ IsStoppingTriggeredAt C 0 := by
  rw [isStoppingTriggeredAt_iff]; omega

/-- A single-step cost variation strictly below `1e-8` at `1 ≤ k` triggers `IsStoppingTriggeredAt`.
-/
theorem isStoppingTriggeredAt_of_single_step {C : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (h1 : |C k - C (k - 1)| < (1e-8 : ℝ)) : IsStoppingTriggeredAt C k :=
  (isStoppingTriggeredAt_iff C k).mpr (Or.inl ⟨hk, h1⟩)

/-- Three consecutive cost variations strictly below `1e-7` at `3 ≤ k` trigger
`IsStoppingTriggeredAt`. -/
theorem isStoppingTriggeredAt_of_three_steps {C : ℕ → ℝ} {k : ℕ} (hk : 3 ≤ k)
    (h1 : |C k - C (k - 1)| < (1e-7 : ℝ)) (h2 : |C (k - 1) - C (k - 2)| < (1e-7 : ℝ))
    (h3 : |C (k - 2) - C (k - 3)| < (1e-7 : ℝ)) : IsStoppingTriggeredAt C k :=
  (isStoppingTriggeredAt_iff C k).mpr (Or.inr ⟨hk, h1, h2, h3⟩)

/-- A constant cost sequence triggers `IsStoppingTriggeredAt` at every step `1 ≤ k`. -/
theorem isStoppingTriggeredAt_const (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    IsStoppingTriggeredAt (fun _ ↦ c) k :=
  isStoppingTriggeredAt_of_single_step hk (by norm_num)

/-- Percentage relative `L²` displacement error `relL2PercentError L uVq uNls` is non-negative. -/
theorem relL2PercentError_nonneg (L : ℝ) (uVq uNls : ℝ → ℝ) :
    0 ≤ relL2PercentError L uVq uNls := by
  rw [relL2PercentError_apply]
  positivity

/-- Percentage relative `L²` displacement error vanishes when `uVq = uNls`. -/
theorem relL2PercentError_self (L : ℝ) (u : ℝ → ℝ) :
    relL2PercentError L u u = 0 := by
  rw [relL2PercentError_apply]
  simp

/-- Maximum displacement-gradient error `gradMaxError L duVq duNls` is non-negative. -/
theorem gradMaxError_nonneg (L : ℝ) (duVq duNls : ℝ → ℝ) :
    0 ≤ gradMaxError L duVq duNls := by
  rw [gradMaxError_apply]
  refine Real.sSup_nonneg ?_
  rintro y ⟨x, _, rfl⟩
  exact abs_nonneg _

/-- Maximum displacement-gradient error vanishes when `duVq = duNls` on `[0, L]` (`0 ≤ L`). -/
theorem gradMaxError_self {L : ℝ} (hL : 0 ≤ L) (du : ℝ → ℝ) :
    gradMaxError L du du = 0 := by
  rw [gradMaxError_apply]
  have himg : ((fun x ↦ |du x - du x|) '' Icc 0 L) = {0} := by
    ext y
    simp only [mem_image, mem_Icc, sub_self, abs_zero, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, ⟨le_rfl, hL⟩, hy.symm⟩⟩
  rw [himg, csSup_singleton]

/-- Maximum qubit count `(k + 1) * n - 1` for the direct-expansion order-`k` Taylor scheme on an
`n`-qubit main register (`main.tex:1229`). -/
def directExpansionMaxQubits (n k : ℕ) : ℕ := (k + 1) * n - 1

/-- Definitional expansion of `directExpansionMaxQubits`. -/
theorem directExpansionMaxQubits_def (n k : ℕ) :
    directExpansionMaxQubits n k = (k + 1) * n - 1 := by rfl

/-- Pointwise evaluation of `directExpansionMaxQubits`. -/
@[simp, grind =] theorem directExpansionMaxQubits_apply (n k : ℕ) :
    directExpansionMaxQubits n k = (k + 1) * n - 1 := by rfl

/-- Maximum qubit count `4 * n - 1 + 2 * a` for the Section 6.3 (`BE1`/`BE2`) block-encoding cubic
scheme on an `n`-qubit main register with `a` post-measurement ancillas per block encoding
(`2 * a` postselection ancillas total: `4` for `BE1` at `a = 2` and `6` for `BE2` at `a = 3`,
with `3` circuits vs. `8` for direct `D1`, `main.tex:1449`, matching `15` and `17` qubits at
`n = 3`; compare `3 * n + 5` at `main.tex:764, 779` for `n`-dependent cubic block encoding with
`3` ancillas per block encoding). -/
def blockEncodingCubicMaxQubits (n a : ℕ) : ℕ := 4 * n - 1 + 2 * a

/-- Definitional expansion of `blockEncodingCubicMaxQubits`. -/
theorem blockEncodingCubicMaxQubits_def (n a : ℕ) :
    blockEncodingCubicMaxQubits n a = 4 * n - 1 + 2 * a := by rfl

/-- Pointwise evaluation of `blockEncodingCubicMaxQubits`. -/
@[simp, grind =] theorem blockEncodingCubicMaxQubits_apply (n a : ℕ) :
    blockEncodingCubicMaxQubits n a = 4 * n - 1 + 2 * a := by rfl

/-- For cubic Taylor truncation (`k = 3`), `directExpansionMaxQubits n 3` equals `4 * n - 1`
(`main.tex:1376`). -/
theorem directExpansionMaxQubits_three (n : ℕ) :
    directExpansionMaxQubits n 3 = 4 * n - 1 := by
  rw [directExpansionMaxQubits_apply]

/-- Section 4.1 (`main.tex:764, 779`) block-encoding QNPU circuit qubit-count register breakdowns
for `2 ≤ n`: single block encodings of `α^{(K,g)}` and `β^{(K,g)}` use `n` main-register
qubits, `n - 2` reusable adder ancillas, and `2` or `3` postselection ancillas (`2 * n` and
`2 * n + 1` qubits), while the two-port cubic circuit (`eq:cubic_block_encode_formula`,
`fig:block_encode_qnpu`) uses `2 * n` input-register qubits, `n - 2` shared adder ancillas, `1`
Hadamard ancilla, and `6 = 2 * 3` postselection ancillas (`3 * n + 5` qubits total). -/
theorem sec41_blockEncoding_qubit_counts {n : ℕ} (hn : 2 ≤ n) :
    (n + (n - 2) + 2 = 2 * n ∧ n + (n - 2) + 3 = 2 * n + 1) ∧
      2 * n + (n - 2) + 1 + 6 = 3 * n + 5 := by
  omega

/-- Verified maximum circuit qubit counts `11, 14, 17` for `T3, T4, T5` (`n = 3, k = 3, 4, 5`) and
`15, 17` for `BE1, BE2` (`n = 3, a = 2, 3`) (`main.tex:1229, 1449`). -/
theorem benchmark_qubit_counts :
    directExpansionMaxQubits 3 3 = 11 ∧
    directExpansionMaxQubits 3 4 = 14 ∧
    directExpansionMaxQubits 3 5 = 17 ∧
    blockEncodingCubicMaxQubits 3 2 = 15 ∧
    blockEncodingCubicMaxQubits 3 3 = 17 := by
  norm_num

/-- Verified Section 6.3 (`main.tex:1449`) block-encoding postselection ancilla counts (`2 * 2 = 4`
for `BE1` and `2 * 3 = 6` for `BE2`, requiring `3` circuits compared to `8` for direct `D1`) and
resulting maximum circuit qubit counts `15` and `17` at `n = 3`. -/
theorem sec63_postselection_ancilla_counts :
    (2 * 2 = 4 ∧ blockEncodingCubicMaxQubits 3 2 = directExpansionMaxQubits 3 3 + 4 ∧
      blockEncodingCubicMaxQubits 3 2 = 15) ∧
    (2 * 3 = 6 ∧ blockEncodingCubicMaxQubits 3 3 = directExpansionMaxQubits 3 3 + 6 ∧
      blockEncodingCubicMaxQubits 3 3 = 17) := by
  simp only [blockEncodingCubicMaxQubits_apply, directExpansionMaxQubits_apply]
  norm_num

/-! ### 3. Section 6.1 and Section 6.3 Benchmark Meshes and Joint Non-Vacuity Witnesses -/

/-- Under the discrete IHT constraint `y e = ihtRatio (p1ElemDeriv (meshStep X) u e)` with
admissible element strains `-1 < p1ElemDeriv (meshStep X) u e`, `p1IhtPenaltyEnergy` reduces
to the two-term IHT discrete potential energy. -/
theorem p1IhtPenaltyEnergy_eq_two_term_of_constraint {N : ℕ} (μ pBar pen : ℝ)
    (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (y : Fin N → ℝ)
    (hy : ∀ e : Fin N, -1 < p1ElemDeriv (meshStep X) u e ∧
      y e = ihtRatio (p1ElemDeriv (meshStep X) u e)) :
    p1IhtPenaltyEnergy μ pBar pen X B u y =
      (∑ e : Fin N, meshStep X e *
        (μ * (p1ElemDeriv (meshStep X) u e + (1 / 2) * (p1ElemDeriv (meshStep X) u e) ^ 2 -
          logIhtPoly 2 (p1ElemDeriv (meshStep X) u e)))) -
        p1BodyForceQuadrature X B u - pBar * u (Fin.last N) := by
  rw [p1IhtPenaltyEnergy_apply]
  congr 2
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  obtain ⟨hdx, hye⟩ := hy e
  have hpen : y e * (p1ElemDeriv (meshStep X) u e + 2) - p1ElemDeriv (meshStep X) u e = 0 := by
    have h0 := (iht_constraint_eq_zero_iff hdx).mpr hye
    linarith
  have hiht2 : logIhtPoly 2 (p1ElemDeriv (meshStep X) u e) = 2 * (y e + (1 / 3) * y e ^ 3) := by
    rw [logIhtPoly_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      ← hye]
    norm_num
  rw [hpen, hiht2]
  ring

/-- Uniform 8-element (`9`-node) first-order mesh on `[0, 1]` used in Section 6.1 and Section 6.2
(`main.tex:1224`). -/
noncomputable def sec61UniformNodes : Fin 9 → ℝ := fun i ↦ (i.val : ℝ) / 8

/-- Definitional expansion of `sec61UniformNodes`. -/
theorem sec61UniformNodes_def : sec61UniformNodes = fun i : Fin 9 ↦ (i.val : ℝ) / 8 := by rfl

/-- Pointwise evaluation of `sec61UniformNodes`. -/
@[simp, grind =] theorem sec61UniformNodes_apply (i : Fin 9) :
    sec61UniformNodes i = (i.val : ℝ) / 8 := by rfl

/-- `sec61UniformNodes` forms a strict interval subdivision of `[0, 1]`. -/
theorem isStrictIntervalSubdivision_sec61UniformNodes :
    Order.IsStrictIntervalSubdivision sec61UniformNodes 0 1 := by
  refine Order.isStrictIntervalSubdivision_iff.mpr ⟨fun i j hij ↦ ?_, ?_, ?_⟩
  · rw [sec61UniformNodes_apply, sec61UniformNodes_apply]
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by norm_num)
  · simp [sec61UniformNodes_apply]
  · simp [sec61UniformNodes_apply]

/-- Every element `e : Fin 8` of `sec61UniformNodes` has uniform step size `1 / 8`. -/
theorem meshStep_sec61UniformNodes (e : Fin 8) :
    meshStep sec61UniformNodes e = 1 / 8 := by
  rw [meshStep_apply, sec61UniformNodes_apply, sec61UniformNodes_apply]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- Joint non-vacuity witness for the Section 6.1 problem (`L = 1`, `μ = 1`, `uBar = 0`,
`pBar = 0`, `B(x) = 1.5 * x`, `pen = 100`, `n = 3`, `d = 2`): verifies strict subdivision of
`sec61UniformNodes`, uniform step size `1 / 8`, continuum strong-solution well-posedness and
Taylor-convergence bound `|u'(x)| < 1` on `[0, 1]`, discrete `P¹` Taylor energy exactness, and
both discrete and continuum IHT penalty exactness. -/
theorem sec61_benchmark_joint_nonvacuity :
    let B : ℝ → ℝ := fun x ↦ (3 / 2 : ℝ) * x
    let uEx : ℝ → ℝ := exactDisplacement1D 1 1 0 0 B
    let u : Fin 9 → ℝ := fun i ↦ (sec61UniformNodes i) ^ 2 / 4
    let y : Fin 8 → ℝ := fun e ↦ ihtRatio (p1ElemDeriv (meshStep sec61UniformNodes) u e)
    Order.IsStrictIntervalSubdivision sec61UniformNodes 0 1 ∧
      (∀ e : Fin 8, meshStep sec61UniformNodes e = 1 / 8) ∧
      IsStrongSolution1D 1 1 0 0 B uEx ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |deriv uEx x| < 1) ∧
      taylorPotentialEnergy1D 3 1 1 0 B (p1Field sec61UniformNodes u) =
        p1TaylorEnergy 3 1 0 sec61UniformNodes B u ∧
      p1IhtPenaltyEnergy 1 0 100 sec61UniformNodes B u y =
        (∑ e : Fin 8, meshStep sec61UniformNodes e *
          (1 * (p1ElemDeriv (meshStep sec61UniformNodes) u e +
            (1 / 2) * (p1ElemDeriv (meshStep sec61UniformNodes) u e) ^ 2 -
            logIhtPoly 2 (p1ElemDeriv (meshStep sec61UniformNodes) u e)))) -
          p1BodyForceQuadrature sec61UniformNodes B u - 0 * u (Fin.last 8) ∧
      ihtPenaltyEnergy1D 1 1 0 100 B uEx (fun x ↦ ihtRatio (deriv uEx x)) =
        (∫ x in (0 : ℝ)..1,
          (1 * (deriv uEx x + (1 / 2) * deriv uEx x ^ 2 - logIhtPoly 2 (deriv uEx x)) -
            B x * uEx x)) - 0 * uEx 1 := by
  dsimp only
  let B : ℝ → ℝ := fun x ↦ (3 / 2 : ℝ) * x
  let uEx : ℝ → ℝ := exactDisplacement1D 1 1 0 0 B
  let u : Fin 9 → ℝ := fun i ↦ (sec61UniformNodes i) ^ 2 / 4
  let y : Fin 8 → ℝ := fun e ↦ ihtRatio (p1ElemDeriv (meshStep sec61UniformNodes) u e)
  have hX := isStrictIntervalSubdivision_sec61UniformNodes
  have hstep := meshStep_sec61UniformNodes
  have hB_cont : Continuous B := continuous_const.mul continuous_id
  have hstrong : IsStrongSolution1D 1 1 0 0 B uEx :=
    isStrongSolution1D_exactDisplacement1D (by norm_num) (by norm_num) hB_cont
  have hstr : ∀ x ∈ Icc (0 : ℝ) 1, |deriv uEx x| < 1 :=
    fun x hx ↦ abs_deriv_exactDisplacement1D_linearBodyForce_lt_one 0 (by norm_num) (by norm_num) hx
  let P : Polynomial ℝ := Polynomial.C (3 / 2 : ℝ) * Polynomial.X
  have hPB : B = fun x ↦ P.eval x := funext fun x ↦ by simp [B, P]
  have hdegP : P.natDegree ≤ 2 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have htay : taylorPotentialEnergy1D 3 1 1 0 B (p1Field sec61UniformNodes u) =
      p1TaylorEnergy 3 1 0 sec61UniformNodes B u := by
    rw [hPB]
    exact taylorPotentialEnergy1D_p1Field_poly_eq 3 hX hdegP u
  have hy_gt : ∀ e : Fin 8, -1 < p1ElemDeriv (meshStep sec61UniformNodes) u e := fun e ↦ by
    rw [p1ElemDeriv_apply, hstep e]
    dsimp only [u]
    rw [sec61UniformNodes_apply, sec61UniformNodes_apply]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    have he0 : (0 : ℝ) ≤ e.val := Nat.cast_nonneg e.val
    nlinarith
  have hiht_disc := p1IhtPenaltyEnergy_eq_two_term_of_constraint 1 0 100 sec61UniformNodes B u y
    fun e ↦ ⟨hy_gt e, rfl⟩
  have hiht_cont := ihtPenaltyEnergy1D_eq_two_term_of_constraint (L := 1) (μ := 1) (pBar := 0)
    (pen := 100) (B := B) (u := uEx) (y := fun x ↦ ihtRatio (deriv uEx x)) zero_le_one
    fun x hx ↦ ⟨(abs_lt.mp (hstr x hx)).1, rfl⟩
  exact ⟨hX, hstep, hstrong, hstr, htay, hiht_disc, hiht_cont⟩

/-- Non-uniform 4-element (`5`-node) second-order (`P²`) mesh on `[0, 1]` with element lengths
`[0.5, 0.2, 0.1, 0.2]` from Section 6.3 (`main.tex:1384`). -/
def sec63P2Nodes : Fin 5 → ℝ := ![0, 0.5, 0.7, 0.8, 1.0]

/-- Definitional expansion of `sec63P2Nodes`. -/
theorem sec63P2Nodes_def : sec63P2Nodes = ![0, 0.5, 0.7, 0.8, 1.0] := by rfl

/-- Non-uniform 8-element (`9`-node) first-order (`P¹`) mesh on `[0, 1]` with element lengths
`[0.25, 0.25, 0.1, 0.1, 0.05, 0.05, 0.1, 0.1]` obtained by uniform bisection of `sec63P2Nodes`
(`main.tex:1384`). -/
def sec63P1Nodes : Fin 9 → ℝ := ![0, 0.25, 0.5, 0.6, 0.7, 0.75, 0.8, 0.9, 1.0]

/-- Definitional expansion of `sec63P1Nodes`. -/
theorem sec63P1Nodes_def :
    sec63P1Nodes = ![0, 0.25, 0.5, 0.6, 0.7, 0.75, 0.8, 0.9, 1.0] := by rfl

/-- `sec63P2Nodes` forms a strict interval subdivision of `[0, 1]`. -/
theorem isStrictIntervalSubdivision_sec63P2Nodes :
    Order.IsStrictIntervalSubdivision sec63P2Nodes 0 1 := by
  refine Order.isStrictIntervalSubdivision_iff.mpr ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_,
    by norm_num [sec63P2Nodes], by norm_num [sec63P2Nodes]⟩
  fin_cases i <;> norm_num [sec63P2Nodes]

/-- `sec63P1Nodes` forms a strict interval subdivision of `[0, 1]`. -/
theorem isStrictIntervalSubdivision_sec63P1Nodes :
    Order.IsStrictIntervalSubdivision sec63P1Nodes 0 1 := by
  refine Order.isStrictIntervalSubdivision_iff.mpr ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_,
    by norm_num [sec63P1Nodes], by norm_num [sec63P1Nodes]⟩
  fin_cases i <;> norm_num [sec63P1Nodes]

/-- Element lengths of `sec63P2Nodes` equal `![0.5, 0.2, 0.1, 0.2]`. -/
theorem meshStep_sec63P2Nodes (e : Fin 4) :
    meshStep sec63P2Nodes e = (![0.5, 0.2, 0.1, 0.2] : Fin 4 → ℝ) e := by
  fin_cases e <;> norm_num [meshStep_apply, sec63P2Nodes]

/-- Element lengths of `sec63P1Nodes` equal `![0.25, 0.25, 0.1, 0.1, 0.05, 0.05, 0.1, 0.1]`. -/
theorem meshStep_sec63P1Nodes (e : Fin 8) :
    meshStep sec63P1Nodes e =
      (![0.25, 0.25, 0.1, 0.1, 0.05, 0.05, 0.1, 0.1] : Fin 8 → ℝ) e := by
  fin_cases e <;> norm_num [meshStep_apply, sec63P1Nodes]

/-- `sec63P1Nodes` is a nested refinement of `sec63P2Nodes`: even-indexed vertices coincide with
`sec63P2Nodes`. -/
theorem sec63P1Nodes_even_eq_sec63P2Nodes (k : Fin 5) :
    sec63P1Nodes ⟨2 * k.val, by omega⟩ = sec63P2Nodes k := by
  fin_cases k <;> norm_num [sec63P1Nodes, sec63P2Nodes]

/-- Joint non-vacuity witness for the Section 6.3 non-uniform mesh problem (`L = 1`, `μ = 1`,
`uBar = 0.1`, `pBar = -0.8`, `B(x) = 5 * x ^ 2`): verifies strict subdivision and exact element
lengths of `sec63P2Nodes` and `sec63P1Nodes`, nested vertex refinement, continuum strong-solution
well-posedness of `exactDisplacement1D`, discrete `P¹` Taylor energy exactness, and discrete `P²`
strain-energy quadrature exactness with positive Gauss-point stretch. -/
theorem sec63_benchmark_joint_nonvacuity :
    let B : ℝ → ℝ := fun x ↦ 5 * x ^ 2
    let uDof : Fin 9 → ℝ := fun i ↦ 0.1 + 0.2 * sec63P1Nodes i
    Order.IsStrictIntervalSubdivision sec63P2Nodes 0 1 ∧
      Order.IsStrictIntervalSubdivision sec63P1Nodes 0 1 ∧
      (∀ e : Fin 4, meshStep sec63P2Nodes e = (![0.5, 0.2, 0.1, 0.2] : Fin 4 → ℝ) e) ∧
      (∀ e : Fin 8, meshStep sec63P1Nodes e =
        (![0.25, 0.25, 0.1, 0.1, 0.05, 0.05, 0.1, 0.1] : Fin 8 → ℝ) e) ∧
      (∀ k : Fin 5, sec63P1Nodes ⟨2 * k.val, by omega⟩ = sec63P2Nodes k) ∧
      IsStrongSolution1D 1 1 0.1 (-0.8) B (exactDisplacement1D 1 1 0.1 (-0.8) B) ∧
      uDof 0 = 0.1 ∧
      (∀ e : Fin 8, 0 < 1 + p1ElemDeriv (meshStep sec63P1Nodes) uDof e) ∧
      taylorPotentialEnergy1D 3 1 1 (-0.8) B (p1Field sec63P1Nodes uDof) =
        p1TaylorEnergy 3 1 (-0.8) sec63P1Nodes B uDof ∧
      (∀ (e : Fin 4) (g : Fin 2),
        0 < 1 + deriv (p2Field sec63P2Nodes uDof) (elemGaussCoord sec63P2Nodes e g)) ∧
      energyQuadTerm 1 1 (p2Field sec63P2Nodes uDof) =
        p2QuadEnergy 1 (meshStep sec63P2Nodes) uDof ∧
      energyHigherTerm 3 1 1 (p2Field sec63P2Nodes uDof) =
        p2HigherEnergy 3 1 (meshStep sec63P2Nodes) uDof ∧
      IsAdmissibleDisplacement 1 0.1 (p2Field sec63P2Nodes uDof) := by
  dsimp only
  let B : ℝ → ℝ := fun x ↦ 5 * x ^ 2
  let uDof : Fin 9 → ℝ := fun i ↦ 0.1 + 0.2 * sec63P1Nodes i
  have hB_cont : Continuous B := continuous_const.mul (continuous_pow 2)
  have hstrong : IsStrongSolution1D 1 1 0.1 (-0.8) B (exactDisplacement1D 1 1 0.1 (-0.8) B) :=
    isStrongSolution1D_exactDisplacement1D (by norm_num) (by norm_num) hB_cont
  have hu0 : uDof 0 = 0.1 := by norm_num [uDof, sec63P1Nodes]
  have hp1_str : ∀ e : Fin 8, 0 < 1 + p1ElemDeriv (meshStep sec63P1Nodes) uDof e := fun e ↦ by
    fin_cases e <;> norm_num [p1ElemDeriv_apply, meshStep_apply, uDof, sec63P1Nodes]
  let P : Polynomial ℝ := Polynomial.C 5 * Polynomial.X ^ 2
  have hPB : B = fun x ↦ P.eval x := funext fun x ↦ by simp [B, P]
  have hdegP : P.natDegree ≤ 2 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have htay : taylorPotentialEnergy1D 3 1 1 (-0.8) B (p1Field sec63P1Nodes uDof) =
      p1TaylorEnergy 3 1 (-0.8) sec63P1Nodes B uDof := by
    rw [hPB]
    exact taylorPotentialEnergy1D_p1Field_poly_eq 3
      isStrictIntervalSubdivision_sec63P1Nodes hdegP uDof
  have hidx : ∀ (e' : Fin 4) (j : Fin 3),
      p2LocalNode 4 e' j = ⟨2 * e'.val + j.val, by omega⟩ :=
    fun e' j ↦ Fin.ext (p2LocalNode_val 4 e' j)
  have hloc : ∀ e : Fin 4,
      uDof (p2LocalNode 4 e 0) = 0.1 + 0.2 * sec63P2Nodes e.castSucc ∧
      uDof (p2LocalNode 4 e 1) =
        0.1 + 0.2 * ((sec63P2Nodes e.castSucc + sec63P2Nodes e.succ) / 2) ∧
      uDof (p2LocalNode 4 e 2) = 0.1 + 0.2 * sec63P2Nodes e.succ := fun e ↦ by
    simp only [hidx]
    fin_cases e <;> refine ⟨?_, ?_, ?_⟩ <;> norm_num [uDof, sec63P1Nodes, sec63P2Nodes]
  have hderiv_cell : ∀ (e : Fin 4) (x : ℝ),
      ∑ j : Fin 3, uDof (p2LocalNode 4 e j) * FiniteElement.quadLagrangeShapeDeriv
        (sec63P2Nodes e.castSucc) ((sec63P2Nodes e.castSucc + sec63P2Nodes e.succ) / 2)
        (sec63P2Nodes e.succ) j x = 0.2 := fun e x ↦ by
    rw [Fin.sum_univ_three, (hloc e).1, (hloc e).2.1, (hloc e).2.2]
    fin_cases e <;>
      norm_num [sec63P2Nodes, FiniteElement.quadLagrangeShapeDeriv_zero,
        FiniteElement.quadLagrangeShapeDeriv_one, FiniteElement.quadLagrangeShapeDeriv_two] <;>
      ring
  have hp2_str : ∀ (e : Fin 4) (g : Fin 2),
      0 < 1 + deriv (p2Field sec63P2Nodes uDof) (elemGaussCoord sec63P2Nodes e g) := fun e g ↦ by
    rw [deriv_p2Field_elemGaussCoord isStrictIntervalSubdivision_sec63P2Nodes.strictMono uDof e g]
    have hEq : (2 / meshStep sec63P2Nodes e) *
        ∑ j : Fin 3, uDof (p2LocalNode 4 e j) * betaII j g = 0.2 := by
      rw [Fin.sum_univ_three, (hloc e).1, (hloc e).2.1, (hloc e).2.2]
      fin_cases e <;>
        norm_num [betaII_apply, refQuadShapeDeriv_apply,
          FiniteElement.quadLagrangeShapeDeriv_zero, FiniteElement.quadLagrangeShapeDeriv_one,
          FiniteElement.quadLagrangeShapeDeriv_two, meshStep_apply, sec63P2Nodes] <;>
        ring
    rw [hEq]
    norm_num
  have hp2_adm : IsAdmissibleDisplacement 1 0.1 (p2Field sec63P2Nodes uDof) :=
    isAdmissibleDisplacement_p2Field isStrictIntervalSubdivision_sec63P2Nodes hu0 fun e x _ ↦ by
      rw [hderiv_cell e x]; norm_num
  exact ⟨isStrictIntervalSubdivision_sec63P2Nodes, isStrictIntervalSubdivision_sec63P1Nodes,
    meshStep_sec63P2Nodes, meshStep_sec63P1Nodes, sec63P1Nodes_even_eq_sec63P2Nodes,
    hstrong, hu0, hp1_str, htay, hp2_str,
    energyQuadTerm_p2Field_eq isStrictIntervalSubdivision_sec63P2Nodes uDof,
    energyHigherTerm_three_p2Field_eq isStrictIntervalSubdivision_sec63P2Nodes uDof, hp2_adm⟩

end Papers.arxiv_2605_29181
