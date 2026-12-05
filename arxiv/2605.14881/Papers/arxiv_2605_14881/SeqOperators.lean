module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Ji Guan, Mingsheng Ying,
   "QSeqSim: A Symbolic Simulator for Qiskit While Loops Using Sequential Quantum Circuits",
   arXiv:2605.14881, https://arxiv.org/abs/2605.14881, DOI:
   https://doi.org/10.1007/978-3-032-26204-2_30. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Normalize
public import CslibFrontier.Foundations.Quantum.Measurement.Classical
public import Papers.arxiv_2605_14881.BitSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symbolic Operators for Sequential Quantum Circuits

This module formalizes the register partition `Q[m + l] = Q_ex[m] ∪ Q_in[l]` and the three core
symbolic operators of `QSeqSim` (`arXiv:2605.14881`, Appendices A–D) on the bit-sliced Boolean
encoding `(k, {F_x^i})`:

1. **State composition** (`stateCompose`, Theorem 1 / `thm:app-tensor`, Appendix B), together with
   the remark on unitarily prepared external inputs `U |e⟩ ⊗ |ψ_in⟩ = (U ⊗ I)(|e⟩ ⊗ |ψ_in⟩)`.
2. **Mid-circuit measurement** (`midMeasure`, Theorem 2 / `thm:app-mid`; and `midMeasureMulti`,
   Corollary 1 / `cor:app-mid-multi`, Appendix C).
3. **State retention / partial trace** (`stateRetain`, Theorem 3 / `thm:app-trace`, Appendix D),
   linking the conditional state `Cslib.Quantum.condState`, the selective Lüders update
   `Cslib.Quantum.projOutcomes`, and the reduced density matrix `Cslib.Quantum.partialTraceLeft`.

## Main definitions

* `Papers.arxiv_2605_14881.splitStateEquiv`: isometric identification of `Qubits (m + l)` with
  bipartite states on `BitString m × BitString l`.
* `Papers.arxiv_2605_14881.stateCompose`: symbolic tensor product
  `(k_in, {F_{d,ex}^0 ∧ F_{x,in}^i})`.
* `Papers.arxiv_2605_14881.midMeasure`, `Papers.arxiv_2605_14881.midMeasureMulti`: single-
  and multi-qubit Boolean mid-circuit measurement operators.
* `Papers.arxiv_2605_14881.stateRetain`: Boolean state-retention (cofactoring) operator discarding
  measured external qubits.

## Main results

* `Papers.arxiv_2605_14881.stateCompose_sound` (Theorem 1 / `thm:app-tensor`).
* `Papers.arxiv_2605_14881.prepared_external_compose` (Appendix B Remark).
* `Papers.arxiv_2605_14881.midMeasure_sound` (Theorem 2 / `thm:app-mid`).
* `Papers.arxiv_2605_14881.midMeasureMulti_eq_fold`,
  `Papers.arxiv_2605_14881.midMeasureMulti_sound` (Corollary 1 / `cor:app-mid-multi`).
* `Papers.arxiv_2605_14881.stateRetain_sound`,
  `Papers.arxiv_2605_14881.stateRetain_partialTraceLeft` (Theorem 3 / `thm:app-trace`).
-/

public section

namespace Papers.arxiv_2605_14881

open Finset

/-! ### Register Partition `Q[m + l] = Q_ex[m] ∪ Q_in[l]` -/

/-- Extract the `m`-bit external register `Q_ex[m] = {q_0, …, q_{m-1}}` from an `(m + l)`-bit
string. -/
def splitEx {m l : ℕ} (z : Cslib.BitString (m + l)) : Cslib.BitString m :=
  fun j ↦ z (Fin.castAdd l j)

/-- Extract the `l`-bit internal register `Q_in[l] = {q_m, …, q_{m+l-1}}` from an `(m + l)`-bit
string. -/
def splitIn {m l : ℕ} (z : Cslib.BitString (m + l)) : Cslib.BitString l :=
  fun j ↦ z (Fin.natAdd m j)

/-- Concatenate an external `m`-bit string and an internal `l`-bit string into an `(m + l)`-bit
string. -/
def joinBits {m l : ℕ} (s : Cslib.BitString m) (t : Cslib.BitString l) :
    Cslib.BitString (m + l) :=
  Fin.addCases s t

@[simp]
theorem joinBits_castAdd {m l : ℕ} (s : Cslib.BitString m) (t : Cslib.BitString l) (j : Fin m) :
    joinBits s t (Fin.castAdd l j) = s j := by
  simp [joinBits]

@[simp]
theorem joinBits_natAdd {m l : ℕ} (s : Cslib.BitString m) (t : Cslib.BitString l) (j : Fin l) :
    joinBits s t (Fin.natAdd m j) = t j := by
  simp [joinBits]

@[simp]
theorem splitEx_apply {m l : ℕ} (z : Cslib.BitString (m + l)) (j : Fin m) :
    splitEx z j = z (Fin.castAdd l j) := by
  rfl

@[simp]
theorem splitIn_apply {m l : ℕ} (z : Cslib.BitString (m + l)) (j : Fin l) :
    splitIn z j = z (Fin.natAdd m j) := by
  rfl

@[simp]
theorem splitEx_joinBits {m l : ℕ} (s : Cslib.BitString m) (t : Cslib.BitString l) :
    splitEx (joinBits s t) = s := by
  funext j
  simp [splitEx, joinBits]

@[simp]
theorem splitIn_joinBits {m l : ℕ} (s : Cslib.BitString m) (t : Cslib.BitString l) :
    splitIn (joinBits s t) = t := by
  funext j
  simp [splitIn, joinBits]

@[simp]
theorem joinBits_splitEx_splitIn {m l : ℕ} (z : Cslib.BitString (m + l)) :
    joinBits (splitEx z) (splitIn z) = z := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp [joinBits, splitEx]
  · simp [joinBits, splitIn]

/-- Canonical equivalence `(Fin (m + l) → Bool) ≃ (Fin m → Bool) × (Fin l → Bool)` separating
external and internal registers. -/
def splitBitStringEquiv (m l : ℕ) :
    Cslib.BitString (m + l) ≃ Cslib.BitString m × Cslib.BitString l where
  toFun z := (splitEx z, splitIn z)
  invFun p := joinBits p.1 p.2
  left_inv := joinBits_splitEx_splitIn
  right_inv p := Prod.ext (splitEx_joinBits p.1 p.2) (splitIn_joinBits p.1 p.2)

/-- Embedding of the external register wires `{q_0, …, q_{m-1}}` into `{q_0, …, q_{m+l-1}}`. -/
def exWireEmb (m l : ℕ) : Fin m ↪ Fin (m + l) :=
  ⟨Fin.castAdd l, fun _ _ h ↦ Fin.castAdd_injective m l h⟩

@[simp]
theorem exWireEmb_apply (m l : ℕ) (j : Fin m) : exWireEmb m l j = Fin.castAdd l j := by
  rfl

/-- Big-endian natural-number index of a bitstring `z : BitString n`, matching the `s << l + t`
tensor-product indexing in Appendix B of `arXiv:2605.14881`. -/
def bitStringToNat {n : ℕ} (z : Cslib.BitString n) : ℕ :=
  ∑ i : Fin n, if z i then 2 ^ (n - 1 - i.val) else 0

/-- Big-endian concatenation law: `bitStringToNat (joinBits s t) = bitStringToNat s * 2^l +
bitStringToNat t`. -/
theorem bitStringToNat_joinBits {m l : ℕ} (s : Cslib.BitString m) (t : Cslib.BitString l) :
    bitStringToNat (joinBits s t) = bitStringToNat s * 2 ^ l + bitStringToNat t := by
  unfold bitStringToNat
  rw [Fin.sum_univ_add, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [joinBits, Fin.addCases_left, Fin.val_castAdd]
    split_ifs
    · have hexp : m + l - 1 - j.val = (m - 1 - j.val) + l := by omega
      rw [hexp, pow_add]
    · simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [joinBits, Fin.addCases_right, Fin.val_natAdd]
    have hexp : m + l - 1 - (m + j.val) = l - 1 - j.val := by omega
    rw [hexp]

/-- Linear isometric equivalence identifying the joint `(m + l)`-qubit space `Qubits (m + l)` with
the bipartite state space `EuclideanSpace ℂ (BitString m × BitString l)`. -/
noncomputable def splitStateEquiv (m l : ℕ) :
    Cslib.Quantum.Qubits (m + l) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Cslib.BitString m × Cslib.BitString l) where
  toFun Φ := WithLp.toLp 2 (fun p ↦ Φ.ofLp (joinBits p.1 p.2))
  invFun Ψ := WithLp.toLp 2 (fun z ↦ Ψ.ofLp (splitEx z, splitIn z))
  left_inv Φ := by
    ext z
    simp
  right_inv Ψ := by
    ext ⟨s, t⟩
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' Φ := by
    have hsq : ‖WithLp.toLp 2 (fun p : Cslib.BitString m × Cslib.BitString l ↦
        Φ.ofLp (joinBits p.1 p.2))‖ ^ 2 = ‖Φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv (splitBitStringEquiv m l).symm _ _ fun _ ↦ rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem splitStateEquiv_apply (m l : ℕ) (Φ : Cslib.Quantum.Qubits (m + l))
    (p : Cslib.BitString m × Cslib.BitString l) :
    (splitStateEquiv m l Φ).ofLp p = Φ.ofLp (joinBits p.1 p.2) := by
  rfl

@[simp]
theorem splitStateEquiv_symm_apply (m l : ℕ)
    (Ψ : EuclideanSpace ℂ (Cslib.BitString m × Cslib.BitString l))
    (z : Cslib.BitString (m + l)) :
    ((splitStateEquiv m l).symm Ψ).ofLp z = Ψ.ofLp (splitEx z, splitIn z) := by
  rfl

/-- `splitStateEquiv` preserves `measureProb` along `splitBitStringEquiv`. -/
theorem measureProb_splitStateEquiv_prefix (m l : ℕ) (Φ : Cslib.Quantum.Qubits (m + l))
    (M : Cslib.BitString m) :
    Cslib.Quantum.measureProb (splitStateEquiv m l Φ) (Finset.univ.filter fun p ↦ p.1 = M) =
      Cslib.Quantum.measureProb Φ (Finset.univ.filter fun z ↦ splitEx z = M) := by
  unfold Cslib.Quantum.measureProb
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv (splitBitStringEquiv m l).symm _ _ fun p ↦ by
    simp [splitBitStringEquiv]

/-! ### Boolean Literals and Cofactors -/

/-- The Boolean literal `q̃_t`: `¬q_t` if `b = false` (`M[q_t] = 0`), and `q_t` if `b = true`
(`M[q_t] = 1`). -/
def literal {n : ℕ} (t : Fin n) (b : Bool) : Cslib.BooleanFunction n :=
  fun z ↦ z t == b

/-- Single-qubit cofactor `F |_{q̃_t}` obtained by substituting `q_t := b` into `F`. -/
def cofactor {n : ℕ} (F : Cslib.BooleanFunction n) (t : Fin n) (b : Bool) :
    Cslib.BooleanFunction n :=
  fun z ↦ F (Function.update z t b)

/-- Multi-qubit literal conjunction `q̃_0 ⋯ q̃_{m-1}` on the external register `Q_ex[m]`. -/
def prefixLiteral (m l : ℕ) (M : Cslib.BitString m) : Cslib.BooleanFunction (m + l) :=
  fun z ↦ decide (splitEx z = M)

/-- `prefixLiteral m l M z = true` iff every external qubit literal `literal (castAdd l j) (M j)`
holds at `z`. -/
theorem prefixLiteral_eq_true_iff (m l : ℕ) (M : Cslib.BitString m)
    (z : Cslib.BitString (m + l)) :
    prefixLiteral m l M z = true ↔ ∀ j : Fin m, literal (Fin.castAdd l j) (M j) z = true := by
  simp only [prefixLiteral, decide_eq_true_eq, funext_iff, splitEx, literal, beq_iff_eq]

/-- Multi-qubit cofactor `F |_{q̃_0 ⋯ q̃_{m-1}}` on the joint register `Q_ex[m] ∪ Q_in[l]`,
fixing external qubits `q_0, …, q_{m-1}` to `M` while leaving `Q_in[l]` unchanged. -/
def cofactorPrefix {m l : ℕ} (F : Cslib.BooleanFunction (m + l)) (M : Cslib.BitString m) :
    Cslib.BooleanFunction (m + l) :=
  fun z ↦ F (joinBits M (splitIn z))

/-- Multi-qubit cofactor `F |_{q̃_0 ⋯ q̃_{m-1}}` viewed directly as a Boolean function on the
internal register `Q_in[l]` (Theorem 3 / `thm:app-trace`). -/
def restrictPrefix {m l : ℕ} (F : Cslib.BooleanFunction (m + l)) (M : Cslib.BitString m) :
    Cslib.BooleanFunction l :=
  fun t ↦ F (joinBits M t)

/-- Key Boolean identity underlying Theorem 2 (`thm:app-mid`):
`q̃_t ∧ (F |_{q̃_t}) = q̃_t ∧ F`. -/
theorem literal_and_cofactor {n : ℕ} (F : Cslib.BooleanFunction n) (t : Fin n) (b : Bool)
    (z : Cslib.BitString n) :
    (literal t b z && cofactor F t b z) = (literal t b z && F z) := by
  unfold literal cofactor
  by_cases hzt : z t = b
  · rw [hzt, beq_self_eq_true, Bool.true_and, Bool.true_and,
      Function.update_eq_self_iff.mpr hzt.symm]
  · simp [beq_eq_false_iff_ne.mpr hzt]

/-- Key Boolean identity underlying Corollary 1 (`cor:app-mid-multi`):
`(q̃_0 ⋯ q̃_{m-1}) ∧ (F |_{q̃_0 ⋯ q̃_{m-1}}) = (q̃_0 ⋯ q̃_{m-1}) ∧ F`. -/
theorem prefixLiteral_and_cofactorPrefix {m l : ℕ} (F : Cslib.BooleanFunction (m + l))
    (M : Cslib.BitString m) (z : Cslib.BitString (m + l)) :
    (prefixLiteral m l M z && cofactorPrefix F M z) = (prefixLiteral m l M z && F z) := by
  unfold prefixLiteral cofactorPrefix
  by_cases hM : splitEx z = M
  · subst hM
    simp [joinBits_splitEx_splitIn]
  · simp [hM]

/-! ### Theorem 1 (`thm:app-tensor`): State Composition -/

/-- Symbolic state composition (Theorem 1 / `thm:app-tensor`, Algorithm 2 line 4):
given external state `(0, {F_{x,ex}^i})` on `Q_ex[m]` and internal state `(k_in, {F_{x,in}^i})`
on `Q_in[l]`, forms `(k_in, {F_{d,ex}^0 ∧ F_{x,in}^i})` on `Q_ex[m] ∪ Q_in[l]`. -/
def stateCompose {m l r : ℕ} (ex : BitSlicedState m r) (inn : BitSlicedState l r) :
    BitSlicedState (m + l) r where
  scale := inn.scale
  slice x i z := ex.lsb .d (splitEx z) && inn.slice x i (splitIn z)

@[simp]
theorem stateCompose_scale {m l r : ℕ} (ex : BitSlicedState m r) (inn : BitSlicedState l r) :
    (stateCompose ex inn).scale = inn.scale := by
  rfl

@[simp]
theorem stateCompose_slice {m l r : ℕ} (ex : BitSlicedState m r) (inn : BitSlicedState l r)
    (x : AmpComp) (i : Fin r) (z : Cslib.BitString (m + l)) :
    (stateCompose ex inn).slice x i z = (ex.lsb .d (splitEx z) && inn.slice x i (splitIn z)) := by
  rfl

/-- Coordinatewise amplitude formula for `stateCompose` (Appendix B proof, lines 1087–1105):
when `ex` is a `scale = 0` encoding of `|j⟩`, the amplitude at `joinBits s t` (big-endian index
`s << l + t`) equals `ex.amp s * inn.amp t`. -/
theorem stateCompose_amp_joinBits {m l r : ℕ} (ex : BitSlicedState m r)
    (inn : BitSlicedState l r) {j : Cslib.BitString m} (hk : ex.scale = 0)
    (hket : ex.toState = Cslib.Quantum.ket j) (s : Cslib.BitString m) (t : Cslib.BitString l) :
    (stateCompose ex inn).amp (joinBits s t) = ex.amp s * inn.amp t := by
  have hex : ex.amp s = if s = j then 1 else 0 := by
    have hz := congrArg (fun v : Cslib.Quantum.Qubits m ↦ v.ofLp s) hket
    simpa only [BitSlicedState.toState_apply, Cslib.Quantum.ket_apply] using hz
  have hlsb : ex.lsb .d s = decide (s = j) := BitSlicedState.lsb_d_of_toState_ket hk hket s
  have hamp := BitSlicedState.amp_eq_ite_of_slice_and
    (ψ₁ := stateCompose ex inn) (ψ₂ := inn) (z₁ := joinBits s t) (z₂ := t)
    (cond := decide (s = j)) rfl (fun x i ↦ by simp [stateCompose, hlsb])
  rw [hex, hamp]
  by_cases hsj : s = j <;> simp [hsj]

/-- **Theorem 1 (`thm:app-tensor`, Appendix B)**: State composition on bit-sliced states
`stateCompose ex inn = (k_in, {F_{d,ex}^0 ∧ F_{x,in}^i})` realizes the exact Hilbert-space tensor
product `|ψ_ex⟩ ⊗ |ψ_in⟩` whenever `ex = (0, {F_{x,ex}^i})` represents a computational basis state
`|j⟩` on `Q_ex[m]` and `inn = (k_in, {F_{x,in}^i})` is an arbitrary state on `Q_in[l]`. -/
theorem stateCompose_sound {m l r : ℕ} (ex : BitSlicedState m r) (inn : BitSlicedState l r)
    {j : Cslib.BitString m} (hk : ex.scale = 0) (hket : ex.toState = Cslib.Quantum.ket j) :
    splitStateEquiv m l (stateCompose ex inn).toState =
      Cslib.Quantum.prodState ex.toState inn.toState := by
  ext ⟨s, t⟩
  simp only [splitStateEquiv_apply, BitSlicedState.toState_apply, Cslib.Quantum.prodState_apply]
  exact stateCompose_amp_joinBits ex inn hk hket s t

/-- **Appendix B Remark (prepared external inputs)**: for any preparatory unitary `U` on `Q_ex[m]`
and computational basis state `|e⟩`, `(U |e⟩) ⊗ |ψ_in⟩ = (U ⊗ I)(|e⟩ ⊗ |ψ_in⟩)`, where `U ⊗ I`
is `PlacedGate` placement of `U` on the external wires `exWireEmb m l`. -/
theorem prepared_external_compose_unitary {m l r : ℕ} (U : Cslib.Quantum.Gate m)
    (ex : BitSlicedState m r) (inn : BitSlicedState l r) {e : Cslib.BitString m}
    (hk : ex.scale = 0) (hket : ex.toState = Cslib.Quantum.ket e) :
    Cslib.Quantum.prodState (Cslib.Quantum.unitaryEquiv U ex.toState) inn.toState =
      splitStateEquiv m l
        ((Cslib.Quantum.PlacedGate.mk m U (exWireEmb m l)).eval (stateCompose ex inn).toState) := by
  ext ⟨s, t⟩
  simp only [Cslib.Quantum.prodState_apply, Cslib.Quantum.unitaryEquiv_apply,
    splitStateEquiv_apply, Cslib.Quantum.PlacedGate.eval, Matrix.mulVec, dotProduct,
    Cslib.Quantum.PlacedGate.matrix_apply, BitSlicedState.toState_apply]
  have hagree (x : Cslib.BitString (m + l)) :
      (∀ i : Fin (m + l), (¬∃ j : Fin m, exWireEmb m l j = i) → joinBits s t i = x i) ↔
        splitIn x = t := by
    constructor
    · intro h
      funext k
      have hnot : ¬∃ j : Fin m, exWireEmb m l j = Fin.natAdd m k := by
        rintro ⟨j, hj⟩
        have hv := congrArg Fin.val hj
        simp only [exWireEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      have heq := h (Fin.natAdd m k) hnot
      simp only [joinBits, Fin.addCases_right] at heq
      exact heq.symm
    · intro h i hi
      refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i hi
      · intro hnot
        exact absurd ⟨j, rfl⟩ hnot
      · intro _
        simp only [joinBits, Fin.addCases_right]
        exact (congrFun h k).symm
  rw [← Fintype.sum_equiv (splitBitStringEquiv m l).symm
    (fun p : Cslib.BitString m × Cslib.BitString l ↦
      (if ∀ i, (¬∃ j, exWireEmb m l j = i) → joinBits s t i = joinBits p.1 p.2 i then
        (U : Matrix _ _ ℂ) (joinBits s t ∘ exWireEmb m l) (joinBits p.1 p.2 ∘ exWireEmb m l)
      else 0) * (stateCompose ex inn).amp (joinBits p.1 p.2))
    _ (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  have hcomp (a : Cslib.BitString m) (b : Cslib.BitString l) :
      joinBits a b ∘ exWireEmb m l = a :=
    splitEx_joinBits a b
  have hinner (a : Cslib.BitString m) :
      (∑ b : Cslib.BitString l,
        (if ∀ i, (¬∃ j, exWireEmb m l j = i) → joinBits s t i = joinBits a b i then
          (U : Matrix _ _ ℂ) (joinBits s t ∘ exWireEmb m l) (joinBits a b ∘ exWireEmb m l)
        else 0) * (stateCompose ex inn).amp (joinBits a b)) =
        (U : Matrix _ _ ℂ) s a * (ex.amp a * inn.amp t) := by
    rw [Finset.sum_eq_single t]
    · simp only [hagree, splitIn_joinBits, ↓reduceIte, hcomp]
      rw [stateCompose_amp_joinBits ex inn hk hket]
    · intro b _ hbt
      have hfalse : ¬∀ i, (¬∃ j, exWireEmb m l j = i) → joinBits s t i = joinBits a b i :=
        fun h ↦ hbt (by simpa only [splitIn_joinBits] using (hagree (joinBits a b)).mp h)
      rw [ite_eq_right hfalse, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ t) hmem
  simp only [hinner, Finset.sum_mul, mul_assoc]

/-- **Appendix B Remark (circuit form)**: for any preparatory CQC `C` on `Q_ex[m]`,
`(C.eval |e⟩) ⊗ |ψ_in⟩ = (C.mapWires (exWireEmb m l)).eval (|e⟩ ⊗ |ψ_in⟩)`. -/
theorem prepared_external_compose_circuit {m l r : ℕ} (C : Cslib.Quantum.Circuit m)
    (ex : BitSlicedState m r) (inn : BitSlicedState l r) {e : Cslib.BitString m}
    (hk : ex.scale = 0) (hket : ex.toState = Cslib.Quantum.ket e) :
    Cslib.Quantum.prodState (C.eval ex.toState) inn.toState =
      splitStateEquiv m l
        ((C.mapWires (exWireEmb m l)).eval (stateCompose ex inn).toState) := by
  have hmat :
      (C.mapWires (exWireEmb m l)).matrix =
        (Cslib.Quantum.PlacedGate.mk m C.matrix (exWireEmb m l)).matrix := by
    apply Subtype.ext
    ext y x
    rw [Cslib.Quantum.Circuit.matrix_mapWires, Cslib.Quantum.PlacedGate.matrix_apply]
    have hiff : Cslib.Quantum.AgreeOff (exWireEmb m l) y x ↔
        ∀ j, (¬∃ i, exWireEmb m l i = j) → y j = x j := by
      simp [Cslib.Quantum.AgreeOff]
    exact if_congr hiff rfl rfl
  have heval :
      (C.mapWires (exWireEmb m l)).eval (stateCompose ex inn).toState =
        (Cslib.Quantum.PlacedGate.mk m C.matrix (exWireEmb m l)).eval
          (stateCompose ex inn).toState := by
    simp only [Cslib.Quantum.Circuit.eval, Cslib.Quantum.PlacedGate.eval, hmat]
  rw [heval]
  exact prepared_external_compose_unitary C.matrix ex inn hk hket

/-! ### Theorem 2 (`thm:app-mid`) & Corollary 1 (`cor:app-mid-multi`): Mid-Circuit Measurement -/

/-- Symbolic single-qubit mid-circuit measurement `MidMeasure(ψ, q_t, b)` (Theorem 2 /
`thm:app-mid`, Algorithm 1 line 481): preserves `k` and replaces each slice `F_x^i` by
`q̃_t ∧ (F_x^i |_{q̃_t})`. -/
def midMeasure {n r : ℕ} (ψ : BitSlicedState n r) (t : Fin n) (b : Bool) :
    BitSlicedState n r where
  scale := ψ.scale
  slice x i z := literal t b z && cofactor (ψ.slice x i) t b z

/-- **Theorem 2 (`thm:app-mid`, Appendix C)**: Single-qubit Boolean mid-circuit measurement
`midMeasure ψ t b` realizes the exact quantum orthogonal projection `projOutcomes (z t = b)` onto
the outcome-`b` eigenspace of qubit `q_t`. -/
theorem midMeasure_sound {n r : ℕ} (ψ : BitSlicedState n r) (t : Fin n) (b : Bool) :
    (midMeasure ψ t b).toState =
      Cslib.Quantum.projOutcomes (fun z : Cslib.BitString n ↦ z t = b) ψ.toState := by
  ext z
  rw [BitSlicedState.toState_apply, Cslib.Quantum.projOutcomes_apply, BitSlicedState.toState_apply]
  have hamp := BitSlicedState.amp_eq_ite_of_slice_and
    (ψ₁ := midMeasure ψ t b) (ψ₂ := ψ) (z₁ := z) (z₂ := z) (cond := literal t b z) rfl
    (fun x i ↦ literal_and_cofactor (ψ.slice x i) t b z)
  rw [hamp]
  by_cases hzt : z t = b <;> simp [literal, hzt]

/-- Density-matrix (selective Lüders branch) form of Theorem 2 (`thm:app-mid`). -/
theorem midMeasure_pureState {n r : ℕ} (ψ : BitSlicedState n r) (t : Fin n) (b : Bool) :
    Cslib.Quantum.pureState (midMeasure ψ t b).toState =
      Cslib.Quantum.classicalDensityBranch (fun z : Cslib.BitString n ↦ z t) b
        (Cslib.Quantum.pureState ψ.toState) := by
  rw [midMeasure_sound, Cslib.Quantum.classicalDensityBranch_pureState]

/-- Squared norm of `midMeasure ψ t b` equals the unnormalized measurement probability of outcome
`b` on qubit `q_t`. -/
theorem norm_midMeasure_sq {n r : ℕ} (ψ : BitSlicedState n r) (t : Fin n) (b : Bool) :
    ‖(midMeasure ψ t b).toState‖ ^ 2 =
      Cslib.Quantum.measureProb ψ.toState (Finset.univ.filter fun z ↦ z t = b) := by
  rw [midMeasure_sound, Cslib.Quantum.norm_projOutcomes_sq]

/-- Single-qubit mid-circuit measurements commute. -/
theorem midMeasure_comm {n r : ℕ} (ψ : BitSlicedState n r) (t₁ t₂ : Fin n) (b₁ b₂ : Bool) :
    midMeasure (midMeasure ψ t₁ b₁) t₂ b₂ = midMeasure (midMeasure ψ t₂ b₂) t₁ b₁ := by
  ext x i z
  · rfl
  · simp only [midMeasure, literal_and_cofactor]
    rw [← Bool.and_assoc, Bool.and_comm (literal t₂ b₂ z), Bool.and_assoc]

/-- Repeating the same single-qubit mid-circuit measurement is idempotent. -/
theorem midMeasure_self {n r : ℕ} (ψ : BitSlicedState n r) (t : Fin n) (b : Bool) :
    midMeasure (midMeasure ψ t b) t b = midMeasure ψ t b := by
  ext x i z
  · rfl
  · simp only [midMeasure, literal_and_cofactor]
    rw [← Bool.and_assoc, Bool.and_self]

/-- Symbolic multi-qubit mid-circuit measurement on the external register
`Q_ex[m] = {q_0, …, q_{m-1}}` (Corollary 1 / `cor:app-mid-multi`):
`F̂_x^i = (q̃_0 ⋯ q̃_{m-1}) ∧ (F_x^i |_{q̃_0 ⋯ q̃_{m-1}})`. -/
def midMeasureMulti {m l r : ℕ} (ψ : BitSlicedState (m + l) r) (M : Cslib.BitString m) :
    BitSlicedState (m + l) r where
  scale := ψ.scale
  slice x i z := prefixLiteral m l M z && cofactorPrefix (ψ.slice x i) M z

/-- Iterated application of `midMeasure` successively to `q_0, …, q_{m-1}`. -/
def midMeasurePrefixFold {m l r : ℕ} (ψ : BitSlicedState (m + l) r) (M : Cslib.BitString m) :
    BitSlicedState (m + l) r :=
  (List.finRange m).foldl (fun acc j ↦ midMeasure acc (Fin.castAdd l j) (M j)) ψ

private theorem foldl_midMeasure_prefix_scale {m l r : ℕ} (L : List (Fin m))
    (M : Cslib.BitString m) (ψ : BitSlicedState (m + l) r) :
    (L.foldl (fun acc j ↦ midMeasure acc (Fin.castAdd l j) (M j)) ψ).scale = ψ.scale := by
  induction L generalizing ψ with
  | nil => rfl
  | cons a L ih => exact ih (midMeasure ψ (Fin.castAdd l a) (M a))

private theorem foldl_midMeasure_prefix_slice {m l r : ℕ} (L : List (Fin m))
    (M : Cslib.BitString m) (ψ : BitSlicedState (m + l) r) (x : AmpComp) (i : Fin r)
    (z : Cslib.BitString (m + l)) :
    (L.foldl (fun acc j ↦ midMeasure acc (Fin.castAdd l j) (M j)) ψ).slice x i z =
      ((L.all (fun j ↦ literal (Fin.castAdd l j) (M j) z)) && ψ.slice x i z) := by
  induction L generalizing ψ with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons, ih, List.all_cons]
    simp only [midMeasure, literal_and_cofactor]
    rw [Bool.and_comm (literal (Fin.castAdd l a) (M a) z) (L.all _), Bool.and_assoc]

/-- **Corollary 1 (`cor:app-mid-multi`) proof equivalence**: the single-shot multi-qubit operator
`midMeasureMulti ψ M` is bit-for-bit identical to applying Theorem 2 (`midMeasure`) successively
to `q_0, …, q_{m-1}`. -/
theorem midMeasureMulti_eq_fold {m l r : ℕ} (ψ : BitSlicedState (m + l) r)
    (M : Cslib.BitString m) :
    midMeasureMulti ψ M = midMeasurePrefixFold ψ M := by
  ext x i z
  · exact (foldl_midMeasure_prefix_scale (List.finRange m) M ψ).symm
  · rw [midMeasurePrefixFold, foldl_midMeasure_prefix_slice]
    simp only [midMeasureMulti, prefixLiteral_and_cofactorPrefix]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [prefixLiteral_eq_true_iff, List.all_eq_true]
    exact ⟨fun h j _ ↦ h j, fun h j ↦ h j (List.mem_finRange j)⟩

/-- **Corollary 1 (`cor:app-mid-multi`, Appendix C)**: Multi-qubit mid-circuit measurement
`midMeasureMulti ψ M` realizes the exact quantum orthogonal projection onto the joint eigenspace
`{z | splitEx z = M}` of the external register `Q_ex[m]`. -/
theorem midMeasureMulti_sound {m l r : ℕ} (ψ : BitSlicedState (m + l) r)
    (M : Cslib.BitString m) :
    (midMeasureMulti ψ M).toState =
      Cslib.Quantum.projOutcomes (fun z : Cslib.BitString (m + l) ↦ splitEx z = M) ψ.toState := by
  ext z
  rw [BitSlicedState.toState_apply, Cslib.Quantum.projOutcomes_apply, BitSlicedState.toState_apply]
  have hamp := BitSlicedState.amp_eq_ite_of_slice_and
    (ψ₁ := midMeasureMulti ψ M) (ψ₂ := ψ) (z₁ := z) (z₂ := z) (cond := prefixLiteral m l M z) rfl
    (fun x i ↦ prefixLiteral_and_cofactorPrefix (ψ.slice x i) M z)
  rw [hamp]
  by_cases hM : splitEx z = M <;> simp [prefixLiteral, hM]

/-- Density-matrix (selective Lüders branch) form of Corollary 1 (`cor:app-mid-multi`). -/
theorem midMeasureMulti_pureState {m l r : ℕ} (ψ : BitSlicedState (m + l) r)
    (M : Cslib.BitString m) :
    Cslib.Quantum.pureState (midMeasureMulti ψ M).toState =
      Cslib.Quantum.classicalDensityBranch splitEx M (Cslib.Quantum.pureState ψ.toState) := by
  rw [midMeasureMulti_sound, Cslib.Quantum.classicalDensityBranch_pureState]

/-- Squared norm of `midMeasureMulti ψ M` equals the unnormalized measurement probability of
external outcome `M`. -/
theorem norm_midMeasureMulti_sq {m l r : ℕ} (ψ : BitSlicedState (m + l) r)
    (M : Cslib.BitString m) :
    ‖(midMeasureMulti ψ M).toState‖ ^ 2 =
      Cslib.Quantum.measureProb ψ.toState (Finset.univ.filter fun z ↦ splitEx z = M) := by
  rw [midMeasureMulti_sound, Cslib.Quantum.norm_projOutcomes_sq]

/-! ### Theorem 3 (`thm:app-trace`): State Retention and Partial Trace -/

/-- Symbolic state retention (Theorem 3 / `thm:app-trace`, Algorithm 2 line 8):
after measuring `Q_ex[m]` with outcome `M`, retains the internal register `Q_in[l]` by
cofactoring each Boolean slice `F_x^i` to `F_x^i |_{q̃_0 ⋯ q̃_{m-1}}` and preserving `k`. -/
def stateRetain {m l r : ℕ} (ψ : BitSlicedState (m + l) r) (M : Cslib.BitString m) :
    BitSlicedState l r where
  scale := ψ.scale
  slice x i := restrictPrefix (ψ.slice x i) M

@[simp]
theorem stateRetain_scale {m l r : ℕ} (ψ : BitSlicedState (m + l) r) (M : Cslib.BitString m) :
    (stateRetain ψ M).scale = ψ.scale := by
  rfl

@[simp]
theorem stateRetain_slice {m l r : ℕ} (ψ : BitSlicedState (m + l) r) (M : Cslib.BitString m)
    (x : AmpComp) (i : Fin r) (t : Cslib.BitString l) :
    (stateRetain ψ M).slice x i t = ψ.slice x i (joinBits M t) := by
  rfl

/-- **Theorem 3 (`thm:app-trace`, Appendix D — pure conditional state)**: State retention
`stateRetain ψ M` computes the exact unnormalized conditional state `(⟨M| ⊗ I) |ψ⟩`
(`Cslib.Quantum.condState M`) on the internal Hilbert space `H_in`. -/
theorem stateRetain_sound {m l r : ℕ} (ψ : BitSlicedState (m + l) r) (M : Cslib.BitString m) :
    (stateRetain ψ M).toState = Cslib.Quantum.condState M (splitStateEquiv m l ψ.toState) := by
  ext t
  simp only [BitSlicedState.toState_apply, Cslib.Quantum.condState_apply, splitStateEquiv_apply]
  exact BitSlicedState.amp_eq_of_slice_eq rfl (fun _ _ ↦ rfl)

/-- **Appendix D ("Relation to mid-circuit measurement", lines 1194–1198)**: the post-measurement
joint state of Corollary 1 factors as `|M⟩ ⊗ |ψ_in⟩`, where `|ψ_in⟩` is the retained internal
state of Theorem 3. -/
theorem midMeasureMulti_eq_prodState_stateRetain {m l r : ℕ} (ψ : BitSlicedState (m + l) r)
    (M : Cslib.BitString m) :
    splitStateEquiv m l (midMeasureMulti ψ M).toState =
      Cslib.Quantum.prodState (Cslib.Quantum.ket M) (stateRetain ψ M).toState := by
  ext ⟨s, t⟩
  simp only [splitStateEquiv_apply, midMeasureMulti_sound, Cslib.Quantum.projOutcomes_apply,
    splitEx_joinBits, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply,
    stateRetain_sound, Cslib.Quantum.condState_apply]
  by_cases hsM : s = M
  · subst hsM
    simp
  · simp [hsM]

/-- **Theorem 3 (`thm:app-trace`, Appendix D — partial trace)**: taking the partial trace
`Tr_{H_ex}` (`Cslib.Quantum.partialTraceLeft`) over the measured external subsystem of the joint
post-measurement pure state yields exactly `|ψ_in⟩⟨ψ_in|` for the retained state
`stateRetain ψ M`. -/
theorem stateRetain_partialTraceLeft {m l r : ℕ} (ψ : BitSlicedState (m + l) r)
    (M : Cslib.BitString m) :
    Cslib.Quantum.pureState (stateRetain ψ M).toState =
      Cslib.Quantum.partialTraceLeft
        (Cslib.Quantum.pureState (splitStateEquiv m l (midMeasureMulti ψ M).toState)) := by
  ext t₁ t₂
  rw [Cslib.Quantum.partialTraceLeft_apply]
  simp only [midMeasureMulti_eq_prodState_stateRetain, Cslib.Quantum.pureState_apply,
    Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single M]
  · simp
  · intro s _ hsM
    simp [hsM]
  · intro hmem
    exact absurd (Finset.mem_univ M) hmem

/-- Squared norm of the retained state `stateRetain ψ M` equals the unnormalized probability of
external outcome `M`, computed directly via weighted model counting `wmcProb`. -/
theorem norm_stateRetain_sq {m l r : ℕ} (ψ : BitSlicedState (m + l) r) (M : Cslib.BitString m) :
    ‖(stateRetain ψ M).toState‖ ^ 2 =
      wmcProb ψ (Finset.univ.filter fun z ↦ splitEx z = M) := by
  rw [stateRetain_sound, Cslib.Quantum.norm_condState_sq, measureProb_splitStateEquiv_prefix,
    wmcProb_eq_measureProb]

/-- Normalizing the retained state `stateRetain ψ M` reproduces the exact normalized quantum
post-measurement state `Cslib.Quantum.postMeasure M`. -/
theorem stateRetain_normalize_eq_postMeasure {m l r : ℕ} (ψ : BitSlicedState (m + l) r)
    (M : Cslib.BitString m) :
    (((‖(stateRetain ψ M).toState‖⁻¹ : ℝ) : ℂ)) • (stateRetain ψ M).toState =
      Cslib.Quantum.postMeasure M (splitStateEquiv m l ψ.toState) := by
  rw [stateRetain_sound, Cslib.Quantum.postMeasure_def]

/-- Normalized partial-trace form of Theorem 3 (`thm:app-trace`): whenever external outcome `M` has
nonzero probability, normalizing the traced-out post-measurement density matrix yields the exact
density matrix `|postMeasure M⟩⟨postMeasure M|`. -/
theorem stateRetain_normalizeDensity {m l r : ℕ} (ψ : BitSlicedState (m + l) r)
    (M : Cslib.BitString m) :
    Cslib.Quantum.normalizeDensity
      (Cslib.Quantum.partialTraceLeft
        (Cslib.Quantum.pureState (splitStateEquiv m l (midMeasureMulti ψ M).toState))) =
      Cslib.Quantum.pureState (Cslib.Quantum.postMeasure M (splitStateEquiv m l ψ.toState)) := by
  rw [← stateRetain_partialTraceLeft, ← stateRetain_normalize_eq_postMeasure]
  ext t₁ t₂
  rw [Cslib.Quantum.normalizeDensity_apply, Matrix.smul_apply, Cslib.Quantum.trace_pureState,
    Complex.ofReal_re, Cslib.Quantum.pureState_apply, Cslib.Quantum.pureState_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.real_smul]
  have hreal :
      ((((‖(stateRetain ψ M).toState‖ ^ 2)⁻¹ : ℝ) : ℂ)) =
        ((‖(stateRetain ψ M).toState‖⁻¹ : ℝ) : ℂ) * ((‖(stateRetain ψ M).toState‖⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow]
  rw [hreal]
  ring

end Papers.arxiv_2605_14881
