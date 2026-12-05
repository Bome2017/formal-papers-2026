module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syed Asad Shah, A. Yavuz Oruc, "On the
   Reachability Problem in Quantum Petri Nets", arXiv:2608.21428,
   https://arxiv.org/abs/2608.21428. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2608_21428.Defs
import Mathlib.Tactic.Ring

/-!
# Quantum Register Encodings and Unitarity of the Transition Operator (Lemma 1)

Formalizes the quantum register encodings of Algorithm 1 (Steps 1–3, `main.tex:153-175`) and
Lemma 1 (`main.tex:269-293`) of Shah and Oruc, *On the Reachability Problem in Quantum Petri Nets*
(`arXiv:2608.21428`).

## Formalization note on Lemma 1 and Footnote 4

Footnote 4 (`main.tex:192-196`) writes the single-transition action as
$U_t \lvert\mu\rangle\lvert b\rangle = \lvert\mu + e_t(\mu, v_t)\Delta_t\rangle
\lvert b \oplus e_t(\mu, v_t)\rangle$, whereas the authors' Q# implementation in Appendix A
(Listing 1, `main.tex:1079-1129`) first toggles the firing qubit $b' = b \oplus e_t(\mu)$ and then
updates the marking register controlled on the *updated* firing qubit $b'$, implementing
$U_t^{\mathrm{rev}} \lvert\mu\rangle\lvert b\rangle =
\lvert\mu + (b \oplus e_t(\mu))\Delta_t \pmod{2^{w_M}}\rangle\lvert b \oplus e_t(\mu)\rangle$.

This module proves both:
* `Papers.arxiv_2608_21428.literalSingleTransMatrix_not_mem_unitaryGroup`: the literal Footnote 4
  formula fails injectivity and is **not** unitary whenever some transition `t` is enabled at a
  marking `μ` and disabled at `fire t μ` (colliding `(|μ⟩|0⟩)` and `(|fire t μ⟩|1⟩)`).
* `Papers.arxiv_2608_21428.transitionMatrix_mem_unitaryGroup` and
  `Papers.arxiv_2608_21428.transitionOp`: the two-stage reversible operator from Appendix A
  Listing 1 is strictly unitary (`∈ Matrix.unitaryGroup`) for every QPN, and agrees identically
  with Footnote 4 on the `b = false` Phase-I subspace (`transitionOp_ket_false`).

## Main definitions

* `Papers.arxiv_2608_21428.placeWidth`, `Papers.arxiv_2608_21428.transWidth`, and
  `Papers.arxiv_2608_21428.totalQubits`: exact register qubit widths
  $\lceil \log_2(n + 1) \rceil$, $\lceil \log_2(k + 1) \rceil$, and total Phase-I qubit count.
* `Papers.arxiv_2608_21428.MarkingReg`, `Papers.arxiv_2608_21428.StepBasis`,
  `Papers.arxiv_2608_21428.encodeMarking`, `Papers.arxiv_2608_21428.decodeMarking`,
  `Papers.arxiv_2608_21428.decodeTrans`, and `Papers.arxiv_2608_21428.encodeTrans`.
* `Papers.arxiv_2608_21428.permLinearIsometryEquiv`: unitary permutation operator on
  `EuclideanSpace ℂ ι`.
* `Papers.arxiv_2608_21428.transitionStepEquiv`, `Papers.arxiv_2608_21428.transitionOp`, and
  `Papers.arxiv_2608_21428.transitionMatrix`: the reversible transition operator $U_T$.
* `Papers.arxiv_2608_21428.literalSingleTransMap` and
  `Papers.arxiv_2608_21428.literalSingleTransMatrix`: Footnote 4's literal formula.

## Main results

* `Papers.arxiv_2608_21428.transitionMatrix_mem_unitaryGroup`: Lemma 1 — $U_T$ is unitary.
* `Papers.arxiv_2608_21428.transitionOp_ket_false`: on `b = false` and valid markings of a
  conservative QPN, $U_T$ performs exact Petri-net firing without modular wraparound.
* `Papers.arxiv_2608_21428.literalSingleTransMatrix_not_mem_unitaryGroup`: counterexample
  showing Footnote 4's literal formula is not unitary.
-/

public section

namespace Papers.arxiv_2608_21428

open Finset Cslib.Quantum

universe u v

section RegisterWidths

/-- Number of qubits allocated per place in the marking register: $\lceil \log_2(n + 1) \rceil$
(Step 3, Footnote 3, `main.tex:172-174`). -/
def placeWidth (n : ℕ) : ℕ :=
  Nat.clog 2 (n + 1)

/-- Formula for `placeWidth n`. -/
theorem placeWidth_eq (n : ℕ) : placeWidth n = Nat.clog 2 (n + 1) := by rfl

/-- Number of qubits allocated per ancillary transition register: $\lceil \log_2(k + 1) \rceil$
(Step 1, Footnote 1, `main.tex:155-162`). -/
def transWidth (k : ℕ) : ℕ :=
  Nat.clog 2 (k + 1)

/-- Formula for `transWidth k`. -/
theorem transWidth_eq (k : ℕ) : transWidth k = Nat.clog 2 (k + 1) := by rfl

/-- Total number of qubits used in Phase I of Algorithm 1:
$m \lceil \log_2(n + 1) \rceil + p \lceil \log_2(k + 1) \rceil + p$ (`main.tex:914-915`). -/
def totalQubits (m n k p : ℕ) : ℕ :=
  m * placeWidth n + p * transWidth k + p

/-- Formula for `totalQubits m n k p`. -/
theorem totalQubits_eq (m n k p : ℕ) :
    totalQubits m n k p = m * placeWidth n + p * transWidth k + p := by rfl

/-- Every token count `x ≤ n` fits strictly below `2 ^ placeWidth n`. -/
theorem lt_two_pow_placeWidth {n x : ℕ} (hx : x ≤ n) : x < 2 ^ placeWidth n := by
  have h : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) (n + 1)
  unfold placeWidth
  omega

/-- Every transition index `x ≤ k` (including `0` for no-transition and `1, ..., k` for
transitions) fits strictly below `2 ^ transWidth k`. -/
theorem lt_two_pow_transWidth {k x : ℕ} (hx : x ≤ k) : x < 2 ^ transWidth k := by
  have h : k + 1 ≤ 2 ^ Nat.clog 2 (k + 1) := Nat.le_pow_clog (by norm_num) (k + 1)
  unfold transWidth
  omega

/-- The transition register state space size `2 ^ transWidth k` is strictly positive. -/
theorem zero_lt_two_pow_transWidth (k : ℕ) : 0 < 2 ^ transWidth k :=
  Nat.pos_of_ne_zero (by positivity)

/-- For $k \ge 1$ transitions, each transition register has at least $2$ computational basis
states. -/
theorem two_le_two_pow_transWidth {k : ℕ} (hk : 1 ≤ k) : 2 ≤ 2 ^ transWidth k := by
  have h := lt_two_pow_transWidth (k := k) (x := k) le_rfl
  omega

/-- The marking register basis states for place set `P` and token budget `n`: each place stores
an integer in `{0, ..., 2 ^ placeWidth n - 1}`. -/
abbrev MarkingReg (P : Type u) (n : ℕ) := P → Fin (2 ^ placeWidth n)

/-- Decode a marking register basis state into a natural-number cardinality marking `P → ℕ`. -/
def decodeMarking {P : Type u} {n : ℕ} (r : MarkingReg P n) : P → ℕ :=
  fun p ↦ (r p).val

/-- Encode a cardinality marking `μ : P → ℕ` satisfying `∀ p, μ p ≤ n` into `MarkingReg P n`. -/
def encodeMarking {P : Type u} (n : ℕ) (μ : P → ℕ) (hμ : ∀ p, μ p ≤ n) : MarkingReg P n :=
  fun p ↦ ⟨μ p, lt_two_pow_placeWidth (hμ p)⟩

/-- Decoding an encoded marking recovers the original marking. -/
@[simp]
theorem decodeMarking_encodeMarking {P : Type u} (n : ℕ) (μ : P → ℕ) (hμ : ∀ p, μ p ≤ n) :
    decodeMarking (encodeMarking n μ hμ) = μ := by
  funext p
  rfl

/-- Evaluating an encoded marking at place `p` recovers `μ p`. -/
@[simp]
theorem encodeMarking_apply_val {P : Type u} (n : ℕ) (μ : P → ℕ) (hμ : ∀ p, μ p ≤ n) (p : P) :
    (encodeMarking n μ hμ p).val = μ p := by rfl

/-- Two encodings of equal markings coincide regardless of the bounding proofs. -/
theorem encodeMarking_congr {P : Type u} (n : ℕ) {μ₁ μ₂ : P → ℕ}
    (h₁ : ∀ p, μ₁ p ≤ n) (h₂ : ∀ p, μ₂ p ≤ n) (h : μ₁ = μ₂) :
    encodeMarking n μ₁ h₁ = encodeMarking n μ₂ h₂ := by
  funext p
  apply Fin.ext
  simpa [encodeMarking_apply_val] using congrFun h p

/-- `encodeMarking` is injective on markings bounded by `n`. -/
theorem encodeMarking_injective {P : Type u} (n : ℕ) {μ₁ μ₂ : P → ℕ}
    (h₁ : ∀ p, μ₁ p ≤ n) (h₂ : ∀ p, μ₂ p ≤ n)
    (heq : encodeMarking n μ₁ h₁ = encodeMarking n μ₂ h₂) : μ₁ = μ₂ := by
  have h := congrArg decodeMarking heq
  simpa using h

/-- Idle (no-transition) computational basis state `|0⟩` of a transition register (`main.tex:161`).
-/
def idleTrans (k : ℕ) : Fin (2 ^ transWidth k) :=
  ⟨0, zero_lt_two_pow_transWidth k⟩

/-- The idle code `idleTrans k` has underlying value `0`. -/
@[simp]
theorem idleTrans_val (k : ℕ) : (idleTrans k).val = 0 := by rfl

/-- Decode a transition-register basis state using a transition ordering `eT : T ≃ Fin |T|`:
`0` and values `> |T|` map to `none` (no-transition / idle), while `1, ..., |T|` map to
`T₁, ..., T_k` (Step 1, Footnote 1, `main.tex:156-162`). -/
def decodeTrans {T : Type v} [Fintype T] (eT : T ≃ Fin (Fintype.card T))
    (a : Fin (2 ^ transWidth (Fintype.card T))) : Option T :=
  if h : 1 ≤ a.val ∧ a.val ≤ Fintype.card T then
    some (eT.symm ⟨a.val - 1, by omega⟩)
  else
    none

/-- Evaluation formula for `decodeTrans`. -/
theorem decodeTrans_eq {T : Type v} [Fintype T] (eT : T ≃ Fin (Fintype.card T))
    (a : Fin (2 ^ transWidth (Fintype.card T))) :
    decodeTrans eT a =
      if h : 1 ≤ a.val ∧ a.val ≤ Fintype.card T then
        some (eT.symm ⟨a.val - 1, by omega⟩)
      else
        none := by rfl

/-- Encode a transition `t : T` as its 1-indexed computational basis state `eT t + 1` in the
transition register. -/
def encodeTrans {T : Type v} [Fintype T] (eT : T ≃ Fin (Fintype.card T)) (t : T) :
    Fin (2 ^ transWidth (Fintype.card T)) :=
  ⟨(eT t).val + 1, lt_two_pow_transWidth (Nat.succ_le_of_lt (eT t).isLt)⟩

/-- The idle code `|0⟩` decodes to no transition. -/
@[simp]
theorem decodeTrans_idleTrans {T : Type v} [Fintype T] (eT : T ≃ Fin (Fintype.card T)) :
    decodeTrans eT (idleTrans (Fintype.card T)) = none := by
  simp [decodeTrans, idleTrans]

/-- Decoding an encoded transition recovers that transition. -/
@[simp]
theorem decodeTrans_encodeTrans {T : Type v} [Fintype T] (eT : T ≃ Fin (Fintype.card T)) (t : T) :
    decodeTrans eT (encodeTrans eT t) = some t := by
  have hlt : (eT t).val < Fintype.card T := (eT t).isLt
  have hcond : 1 ≤ (eT t).val + 1 ∧ (eT t).val + 1 ≤ Fintype.card T := by omega
  simp [decodeTrans, encodeTrans, hcond]

/-- `MarkingReg P n` has cardinality `(2 ^ placeWidth n) ^ |P| = 2 ^ (|P| * placeWidth n)`. -/
theorem card_markingReg (P : Type u) [Fintype P] [DecidableEq P] (n : ℕ) :
    Fintype.card (MarkingReg P n) = 2 ^ (Fintype.card P * placeWidth n) := by
  rw [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]

end RegisterWidths

section ModularArithmetic

/-- Modular addition `(x + d) mod M` on `Fin M` for `0 < M`, using Euclidean integer remainder so
that negative deltas wrap cleanly without clamping. -/
def finModAdd (M : ℕ) (hM : 0 < M) (x : Fin M) (d : ℤ) : Fin M :=
  ⟨(((x.val : ℤ) + d) % (M : ℤ)).toNat, by
    have hMpos : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM
    have hlt : ((x.val : ℤ) + d) % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hMpos
    have hnn : 0 ≤ ((x.val : ℤ) + d) % (M : ℤ) := Int.emod_nonneg _ hMpos.ne'
    omega⟩

/-- Adding `0` modulo `M` leaves `x : Fin M` unchanged. -/
@[simp]
theorem finModAdd_zero (M : ℕ) (hM : 0 < M) (x : Fin M) : finModAdd M hM x 0 = x := by
  apply Fin.ext
  have hlt : (x.val : ℤ) < (M : ℤ) := Nat.cast_lt.mpr x.isLt
  have hmod : (x.val : ℤ) % (M : ℤ) = (x.val : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt
  simp only [finModAdd, add_zero, hmod, Int.toNat_natCast]

/-- Modular addition is an additive action of `ℤ` on `Fin M`. -/
theorem finModAdd_add (M : ℕ) (hM : 0 < M) (x : Fin M) (d₁ d₂ : ℤ) :
    finModAdd M hM (finModAdd M hM x d₁) d₂ = finModAdd M hM x (d₁ + d₂) := by
  apply Fin.ext
  have hMpos : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM
  have hnn : 0 ≤ ((x.val : ℤ) + d₁) % (M : ℤ) := Int.emod_nonneg _ hMpos.ne'
  have hcast : ((((x.val : ℤ) + d₁) % (M : ℤ)).toNat : ℤ) = ((x.val : ℤ) + d₁) % (M : ℤ) :=
    Int.toNat_of_nonneg hnn
  have hmod : ((((x.val : ℤ) + d₁) % (M : ℤ)) + d₂) % (M : ℤ) =
      ((x.val : ℤ) + (d₁ + d₂)) % (M : ℤ) := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, add_assoc]
  simp only [finModAdd, hcast, hmod]

/-- When `(x.val : ℤ) + d` lies in `[0, M)`, `finModAdd` computes exact arithmetic with zero
wraparound. -/
theorem finModAdd_val_of_bounds (M : ℕ) (hM : 0 < M) (x : Fin M) (d : ℤ)
    (hlo : 0 ≤ (x.val : ℤ) + d) (hhi : (x.val : ℤ) + d < (M : ℤ)) :
    ((finModAdd M hM x d).val : ℤ) = (x.val : ℤ) + d := by
  have hmod : ((x.val : ℤ) + d) % (M : ℤ) = (x.val : ℤ) + d := Int.emod_eq_of_lt hlo hhi
  simp only [finModAdd, hmod]
  exact Int.toNat_of_nonneg hlo

end ModularArithmetic

section PermutationUnitary

/-- The linear isometry equivalence on `EuclideanSpace ℂ ι` induced by a bijection `σ` of the
computational basis, sending `|x⟩ ↦ |σ x⟩`. -/
noncomputable def permLinearIsometryEquiv {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 fun y ↦ ψ.ofLp (σ.symm y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := WithLp.toLp 2 fun y ↦ ψ.ofLp (σ y)
  left_inv ψ := by ext x; simp
  right_inv ψ := by ext x; simp
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun y ↦ ψ.ofLp (σ.symm y))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv σ.symm _ _ (fun _ ↦ rfl)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Evaluating `permLinearIsometryEquiv σ` at coordinate `y` reads coordinate `σ.symm y`. -/
@[simp]
theorem permLinearIsometryEquiv_apply {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (ψ : EuclideanSpace ℂ ι) (y : ι) :
    (permLinearIsometryEquiv σ ψ).ofLp y = ψ.ofLp (σ.symm y) := by rfl

/-- `permLinearIsometryEquiv σ` maps computational basis state `|x⟩` to `|σ x⟩`. -/
@[simp]
theorem permLinearIsometryEquiv_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (x : ι) :
    permLinearIsometryEquiv σ (ket x) = ket (σ x) := by
  ext y
  simp only [permLinearIsometryEquiv_apply, ket_apply]
  by_cases h : y = σ x
  · subst h; simp
  · have h' : σ.symm y ≠ x := fun hc ↦ h (by rw [← hc, σ.apply_symm_apply])
    simp [h, h']

/-- The inverse of `permLinearIsometryEquiv σ` is `permLinearIsometryEquiv σ.symm`. -/
@[simp]
theorem permLinearIsometryEquiv_symm {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) :
    (permLinearIsometryEquiv σ).symm = permLinearIsometryEquiv σ.symm := by rfl

/-- The matrix of `permLinearIsometryEquiv σ` in the standard computational basis is unitary. -/
theorem permLinearIsometryEquiv_toMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    (permLinearIsometryEquiv σ).toMatrix (EuclideanSpace.basisFun ι ℂ).toBasis
        (EuclideanSpace.basisFun ι ℂ).toBasis ∈ Matrix.unitaryGroup ι ℂ :=
  LinearIsometryEquiv.toMatrix_mem_unitaryGroup _ _ _

end PermutationUnitary

section TransitionOperator

/-- Single-step computational basis `|M⟩|α⟩|b⟩` on which the transition operator $U_T$ acts
(Algorithm 1 Step 5, `main.tex:186-199`). -/
abbrev StepBasis (P : Type u) (T : Type v) [Fintype T] (n : ℕ) :=
  MarkingReg P n × Fin (2 ^ transWidth (Fintype.card T)) × Bool

variable {P : Type u} {T : Type v} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]

/-- Boolean enabling indicator $e_\alpha(\mu)$ for transition-register value `a` and marking
register `r`: `true` iff `a` encodes a transition `t` enabled at `decodeMarking r`. -/
def stepEnabled (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) {n : ℕ}
    (a : Fin (2 ^ transWidth (Fintype.card T))) (r : MarkingReg P n) : Bool :=
  match decodeTrans eT a with
  | some t => decide (N.IsEnabled t (decodeMarking r))
  | none => false

/-- Stage 1 of the Appendix A `UT` circuit (`main.tex:1091-1109`): reversibly XORs the enabling
flag `stepEnabled N eT a r` into the firing qubit `b`, leaving `r` and `a` fixed. -/
def toggleFiredEquiv (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (n : ℕ) :
    Equiv.Perm (StepBasis P T n) where
  toFun x := (x.1, x.2.1, xor x.2.2 (stepEnabled N eT x.2.1 x.1))
  invFun x := (x.1, x.2.1, xor x.2.2 (stepEnabled N eT x.2.1 x.1))
  left_inv x := by
    rcases x with ⟨r, a, b⟩
    simp
  right_inv x := by
    rcases x with ⟨r, a, b⟩
    simp

/-- Modular shift of the marking register by `sgn * Δ_t` for the transition encoded by `a`
(identity when `a` is idle). -/
def applyTransDelta (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (n : ℕ) (sgn : ℤ)
    (a : Fin (2 ^ transWidth (Fintype.card T))) (r : MarkingReg P n) : MarkingReg P n :=
  match decodeTrans eT a with
  | some t => fun p ↦ finModAdd (2 ^ placeWidth n) (by positivity) (r p) (sgn * N.delta t p)
  | none => r

/-- Stage 2 of the Appendix A `UT` circuit (`main.tex:1111-1128`): controlled on the updated
firing qubit `b`, shifts the marking register by `+Δ_t` modulo `2 ^ placeWidth n`. -/
def applyDeltaEquiv (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (n : ℕ) :
    Equiv.Perm (StepBasis P T n) where
  toFun x := (if x.2.2 then applyTransDelta N eT n 1 x.2.1 x.1 else x.1, x.2.1, x.2.2)
  invFun x := (if x.2.2 then applyTransDelta N eT n (-1) x.2.1 x.1 else x.1, x.2.1, x.2.2)
  left_inv x := by
    rcases x with ⟨r, a, b⟩
    cases b with
    | false => rfl
    | true =>
      simp only [ite_true, Prod.mk.injEq, and_true]
      unfold applyTransDelta
      cases decodeTrans eT a with
      | none => rfl
      | some t =>
        funext p
        dsimp only
        rw [finModAdd_add]
        have hzero : 1 * N.delta t p + -1 * N.delta t p = 0 := by ring
        rw [hzero, finModAdd_zero]
  right_inv x := by
    rcases x with ⟨r, a, b⟩
    cases b with
    | false => rfl
    | true =>
      simp only [ite_true, Prod.mk.injEq, and_true]
      unfold applyTransDelta
      cases decodeTrans eT a with
      | none => rfl
      | some t =>
        funext p
        dsimp only
        rw [finModAdd_add]
        have hzero : -1 * N.delta t p + 1 * N.delta t p = 0 := by ring
        rw [hzero, finModAdd_zero]

/-- Two-stage reversible basis permutation of the transition operator $U_T$ (Appendix A Listing 1,
`main.tex:1079-1129`): Stage 1 toggles the firing qubit by `e_α(μ)`, and Stage 2 shifts the
marking register controlled on the updated firing qubit. -/
def transitionStepEquiv (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (n : ℕ) :
    Equiv.Perm (StepBasis P T n) :=
  (toggleFiredEquiv N eT n).trans (applyDeltaEquiv N eT n)

/-- `transitionStepEquiv` preserves the transition-register component `α`. -/
@[simp]
theorem transitionStepEquiv_snd_fst (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (n : ℕ)
    (x : StepBasis P T n) :
    (transitionStepEquiv N eT n x).2.1 = x.2.1 := by rfl

/-- `(transitionStepEquiv).symm` preserves the transition-register component `α`. -/
@[simp]
theorem transitionStepEquiv_symm_snd_fst (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (n : ℕ)
    (x : StepBasis P T n) :
    ((transitionStepEquiv N eT n).symm x).2.1 = x.2.1 := by rfl

/-- The unitary transition operator $U_T$ on `EuclideanSpace ℂ (StepBasis P T n)` as a linear
isometry equivalence (`≃ₗᵢ[ℂ]`). -/
noncomputable def transitionOp (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (n : ℕ) :
    EuclideanSpace ℂ (StepBasis P T n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (StepBasis P T n) :=
  permLinearIsometryEquiv (transitionStepEquiv N eT n)

/-- Computational-basis matrix representation of the transition operator $U_T$. -/
noncomputable def transitionMatrix (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (n : ℕ) :
    Matrix (StepBasis P T n) (StepBasis P T n) ℂ :=
  (transitionOp N eT n).toMatrix
    (EuclideanSpace.basisFun (StepBasis P T n) ℂ).toBasis
    (EuclideanSpace.basisFun (StepBasis P T n) ℂ).toBasis

/-- **Lemma 1** (`main.tex:269-271`, Appendix A `main.tex:1079-1129`): the two-stage reversible
transition operator $U_T$ is unitary (`∈ Matrix.unitaryGroup`). -/
theorem transitionMatrix_mem_unitaryGroup (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T))
    (n : ℕ) :
    transitionMatrix N eT n ∈ Matrix.unitaryGroup (StepBasis P T n) ℂ :=
  permLinearIsometryEquiv_toMatrix_mem_unitaryGroup (transitionStepEquiv N eT n)

/-- Deterministic single-step marking update under transition-register code `a`: fires the encoded
transition if it is enabled, and otherwise leaves `μ` unchanged. -/
def stepMarking (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T))
    (a : Fin (2 ^ transWidth (Fintype.card T))) (μ : P → ℕ) : P → ℕ :=
  match decodeTrans eT a with
  | some t => if N.IsEnabled t μ then N.fire t μ else μ
  | none => μ

/-- When `a` decodes to no transition, `stepMarking` leaves `μ` unchanged. -/
theorem stepMarking_of_decodeTrans_none (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T))
    {a : Fin (2 ^ transWidth (Fintype.card T))} (h : decodeTrans eT a = none) (μ : P → ℕ) :
    stepMarking N eT a μ = μ := by
  simp [stepMarking, h]

/-- When `a` decodes to an enabled transition `t`, `stepMarking` fires `t`. -/
theorem stepMarking_of_decodeTrans_some_enabled (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T))
    {a : Fin (2 ^ transWidth (Fintype.card T))} {t : T} (h : decodeTrans eT a = some t)
    {μ : P → ℕ} (hen : N.IsEnabled t μ) :
    stepMarking N eT a μ = N.fire t μ := by
  simp [stepMarking, h, hen]

/-- When `a` decodes to a disabled transition `t`, `stepMarking` leaves `μ` unchanged. -/
theorem stepMarking_of_decodeTrans_some_not_enabled (N : QPNNet P T)
    (eT : T ≃ Fin (Fintype.card T)) {a : Fin (2 ^ transWidth (Fintype.card T))} {t : T}
    (h : decodeTrans eT a = some t) {μ : P → ℕ} (hen : ¬ N.IsEnabled t μ) :
    stepMarking N eT a μ = μ := by
  simp [stepMarking, h, hen]

/-- Deterministic single-step firing indicator under transition-register code `a`. -/
def stepFired (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T))
    (a : Fin (2 ^ transWidth (Fintype.card T))) (μ : P → ℕ) : Bool :=
  match decodeTrans eT a with
  | some t => decide (N.IsEnabled t μ)
  | none => false

/-- In a conservative QPN, `stepMarking` preserves the total token count. -/
theorem sum_stepMarking_eq (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) (a : Fin (2 ^ transWidth (Fintype.card T))) (μ : P → ℕ) :
    ∑ p : P, stepMarking N eT a μ p = ∑ p : P, μ p := by
  unfold stepMarking
  cases decodeTrans eT a with
  | none => rfl
  | some t =>
    by_cases hen : N.IsEnabled t μ
    · simp only [hen, ite_true]
      exact N.sum_fire_eq hcons hen
    · simp [hen]

/-- Every place count after `stepMarking` in a conservative QPN remains bounded by `n` whenever
`∑ p, μ p ≤ n`. -/
theorem stepMarking_le_of_sum_le (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) (a : Fin (2 ^ transWidth (Fintype.card T)))
    {n : ℕ} {μ : P → ℕ} (hsum : ∑ p : P, μ p ≤ n) (p : P) :
    stepMarking N eT a μ p ≤ n := by
  have h1 : stepMarking N eT a μ p ≤ ∑ q : P, stepMarking N eT a μ q :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
  rw [sum_stepMarking_eq N hcons eT a μ] at h1
  exact h1.trans hsum

/-- On a conservative QPN with `∑ q, μ q ≤ n` and initial firing qubit `b = false`, applying
`transitionStepEquiv` computes the exact unmodularized Petri-net transition `(stepMarking, a,
stepFired)` without overflow or underflow. -/
theorem transitionStepEquiv_encode_false (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) {n : ℕ} (a : Fin (2 ^ transWidth (Fintype.card T)))
    {μ : P → ℕ} (hsum : ∑ p : P, μ p ≤ n) (hμ : ∀ p, μ p ≤ n) :
    transitionStepEquiv N eT n (encodeMarking n μ hμ, a, false) =
      (encodeMarking n (stepMarking N eT a μ) (stepMarking_le_of_sum_le N hcons eT a hsum),
        a, stepFired N eT a μ) := by
  simp only [transitionStepEquiv, Equiv.trans_apply, toggleFiredEquiv, applyDeltaEquiv,
    Equiv.coe_fn_mk, Bool.false_xor]
  have hflag : stepEnabled N eT a (encodeMarking n μ hμ) = stepFired N eT a μ := by
    simp [stepEnabled, stepFired]
  rw [hflag]
  refine Prod.ext ?_ rfl
  funext p
  apply Fin.ext
  have hμ' := stepMarking_le_of_sum_le N hcons eT a hsum p
  cases hdec : decodeTrans eT a with
  | none =>
    simp [stepFired, stepMarking, encodeMarking, hdec]
  | some t =>
    by_cases hen : N.IsEnabled t μ
    · have hfire_int : (N.fire t μ p : ℤ) = (μ p : ℤ) + N.delta t p := N.fire_int_eq hen p
      have hfire_le : N.fire t μ p ≤ n := by
        simpa [stepMarking, hdec, hen] using hμ'
      have hfire_lt : N.fire t μ p < 2 ^ placeWidth n := lt_two_pow_placeWidth hfire_le
      have hlo : 0 ≤ ((encodeMarking n μ hμ p).val : ℤ) + 1 * N.delta t p := by
        simp only [encodeMarking, one_mul, ← hfire_int]
        exact Int.natCast_nonneg _
      have hhi : ((encodeMarking n μ hμ p).val : ℤ) + 1 * N.delta t p <
          ((2 ^ placeWidth n : ℕ) : ℤ) := by
        simp only [encodeMarking, one_mul, ← hfire_int]
        exact Nat.cast_lt.mpr hfire_lt
      have hval := finModAdd_val_of_bounds (2 ^ placeWidth n) (by positivity)
        (encodeMarking n μ hμ p) (1 * N.delta t p) hlo hhi
      have hfired : stepFired N eT a μ = true := by simp [stepFired, hdec, hen]
      have hsm : stepMarking N eT a μ = N.fire t μ := by simp [stepMarking, hdec, hen]
      simp only [hfired, hsm, applyTransDelta, hdec, encodeMarking, ite_true, one_mul]
      simp only [encodeMarking, one_mul, ← hfire_int] at hval
      exact Int.ofNat.inj hval
    · simp [stepFired, stepMarking, encodeMarking, hdec, hen]

/-- On the Phase-I subspace (`b = false`), the unitary operator `transitionOp` agrees identically
with the intended firing semantics `|μ⟩|α⟩|0⟩ ↦ |stepMarking⟩|α⟩|stepFired⟩`. -/
theorem transitionOp_ket_false (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) {n : ℕ} (a : Fin (2 ^ transWidth (Fintype.card T)))
    {μ : P → ℕ} (hsum : ∑ p : P, μ p ≤ n) (hμ : ∀ p, μ p ≤ n) :
    transitionOp N eT n (ket (encodeMarking n μ hμ, a, false)) =
      ket (encodeMarking n (stepMarking N eT a μ) (stepMarking_le_of_sum_le N hcons eT a hsum),
        a, stepFired N eT a μ) := by
  rw [transitionOp, permLinearIsometryEquiv_ket,
    transitionStepEquiv_encode_false N hcons eT a hsum hμ]

end TransitionOperator

section Footnote4Counterexample

variable {P : Type u} {T : Type v} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]

/-- Literal single-transition basis map from Footnote 4 (`main.tex:192-196`):
`(r, b) ↦ (if e_t(r) then r + Δ_t mod 2^{w_M} else r, b ⊕ e_t(r))`, where the marking update is
controlled on the pre-update enabling flag `e_t(r)` rather than the updated firing qubit `b'`. -/
def literalSingleTransMap (N : QPNNet P T) (t : T) (n : ℕ)
    (x : MarkingReg P n × Bool) : MarkingReg P n × Bool :=
  let en := decide (N.IsEnabled t (decodeMarking x.1))
  let r' : MarkingReg P n :=
    if en then fun p ↦ finModAdd (2 ^ placeWidth n) (by positivity) (x.1 p) (N.delta t p)
    else x.1
  (r', xor x.2 en)

/-- Basis-action matrix of any deterministic map `f : ι → ι`: column `x` is the basis vector
`|f x⟩`. -/
def basisActionMatrix {ι : Type*} [DecidableEq ι] (f : ι → ι) : Matrix ι ι ℂ :=
  Matrix.of fun y x ↦ if f x = y then (1 : ℂ) else 0

/-- Literal Footnote 4 single-transition matrix $U_t^{\mathrm{lit}}$ (`main.tex:192-196`). -/
def literalSingleTransMatrix (N : QPNNet P T) (t : T) (n : ℕ) :
    Matrix (MarkingReg P n × Bool) (MarkingReg P n × Bool) ℂ :=
  basisActionMatrix (literalSingleTransMap N t n)

/-- Any basis-action matrix of a non-injective map fails to lie in `Matrix.unitaryGroup ι ℂ`. -/
theorem basisActionMatrix_not_mem_unitaryGroup_of_not_injective {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : ι → ι} {x₁ x₂ : ι} (hne : x₁ ≠ x₂) (hcoll : f x₁ = f x₂) :
    basisActionMatrix f ∉ Matrix.unitaryGroup ι ℂ := by
  intro hmem
  have hmul : (basisActionMatrix f).conjTranspose * basisActionMatrix f = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hmem
  have hentry := congrArg (fun M : Matrix ι ι ℂ ↦ M x₁ x₂) hmul
  rw [Matrix.one_apply_ne hne, Matrix.mul_apply] at hentry
  have hsum : ∑ y : ι, (basisActionMatrix f).conjTranspose x₁ y * basisActionMatrix f y x₂ = 1 := by
    rw [Finset.sum_eq_single (f x₁)]
    · simp [basisActionMatrix, Matrix.conjTranspose_apply, hcoll]
    · intro y _ hy
      simp [basisActionMatrix, Matrix.conjTranspose_apply, Ne.symm hy]
    · intro hnot
      exact absurd (Finset.mem_univ (f x₁)) hnot
  rw [hsum] at hentry
  exact one_ne_zero hentry

/-- **Counterexample theorem for Footnote 4 (`main.tex:192-196`)**: in any conservative QPN, if
transition `t` is enabled at a valid marking `μ` and disabled at `fire t μ`, then Footnote 4's
literal formula collides `(|μ⟩|0⟩)` and `(|fire t μ⟩|1⟩)` and is **not unitary**. -/
theorem literalSingleTransMatrix_not_mem_unitaryGroup (N : QPNNet P T) (hcons : N.IsConservative)
    (t : T) {n : ℕ} {μ : P → ℕ} (hsum : ∑ p : P, μ p ≤ n) (hμ : ∀ p, μ p ≤ n)
    (hen : N.IsEnabled t μ) (hdis : ¬ N.IsEnabled t (N.fire t μ)) :
    literalSingleTransMatrix N t n ∉ Matrix.unitaryGroup (MarkingReg P n × Bool) ℂ := by
  have hsum' : ∑ p : P, N.fire t μ p ≤ n := by
    rw [N.sum_fire_eq hcons hen]
    exact hsum
  have hμ' : ∀ p, N.fire t μ p ≤ n := fun p ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)).trans hsum'
  have hne : (encodeMarking n μ hμ, false) ≠ (encodeMarking n (N.fire t μ) hμ', true) := by
    intro h
    exact Bool.false_ne_true (congrArg Prod.snd h)
  have hcoll :
      literalSingleTransMap N t n (encodeMarking n μ hμ, false) =
        literalSingleTransMap N t n (encodeMarking n (N.fire t μ) hμ', true) := by
    simp only [literalSingleTransMap, decodeMarking_encodeMarking, hen, decide_true, ite_true,
      Bool.false_xor, hdis, decide_false, Bool.false_eq_true, ite_false, Bool.true_xor]
    refine Prod.ext ?_ rfl
    funext p
    apply Fin.ext
    have hfire_int : (N.fire t μ p : ℤ) = (μ p : ℤ) + N.delta t p := N.fire_int_eq hen p
    have hlo : 0 ≤ ((encodeMarking n μ hμ p).val : ℤ) + N.delta t p := by
      simp only [encodeMarking, ← hfire_int]
      exact Int.natCast_nonneg _
    have hhi : ((encodeMarking n μ hμ p).val : ℤ) + N.delta t p <
        ((2 ^ placeWidth n : ℕ) : ℤ) := by
      simp only [encodeMarking, ← hfire_int]
      exact Nat.cast_lt.mpr (lt_two_pow_placeWidth (hμ' p))
    have hval := finModAdd_val_of_bounds (2 ^ placeWidth n) (by positivity)
      (encodeMarking n μ hμ p) (N.delta t p) hlo hhi
    simp only [encodeMarking, ← hfire_int] at hval ⊢
    exact Int.ofNat.inj hval
  exact basisActionMatrix_not_mem_unitaryGroup_of_not_injective hne hcoll

end Footnote4Counterexample

end Papers.arxiv_2608_21428
