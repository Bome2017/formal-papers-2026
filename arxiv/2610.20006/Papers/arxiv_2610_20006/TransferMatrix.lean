module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Behtash, Syo Kamata,
   "Multi-Instantons and Exact-WKB Stokes Jumps in Multi-Well Quantum Mechanics",
   arXiv:2610.20006 (v1), https://arxiv.org/abs/2610.20006v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20006.Quantization
public import Papers.arxiv_2610_20006.ConnectedCoeff
public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Basic.Complex.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Transfer Matrix of Consecutive Tunneling Events and Formal Trace-Log Identity

Formalizes Section 7.1 (`subsec:transferMatrix`) of Behtash and Kamata (`arXiv:2610.20006v1`),
`ddp_qmi_matching_final_v1.tex`, Eqs. `eq:physicalWeberTransferPhysics`--`eq:traceLog`:

* Local $2 \times 2$ Weber transfer and scattering matrices (`weberStokesPlus`, `weberStokesMinus`,
  `weberTransferMatrix`, `transferToScattering`, `weberScatteringMatrix`).
* Oriented tunneling events (`OrientedEvent N`), transfer matrix (`transferMatrix`), channel
  telescoping (`channelOp`, `channelOp_list_prod`), minimal cycle weight
  (`BarrierInterval.minimalCycleWeight`), and the cut identity (`cutIdentity`).
* Exact determinant identity $\det(1 - \mathbb{T}) = \mathcal{Z}_N$ (`det_one_sub_transferMatrix`).
* Formal Jacobi trace-log identity (`negTraceLogSeries`, `formalLog_det_one_sub`,
  `formalLog_normalizedQuantFunc_eq_negTraceLogSeries`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_20006

open Finset Matrix

/-! ### Part 1: Local $2 \times 2$ Weber Transfer and Scattering Matrices -/

/-- Upper-triangular Weber Stokes matrix $\mathsf{S}_+$. -/
def weberStokesPlus : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]
theorem weberStokesPlus_def : weberStokesPlus = !![1, Complex.I; 0, 1] := rfl

/-- Lower-triangular Weber Stokes matrix $\mathsf{S}_-$. -/
def weberStokesMinus : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; Complex.I, 1]
theorem weberStokesMinus_def : weberStokesMinus = !![1, 0; Complex.I, 1] := rfl

/-- Inverse Weber Stokes matrix $(\mathsf{S}_-)^{-1}$. -/
def weberStokesMinusInv : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -Complex.I, 1]
theorem weberStokesMinusInv_def : weberStokesMinusInv = !![1, 0; -Complex.I, 1] := rfl

theorem weberStokesMinusInv_mul : weberStokesMinusInv * weberStokesMinus = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weberStokesMinusInv_def, weberStokesMinus_def, Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_weberStokesMinusInv : weberStokesMinus * weberStokesMinusInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weberStokesMinusInv_def, weberStokesMinus_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Normalized local Weber transfer matrix $\mathsf{W}_v^\pm$
(`eq:physicalWeberTransferPhysics`). -/
noncomputable def weberTransferMatrix (u r : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![u / r, Complex.I * u / r; -Complex.I * u / r, 1 / r]
theorem weberTransferMatrix_def (u r : ℂ) :
    weberTransferMatrix u r = !![u / r, Complex.I * u / r; -Complex.I * u / r, 1 / r] := rfl

/-- Stokes factorization $\mathsf{W}_v^\pm = (\mathsf{S}_-)^{-1} \mathrm{diag}(a, a^{-1})
\mathsf{S}_+$ with $a = u / r$ (`eq:physicalWeberTransferPhysics`). -/
theorem weberTransferMatrix_factor {u r : ℂ} (hr : r ≠ 0) (hu : u ≠ 0)
    (hcut : r ^ 2 + u ^ 2 = u) :
    weberStokesMinusInv * Matrix.diagonal ![u / r, r / u] * weberStokesPlus =
      weberTransferMatrix u r := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weberStokesMinusInv_def, weberStokesPlus_def, weberTransferMatrix_def,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]
  · ring
  · ring
  · have hI := Complex.I_sq; field_simp [hr, hu]; linear_combination -u ^ 2 * hI + hcut

/-- Unit-determinant property $\det \mathsf{W}_v^\pm = 1$ under $r^2 + u^2 = u$
(`eq:physicalWeberTransferPhysics`). -/
theorem det_weberTransferMatrix {u r : ℂ} (hr : r ≠ 0) (hcut : r ^ 2 + u ^ 2 = u) :
    Matrix.det (weberTransferMatrix u r) = 1 := by
  rw [weberTransferMatrix_def, Matrix.det_fin_two_of]
  have hI := Complex.I_sq; field_simp [hr]; linear_combination u ^ 2 * hI - hcut

/-- Transfer-to-scattering transformation (`eq:transferToScatteringPhysics`). -/
noncomputable def transferToScattering (W : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (W 1 1)⁻¹ • !![-W 1 0, 1; 1, W 0 1]
theorem transferToScattering_def (W : Matrix (Fin 2) (Fin 2) ℂ) :
    transferToScattering W = (W 1 1)⁻¹ • !![-W 1 0, 1; 1, W 0 1] := rfl

/-- Local Weber scattering matrix $\Sigma_v^\pm$ (`eq:physicalWeberScatteringPhysics`). -/
def weberScatteringMatrix (u r : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * u, r; r, Complex.I * u]
theorem weberScatteringMatrix_def (u r : ℂ) :
    weberScatteringMatrix u r = !![Complex.I * u, r; r, Complex.I * u] := rfl

/-- Converting the local Weber transfer matrix yields the Weber scattering matrix
(`eq:physicalWeberScatteringPhysics`). -/
theorem transferToScattering_weberTransferMatrix {u r : ℂ} (hr : r ≠ 0) :
    transferToScattering (weberTransferMatrix u r) = weberScatteringMatrix u r := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [transferToScattering_def, weberTransferMatrix_def, weberScatteringMatrix_def] <;>
    field_simp [hr]

/-- Input-output scattering relation for any unit-determinant $2 \times 2$ transfer matrix $W$
with $W_{11} \neq 0$ (`eq:transferToScatteringPhysics`). -/
theorem transferToScattering_mulVec {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : Matrix.det W = 1) (h11 : W 1 1 ≠ 0) {aL bL aR bR : ℂ}
    (hW : ![aR, bR] = W *ᵥ ![aL, bL]) :
    ![bL, aR] = transferToScattering W *ᵥ ![aL, bR] := by
  have haR : aR = W 0 0 * aL + W 0 1 * bL := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hW 0
  have hbR : bR = W 1 0 * aL + W 1 1 * bL := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hW 1
  rw [Matrix.det_fin_two] at hdet; ext i; fin_cases i
  · simp [transferToScattering_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hbR]
    field_simp [h11]; ring
  · simp [transferToScattering_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, haR, hbR]
    field_simp [h11]; linear_combination aL * hdet

/-! ### Part 2: Oriented Tunneling Events and Transfer Matrix $\mathbb{T}$ -/

/-- An oriented tunneling event crossing barrier `e : Fin (N - 1)`:
`dir = true` is an instanton `(e → e + 1)`; `dir = false` is an anti-instanton `(e + 1 → e)`. -/
@[ext]
structure OrientedEvent (N : ℕ) where
  /-- Barrier crossed by the tunneling event. -/
  barrier : Fin (N - 1)
  /-- Direction: `true` for left-to-right instanton, `false` for right-to-left anti-instanton. -/
  dir : Bool
  deriving DecidableEq, Repr

/-- Equivalence between `OrientedEvent N` and `Fin (N - 1) × Bool`. -/
def OrientedEvent.equivProd (N : ℕ) : OrientedEvent N ≃ Fin (N - 1) × Bool :=
  ⟨fun d ↦ (d.barrier, d.dir), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem OrientedEvent.equivProd_apply {N : ℕ} (d : OrientedEvent N) :
    OrientedEvent.equivProd N d = (d.barrier, d.dir) := rfl
theorem OrientedEvent.equivProd_symm_apply {N : ℕ} (p : Fin (N - 1) × Bool) :
    (OrientedEvent.equivProd N).symm p = ⟨p.1, p.2⟩ := rfl
instance instFintypeOrientedEvent (N : ℕ) : Fintype (OrientedEvent N) :=
  Fintype.ofEquiv (Fin (N - 1) × Bool) (OrientedEvent.equivProd N).symm
theorem card_orientedEvent (N : ℕ) : Fintype.card (OrientedEvent N) = 2 * (N - 1) := by
  rw [Fintype.card_congr (OrientedEvent.equivProd N), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, mul_comm]

namespace OrientedEvent
variable {N : ℕ}

/-- Source well $p$ of an oriented event $d = (p \to v)$. -/
def sourceWell (d : OrientedEvent N) : Fin N :=
  if d.dir then ⟨d.barrier.val, by omega⟩ else ⟨d.barrier.val + 1, by omega⟩
theorem sourceWell_def (d : OrientedEvent N) :
    d.sourceWell = if d.dir then ⟨d.barrier.val, by omega⟩ else ⟨d.barrier.val + 1, by omega⟩ := rfl
@[simp] theorem sourceWell_true (e : Fin (N - 1)) :
    (⟨e, true⟩ : OrientedEvent N).sourceWell = ⟨e.val, by omega⟩ := rfl
@[simp] theorem sourceWell_false (e : Fin (N - 1)) :
    (⟨e, false⟩ : OrientedEvent N).sourceWell = ⟨e.val + 1, by omega⟩ := rfl

/-- Target well $v$ of an oriented event $d = (p \to v)$. -/
def targetWell (d : OrientedEvent N) : Fin N :=
  if d.dir then ⟨d.barrier.val + 1, by omega⟩ else ⟨d.barrier.val, by omega⟩
theorem targetWell_def (d : OrientedEvent N) :
    d.targetWell = if d.dir then ⟨d.barrier.val + 1, by omega⟩ else ⟨d.barrier.val, by omega⟩ := rfl
@[simp] theorem targetWell_true (e : Fin (N - 1)) :
    (⟨e, true⟩ : OrientedEvent N).targetWell = ⟨e.val + 1, by omega⟩ := rfl
@[simp] theorem targetWell_false (e : Fin (N - 1)) :
    (⟨e, false⟩ : OrientedEvent N).targetWell = ⟨e.val, by omega⟩ := rfl

/-- Orientation reversal $(p \to v) \mapsto (v \to p)$. -/
def reverse (d : OrientedEvent N) : OrientedEvent N := ⟨d.barrier, !d.dir⟩
theorem reverse_def (d : OrientedEvent N) : d.reverse = ⟨d.barrier, !d.dir⟩ := rfl
@[simp] theorem reverse_reverse (d : OrientedEvent N) : d.reverse.reverse = d := by
  rcases d with ⟨_, dir⟩; cases dir <;> rfl
@[simp] theorem sourceWell_reverse (d : OrientedEvent N) : d.reverse.sourceWell = d.targetWell := by
  rcases d with ⟨_, dir⟩; cases dir <;> rfl
@[simp] theorem targetWell_reverse (d : OrientedEvent N) : d.reverse.targetWell = d.sourceWell := by
  rcases d with ⟨_, dir⟩; cases dir <;> rfl

/-- Predicate recording that two oriented events $d = (p \to v)$ and $d' = (v \to q)$ are
consecutive. -/
def IsConsecutive (d d' : OrientedEvent N) : Prop := d.targetWell = d'.sourceWell
theorem isConsecutive_def (d d' : OrientedEvent N) :
    d.IsConsecutive d' ↔ d.targetWell = d'.sourceWell := Iff.rfl
instance instDecidableIsConsecutive (d d' : OrientedEvent N) : Decidable (d.IsConsecutive d') :=
  inferInstanceAs (Decidable (d.targetWell = d'.sourceWell))

/-- Consecutive events reflect ($q = p$, an $\mathcal{I}\bar{\mathcal{I}}$ pair) if and only if
$d' = d.\mathrm{reverse}$. -/
theorem isConsecutive_targetWell_eq_sourceWell_iff {d d' : OrientedEvent N}
    (hc : d.IsConsecutive d') : d'.targetWell = d.sourceWell ↔ d' = d.reverse := by
  rw [isConsecutive_def] at hc
  refine ⟨fun ht ↦ ?_, fun h ↦ h ▸ targetWell_reverse d⟩
  rcases d with ⟨e, dir⟩; rcases d' with ⟨e', dir'⟩
  cases dir <;> cases dir' <;> simp only [sourceWell_true, sourceWell_false, targetWell_true,
    targetWell_false, reverse_def, Bool.not_true, Bool.not_false, Fin.mk.injEq] at hc ht ⊢ <;>
    first | omega | exact OrientedEvent.ext (Fin.ext (by dsimp at hc ht ⊢; omega)) rfl

end OrientedEvent

section TransferMatrixDef
variable {N : ℕ} {R : Type*} [CommRing R]

section TransferMatrixCore
variable (imag : R) (u r : Fin N → R) (b : Fin (N - 1) → R)

/-- Transfer matrix $\mathbb{T}$ on oriented tunneling events (`eq:transferMatrix`). -/
def transferMatrix : Matrix (OrientedEvent N) (OrientedEvent N) R :=
  Matrix.of fun d d' ↦ if d.targetWell = d'.sourceWell then
    b d'.barrier * (if d'.targetWell = d.sourceWell then imag * u d.targetWell else r d.targetWell)
  else 0
theorem transferMatrix_def : transferMatrix imag u r b = Matrix.of fun d d' ↦
    if d.targetWell = d'.sourceWell then
      b d'.barrier *
        (if d'.targetWell = d.sourceWell then imag * u d.targetWell else r d.targetWell)
    else 0 := rfl
@[simp] theorem transferMatrix_apply (d d' : OrientedEvent N) :
    transferMatrix imag u r b d d' = if d.targetWell = d'.sourceWell then
      b d'.barrier *
        (if d'.targetWell = d.sourceWell then imag * u d.targetWell else r d.targetWell)
    else 0 := rfl

private theorem transferMatrix_eq_zero {d d' : OrientedEvent N}
    (h : d.targetWell ≠ d'.sourceWell) : transferMatrix imag u r b d d' = 0 := ite_eq_right h
private theorem transferMatrix_self (d : OrientedEvent N) : transferMatrix imag u r b d d = 0 :=
  transferMatrix_eq_zero imag u r b (by rcases d with ⟨_, dir⟩; cases dir <;> simp [Fin.ext_iff])
private theorem transferMatrix_refl (d : OrientedEvent N) :
    transferMatrix imag u r b d d.reverse = b d.barrier * (imag * u d.targetWell) := by
  rw [transferMatrix_apply, ite_eq_left (OrientedEvent.sourceWell_reverse d).symm,
    ite_eq_left (OrientedEvent.targetWell_reverse d)]; rfl
private theorem transferMatrix_trans {d d' : OrientedEvent N} (hc : d.targetWell = d'.sourceWell)
    (hnr : d'.targetWell.val ≠ d.sourceWell.val) :
    transferMatrix imag u r b d d' = b d'.barrier * r d.targetWell := by
  rw [transferMatrix_apply, ite_eq_left hc, ite_eq_right fun h ↦ hnr (congrArg Fin.val h)]
end TransferMatrixCore

section ChannelOps
variable (T : Matrix (OrientedEvent N) (OrientedEvent N) R)

/-- Elementary channel operator $\mathcal{A}_{d \to d'} := T_{d,d'} E_{d',d}$
(`eq:physicalChannelTelescopingPhysics`). -/
def channelOp (d d' : OrientedEvent N) : Matrix (OrientedEvent N) (OrientedEvent N) R :=
  T d d' • Matrix.single d' d (1 : R)
theorem channelOp_def (d d' : OrientedEvent N) :
    channelOp T d d' = T d d' • Matrix.single d' d (1 : R) := rfl

/-- Reverse-order matrix product of channel operators along an event list starting at `d₀`. -/
def channelOpProd :
    OrientedEvent N → List (OrientedEvent N) → Matrix (OrientedEvent N) (OrientedEvent N) R
  | d₀, [] => Matrix.single d₀ d₀ (1 : R)
  | d₀, [d₁] => channelOp T d₀ d₁
  | d₀, d₁ :: d₂ :: rest => channelOpProd d₁ (d₂ :: rest) * channelOp T d₀ d₁
theorem channelOpProd_nil (d₀ : OrientedEvent N) :
    channelOpProd T d₀ [] = Matrix.single d₀ d₀ (1 : R) := rfl
theorem channelOpProd_singleton (d₀ d₁ : OrientedEvent N) :
    channelOpProd T d₀ [d₁] = channelOp T d₀ d₁ := rfl
theorem channelOpProd_cons_cons (d₀ d₁ d₂ : OrientedEvent N) (rest : List (OrientedEvent N)) :
    channelOpProd T d₀ (d₁ :: d₂ :: rest) =
      channelOpProd T d₁ (d₂ :: rest) * channelOp T d₀ d₁ := rfl

/-- Scalar transition-weight product $\prod_{j=0}^{L-1} T_{d_j, d_{j+1}}$ along a list of events. -/
def eventPathWeight : OrientedEvent N → List (OrientedEvent N) → R
  | _, [] => 1
  | d₀, d₁ :: rest => T d₀ d₁ * eventPathWeight d₁ rest
theorem eventPathWeight_nil (d₀ : OrientedEvent N) : eventPathWeight T d₀ [] = 1 := rfl
theorem eventPathWeight_cons (d₀ d₁ : OrientedEvent N) (rest : List (OrientedEvent N)) :
    eventPathWeight T d₀ (d₁ :: rest) = T d₀ d₁ * eventPathWeight T d₁ rest := rfl

/-- Channel telescoping along any event sequence $(d_0, d_1, \dots, d_L)$
(`eq:physicalChannelTelescopingPhysics`). -/
theorem channelOp_list_prod (d₀ : OrientedEvent N) (L : List (OrientedEvent N)) :
    channelOpProd T d₀ L = eventPathWeight T d₀ L • Matrix.single (L.getLastD d₀) d₀ (1 : R) := by
  induction L generalizing d₀ with
  | nil => simp [channelOpProd_nil, eventPathWeight_nil]
  | cons d₁ rest ih =>
    cases rest with
    | nil =>
      simp [channelOpProd_singleton, channelOp_def, eventPathWeight_cons, eventPathWeight_nil]
    | cons d₂ tail =>
      rw [channelOpProd_cons_cons, ih d₁, channelOp_def, eventPathWeight_cons,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.single_mul_single_same, mul_one,
        mul_comm]; rfl
end ChannelOps

/-- Cut identity $r^2 + u^2 = u$ deduced from $r^2 = u(1 - u)$ (`eq:cutIdentity`). -/
theorem cutIdentity {u r : R} (h : r ^ 2 = u * (1 - u)) : r ^ 2 + u ^ 2 = u := by
  linear_combination h

/-! ### Minimal Closed Event Sequence of a Barrier Interval (`eq:simpleCycleWeight`) -/

/-- Forward instanton chain across barriers `a, ..., b` for an interval `I = [a, b]`. -/
def BarrierInterval.forwardEvents (I : BarrierInterval N) : List (OrientedEvent N) :=
  List.ofFn fun k : Fin (I.right.val - I.left.val + 1) ↦
    ⟨⟨I.left.val + k.val, by have := I.right.isLt; have := I.le; omega⟩, true⟩
theorem BarrierInterval.forwardEvents_def (I : BarrierInterval N) :
    I.forwardEvents = List.ofFn fun k : Fin (I.right.val - I.left.val + 1) ↦
      ⟨⟨I.left.val + k.val, by have := I.right.isLt; have := I.le; omega⟩, true⟩ := rfl

/-- Backward anti-instanton chain across barriers `b, ..., a` for `I = [a, b]`. -/
def BarrierInterval.backwardEvents (I : BarrierInterval N) : List (OrientedEvent N) :=
  List.ofFn fun k : Fin (I.right.val - I.left.val + 1) ↦
    ⟨⟨I.right.val - k.val, by have := I.right.isLt; have := I.le; omega⟩, false⟩
theorem BarrierInterval.backwardEvents_def (I : BarrierInterval N) :
    I.backwardEvents = List.ofFn fun k : Fin (I.right.val - I.left.val + 1) ↦
      ⟨⟨I.right.val - k.val, by have := I.right.isLt; have := I.le; omega⟩, false⟩ := rfl

/-- Minimal closed event sequence starting at `(I.left, true)` and returning to `(I.left, true)`. -/
def BarrierInterval.minimalCycleTail (I : BarrierInterval N) : List (OrientedEvent N) :=
  I.forwardEvents.tail ++ I.backwardEvents ++ [⟨I.left, true⟩]
theorem BarrierInterval.minimalCycleTail_def (I : BarrierInterval N) :
    I.minimalCycleTail = I.forwardEvents.tail ++ I.backwardEvents ++ [⟨I.left, true⟩] := rfl

private theorem getLastD_append_cons {α : Type*} (L₁ : List α) (a : α) (L₂ : List α) (d : α) :
    (L₁ ++ a :: L₂).getLastD d = L₂.getLastD a := by
  induction L₁ generalizing d with
  | nil => rw [List.nil_append, List.getLastD_cons]
  | cons x xs ih => rw [List.cons_append, List.getLastD_cons, ih x]
private theorem eventPathWeight_append (T : Matrix (OrientedEvent N) (OrientedEvent N) R)
    (d₀ : OrientedEvent N) (L₁ L₂ : List (OrientedEvent N)) :
    eventPathWeight T d₀ (L₁ ++ L₂) =
      eventPathWeight T d₀ L₁ * eventPathWeight T (L₁.getLastD d₀) L₂ := by
  induction L₁ generalizing d₀ with
  | nil => simp [eventPathWeight_nil]
  | cons d₁ rest ih =>
    rw [List.cons_append, eventPathWeight_cons, eventPathWeight_cons, ih d₁, mul_assoc]
    cases rest <;> rfl
private theorem eventPathWeight_ofFn (T : Matrix (OrientedEvent N) (OrientedEvent N) R)
    (m : ℕ) (f : Fin (m + 1) → OrientedEvent N) :
    eventPathWeight T (f 0) (List.ofFn fun k : Fin m ↦ f k.succ) =
      (∏ k : Fin m, T (f k.castSucc) (f k.succ)) ∧
    (List.ofFn fun k : Fin m ↦ f k.succ).getLastD (f 0) = f (Fin.last m) := by
  induction m with
  | zero => simp [eventPathWeight_nil]
  | succ m ih =>
    obtain ⟨hw, hl⟩ := ih (fun i ↦ f i.castSucc)
    simp only [Fin.castSucc_zero, ← Fin.succ_castSucc] at hw hl
    rw [show (List.ofFn fun k : Fin (m + 1) ↦ f k.succ) =
        (List.ofFn fun k : Fin m ↦ f k.castSucc.succ) ++ [f (Fin.last (m + 1))] by
      rw [List.ofFn_succ']; simp [Fin.succ_last]]
    exact ⟨by rw [eventPathWeight_append, hw, hl, eventPathWeight_cons, eventPathWeight_nil,
        mul_one, Fin.prod_univ_castSucc]; rfl, by rw [getLastD_append_cons, List.getLastD_nil]⟩
private theorem prod_fin_eq_prod_filter {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M)
    (a len : ℕ) (hlen : a + len ≤ n) :
    (∏ k : Fin len, f ⟨a + k.val, by omega⟩) =
      ∏ x ∈ Finset.univ.filter (fun x : Fin n ↦ a ≤ x.val ∧ x.val < a + len), f x := by
  refine Finset.prod_bij (fun k _ ↦ ⟨a + k.val, by omega⟩) (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact ⟨⟨x.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
private theorem prod_fin_rev_eq_prod_filter {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M)
    (a len : ℕ) (hlen : a + len ≤ n) :
    (∏ k : Fin len, f ⟨a + len - 1 - k.val, by omega⟩) =
      ∏ x ∈ Finset.univ.filter (fun x : Fin n ↦ a ≤ x.val ∧ x.val < a + len), f x := by
  rw [← prod_fin_eq_prod_filter f a len hlen]
  exact Finset.prod_bij (fun k _ ↦ k.rev) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun k _ ↦ ⟨k.rev, Finset.mem_univ _, Fin.rev_rev k⟩)
    (fun k _ ↦ congrArg f (Fin.ext (by simp [Fin.rev]; omega)))

/-- Minimal closed-cycle weight of a barrier interval $I = [a, b]$ (`eq:simpleCycleWeight`). -/
theorem BarrierInterval.minimalCycleWeight {imag : R} (himag : imag ^ 2 = -1)
    (u r : Fin N → R) (b : Fin (N - 1) → R) (I : BarrierInterval N) :
    eventPathWeight (transferMatrix imag u r b) ⟨I.left, true⟩ I.minimalCycleTail =
      -(∏ e ∈ I.barriers, (b e) ^ 2) * u I.leftWell * u I.rightWell *
        (∏ v ∈ I.internalWells, (r v) ^ 2) := by
  set m := I.right.val - I.left.val; have hle := I.le; have hrlt := I.right.isLt
  let fFwd : Fin (m + 1) → OrientedEvent N := fun k ↦ ⟨⟨I.left.val + k.val, by omega⟩, true⟩
  let fBwd : Fin (m + 1) → OrientedEvent N := fun k ↦ ⟨⟨I.right.val - k.val, by omega⟩, false⟩
  obtain ⟨hfw, hfl⟩ := eventPathWeight_ofFn (transferMatrix imag u r b) m fFwd
  obtain ⟨hbw, hbl⟩ := eventPathWeight_ofFn (transferMatrix imag u r b) m fBwd
  have hb0 : fBwd 0 = ⟨I.right, false⟩ := OrientedEvent.ext (Fin.ext (by simp [fBwd])) rfl
  rw [show fFwd 0 = ⟨I.left, true⟩ from OrientedEvent.ext (Fin.ext (by simp [fFwd])) rfl] at hfw hfl
  rw [hb0] at hbw hbl
  rw [show fFwd (Fin.last m) = ⟨I.right, true⟩ from
    OrientedEvent.ext (Fin.ext (by simp [fFwd]; omega)) rfl] at hfl
  rw [show fBwd (Fin.last m) = ⟨I.left, false⟩ from
    OrientedEvent.ext (Fin.ext (by simp [fBwd]; omega)) rfl] at hbl
  rw [BarrierInterval.minimalCycleTail_def, eventPathWeight_append, eventPathWeight_append,
    show I.forwardEvents.tail = List.ofFn fun k : Fin m ↦ fFwd k.succ by
      rw [BarrierInterval.forwardEvents_def, List.ofFn_succ, List.tail_cons], hfw, hfl,
    show I.backwardEvents = ⟨I.right, false⟩ :: List.ofFn fun k : Fin m ↦ fBwd k.succ by
      rw [BarrierInterval.backwardEvents_def, List.ofFn_succ]; exact congrArg (· :: _) hb0,
    getLastD_append_cons, hbl, eventPathWeight_cons, hbw, eventPathWeight_cons,
    eventPathWeight_nil, mul_one,
    show transferMatrix imag u r b ⟨I.right, true⟩ ⟨I.right, false⟩ =
      b I.right * (imag * u I.rightWell) from transferMatrix_refl imag u r b ⟨I.right, true⟩,
    show transferMatrix imag u r b ⟨I.left, false⟩ ⟨I.left, true⟩ =
      b I.left * (imag * u I.leftWell) from transferMatrix_refl imag u r b ⟨I.left, false⟩]
  have hbar : Finset.univ.filter (fun e : Fin (N - 1) ↦
      I.left.val ≤ e.val ∧ e.val < I.left.val + (m + 1)) = I.barriers := by
    ext e; have hmem : e ∈ I.barriers ↔ I.left.val ≤ e.val ∧ e.val ≤ I.right.val :=
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    simp [hmem]; omega
  have hint : Finset.univ.filter (fun v : Fin N ↦
      I.left.val + 1 ≤ v.val ∧ v.val < I.left.val + 1 + m) = I.internalWells := by
    ext v; simp [BarrierInterval.mem_internalWells_iff]; omega
  have hfw_eval : (∏ k : Fin m, transferMatrix imag u r b (fFwd k.castSucc) (fFwd k.succ)) =
      (∏ k : Fin m, b ⟨I.left.val + k.val + 1, by omega⟩) * ∏ v ∈ I.internalWells, r v := by
    rw [← hint, ← prod_fin_eq_prod_filter r (I.left.val + 1) m (by omega),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [transferMatrix_trans imag u r b (Fin.ext (by simp [fFwd]; omega)) (by simp [fFwd]; omega)]
    exact congrArg (_ * r ·) (Fin.ext (by simp [fFwd]; omega))
  have hbw_eval : (∏ k : Fin m, transferMatrix imag u r b (fBwd k.castSucc) (fBwd k.succ)) =
      (∏ k : Fin m, b ⟨I.right.val - (k.val + 1), by omega⟩) * ∏ v ∈ I.internalWells, r v := by
    rw [← hint, ← prod_fin_rev_eq_prod_filter r (I.left.val + 1) m (by omega),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [transferMatrix_trans imag u r b (Fin.ext (by simp [fBwd]; omega)) (by simp [fBwd]; omega)]
    exact congrArg (_ * r ·) (Fin.ext (by simp [fBwd]; omega))
  have hfb : b I.left * (∏ k : Fin m, b ⟨I.left.val + k.val + 1, by omega⟩) =
      ∏ e ∈ I.barriers, b e := by
    rw [← hbar, ← prod_fin_eq_prod_filter b I.left.val (m + 1) (by omega), Fin.prod_univ_succ]; rfl
  have hbb : b I.right * (∏ k : Fin m, b ⟨I.right.val - (k.val + 1), by omega⟩) =
      ∏ e ∈ I.barriers, b e := by
    rw [← hbar, ← prod_fin_rev_eq_prod_filter b I.left.val (m + 1) (by omega), Fin.prod_univ_succ]
    exact congrArg₂ (· * ·) (congrArg b (Fin.ext (by dsimp; omega)))
      (Finset.prod_congr rfl fun k _ ↦ congrArg b (Fin.ext (by dsimp; omega)))
  rw [hfw_eval, hbw_eval, Finset.prod_pow, Finset.prod_pow]
  set Pb := ∏ e ∈ I.barriers, b e; set Pr := ∏ v ∈ I.internalWells, r v
  set Pf := ∏ k : Fin m, b ⟨I.left.val + k.val + 1, by omega⟩
  set Pbw := ∏ k : Fin m, b ⟨I.right.val - (k.val + 1), by omega⟩
  linear_combination (b I.right * Pbw * u I.leftWell * u I.rightWell * Pr ^ 2 * imag ^ 2) * hfb +
    (Pb * u I.leftWell * u I.rightWell * Pr ^ 2 * imag ^ 2) * hbb +
    (Pb ^ 2 * u I.leftWell * u I.rightWell * Pr ^ 2) * himag
end TransferMatrixDef

/-! ### Part 3: Exact Determinant Identity $\det(1 - \mathbb{T}) = \mathcal{Z}_N$ -/

section DeterminantIdentity
variable {R : Type*} [CommRing R]

section DetAux
variable {N k : ℕ} (imag : R) (u r : Fin N → R) (b : Fin (N - 1) → R)
private def modifiedTransfer (u r : Fin (k + 2) → R) (b : Fin (k + 1) → R) (α : R) :
    Matrix (OrientedEvent (k + 2)) (OrientedEvent (k + 2)) R :=
  1 - transferMatrix imag (Function.update u (Fin.last (k + 1)) α) r b
private theorem modifiedTransfer_eq_one_sub (u r : Fin (k + 2) → R) (b : Fin (k + 1) → R) :
    modifiedTransfer imag u r b (u (Fin.last (k + 1))) = 1 - transferMatrix imag u r b := by
  simp [modifiedTransfer]
private theorem one_sub_tm_self (d : OrientedEvent N) :
    (1 - transferMatrix imag u r b) d d = 1 := by
  rw [Matrix.sub_apply, Matrix.one_apply_eq, transferMatrix_self, sub_zero]
private theorem one_sub_tm_ne {d d' : OrientedEvent N} (hne : d ≠ d') :
    (1 - transferMatrix imag u r b) d d' = -transferMatrix imag u r b d d' := by
  rw [Matrix.sub_apply, Matrix.one_apply_ne hne, zero_sub]
private theorem one_sub_tm_zero {d d' : OrientedEvent N} (hne : d ≠ d')
    (hnc : d.targetWell ≠ d'.sourceWell) : (1 - transferMatrix imag u r b) d d' = 0 := by
  rw [one_sub_tm_ne imag u r b hne, transferMatrix_eq_zero imag u r b hnc, neg_zero]
private theorem one_sub_tm_refl (d : OrientedEvent N) :
    (1 - transferMatrix imag u r b) d d.reverse = -(b d.barrier * (imag * u d.targetWell)) := by
  have hne : d ≠ d.reverse := fun h ↦ by
    have hd := congrArg OrientedEvent.dir h
    cases h' : d.dir <;> simp [OrientedEvent.reverse_def, h'] at hd
  rw [one_sub_tm_ne imag u r b hne, transferMatrix_refl]
private theorem targetWell_eq_last_iff (d : OrientedEvent (k + 2)) :
    d.targetWell = Fin.last (k + 1) ↔ d = ⟨Fin.last k, true⟩ := by
  rcases d with ⟨e, dir⟩; have := e.isLt
  cases dir <;> simp [Fin.ext_iff, OrientedEvent.ext_iff]; omega
private theorem sourceWell_eq_last_iff (d : OrientedEvent (k + 2)) :
    d.sourceWell = Fin.last (k + 1) ↔ d = ⟨Fin.last k, false⟩ := by
  rcases d with ⟨e, dir⟩; have := e.isLt
  cases dir <;> simp [Fin.ext_iff, OrientedEvent.ext_iff]; omega
private theorem targetWell_castSucc (d : OrientedEvent (k + 2)) :
    (⟨d.barrier.castSucc, d.dir⟩ : OrientedEvent (k + 3)).targetWell = d.targetWell.castSucc := by
  rcases d with ⟨_, dir⟩; cases dir <;> ext <;> simp
private theorem sourceWell_castSucc (d : OrientedEvent (k + 2)) :
    (⟨d.barrier.castSucc, d.dir⟩ : OrientedEvent (k + 3)).sourceWell = d.sourceWell.castSucc := by
  rcases d with ⟨_, dir⟩; cases dir <;> ext <;> simp
end DetAux

private theorem det_fromBlocks_border_one {α : Type*} [Fintype α] [DecidableEq α]
    (L : Matrix α α R) (v w : α → R) :
    (Matrix.fromBlocks L (Matrix.of fun i (_ : Unit) ↦ v i)
      (Matrix.of fun (_ : Unit) j ↦ w j) (1 : Matrix Unit Unit R)).det =
    (L - Matrix.of fun i j ↦ v i * w j).det := by
  have hmul : Matrix.fromBlocks (1 : Matrix α α R) (Matrix.of fun i (_ : Unit) ↦ -v i) 0 1 *
      Matrix.fromBlocks L (Matrix.of fun i (_ : Unit) ↦ v i) (Matrix.of fun (_ : Unit) j ↦ w j) 1 =
      Matrix.fromBlocks (L - Matrix.of fun i j ↦ v i * w j) 0
        (Matrix.of fun (_ : Unit) j ↦ w j) 1 := by
    rw [Matrix.fromBlocks_multiply]; congr 1 <;> ext i j <;> simp [Matrix.mul_apply, sub_eq_add_neg]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, Matrix.det_one, one_mul, one_mul, mul_one] at hdet; exact hdet

private theorem det_border_rank1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (i₀ j₀ : ι) (a c d : R) :
    (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) ↦ if i = i₀ then c else 0)
      (Matrix.of fun (_ : Unit) j ↦ if j = j₀ then d else 0)
      (Matrix.of fun (_ _ : Unit) ↦ a)).det =
    a * A.det - c * d * (A.updateRow i₀ (Pi.single j₀ (1 : R))).det := by
  set M := Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) ↦ if i = i₀ then c else 0)
    (Matrix.of fun (_ : Unit) j ↦ if j = j₀ then d else 0) (Matrix.of fun (_ _ : Unit) ↦ a)
  let col1 : ι ⊕ Unit → R := fun | Sum.inl _ => 0 | Sum.inr _ => a
  let col2 : ι ⊕ Unit → R := fun | Sum.inl i => if i = i₀ then c else 0 | Sum.inr _ => 0
  have hcol : M.updateCol (Sum.inr ()) (col1 + col2) = M := by
    ext x y; rcases y with _ | ⟨⟩; · simp [M]
    · cases x <;> simp [M, col1, col2]
  rw [← hcol, Matrix.det_updateCol_add]
  have h1 : (M.updateCol (Sum.inr ()) col1).det = a * A.det := by
    rw [show M.updateCol (Sum.inr ()) col1 = Matrix.fromBlocks A 0
          (Matrix.of fun (_ : Unit) j ↦ if j = j₀ then d else 0) (Matrix.of fun (_ _ : Unit) ↦ a) by
        ext x y; cases x <;> cases y <;> simp [M, col1],
      Matrix.det_fromBlocks_zero₁₂, mul_comm]; congr 1; simp [Matrix.det_unique]
  have h2 : (M.updateCol (Sum.inr ()) col2).det =
      -(c * d * (A.updateRow i₀ (Pi.single j₀ (1 : R))).det) := by
    let M₂ := M.updateCol (Sum.inr ()) col2
    let σ : Equiv.Perm (ι ⊕ Unit) := Equiv.swap (Sum.inl i₀) (Sum.inr ())
    have hperm : (M₂.submatrix σ id).det = -M₂.det := by
      rw [Matrix.det_permute, Equiv.Perm.sign_swap (by simp)]; simp
    have hblock : M₂.submatrix σ id = Matrix.fromBlocks (A.updateRow i₀ (Pi.single j₀ d)) 0
        (Matrix.of fun (_ : Unit) j ↦ A i₀ j) (Matrix.of fun (_ _ : Unit) ↦ c) := by
      ext x y; rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
      · by_cases hi : i = i₀
        · subst hi; simp [M₂, M, σ, Pi.single_apply, eq_comm]
        · simp [M₂, M, σ, Equiv.swap_apply_def, hi]
      · by_cases hi : i = i₀
        · subst hi; simp [M₂, col2, σ]
        · simp [M₂, col2, σ, Equiv.swap_apply_def, hi]
      · simp [M₂, M, σ]
      · simp [M₂, col2, σ]
    have hdet_swap : (M₂.submatrix σ id).det =
        c * d * (A.updateRow i₀ (Pi.single j₀ (1 : R))).det := by
      rw [hblock, Matrix.det_fromBlocks_zero₁₂,
        show (Matrix.of fun (_ _ : Unit) ↦ c).det = c by simp [Matrix.det_unique],
        show (Pi.single j₀ d : ι → R) = d • Pi.single j₀ (1 : R) by
          ext j; by_cases hj : j = j₀ <;> simp [hj], Matrix.det_updateRow_smul]; ring
    linear_combination hperm - hdet_swap
  rw [h1, h2]; ring

private theorem modifiedTransfer_one_sub_zero {k : ℕ} (imag : R) (u r : Fin (k + 2) → R)
    (b : Fin (k + 1) → R) :
    (modifiedTransfer imag u r b 1).det - (modifiedTransfer imag u r b 0).det =
      -(b (Fin.last k) * imag) *
        ((modifiedTransfer imag u r b (u (Fin.last (k + 1)))).updateRow
          ⟨Fin.last k, true⟩ (Pi.single ⟨Fin.last k, false⟩ (1 : R))).det := by
  let pLast : OrientedEvent (k + 2) := ⟨Fin.last k, true⟩
  let mLast : OrientedEvent (k + 2) := ⟨Fin.last k, false⟩
  have htwP : pLast.targetWell = Fin.last (k + 1) := (targetWell_eq_last_iff pLast).mpr rfl
  have hrow : ∀ α : R, modifiedTransfer imag u r b α = (modifiedTransfer imag u r b 0).updateRow
      pLast (modifiedTransfer imag u r b 0 pLast +
        (-(b (Fin.last k) * imag * α)) • Pi.single mLast (1 : R)) := fun α ↦ by
    ext d d'; by_cases hd : d = pLast
    · subst hd
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hd' : d' = mLast
      · subst hd'
        have hrefl : ∀ β : R, modifiedTransfer imag u r b β pLast mLast =
            -(b (Fin.last k) * (imag * β)) := fun β ↦ by
          rw [modifiedTransfer, show mLast = pLast.reverse from rfl, one_sub_tm_refl, htwP]
          simp [pLast]
        simp only [↓reduceIte, mul_one, hrefl]; ring
      · simp only [hd', ↓reduceIte, mul_zero, add_zero, modifiedTransfer, Matrix.sub_apply,
          transferMatrix_eq_zero _ _ _ _ (by
            rw [htwP]; exact fun h ↦ hd' ((sourceWell_eq_last_iff d').mp h.symm))]
    · rw [Matrix.updateRow_ne hd]; simp only [modifiedTransfer, Matrix.sub_apply,
        transferMatrix_apply, Function.update_of_ne (mt (targetWell_eq_last_iff d).mp hd)]
  rw [show (modifiedTransfer imag u r b (u (Fin.last (k + 1)))).updateRow pLast
        (Pi.single mLast (1 : R)) =
        (modifiedTransfer imag u r b 0).updateRow pLast (Pi.single mLast (1 : R)) by
      rw [hrow (u (Fin.last (k + 1)))]; ext i j; by_cases hi : i = pLast <;> simp [hi],
    hrow 1, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]; ring

private def eventSplitEquiv (k : ℕ) :
    (OrientedEvent (k + 2) ⊕ Unit) ⊕ Unit ≃ OrientedEvent (k + 3) where
  toFun
    | Sum.inl (Sum.inl d) => ⟨d.barrier.castSucc, d.dir⟩
    | Sum.inl (Sum.inr ()) => ⟨Fin.last (k + 1), false⟩
    | Sum.inr () => ⟨Fin.last (k + 1), true⟩
  invFun d := if h : d.barrier.val < k + 1 then Sum.inl (Sum.inl ⟨⟨d.barrier.val, h⟩, d.dir⟩)
    else if d.dir then Sum.inr () else Sum.inl (Sum.inr ())
  left_inv
    | Sum.inl (Sum.inl d) => by have h : d.barrier.val < k + 1 := d.barrier.isLt; simp [h]
    | Sum.inl (Sum.inr ()) | Sum.inr () => by simp
  right_inv d := by
    by_cases h : d.barrier.val < k + 1 <;> simp only [h, ↓reduceDIte]
    · ext <;> simp
    · have := d.barrier.isLt; cases hd : d.dir <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact OrientedEvent.ext (Fin.ext (by dsimp; omega)) hd.symm

private theorem det_modifiedTransfer_eq_chainRecPair :
    ∀ (k : ℕ) (imag : R) (_himag : imag ^ 2 = -1) (u r : Fin (k + 2) → R)
      (_hcut : ∀ v, (r v) ^ 2 + (u v) ^ 2 = u v) (b : Fin (k + 1) → R) (α : R),
      (modifiedTransfer imag u r b α).det =
        let p := chainRecPair u (fun _ ↦ 1) (fun e ↦ (b e) ^ 2) k (by omega)
        p.1 + (b (Fin.last k)) ^ 2 * α * p.2
  | 0, imag, himag, u, r, _, b, α => by
    let eP : OrientedEvent 2 := ⟨0, true⟩; let eM : OrientedEvent 2 := ⟨0, false⟩
    let e2 : Fin 2 ≃ OrientedEvent 2 :=
      ⟨fun i ↦ if i = 0 then eP else eM, fun d ↦ if d.dir then 0 else 1,
        fun i ↦ by fin_cases i <;> rfl, fun ⟨e, dir⟩ ↦ by fin_cases e; cases dir <;> rfl⟩
    rw [← Matrix.det_submatrix_equiv_self e2, Matrix.det_fin_two]
    set u' := Function.update u (Fin.last 1) α
    have h00 : modifiedTransfer imag u r b α eP eP = 1 := one_sub_tm_self imag u' r b eP
    have h11 : modifiedTransfer imag u r b α eM eM = 1 := one_sub_tm_self imag u' r b eM
    have h01 : modifiedTransfer imag u r b α eP eM = -(b 0 * (imag * α)) := by
      rw [modifiedTransfer, show eM = eP.reverse from rfl, one_sub_tm_refl,
        show eP.targetWell = Fin.last 1 from rfl]; simp [eP]
    have h10 : modifiedTransfer imag u r b α eM eP = -(b 0 * (imag * u 0)) := by
      rw [modifiedTransfer, show eP = eM.reverse from rfl, one_sub_tm_refl,
        show eM.targetWell = 0 from rfl]; simp [eM]
    simp only [Matrix.submatrix_apply, e2, Equiv.coe_fn_mk, ↓reduceIte, one_ne_zero,
      h00, h11, h01, h10, chainRecPair_zero]
    rw [show Fin.last 0 = (0 : Fin 1) from rfl, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl]
    linear_combination -(b 0 ^ 2 * u 0 * α) * himag
  | k + 1, imag, himag, u, r, hcut, b, α => by
    let u₀ : Fin (k + 2) → R := fun v ↦ u v.castSucc; let r₀ : Fin (k + 2) → R := (r ·.castSucc)
    let b₀ : Fin (k + 1) → R := (b ·.castSucc); let u' := Function.update u (Fin.last (k + 2)) α
    let pPrev : OrientedEvent (k + 2) := ⟨Fin.last k, true⟩
    let mPrev : OrientedEvent (k + 2) := ⟨Fin.last k, false⟩
    let pNew : OrientedEvent (k + 3) := ⟨Fin.last (k + 1), true⟩
    let mNew : OrientedEvent (k + 3) := ⟨Fin.last (k + 1), false⟩
    let uk : R := u (Fin.last (k + 1)).castSucc; let rk : R := r (Fin.last (k + 1)).castSucc
    let bL : R := b (Fin.last (k + 1)); let bP : R := b (Fin.last k).castSucc
    let A := (1 : Matrix (OrientedEvent (k + 2)) _ R) - transferMatrix imag u₀ r₀ b₀
    let L : Matrix (OrientedEvent (k + 2) ⊕ Unit) (OrientedEvent (k + 2) ⊕ Unit) R :=
      Matrix.fromBlocks A 0 (Matrix.of fun (_ : Unit) j ↦ if j = mPrev then -(bP * rk) else 0) 1
    let v : OrientedEvent (k + 2) ⊕ Unit → R := fun
      | Sum.inl d => if d = pPrev then -(bL * rk) else 0 | Sum.inr () => -(bL * (imag * uk))
    let w : OrientedEvent (k + 2) ⊕ Unit → R := fun
      | Sum.inl _ => 0 | Sum.inr () => -(bL * (imag * α))
    have htwP : pNew.targetWell = Fin.last (k + 2) := Fin.ext (by simp [pNew])
    have htwM : mNew.targetWell = (Fin.last (k + 1)).castSucc := Fin.ext (by simp [mNew])
    have hswP : pNew.sourceWell = (Fin.last (k + 1)).castSucc := Fin.ext (by simp [pNew])
    have hswM : mNew.sourceWell = Fin.last (k + 2) := Fin.ext (by simp [mNew])
    have hsplit : (modifiedTransfer imag u r b α).submatrix (eventSplitEquiv k)
          (eventSplitEquiv k) = Matrix.fromBlocks L (Matrix.of fun i (_ : Unit) ↦ v i)
          (Matrix.of fun (_ : Unit) j ↦ w j) (1 : Matrix Unit Unit R) := by
      ext x y; rcases x with (d | ⟨⟩) | ⟨⟩ <;> rcases y with (d' | ⟨⟩) | ⟨⟩
      · have heq_ev : (⟨d.barrier.castSucc, d.dir⟩ : OrientedEvent (k + 3)) =
            ⟨d'.barrier.castSucc, d'.dir⟩ ↔ d = d' :=
          ⟨fun h ↦ OrientedEvent.ext
            (Fin.castSucc_injective _ (congrArg (OrientedEvent.barrier (N := k + 3)) h))
            (congrArg (OrientedEvent.dir (N := k + 3)) h), fun h ↦ h ▸ rfl⟩
        simp only [Matrix.submatrix_apply, eventSplitEquiv, Equiv.coe_fn_mk, modifiedTransfer,
          Matrix.fromBlocks_apply₁₁, L, A, Matrix.sub_apply, Matrix.one_apply,
          transferMatrix_apply, heq_ev, targetWell_castSucc, sourceWell_castSucc,
          (Fin.castSucc_injective _).eq_iff, Function.update_of_ne (Fin.castSucc_ne_last _)]; rfl
      · exact one_sub_tm_zero imag u' r b
          (fun h ↦ Fin.castSucc_ne_last d.barrier (congrArg OrientedEvent.barrier h))
          (by dsimp only [eventSplitEquiv, Equiv.coe_fn_mk]
              rw [targetWell_castSucc, hswM]; exact Fin.castSucc_ne_last _)
      · change (1 - transferMatrix imag u' r b) ⟨d.barrier.castSucc, d.dir⟩ pNew =
          if d = pPrev then -(bL * rk) else 0
        by_cases hdp : d = pPrev
        · subst hdp; dsimp only [pPrev, pNew]
          rw [ite_eq_left rfl, one_sub_tm_ne imag u' r b (fun h ↦
              Fin.castSucc_ne_last (Fin.last k) (congrArg OrientedEvent.barrier h)),
            transferMatrix_trans imag u' r b (Fin.ext (by simp)) (by simp; omega)]
          exact congrArg Neg.neg (congrArg (bL * r ·) (Fin.ext (by simp)))
        · rw [ite_eq_right hdp]; exact one_sub_tm_zero imag u' r b
            (fun h ↦ Fin.castSucc_ne_last d.barrier (congrArg OrientedEvent.barrier h))
            (by rw [targetWell_castSucc, hswP]
                exact fun h ↦ hdp ((targetWell_eq_last_iff d).mp (Fin.castSucc_injective _ h)))
      · change (1 - transferMatrix imag u' r b) mNew ⟨d'.barrier.castSucc, d'.dir⟩ =
          if d' = mPrev then -(bP * rk) else 0
        by_cases hdm : d' = mPrev
        · subst hdm; dsimp only [mPrev, mNew]
          rw [ite_eq_left rfl, one_sub_tm_ne imag u' r b (fun h ↦
              Fin.castSucc_ne_last (Fin.last k) (congrArg OrientedEvent.barrier h).symm),
            transferMatrix_trans imag u' r b (Fin.ext (by simp)) (by simp; omega), htwM]
        · rw [ite_eq_right hdm]; exact one_sub_tm_zero imag u' r b
            (fun h ↦ Fin.castSucc_ne_last d'.barrier (congrArg OrientedEvent.barrier h).symm)
            (by rw [htwM, sourceWell_castSucc]; intro h
                exact hdm ((sourceWell_eq_last_iff d').mp (Fin.castSucc_injective _ h.symm)))
      · exact one_sub_tm_self imag u' r b mNew
      · change (1 - transferMatrix imag u' r b) mNew mNew.reverse = -(bL * (imag * uk))
        rw [one_sub_tm_refl, htwM]; simp [u', bL, uk, mNew]
      · exact one_sub_tm_zero imag u' r b
          (fun h ↦ Fin.castSucc_ne_last d'.barrier (congrArg OrientedEvent.barrier h).symm)
          (by dsimp only [eventSplitEquiv, Equiv.coe_fn_mk]
              rw [htwP, sourceWell_castSucc]; exact (Fin.castSucc_ne_last _).symm)
      · change (1 - transferMatrix imag u' r b) pNew pNew.reverse = -(bL * (imag * α))
        rw [one_sub_tm_refl, htwP]; simp [u', bL, pNew]
      · exact one_sub_tm_self imag u' r b pNew
    have hschur : L - Matrix.of (fun i j ↦ v i * w j) = Matrix.fromBlocks A
          (Matrix.of fun i (_ : Unit) ↦ if i = pPrev then -(bL ^ 2 * rk * imag * α) else 0)
          (Matrix.of fun (_ : Unit) j ↦ if j = mPrev then -(bP * rk) else 0)
          (Matrix.of fun (_ _ : Unit) ↦ 1 + bL ^ 2 * uk * α) := by
      ext x y; rcases x with d | ⟨⟩ <;> rcases y with _ | ⟨⟩
      · simp [L, v, w]
      · by_cases hdp : d = pPrev <;> simp [L, v, w, hdp]; ring
      · simp [L, v, w]
      · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq,
          Matrix.of_apply, L, v, w]; linear_combination -(bL ^ 2 * uk * α) * himag
    rw [(Matrix.det_submatrix_equiv_self (eventSplitEquiv k) _).symm, hsplit,
      det_fromBlocks_border_one, hschur, det_border_rank1]
    have hIH := det_modifiedTransfer_eq_chainRecPair k imag himag u₀ r₀ (fun v ↦ hcut v.castSucc) b₀
    have hA_eq : A = modifiedTransfer imag u₀ r₀ b₀ (u₀ (Fin.last (k + 1))) :=
      (modifiedTransfer_eq_one_sub imag u₀ r₀ b₀).symm
    have hdetA := hA_eq ▸ hIH (u₀ (Fin.last (k + 1)))
    have hcof := modifiedTransfer_one_sub_zero imag u₀ r₀ b₀
    rw [hIH 1, hIH 0] at hcof; dsimp only at hcof; rw [← hA_eq] at hcof
    have hrec_eq : ∀ (j : ℕ) (hj : j < k + 2),
        chainRecPair u (fun _ ↦ 1) (fun e ↦ (b e) ^ 2) j (by omega) =
          chainRecPair u₀ (fun _ ↦ 1) (fun e ↦ (b₀ e) ^ 2) j hj := fun j hj ↦ by
      induction j with
      | zero => rw [chainRecPair_zero, chainRecPair_zero]; rfl
      | succ j ihj => rw [chainRecPair_succ, chainRecPair_succ, ihj (by omega)]; rfl
    rw [chainRecPair_succ, hrec_eq k (by omega)]
    set p := chainRecPair u₀ (fun _ ↦ 1) (fun e ↦ (b₀ e) ^ 2) k (by omega)
    dsimp only at hdetA ⊢
    rw [hdetA, show b₀ (Fin.last k) = bP from rfl, show u ⟨k + 1, by omega⟩ = uk from rfl,
      show b ⟨k, by omega⟩ = bP from rfl]; rw [show b₀ (Fin.last k) = bP from rfl] at hcof
    linear_combination -(bL ^ 2 * rk ^ 2 * α) * hcof +
      (bL ^ 2 * bP ^ 2 * α * p.2) * (hcut (Fin.last (k + 1)).castSucc)

/-- **Exact determinant identity** (`eq:determinantIdentity`): over any commutative ring `R` with
`imag ^ 2 = -1` and `r v ^ 2 + u v ^ 2 = u v`, $\det(1 - \mathbb{T}) = \mathcal{Z}_N(u, b^2)$. -/
theorem det_one_sub_transferMatrix {N : ℕ} {imag : R} (himag : imag ^ 2 = -1)
    {u r : Fin N → R} (hcut : ∀ v, (r v) ^ 2 + (u v) ^ 2 = u v) (b : Fin (N - 1) → R) :
    Matrix.det (1 - transferMatrix imag u r b) = normalizedQuantFunc u (fun e ↦ (b e) ^ 2) := by
  have huniv0 : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
  match N with
  | 0 =>
    have : IsEmpty (OrientedEvent 0) := ⟨fun d ↦ Fin.elim0 d.barrier⟩
    rw [Matrix.det_isEmpty, normalizedQuantFunc_def, huniv0, Finset.sum_singleton,
      wellBoundary_empty, Finset.prod_empty, Finset.prod_empty, mul_one]
  | 1 =>
    have : IsEmpty (OrientedEvent 1) := ⟨fun d ↦ Fin.elim0 d.barrier⟩
    rw [Matrix.det_isEmpty, normalizedQuantFunc_def, huniv0, Finset.sum_singleton,
      wellBoundary_empty, Finset.prod_empty, Finset.prod_empty, mul_one]
  | k + 2 =>
    rw [← modifiedTransfer_eq_one_sub,
      det_modifiedTransfer_eq_chainRecPair k imag himag u r hcut b (u (Fin.last (k + 1))),
      ← chainRecPair_fst_eq_normalizedQuantFunc (by omega)]
    change (let p := chainRecPair u (fun _ ↦ 1) (fun e ↦ (b e) ^ 2) k (by omega)
        p.1 + (b (Fin.last k)) ^ 2 * u (Fin.last (k + 1)) * p.2) =
      (chainRecPair u (fun _ ↦ 1) (fun e ↦ (b e) ^ 2) (k + 1) (by omega)).1
    rw [chainRecPair_succ]; simp [Fin.last]

/-- Complex specialization of the exact determinant identity (`eq:determinantIdentity`). -/
theorem det_one_sub_transferMatrix_complex {N : ℕ} {u r : Fin N → ℂ}
    (hcut : ∀ v, (r v) ^ 2 + (u v) ^ 2 = u v) (b : Fin (N - 1) → ℂ) :
    Matrix.det (1 - transferMatrix Complex.I u r b) = normalizedQuantFunc u (fun e ↦ (b e) ^ 2) :=
  det_one_sub_transferMatrix Complex.I_sq hcut b
end DeterminantIdentity

/-! ### Part 4: Formal Trace-Log Identity (`eq:traceLog`) -/

section TraceLog

open MvPowerSeries

section NegTraceLogDef
variable {σ ι A : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι] [DecidableEq ι]

/-- Formal negative trace-logarithm series $-\sum_{k \ge 1} \frac{1}{k} \mathrm{Tr}(M^k)$
of a matrix `M` over `MvPowerSeries σ A`, summed up to total degree `|d|` at multi-index `d`. -/
noncomputable def negTraceLogSeries (M : Matrix ι ι (MvPowerSeries σ A)) : MvPowerSeries σ A :=
  fun d ↦ -(∑ k ∈ Finset.Icc (1 : ℕ) (d.sum fun _ n ↦ n),
    ((k : ℚ)⁻¹ : ℚ) • MvPowerSeries.coeff d (Matrix.trace (M ^ k)))
theorem negTraceLogSeries_def (M : Matrix ι ι (MvPowerSeries σ A)) :
    negTraceLogSeries M = fun d ↦ -(∑ k ∈ Finset.Icc (1 : ℕ) (d.sum fun _ n ↦ n),
      ((k : ℚ)⁻¹ : ℚ) • MvPowerSeries.coeff d (Matrix.trace (M ^ k))) := rfl
theorem coeff_negTraceLogSeries (M : Matrix ι ι (MvPowerSeries σ A)) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (negTraceLogSeries M) = -(∑ k ∈ Finset.Icc (1 : ℕ) (d.sum fun _ n ↦ n),
      ((k : ℚ)⁻¹ : ℚ) • MvPowerSeries.coeff d (Matrix.trace (M ^ k))) := rfl
end NegTraceLogDef

section DerivationHelpers
variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R] (D : Derivation S R R)
private theorem derivation_prod {α : Type*} [DecidableEq α] (s : Finset α) (f : α → R) :
    D (∏ i ∈ s, f i) = ∑ j ∈ s, (∏ i ∈ s.erase j, f i) * D (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, add_comm]
    refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hj), Finset.prod_insert (by simp [ha]),
      mul_assoc]
private theorem derivation_det {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    D (Matrix.det A) = Matrix.trace (Matrix.adjugate A * A.map D) := by
  rw [Matrix.det_apply', map_sum]
  have hterm : ∀ π : Equiv.Perm ι, D ((Equiv.Perm.sign π : R) * ∏ i, A (π i) i) =
      ∑ j : ι, (Equiv.Perm.sign π : R) *
        ((∏ i ∈ Finset.univ.erase j, A (π i) i) * D (A (π j) j)) := fun π ↦ by
    rw [Derivation.leibniz, show D (Equiv.Perm.sign π : R) = 0 by
      rw [show (Equiv.Perm.sign π : R) = algebraMap S R (Equiv.Perm.sign π : S) by simp,
        D.map_algebraMap], smul_zero, add_zero, smul_eq_mul, derivation_prod, Finset.mul_sum]
  simp_rw [hterm]; rw [Finset.sum_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply,
    show (∑ k : ι, Matrix.adjugate A j k * A.map D k j) =
        (A.updateCol j (fun k ↦ D (A k j))).det by
      simpa [Matrix.cramer_apply, Matrix.mulVec, dotProduct, Matrix.map_apply] using
        (congrFun (Matrix.cramer_eq_adjugate_mulVec A (fun k ↦ D (A k j))) j).symm,
    Matrix.det_apply']
  refine Finset.sum_congr rfl fun π _ ↦ congrArg _ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm, Matrix.updateCol_self]
  exact congrArg _ (Finset.prod_congr rfl fun i hi ↦
    (Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)).symm)
private theorem derivation_mat_mul {ι : Type*} [Fintype ι] (M₁ M₂ : Matrix ι ι R) :
    (M₁ * M₂).map D = M₁.map D * M₂ + M₁ * M₂.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]; exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
private theorem derivation_mat_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R)
    (n : ℕ) : (M ^ (n + 1)).map D = ∑ j ∈ Finset.range (n + 1), M ^ j * M.map D * M ^ (n - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, derivation_mat_mul, ih, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.mul_one]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [Matrix.mul_assoc, ← pow_succ,
      Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
private theorem derivation_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R)
    (n : ℕ) : D (Matrix.trace (M ^ (n + 1))) = (n + 1) • Matrix.trace (M ^ n * M.map D) := by
  rw [show D (Matrix.trace (M ^ (n + 1))) = Matrix.trace ((M ^ (n + 1)).map D) by
      simp [Matrix.trace, map_sum], derivation_mat_pow, Matrix.trace_sum]
  rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add,
        Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))],
    Finset.sum_const, Finset.card_range]
end DerivationHelpers

section GeomSeries
variable {σ ι A : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
variable {M : Matrix ι ι (MvPowerSeries σ A)}
private theorem coeff_pow_eq_zero_of_deg_lt
    (hM : ∀ i j, MvPowerSeries.constantCoeff (M i j) = 0) :
    ∀ (k : ℕ) (i j : ι) (d : σ →₀ ℕ), (d.sum fun _ n ↦ n) < k →
      MvPowerSeries.coeff d ((M ^ k) i j) = 0 := by
  classical
  intro k; induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro i j d hd; rw [pow_succ', Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [MvPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, MvPowerSeries.coeff_zero_eq_constantCoeff, hM i l, zero_mul]
    · obtain ⟨s₀, hs₀⟩ := Finsupp.ne_iff.mp hp1
      have hle : p.1 s₀ ≤ p.1.sum fun _ n ↦ n :=
        Finset.single_le_sum (f := fun s ↦ p.1 s) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hs₀)
      have hsum : (p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n) = d.sum fun _ n ↦ n := by
        rw [← hp, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      rw [ih l j p.2 (by have := Nat.pos_of_ne_zero hs₀; omega), mul_zero]
private noncomputable def mvGeomSeries (M : Matrix ι ι (MvPowerSeries σ A)) :
    Matrix ι ι (MvPowerSeries σ A) := Matrix.of fun i j d ↦
  ∑ k ∈ Finset.range ((d.sum fun _ n ↦ n) + 1), MvPowerSeries.coeff d ((M ^ k) i j)
private theorem coeff_mvGeomSeries_eq_sum (hM : ∀ i j, MvPowerSeries.constantCoeff (M i j) = 0)
    (i j : ι) (d : σ →₀ ℕ) {K : ℕ} (hK : (d.sum fun _ n ↦ n) ≤ K) :
    MvPowerSeries.coeff d (mvGeomSeries M i j) =
      ∑ k ∈ Finset.range (K + 1), MvPowerSeries.coeff d ((M ^ k) i j) :=
  Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦
    coeff_pow_eq_zero_of_deg_lt hM k i j d (by rw [Finset.mem_range] at hk; omega)
private theorem coeff_mvGeomSeries_mul (hM : ∀ i j, MvPowerSeries.constantCoeff (M i j) = 0)
    (B : Matrix ι ι (MvPowerSeries σ A)) (i j : ι) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d ((mvGeomSeries M * B) i j) =
      ∑ k ∈ Finset.range ((d.sum fun _ n ↦ n) + 1), MvPowerSeries.coeff d ((M ^ k * B) i j) := by
  classical
  set K := d.sum fun _ n ↦ n; rw [Matrix.mul_apply, map_sum]
  have hterm : ∀ l : ι, MvPowerSeries.coeff d (mvGeomSeries M i l * B l j) =
      ∑ k ∈ Finset.range (K + 1), MvPowerSeries.coeff d ((M ^ k) i l * B l j) := fun l ↦ by
    rw [MvPowerSeries.coeff_mul]
    have hp_eq : ∀ p ∈ Finset.antidiagonal d,
        MvPowerSeries.coeff p.1 (mvGeomSeries M i l) * MvPowerSeries.coeff p.2 (B l j) =
        ∑ k ∈ Finset.range (K + 1),
          MvPowerSeries.coeff p.1 ((M ^ k) i l) * MvPowerSeries.coeff p.2 (B l j) := fun p hp ↦ by
      rw [Finset.mem_antidiagonal] at hp
      have hsum : (p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n) = K := by
        dsimp only [K]; rw [← hp, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      rw [coeff_mvGeomSeries_eq_sum hM i l p.1 (K := K) (by omega), Finset.sum_mul]
    rw [Finset.sum_congr rfl hp_eq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (MvPowerSeries.coeff_mul d _ _).symm
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_apply, map_sum]
private theorem mvGeomSeries_mul_one_sub (hM : ∀ i j, MvPowerSeries.constantCoeff (M i j) = 0) :
    mvGeomSeries M * (1 - M) = 1 := by
  refine Matrix.ext fun i j ↦ MvPowerSeries.ext fun d ↦ ?_
  set K := d.sum fun _ n ↦ n
  rw [mul_sub, Matrix.mul_one, Matrix.sub_apply, map_sub, coeff_mvGeomSeries_mul hM,
    coeff_mvGeomSeries_eq_sum hM i j d le_rfl,
    show (∑ k ∈ Finset.range (K + 1), MvPowerSeries.coeff d ((M ^ k * M) i j)) =
      ∑ k ∈ Finset.range (K + 1), MvPowerSeries.coeff d ((M ^ (k + 1)) i j) from
      Finset.sum_congr rfl fun _ _ ↦ by rw [← pow_succ], ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun k ↦ MvPowerSeries.coeff d ((M ^ k) i j)) (K + 1),
    pow_zero, coeff_pow_eq_zero_of_deg_lt hM (K + 1) i j d (by omega), sub_zero]
end GeomSeries

/-- **General formal Jacobi trace-log identity** (`eq:traceLog`): for any square matrix `M` over
`MvPowerSeries σ A` whose entries have vanishing constant coefficient,
$\log \det(1 - M) = -\sum_{k \ge 1} \frac{1}{k} \mathrm{Tr}(M^k)$. -/
theorem formalLog_det_one_sub {σ ι A : Type*} [CommRing A] [Algebra ℚ A]
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPowerSeries σ A)}
    (hM : ∀ i j, MvPowerSeries.constantCoeff (M i j) = 0) :
    MvPowerSeries.formalLog (Matrix.det (1 - M)) = negTraceLogSeries M := by
  have : HasUniqueDiv A := HasUniqueDiv.of_module_rat A
  have hdet0 : MvPowerSeries.constantCoeff (Matrix.det (1 - M)) = 1 := by
    rw [RingHom.map_det, show MvPowerSeries.constantCoeff.mapMatrix (1 - M) = (1 : Matrix ι ι A) by
      ext i j; simp [Matrix.one_apply, hM i j], Matrix.det_one]
  have hDu : IsUnit (Matrix.det (1 - M)) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hdet0]; exact isUnit_one)
  have hadj : Matrix.adjugate (1 - M) = Matrix.det (1 - M) • mvGeomSeries M := by
    have h := congrArg (· * Matrix.adjugate (1 - M)) (mvGeomSeries_mul_one_sub hM)
    rw [Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one] at h; exact h.symm
  refine MvPowerSeries.pderiv.ext (fun s ↦ ?_) (by
    rw [MvPowerSeries.constantCoeff_formalLog hdet0,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_negTraceLogSeries]; simp)
  set D := MvPowerSeries.pderiv (R := A) s
  have hderivM : (1 - M).map D = -(M.map D) := Matrix.ext fun i j ↦ by
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.neg_apply, map_sub]
    rw [show D (if i = j then (1 : MvPowerSeries σ A) else 0) = 0 by split_ifs <;> simp, zero_sub]
  have hLHS : D (MvPowerSeries.formalLog (Matrix.det (1 - M))) =
      -Matrix.trace (mvGeomSeries M * M.map D) := by
    apply hDu.mul_left_cancel
    rw [MvPowerSeries.mul_pderiv_formalLog hdet0 s, derivation_det (S := A) D (1 - M), hadj,
      hderivM, Matrix.mul_neg, Matrix.trace_neg, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, mul_neg]
  rw [hLHS]; ext d; set K := d.sum fun _ n ↦ n
  have hdeg1 : ((d + Finsupp.single s 1).sum fun _ n ↦ n) = K + 1 := by
    dsimp only [K]
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  rw [MvPowerSeries.coeff_pderiv, coeff_negTraceLogSeries, hdeg1, neg_mul, map_neg, Finset.sum_mul]
  refine congrArg Neg.neg ?_
  have hbij : (∑ k ∈ Finset.Icc 1 (K + 1), ((k : ℚ)⁻¹ : ℚ) •
        MvPowerSeries.coeff (d + Finsupp.single s 1) (Matrix.trace (M ^ k)) * ((d s : A) + 1)) =
      ∑ n ∈ Finset.range (K + 1), MvPowerSeries.coeff d (Matrix.trace (M ^ n * M.map D)) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun n hn ↦ ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hn; omega⟩,
        by omega⟩) (fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk; obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [smul_mul_assoc, ← MvPowerSeries.coeff_pderiv, derivation_trace_pow (S := A) D M n,
      map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]
  rw [hbij, Matrix.trace, map_sum]; simp_rw [Matrix.diag_apply, coeff_mvGeomSeries_mul hM]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun n _ ↦ by rw [Matrix.trace, map_sum]; rfl

/-- **Formal trace-log identity for the multi-well normalized quantization function**
(`eq:traceLog`): in `MvPowerSeries (Fin (N - 1)) A` with $x_e = \sqrt{B_e}$ ($B_e = x_e^2$),
$\log \mathcal{Z}_N(u, x^2) = -\sum_{k \ge 1} \frac{1}{k} \mathrm{Tr}(\mathbb{T}^k)$. -/
theorem formalLog_normalizedQuantFunc_eq_negTraceLogSeries {N : ℕ} {A : Type*}
    [CommRing A] [Algebra ℚ A] {imag : A} (himag : imag ^ 2 = -1)
    {u r : Fin N → A} (hcut : ∀ v, (r v) ^ 2 + (u v) ^ 2 = u v) :
    MvPowerSeries.formalLog (normalizedQuantFunc (fun v ↦ MvPowerSeries.C (u v))
        (fun e : Fin (N - 1) ↦ (MvPowerSeries.X e : MvPowerSeries (Fin (N - 1)) A) ^ 2)) =
      negTraceLogSeries (transferMatrix (MvPowerSeries.C imag) (fun v ↦ MvPowerSeries.C (u v))
        (fun v ↦ MvPowerSeries.C (r v))
        (MvPowerSeries.X : Fin (N - 1) → MvPowerSeries (Fin (N - 1)) A)) := by
  have himagC : (MvPowerSeries.C (σ := Fin (N - 1)) imag) ^ 2 = -1 := by
    rw [← map_pow, himag, map_neg, map_one]
  have hcutC : ∀ v : Fin N, (MvPowerSeries.C (σ := Fin (N - 1)) (r v)) ^ 2 +
      (MvPowerSeries.C (σ := Fin (N - 1)) (u v)) ^ 2 = MvPowerSeries.C (u v) :=
    fun v ↦ by rw [← map_pow, ← map_pow, ← map_add, hcut v]
  rw [← det_one_sub_transferMatrix himagC hcutC]
  refine formalLog_det_one_sub fun d d' ↦ ?_; rw [transferMatrix_apply]; split_ifs <;> simp

end TraceLog

end Papers.arxiv_2610_20006
