module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Berti, Francesco Ghisoni,
   "Efficient Complex-Valued State Preparation on Bucket Brigade QRAM", arXiv:2604.25644v1,
   https://arxiv.org/abs/2604.25644v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25644.Trees
public import Mathlib.Logic.Equiv.Fin.Rotate

import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circular Shift, Routing-Marker Invariant, Magnitude Preparation, and Real Signed Data

This module formalizes Section 4.3 (`def:circular_shift`, `lem:routing_marker`,
`thm:magnitude_prep`, `cor:real_signed`, and Algorithm `alg:magnitude`) of *Efficient
Complex-Valued State Preparation on Bucket Brigade QRAM* (`arXiv:2604.25644v1`) by Alessandro Berti
and Francesco Ghisoni.

## Main definitions

* `Papers.arxiv_2604_25644.packRegs`, `Papers.arxiv_2604_25644.regEquiv`: packing of the
  four QPU registers `(w_θ^t, w_aux^s, v^1, a^k)` into `t + s + 1 + k` qubits (`s = 0` for
  magnitude-only, `s = 1` for real signed, `s = t` for complex).
* `Papers.arxiv_2604_25644.leftCircularShiftGate`: unitary left circular shift
  `Shift |b⟩_v |a_{k-1}⋯a_0⟩_a = |a_{k-1}⟩_v |a_{k-2}⋯a_0 b⟩_a` (`def:circular_shift`).
* `Papers.arxiv_2604_25644.magnitudeIterCircuit`,
  `Papers.arxiv_2604_25644.magnitudeLoopCircuit`: concrete BBQRAM + controlled-`R_y` cascade +
  uncompute + shift circuit (zero reversible arithmetic).
* `Papers.arxiv_2604_25644.exactCtrlRyUnitary`,
  `Papers.arxiv_2604_25644.exactMagnitudeIterUnitary`: exact continuous-angle magnitude step
  unitary coinciding with `magnitudeIterCircuit` on grid-exact angle tables.
* `Papers.arxiv_2604_25644.realSignStepCircuit`,
  `Papers.arxiv_2604_25644.realSignedPrepCircuit`: Step 3 controlled-`Z` sign encoding and full
  Algorithm `alg:magnitude` circuit for real signed matrices.

## Main results

* `Papers.arxiv_2604_25644.leftCircularShiftGate_eval_ket`: exact action of
  `def:circular_shift`.
* `Papers.arxiv_2604_25644.routing_marker_invariant_exact`,
  `Papers.arxiv_2604_25644.routing_marker_invariant_circuit`: Lemma `lem:routing_marker`
  (routing-marker invariant for `1 ≤ h < k` and `h = k`).
* `Papers.arxiv_2604_25644.magnitude_preparation_exact`,
  `Papers.arxiv_2604_25644.magnitude_preparation_circuit_exact_grid`: Theorem
  `thm:magnitude_prep` (magnitude preparation without `U_{2CR}` on `k + t + 1` QPU qubits).
* `Papers.arxiv_2604_25644.real_signed_preparation_exact`,
  `Papers.arxiv_2604_25644.real_signed_preparation_circuit_exact_grid`: Corollary
  `cor:real_signed` (signed real amplitude encoding on `k + t + 2` QPU qubits with `2k + 2`
  BBQRAM queries and cell width `t + 1`).
-/

public section

namespace Papers.arxiv_2604_25644

open Cslib Cslib.Quantum Matrix Finset BigOperators

/-! ### Four-register QPU layout `(w_θ^t, w_aux^s, v^1, a^k)` -/

/-- Pack register bit strings `(w_θ : BitString t, w_aux : BitString s, v : Bool, a : BitString k)`
into a single `(t + s + 1 + k)`-qubit basis string. -/
def packRegs {t s k : ℕ} (wθ : BitString t) (wAux : BitString s) (v : Bool) (a : BitString k) :
    BitString (t + s + 1 + k) := fun i ↦
  if h1 : i.val < t then wθ ⟨i.val, h1⟩
  else if h2 : i.val < t + s then wAux ⟨i.val - t, by omega⟩
  else if _h3 : i.val = t + s then v
  else a ⟨i.val - (t + s + 1), by omega⟩

/-- Wire embedding of the `t`-qubit angle work register `w_θ`. -/
def wThetaEmb (t s k : ℕ) : Fin t ↪ Fin (t + s + 1 + k) :=
  ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Wire embedding of the `s`-qubit auxiliary work register `w_aux` (`w_s` or `w_φ`). -/
def wAuxEmb (t s k : ℕ) : Fin s ↪ Fin (t + s + 1 + k) :=
  ⟨fun j ↦ ⟨t + j.val, by omega⟩, fun a b h ↦ Fin.ext (by
    have hv : t + a.val = t + b.val := congrArg Fin.val h
    omega)⟩

/-- Wire index of the single target/marker qubit `v`. -/
def vWire (t s k : ℕ) : Fin (t + s + 1 + k) :=
  ⟨t + s, by omega⟩

/-- Wire embedding of the `k`-qubit address register `a` (bit `0` LSB, bit `k - 1` MSB). -/
def addrEmb (t s k : ℕ) : Fin k ↪ Fin (t + s + 1 + k) :=
  ⟨fun j ↦ ⟨t + s + 1 + j.val, by omega⟩, fun a b h ↦ Fin.ext (by
    have hv : t + s + 1 + a.val = t + s + 1 + b.val := congrArg Fin.val h
    omega)⟩

@[simp] private theorem val_wThetaEmb (t s k : ℕ) (j : Fin t) :
    (wThetaEmb t s k j).val = j.val := rfl

@[simp] private theorem val_wAuxEmb (t s k : ℕ) (j : Fin s) :
    (wAuxEmb t s k j).val = t + j.val := rfl

@[simp] private theorem val_vWire (t s k : ℕ) :
    (vWire t s k).val = t + s := rfl

@[simp] private theorem val_addrEmb (t s k : ℕ) (j : Fin k) :
    (addrEmb t s k j).val = t + s + 1 + j.val := rfl

/-- Combined query-and-data wire embedding `Fin (k + (t + s)) ↪ Fin (t + s + 1 + k)`:
first `k` wires select address register `a`, next `t` select `w_θ`, last `s` select `w_aux`. -/
def queryWireEmb (t s k : ℕ) : Fin (k + (t + s)) ↪ Fin (t + s + 1 + k) :=
  ⟨fun i ↦
      if h1 : i.val < k then addrEmb t s k ⟨i.val, h1⟩
      else if h2 : i.val < k + t then wThetaEmb t s k ⟨i.val - k, by omega⟩
      else wAuxEmb t s k ⟨i.val - (k + t), by omega⟩,
    by
      intro a b hab
      dsimp only at hab
      ext
      split_ifs at hab <;>
        have hv := congrArg Fin.val hab <;>
        simp only [val_addrEmb, val_wThetaEmb, val_wAuxEmb] at hv <;>
        omega⟩

/-- Wire embedding `Fin (k + 1) ↪ Fin (t + s + 1 + k)` placing `v` at index `0` and
`a_0, …, a_{k-1}` at indices `1, …, k`. -/
def vaWireEmb (t s k : ℕ) : Fin (k + 1) ↪ Fin (t + s + 1 + k) :=
  ⟨fun i ↦ if h : i.val = 0 then vWire t s k else addrEmb t s k ⟨i.val - 1, by omega⟩,
    by
      intro a b hab
      dsimp only at hab
      ext
      split_ifs at hab <;>
        have hv := congrArg Fin.val hab <;>
        simp only [val_vWire, val_addrEmb] at hv <;>
        omega⟩

private theorem queryWireEmb_apply (t s k : ℕ) (i : Fin (k + (t + s))) :
    queryWireEmb t s k i =
      if h1 : i.val < k then addrEmb t s k ⟨i.val, h1⟩
      else if h2 : i.val < k + t then wThetaEmb t s k ⟨i.val - k, by omega⟩
      else wAuxEmb t s k ⟨i.val - (k + t), by omega⟩ := rfl

private theorem vaWireEmb_apply (t s k : ℕ) (i : Fin (k + 1)) :
    vaWireEmb t s k i =
      if h : i.val = 0 then vWire t s k else addrEmb t s k ⟨i.val - 1, by omega⟩ := rfl

/-- Equivalence between `BitString (t + s + 1 + k)` and the four-register tuple
`(w_θ, w_aux, v, a)`. -/
def regEquiv (t s k : ℕ) :
    BitString (t + s + 1 + k) ≃ BitString t × BitString s × Bool × BitString k where
  toFun x := (x ∘ wThetaEmb t s k, x ∘ wAuxEmb t s k, x (vWire t s k), x ∘ addrEmb t s k)
  invFun p := packRegs p.1 p.2.1 p.2.2.1 p.2.2.2
  left_inv x := by
    funext i
    dsimp only
    unfold packRegs
    split_ifs with h1 h2 h3
    · rfl
    · change x (wAuxEmb t s k ⟨i.val - t, _⟩) = x i
      congr 1; ext; simp only [val_wAuxEmb]; omega
    · congr 1; ext; simp only [val_vWire]; exact h3.symm
    · change x (addrEmb t s k ⟨i.val - (t + s + 1), _⟩) = x i
      congr 1; ext; simp only [val_addrEmb]; omega
  right_inv p := by
    rcases p with ⟨wθ, wAux, v, a⟩
    refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_)
      (Prod.ext ?_ (funext fun j ↦ ?_)))
    · change packRegs wθ wAux v a (wThetaEmb t s k j) = wθ j
      unfold packRegs
      rw [dite_eq_left (by simp [j.isLt])]
      exact congrArg wθ (Fin.ext rfl)
    · change packRegs wθ wAux v a (wAuxEmb t s k j) = wAux j
      unfold packRegs
      rw [dite_eq_right (by simp), dite_eq_left (by simp [j.isLt])]
      congr 1; ext; simp
    · change packRegs wθ wAux v a (vWire t s k) = v
      unfold packRegs
      rw [dite_eq_right (by simp), dite_eq_right (by simp), dite_eq_left (by simp)]
    · change packRegs wθ wAux v a (addrEmb t s k j) = a j
      unfold packRegs
      rw [dite_eq_right (by simp; omega), dite_eq_right (by simp; omega),
        dite_eq_right (by simp; omega)]
      congr 1; ext; simp

/-- The inverse of `regEquiv` packs a four-register tuple via `packRegs`. -/
@[simp]
theorem regEquiv_symm_apply (t s k : ℕ) (p : BitString t × BitString s × Bool × BitString k) :
    (regEquiv t s k).symm p = packRegs p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold regEquiv; rfl

/-- Every angle work wire is distinct from `v`. -/
theorem wThetaEmb_ne_vWire (t s k : ℕ) (j : Fin t) : wThetaEmb t s k j ≠ vWire t s k := by
  intro h
  have hv : j.val = t + s := congrArg Fin.val h
  omega

/-- Every auxiliary work wire is distinct from `v`. -/
theorem wAuxEmb_ne_vWire (t s k : ℕ) (j : Fin s) : wAuxEmb t s k j ≠ vWire t s k := by
  intro h
  have hv : t + j.val = t + s := congrArg Fin.val h
  omega

/-- Reading the `w_θ` register from `packRegs` recovers `wθ`. -/
@[simp]
theorem packRegs_comp_wThetaEmb {t s k : ℕ} (wθ : BitString t) (wAux : BitString s) (v : Bool)
    (a : BitString k) :
    packRegs wθ wAux v a ∘ wThetaEmb t s k = wθ :=
  congrArg Prod.fst ((regEquiv t s k).apply_symm_apply (wθ, wAux, v, a))

/-- Reading the `w_aux` register from `packRegs` recovers `wAux`. -/
@[simp]
theorem packRegs_comp_wAuxEmb {t s k : ℕ} (wθ : BitString t) (wAux : BitString s) (v : Bool)
    (a : BitString k) :
    packRegs wθ wAux v a ∘ wAuxEmb t s k = wAux :=
  congrArg (fun p ↦ p.2.1) ((regEquiv t s k).apply_symm_apply (wθ, wAux, v, a))

/-- Reading the target qubit `v` from `packRegs` recovers `v`. -/
@[simp]
theorem packRegs_vWire {t s k : ℕ} (wθ : BitString t) (wAux : BitString s) (v : Bool)
    (a : BitString k) :
    packRegs wθ wAux v a (vWire t s k) = v :=
  congrArg (fun p ↦ p.2.2.1) ((regEquiv t s k).apply_symm_apply (wθ, wAux, v, a))

/-- Reading the address register `a` from `packRegs` recovers `a`. -/
@[simp]
theorem packRegs_comp_addrEmb {t s k : ℕ} (wθ : BitString t) (wAux : BitString s) (v : Bool)
    (a : BitString k) :
    packRegs wθ wAux v a ∘ addrEmb t s k = a :=
  congrArg (fun p ↦ p.2.2.2) ((regEquiv t s k).apply_symm_apply (wθ, wAux, v, a))

/-- Updating wire `v` in `packRegs` replaces only the `v` bit. -/
@[simp]
theorem update_packRegs_vWire {t s k : ℕ} (wθ : BitString t) (wAux : BitString s) (v v' : Bool)
    (a : BitString k) :
    Function.update (packRegs wθ wAux v a) (vWire t s k) v' = packRegs wθ wAux v' a := by
  apply (regEquiv t s k).injective
  simp only [regEquiv, Equiv.coe_fn_mk, packRegs_comp_wThetaEmb, packRegs_comp_wAuxEmb,
    packRegs_vWire, packRegs_comp_addrEmb]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext j
    simp only [Function.comp_apply, Function.update_of_ne (wThetaEmb_ne_vWire t s k j)]
    simpa [Function.comp_apply] using congrFun (packRegs_comp_wThetaEmb wθ wAux v a) j
  · funext j
    simp only [Function.comp_apply, Function.update_of_ne (wAuxEmb_ne_vWire t s k j)]
    simpa [Function.comp_apply] using congrFun (packRegs_comp_wAuxEmb wθ wAux v a) j
  · exact Function.update_self _ _ _
  · funext j
    have hne : addrEmb t s k j ≠ vWire t s k := by
      intro h; have hv : t + s + 1 + j.val = t + s := congrArg Fin.val h; omega
    simp only [Function.comp_apply, Function.update_of_ne hne]
    simpa [Function.comp_apply] using congrFun (packRegs_comp_addrEmb wθ wAux v a) j

/-- Tensor-product embedding of a clean work/marker state `|0⟩_{w_θ} |0⟩_{w_aux} |v⟩_v |ψ⟩_a` into
`Qubits (t + s + 1 + k)`. -/
noncomputable def embedCleanAddr {t s k : ℕ} (v : Bool) (ψ : Qubits k) : Qubits (t + s + 1 + k) :=
  ∑ z : Fin (2 ^ k),
    ψ.ofLp ((BitString.equivFin k).symm z) •
      ket (packRegs (0 : BitString t) (0 : BitString s) v ((BitString.equivFin k).symm z))

/-- Expanding `embedCleanAddr v ψ` as a sum over computational basis indices `z : Fin (2^k)`. -/
theorem sum_smul_ket_packRegs_eq_embedCleanAddr {t s k : ℕ} (v : Bool) (ψ : Qubits k)
    (c : Fin (2 ^ k) → ℂ) (hc : ∀ z, c z = ψ.ofLp ((BitString.equivFin k).symm z)) :
    ∑ z : Fin (2 ^ k), c z •
      ket (packRegs (0 : BitString t) (0 : BitString s) v ((BitString.equivFin k).symm z)) =
    embedCleanAddr (t := t) (s := s) v ψ := by
  unfold embedCleanAddr
  exact Finset.sum_congr rfl fun z _ ↦ by rw [hc z]

/-- `embedCleanAddr` is an isometry preserving Euclidean distance. -/
theorem norm_embedCleanAddr_sub {t s k : ℕ} (v : Bool) (ψ φ : Qubits k) :
    ‖embedCleanAddr (t := t) (s := s) v ψ - embedCleanAddr (t := t) (s := s) v φ‖ = ‖ψ - φ‖ := by
  have hsq :
      ‖embedCleanAddr (t := t) (s := s) v ψ - embedCleanAddr (t := t) (s := s) v φ‖ ^ 2 =
        ‖ψ - φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hdiff : ∀ y : BitString (t + s + 1 + k),
        (embedCleanAddr (t := t) (s := s) v ψ - embedCleanAddr (t := t) (s := s) v φ).ofLp y =
          if y ∘ wThetaEmb t s k = 0 ∧ y ∘ wAuxEmb t s k = 0 ∧ y (vWire t s k) = v then
            (ψ - φ).ofLp (y ∘ addrEmb t s k)
          else 0 := by
      intro y
      simp only [embedCleanAddr, PiLp.sub_apply]
      have hsum : ∀ χ : Qubits k,
          (∑ z : Fin (2 ^ k), χ.ofLp ((BitString.equivFin k).symm z) •
            ket (packRegs (0 : BitString t) (0 : BitString s) v
              ((BitString.equivFin k).symm z))).ofLp y =
          if y ∘ wThetaEmb t s k = 0 ∧ y ∘ wAuxEmb t s k = 0 ∧ y (vWire t s k) = v then
            χ.ofLp (y ∘ addrEmb t s k)
          else 0 := by
        intro χ
        have hs : (∑ z : Fin (2 ^ k), χ.ofLp ((BitString.equivFin k).symm z) •
            ket (packRegs (0 : BitString t) (0 : BitString s) v
              ((BitString.equivFin k).symm z))).ofLp y =
            ∑ z : Fin (2 ^ k), χ.ofLp ((BitString.equivFin k).symm z) *
              (if y = packRegs (0 : BitString t) (0 : BitString s) v
                ((BitString.equivFin k).symm z) then 1 else 0) := by
          simp [ket_apply]
        rw [hs]
        by_cases hclean : y ∘ wThetaEmb t s k = 0 ∧ y ∘ wAuxEmb t s k = 0 ∧ y (vWire t s k) = v
        · rw [ite_eq_left hclean]
          have hy : y = packRegs (0 : BitString t) (0 : BitString s) v (y ∘ addrEmb t s k) := by
            apply (regEquiv t s k).injective
            simp only [regEquiv, Equiv.coe_fn_mk, packRegs_comp_wThetaEmb, packRegs_comp_wAuxEmb,
              packRegs_vWire, packRegs_comp_addrEmb, hclean.1, hclean.2.1, hclean.2.2]
          have heq : ∀ z : Fin (2 ^ k),
              (y = packRegs (0 : BitString t) (0 : BitString s) v
                ((BitString.equivFin k).symm z)) ↔
              BitString.equivFin k (y ∘ addrEmb t s k) = z := by
            intro z
            constructor
            · intro h
              have ha := congrArg (fun u ↦ u ∘ addrEmb t s k) h
              rw [packRegs_comp_addrEmb] at ha
              exact (Equiv.eq_symm_apply (BitString.equivFin k)).mp ha
            · intro h
              rw [hy, ← (Equiv.eq_symm_apply (BitString.equivFin k)).mpr h]
          trans ∑ z : Fin (2 ^ k),
              χ.ofLp ((BitString.equivFin k).symm z) *
                (if BitString.equivFin k (y ∘ addrEmb t s k) = z then 1 else 0)
          · refine Finset.sum_congr rfl fun z _ ↦ by rw [if_congr (heq z) rfl rfl]
          · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
              Equiv.symm_apply_apply]
        · rw [ite_eq_right hclean]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          have hne : y ≠ packRegs (0 : BitString t) (0 : BitString s) v
              ((BitString.equivFin k).symm z) := by
            intro h
            apply hclean
            rw [h]
            exact ⟨packRegs_comp_wThetaEmb _ _ _ _, packRegs_comp_wAuxEmb _ _ _ _,
              packRegs_vWire _ _ _ _⟩
          simp [hne]
      rw [hsum ψ, hsum φ]
      split_ifs <;> simp
    simp only [hdiff]
    rw [← (regEquiv t s k).symm.sum_comp]
    have hsymm : ∀ p : BitString t × BitString s × Bool × BitString k,
        (regEquiv t s k).symm p = packRegs p.1 p.2.1 p.2.2.1 p.2.2.2 := fun _ ↦ rfl
    simp only [hsymm]
    have hclean_iff : ∀ p : BitString t × BitString s × Bool × BitString k,
        (packRegs p.1 p.2.1 p.2.2.1 p.2.2.2 ∘ wThetaEmb t s k = 0 ∧
          packRegs p.1 p.2.1 p.2.2.1 p.2.2.2 ∘ wAuxEmb t s k = 0 ∧
          packRegs p.1 p.2.1 p.2.2.1 p.2.2.2 (vWire t s k) = v) ↔
        (p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2.1 = v) := by
      intro p
      simp [packRegs_comp_wThetaEmb, packRegs_comp_wAuxEmb, packRegs_vWire]
    trans ∑ p : BitString t × BitString s × Bool × BitString k,
        if p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2.1 = v then ‖(ψ - φ).ofLp p.2.2.2‖ ^ 2 else 0
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [if_congr (hclean_iff p) rfl rfl]
      split_ifs
      · rw [packRegs_comp_addrEmb]
      · simp
    · simp only [Fintype.sum_prod_type, ite_and]
      simp [Finset.sum_ite_eq']
  nlinarith [norm_nonneg (embedCleanAddr (t := t) (s := s) v ψ - embedCleanAddr v φ),
    norm_nonneg (ψ - φ)]

/-- Action of a BBQRAM query on `packRegs` basis states: XORs `fstBits (Q.cell z)` into `w_θ`
and `sndBits (Q.cell z)` into `w_aux`, leaving `v` and `a` unchanged. -/
theorem bbqramQuery_packRegs_eval_ket {t s k : ℕ} (Q : BBQRAM k (t + s))
    (wθ : BitString t) (wAux : BitString s) (v : Bool) (z : Fin (2 ^ k)) :
    (bbqramQuery Q (queryWireEmb t s k)).eval
        (ket (packRegs wθ wAux v ((BitString.equivFin k).symm z))) =
      ket (packRegs (wθ + BitString.fstBits (Q.cell z)) (wAux + BitString.sndBits (Q.cell z))
        v ((BitString.equivFin k).symm z)) := by
  have hpack : ∀ (uθ : BitString t) (uAux : BitString s),
      packRegs uθ uAux v ((BitString.equivFin k).symm z) =
        (queryRegisters (queryWireEmb t s k)).symm
          ((BitString.equivFin k).symm z, Fin.append uθ uAux, fun _ ↦ v) := by
    intro uθ uAux
    rw [Equiv.eq_symm_apply, queryRegisters_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      dsimp only
      have hq : queryWireEmb t s k (Fin.castAdd (t + s) i) = addrEmb t s k i := by
        rw [queryWireEmb_apply, dite_eq_left (by simp [i.isLt])]
        exact congrArg (addrEmb t s k) (Fin.ext rfl)
      rw [hq]
      simpa [Function.comp_apply] using
        congrFun (packRegs_comp_addrEmb uθ uAux v ((BitString.equivFin k).symm z)) i
    · funext i
      dsimp only
      by_cases hi : i.val < t
      · have hq : queryWireEmb t s k (Fin.natAdd k i) = wThetaEmb t s k ⟨i.val, hi⟩ := by
          rw [queryWireEmb_apply, dite_eq_right (by simp), dite_eq_left (by simp; omega)]
          congr 1; ext; simp
        rw [hq]
        have h1 := congrFun (packRegs_comp_wThetaEmb uθ uAux v ((BitString.equivFin k).symm z))
          ⟨i.val, hi⟩
        simp only [Function.comp_apply] at h1
        rw [h1]
        have heq : i = Fin.castAdd s ⟨i.val, hi⟩ := by ext; rfl
        conv_rhs => rw [heq, Fin.append_left]
      · have hq : queryWireEmb t s k (Fin.natAdd k i) = wAuxEmb t s k ⟨i.val - t, by omega⟩ := by
          rw [queryWireEmb_apply, dite_eq_right (by simp), dite_eq_right (by simp; omega)]
          congr 1; ext; simp; omega
        rw [hq]
        have h2 := congrFun (packRegs_comp_wAuxEmb uθ uAux v ((BitString.equivFin k).symm z))
          ⟨i.val - t, by omega⟩
        simp only [Function.comp_apply] at h2
        rw [h2]
        have heq : i = Fin.natAdd t ⟨i.val - t, by omega⟩ := by
          ext; change i.val = t + (i.val - t); omega
        conv_rhs => rw [heq, Fin.append_right]
    · funext ⟨j, hj⟩
      dsimp only
      have hjv : j = vWire t s k := by
        ext
        simp only [val_vWire]
        by_contra hne
        apply hj
        by_cases h1 : j.val < t
        · refine ⟨⟨k + j.val, by omega⟩, ?_⟩
          rw [queryWireEmb_apply, dite_eq_right (by omega : ¬(k + j.val < k)),
            dite_eq_left (by omega : k + j.val < k + t)]
          ext; simp
        · by_cases h2 : j.val < t + s
          · refine ⟨⟨k + j.val, by omega⟩, ?_⟩
            rw [queryWireEmb_apply, dite_eq_right (by omega : ¬(k + j.val < k)),
              dite_eq_right (by omega : ¬(k + j.val < k + t))]
            ext; simp; omega
          · refine ⟨⟨j.val - (t + s + 1), by omega⟩, ?_⟩
            rw [queryWireEmb_apply, dite_eq_left (by omega : j.val - (t + s + 1) < k)]
            ext; simp; omega
      subst hjv
      exact packRegs_vWire uθ uAux v _
  rw [hpack wθ wAux, bbqramQuery_eval_ket, hpack]
  congr 2
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  dsimp only
  rw [Pi.add_apply]
  conv_lhs => rw [← BitString.append_fstBits_sndBits (Q.cell z)]
  by_cases hi : i.val < t
  · have heq : i = Fin.castAdd s ⟨i.val, hi⟩ := by ext; rfl
    rw [heq, Fin.append_left, Fin.append_left, Fin.append_left, Pi.add_apply]
  · have heq : i = Fin.natAdd t ⟨i.val - t, by omega⟩ := by
      ext; change i.val = t + (i.val - t); omega
    rw [heq, Fin.append_right, Fin.append_right, Fin.append_right, Pi.add_apply]

/-! ### Left circular shift (`def:circular_shift`) -/

/-- Left shift of address register `a = a_{k-1}⋯a_0` inserting `b` at bit `0` (LSB):
produces `a_{k-2}⋯a_0 b`. -/
def shiftLeftAddr {k : ℕ} (b : Bool) (a : BitString k) : BitString k := fun j ↦
  if h : j.val = 0 then b else a ⟨j.val - 1, by omega⟩

/-- Left circular shift gate on `(v, a)` (`def:circular_shift`):
`Shift |b⟩_v |a_{k-1}⋯a_0⟩_a = |a_{k-1}⟩_v |a_{k-2}⋯a_0 b⟩_a`, realized as a classical wire
permutation in `Cslib.Quantum.PlacedGate`. -/
noncomputable def leftCircularShiftGate (t s k : ℕ) : PlacedGate (t + s + 1 + k) :=
  PlacedGate.mk (k + 1)
    (Gate.ofPerm (Equiv.arrowCongr (finRotate (k + 1)) (Equiv.refl Bool)))
    (vaWireEmb t s k)

private theorem finRotate_succ_val_lt {k m : ℕ} (hm : m < k) :
    finRotate (k + 1) ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ :=
  finRotate_of_lt hm

/-- Exact action of `leftCircularShiftGate` (`def:circular_shift`) for `1 ≤ k`. -/
theorem leftCircularShiftGate_eval_ket {t s k : ℕ} (hk : 1 ≤ k)
    (wθ : BitString t) (wAux : BitString s) (v : Bool) (a : BitString k) :
    (leftCircularShiftGate t s k).eval (ket (packRegs wθ wAux v a)) =
      ket (packRegs wθ wAux (a ⟨k - 1, by omega⟩) (shiftLeftAddr v a)) := by
  unfold leftCircularShiftGate
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  apply (splitEquiv (vaWireEmb t s k)).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · funext i
    simp only [splitEquiv_apply_fst, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Function.comp_apply]
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      have hrot : (finRotate (k + 1)).symm 0 = Fin.last k := by
        apply (finRotate (k + 1)).injective
        rw [Equiv.apply_symm_apply, finRotate_last]
      rw [hrot]
      have hva0 : vaWireEmb t s k 0 = vWire t s k := by simp [vaWireEmb]
      have hvalast : vaWireEmb t s k (Fin.last k) = addrEmb t s k ⟨k - 1, by omega⟩ := by
        rw [vaWireEmb_apply, dite_eq_right (by simp; omega)]
        exact congrArg (addrEmb t s k) (Fin.ext (by simp))
      rw [hvalast, hva0, packRegs_vWire]
      simpa [Function.comp_apply] using
        congrFun (packRegs_comp_addrEmb wθ wAux v a) ⟨k - 1, by omega⟩
    · have hrot : (finRotate (k + 1)).symm i = ⟨i.val - 1, by omega⟩ := by
        apply (finRotate (k + 1)).injective
        rw [Equiv.apply_symm_apply, finRotate_succ_val_lt (by omega : i.val - 1 < k)]
        ext; change i.val = i.val - 1 + 1; omega
      rw [hrot]
      have hvai : vaWireEmb t s k i = addrEmb t s k ⟨i.val - 1, by omega⟩ := by
        rw [vaWireEmb_apply, dite_eq_right hi]
      rw [hvai]
      have haddr := congrFun (packRegs_comp_addrEmb wθ wAux (a ⟨k - 1, by omega⟩)
        (shiftLeftAddr v a)) ⟨i.val - 1, by omega⟩
      simp only [Function.comp_apply] at haddr
      rw [haddr, shiftLeftAddr]
      by_cases hi1 : i.val = 1
      · have hzero : (⟨i.val - 1, by omega⟩ : Fin (k + 1)) = 0 := by
          ext; change i.val - 1 = 0; omega
        have hva0 : vaWireEmb t s k 0 = vWire t s k := by simp [vaWireEmb]
        rw [hzero, hva0, packRegs_vWire, dite_eq_left (by change i.val - 1 = 0; omega)]
      · have hne1 : ¬(i.val - 1 = 0) := by omega
        have hprev : vaWireEmb t s k ⟨i.val - 1, by omega⟩ =
            addrEmb t s k ⟨i.val - 2, by omega⟩ := by
          rw [vaWireEmb_apply, dite_eq_right hne1]
          exact congrArg (addrEmb t s k) (Fin.ext (by change i.val - 1 - 1 = i.val - 2; omega))
        rw [hprev, dite_eq_right (by change ¬(i.val - 1 = 0); omega)]
        have haddr' := congrFun (packRegs_comp_addrEmb wθ wAux v a) ⟨i.val - 2, by omega⟩
        simp only [Function.comp_apply] at haddr'
        rw [haddr']
        exact congrArg a (Fin.ext (by change i.val - 2 = i.val - 1 - 1; omega))
  · funext ⟨j, hj⟩
    simp only [splitEquiv_apply_snd]
    have hjlt : j.val < t + s := by
      by_contra hge
      push Not at hge
      apply hj
      by_cases heq : j.val = t + s
      · refine ⟨0, ?_⟩; ext; simp [vaWireEmb, vWire, heq]
      · refine ⟨⟨j.val - (t + s), by omega⟩, ?_⟩
        rw [vaWireEmb_apply, dite_eq_right (by omega : ¬(j.val - (t + s) = 0))]
        ext; change t + s + 1 + (j.val - (t + s) - 1) = j.val; omega
    by_cases h1 : j.val < t
    · have hjw : j = wThetaEmb t s k ⟨j.val, h1⟩ := by ext; rfl
      rw [hjw]
      have hA := congrFun (packRegs_comp_wThetaEmb wθ wAux v a) ⟨j.val, h1⟩
      have hB := congrFun (packRegs_comp_wThetaEmb wθ wAux (a ⟨k - 1, by omega⟩)
        (shiftLeftAddr v a)) ⟨j.val, h1⟩
      simp only [Function.comp_apply] at hA hB
      rw [hA, hB]
    · have hjw : j = wAuxEmb t s k ⟨j.val - t, by omega⟩ := by
        ext; change j.val = t + (j.val - t); omega
      rw [hjw]
      have hA := congrFun (packRegs_comp_wAuxEmb wθ wAux v a) ⟨j.val - t, by omega⟩
      have hB := congrFun (packRegs_comp_wAuxEmb wθ wAux (a ⟨k - 1, by omega⟩)
        (shiftLeftAddr v a)) ⟨j.val - t, by omega⟩
      simp only [Function.comp_apply] at hA hB
      rw [hA, hB]

/-- Arithmetic of `shiftLeftAddr`:
`equivFin k (shiftLeftAddr b a) = b + 2 * (equivFin k a - a_{k-1} * 2^{k-1})`. -/
private theorem val_equivFin_shiftLeftAddr {k : ℕ} (hk : 1 ≤ k) (b : Bool) (a : BitString k) :
    (BitString.equivFin k (shiftLeftAddr b a) : ℕ) =
      b.toNat + 2 * ((BitString.equivFin k a : ℕ) - (a ⟨k - 1, by omega⟩).toNat * 2 ^ (k - 1)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h1 : (BitString.equivFin (k' + 1) (shiftLeftAddr b a) : ℕ) =
      b.toNat + 2 * (BitString.equivFin k' (Fin.init a) : ℕ) := by
    have hcons : shiftLeftAddr b a = Fin.cons b (Fin.init a) := by
      funext j
      cases j using Fin.cases with
      | zero => simp [shiftLeftAddr]
      | succ i =>
        simp only [shiftLeftAddr, Fin.cons_succ, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
          Fin.init]
        rfl
    rw [hcons, BitString.val_equivFin_cons]
  have h2 := BitString.val_equivFin_succ a
  have hlast : a (Fin.last k') = a ⟨k' + 1 - 1, by omega⟩ := rfl
  rw [hlast] at h2
  have hsub : (BitString.equivFin (k' + 1) a : ℕ) - (a ⟨k' + 1 - 1, by omega⟩).toNat * 2 ^ k' =
      (BitString.equivFin k' (Fin.init a) : ℕ) := by omega
  have hsub' : (BitString.equivFin (k' + 1) a : ℕ) -
      (a ⟨k' + 1 - 1, by omega⟩).toNat * 2 ^ (k' + 1 - 1) =
      (BitString.equivFin k' (Fin.init a) : ℕ) := by simpa using hsub
  rw [hsub']
  exact h1

/-- MSB and shifted integer value at intermediate levels (`h + 1 < k`, `p < 2^h`):
the MSB of `2^h + p` is `false`, and left-shifting with bit `b` yields `2^{h+1} + (2p + b)`. -/
theorem shiftLeft_intermediate {k h p : ℕ} (hh : h + 1 < k) (hp : p < 2 ^ h) (b : Bool) :
    let z : Fin (2 ^ k) := ⟨2 ^ h + p, lt_of_lt_of_le (by rw [pow_succ]; omega)
      (Nat.pow_le_pow_right (by norm_num) (by omega : h + 1 ≤ k))⟩
    let a := (BitString.equivFin k).symm z
    a ⟨k - 1, by omega⟩ = false ∧
    BitString.equivFin k (shiftLeftAddr b a) =
      ⟨2 ^ (h + 1) + (2 * p + b.toNat), by
        have hb : b.toNat ≤ 1 := by cases b <;> simp
        have h1 : 2 ^ (h + 1) + (2 * p + b.toNat) < 2 ^ (h + 2) := by
          rw [pow_succ (2 : ℕ) (h + 1), pow_succ (2 : ℕ) h]; omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))⟩ := by
  intro z a
  have hlt : z.val < 2 ^ (k - 1) := by
    have h1 : z.val < 2 ^ (h + 1) := by dsimp [z]; rw [pow_succ]; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hmsb : a ⟨k - 1, by omega⟩ = false := by
    dsimp [a]
    rw [BitString.equivFin_symm_apply]
    exact Nat.testBit_eq_false_of_lt hlt
  refine ⟨hmsb, ?_⟩
  ext
  rw [val_equivFin_shiftLeftAddr (by omega) b a, hmsb]
  simp only [a, Equiv.apply_symm_apply, Bool.toNat_false, zero_mul, Nat.sub_zero]
  dsimp [z]
  rw [pow_succ]
  omega

/-- MSB and shifted integer value at the final level (`h = k - 1`, `p < 2^{k-1}`):
the MSB of `2^{k-1} + p` is `true`, and left-shifting with bit `b` yields `2p + b`. -/
theorem shiftLeft_final {k p : ℕ} (hk : 1 ≤ k) (hp : p < 2 ^ (k - 1)) (b : Bool) :
    let z : Fin (2 ^ k) := ⟨2 ^ (k - 1) + p, by
      have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      omega⟩
    let a := (BitString.equivFin k).symm z
    a ⟨k - 1, by omega⟩ = true ∧
    BitString.equivFin k (shiftLeftAddr b a) =
      ⟨2 * p + b.toNat, by
        have hb : b.toNat ≤ 1 := by cases b <;> simp
        have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        omega⟩ := by
  intro z a
  have hmsb : a ⟨k - 1, by omega⟩ = true := by
    dsimp [a]
    rw [BitString.equivFin_symm_apply]
    have hdiv : z.val / 2 ^ (k - 1) = 1 := by
      dsimp [z]
      rw [show 2 ^ (k - 1) + p = p + 2 ^ (k - 1) * 1 by omega,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hp, zero_add]
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    rfl
  refine ⟨hmsb, ?_⟩
  ext
  rw [val_equivFin_shiftLeftAddr hk b a, hmsb]
  simp only [a, Equiv.apply_symm_apply, Bool.toNat_true, one_mul]
  dsimp [z]
  omega

/-! ### Magnitude-preparation iteration (concrete circuit and exact continuous-angle unitary) -/

/-- One magnitude-preparation iteration circuit (Algorithm `alg:magnitude` Step 2 / Algorithm
`alg:complex` Step 1): BBQRAM retrieval, `t`-gate controlled-`R_y` cascade, reverse BBQRAM
uncomputation, and left circular shift. Contains zero reversible arithmetic gates. -/
noncomputable def magnitudeIterCircuit {t s k : ℕ} (Q : BBQRAM k (t + s)) :
    Circuit (t + s + 1 + k) :=
  [bbqramQuery Q (queryWireEmb t s k)] ++
  cascadeCircuit ryGate (magnitudeIncrement t) (wThetaEmb t s k) (vWire t s k)
    (wThetaEmb_ne_vWire t s k) ++
  [bbqramQuery Q (queryWireEmb t s k), leftCircularShiftGate t s k]

/-- Gate count of a single magnitude-preparation iteration: `t + 3` (`2` BBQRAM queries, `t`
controlled `R_y` rotations, `1` left circular shift). -/
@[simp]
theorem magnitudeIterCircuit_length {t s k : ℕ} (Q : BBQRAM k (t + s)) :
    (magnitudeIterCircuit Q).length = t + 3 := by
  simp only [magnitudeIterCircuit, List.length_append, List.length_cons, List.length_nil,
    cascadeCircuit_length]
  omega

/-- Full `h`-iteration magnitude-preparation loop circuit (`List.replicate h` concatenated). -/
noncomputable def magnitudeLoopCircuit {t s k : ℕ} (Q : BBQRAM k (t + s)) :
    ℕ → Circuit (t + s + 1 + k)
  | 0 => []
  | h + 1 => magnitudeLoopCircuit Q h ++ magnitudeIterCircuit Q

/-- Matrix decomposition of `magnitudeIterCircuit`: query, controlled-`R_y` cascade, reverse query,
and left circular shift. -/
theorem magnitudeIterCircuit_matrix {t s k : ℕ} (Q : BBQRAM k (t + s)) :
    (magnitudeIterCircuit Q).matrix =
      (leftCircularShiftGate t s k).matrix *
        (bbqramQuery Q (queryWireEmb t s k)).matrix *
        (cascadeCircuit ryGate (magnitudeIncrement t) (wThetaEmb t s k) (vWire t s k)
          (wThetaEmb_ne_vWire t s k)).matrix *
        (bbqramQuery Q (queryWireEmb t s k)).matrix := by
  simp only [magnitudeIterCircuit, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
    one_mul, mul_assoc]

/-- Action of `magnitudeIterCircuit` decomposed into its four sequential stages. -/
theorem magnitudeIterCircuit_eval_eq {t s k : ℕ} (Q : BBQRAM k (t + s))
    (ψ : Qubits (t + s + 1 + k)) :
    (magnitudeIterCircuit Q).eval ψ =
      (leftCircularShiftGate t s k).eval
        ((bbqramQuery Q (queryWireEmb t s k)).eval
          ((cascadeCircuit ryGate (magnitudeIncrement t) (wThetaEmb t s k) (vWire t s k)
            (wThetaEmb_ne_vWire t s k)).eval
            ((bbqramQuery Q (queryWireEmb t s k)).eval ψ))) := by
  simp only [magnitudeIterCircuit, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]

/-- Matrix of `h` iterations of `magnitudeLoopCircuit` is the `h`-th power of one iteration. -/
theorem magnitudeLoopCircuit_matrix {t s k : ℕ} (Q : BBQRAM k (t + s)) (h : ℕ) :
    (magnitudeLoopCircuit Q h).matrix = (magnitudeIterCircuit Q).matrix ^ h := by
  induction h with
  | zero => simp [magnitudeLoopCircuit]
  | succ h ih => rw [magnitudeLoopCircuit, Circuit.matrix_append, ih, pow_succ']

/-- Evaluation of `magnitudeLoopCircuit` is the `h`-fold iterate of `magnitudeIterCircuit.eval`. -/
theorem magnitudeLoopCircuit_eval {t s k : ℕ} (Q : BBQRAM k (t + s)) (h : ℕ)
    (ψ : Qubits (t + s + 1 + k)) :
    Circuit.eval (magnitudeLoopCircuit Q h) ψ =
      ((magnitudeIterCircuit Q).eval : Qubits (t + s + 1 + k) → Qubits (t + s + 1 + k))^[h] ψ := by
  induction h with
  | zero => simp [magnitudeLoopCircuit]
  | succ h ih =>
    rw [magnitudeLoopCircuit, Circuit.eval_append, ih, Function.iterate_succ_apply']

/-- Total gate count of `h` iterations of the magnitude-preparation loop. -/
@[simp]
theorem magnitudeLoopCircuit_length {t s k : ℕ} (Q : BBQRAM k (t + s)) (h : ℕ) :
    (magnitudeLoopCircuit Q h).length = h * (t + 3) := by
  induction h with
  | zero => simp [magnitudeLoopCircuit]
  | succ h ih =>
    rw [magnitudeLoopCircuit, List.length_append, ih, magnitudeIterCircuit_length]
    ring

/-- Exact action of one `magnitudeIterCircuit` iteration on any clean basis state
`|0⟩_{w_θ} |0⟩_{w_aux} |0⟩_v |z⟩_a`: splits `v` by the stored `t`-bit angle `θ̃_z`, uncomputes
`(w_θ, w_aux)` back to `0`, and shifts `(v, a)`. -/
theorem magnitudeIterCircuit_eval_ket {t s k : ℕ} (hk : 1 ≤ k) (Q : BBQRAM k (t + s))
    (z : Fin (2 ^ k)) :
    let a := (BitString.equivFin k).symm z
    let θ := magnitudeDecode t (BitString.fstBits (Q.cell z))
    Circuit.eval (magnitudeIterCircuit Q) (ket (packRegs (0 : BitString t) (0 : BitString s)
        false a)) =
      (Real.cos (θ / 2) : ℂ) •
        ket (packRegs 0 0 (a ⟨k - 1, by omega⟩) (shiftLeftAddr false a)) +
      (Real.sin (θ / 2) : ℂ) •
        ket (packRegs 0 0 (a ⟨k - 1, by omega⟩) (shiftLeftAddr true a)) := by
  intro a θ
  simp only [magnitudeIterCircuit, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
  rw [bbqramQuery_packRegs_eval_ket, zero_add, zero_add]
  rw [cascadeCircuit_ry_eval_ket_false _ _ _ _ _ (packRegs_vWire _ _ _ _)]
  rw [packRegs_comp_wThetaEmb, update_packRegs_vWire]
  have hθ : fixedPointValue (magnitudeIncrement t) (BitString.fstBits (Q.cell z)) = θ :=
    (magnitudeDecode_eq_fixedPointValue t _).symm
  rw [hθ, map_add, map_smul, map_smul, bbqramQuery_packRegs_eval_ket, bbqramQuery_packRegs_eval_ket,
    BitString.add_self, BitString.add_self, map_add, map_smul, map_smul,
    leftCircularShiftGate_eval_ket hk, leftCircularShiftGate_eval_ket hk]

/-- Exact continuous-angle address-controlled `R_y` unitary matrix on `t + s + 1 + k` qubits:
applies `ryGate (θ (equivFin k a))` to wire `v` conditioned on the address `a`, leaving all
other wires unchanged. -/
noncomputable def exactCtrlRyMatrix {t s k : ℕ} (θ : Fin (2 ^ k) → ℝ) :
    Matrix (BitString (t + s + 1 + k)) (BitString (t + s + 1 + k)) ℂ :=
  Matrix.of fun y x ↦
    if y ∘ wThetaEmb t s k = x ∘ wThetaEmb t s k ∧
       y ∘ wAuxEmb t s k = x ∘ wAuxEmb t s k ∧
       y ∘ addrEmb t s k = x ∘ addrEmb t s k then
      (ryGate (θ (BitString.equivFin k (x ∘ addrEmb t s k))) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ y (vWire t s k)) (fun _ ↦ x (vWire t s k))
    else 0

private theorem exactCtrlRyMatrix_mul {t s k : ℕ} (θ₁ θ₂ : Fin (2 ^ k) → ℝ) :
    exactCtrlRyMatrix (t := t) (s := s) θ₁ * exactCtrlRyMatrix θ₂ =
      exactCtrlRyMatrix (fun z ↦ θ₁ z + θ₂ z) := by
  ext y x
  rw [Matrix.mul_apply, ← (regEquiv t s k).symm.sum_comp]
  have hsymm : ∀ p : BitString t × BitString s × Bool × BitString k,
      (regEquiv t s k).symm p = packRegs p.1 p.2.1 p.2.2.1 p.2.2.2 := fun _ ↦ rfl
  simp only [exactCtrlRyMatrix, Matrix.of_apply, hsymm,
    packRegs_comp_wThetaEmb, packRegs_comp_wAuxEmb, packRegs_comp_addrEmb, packRegs_vWire]
  by_cases hagree : y ∘ wThetaEmb t s k = x ∘ wThetaEmb t s k ∧
      y ∘ wAuxEmb t s k = x ∘ wAuxEmb t s k ∧ y ∘ addrEmb t s k = x ∘ addrEmb t s k
  · rw [ite_eq_left hagree]
    have hsum :
        ∑ p : BitString t × BitString s × Bool × BitString k,
          (if y ∘ wThetaEmb t s k = p.1 ∧ y ∘ wAuxEmb t s k = p.2.1 ∧
              y ∘ addrEmb t s k = p.2.2.2 then
            (ryGate (θ₁ (BitString.equivFin k p.2.2.2)) :
              Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ ↦ y (vWire t s k)) (fun _ ↦ p.2.2.1)
           else 0) *
          (if p.1 = x ∘ wThetaEmb t s k ∧ p.2.1 = x ∘ wAuxEmb t s k ∧
              p.2.2.2 = x ∘ addrEmb t s k then
            (ryGate (θ₂ (BitString.equivFin k (x ∘ addrEmb t s k))) :
              Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ ↦ p.2.2.1) (fun _ ↦ x (vWire t s k))
           else 0) =
        ∑ b : Bool,
          (ryGate (θ₁ (BitString.equivFin k (x ∘ addrEmb t s k))) :
            Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ ↦ y (vWire t s k)) (fun _ ↦ b) *
          (ryGate (θ₂ (BitString.equivFin k (x ∘ addrEmb t s k))) :
            Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ ↦ b) (fun _ ↦ x (vWire t s k)) := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (x ∘ wThetaEmb t s k)]
      · rw [Finset.sum_eq_single (x ∘ wAuxEmb t s k)]
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_eq_single (x ∘ addrEmb t s k)]
          · simp [hagree]
          · intro a _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u _ hne
          refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hne
        refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ ?_
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, ryGate_add, Submonoid.coe_mul, Matrix.mul_apply]
    let e : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun b _ ↦ b, invFun := fun g ↦ g 0, left_inv := fun _ ↦ rfl,
        right_inv := fun g ↦ by funext i; fin_cases i; rfl }
    rw [← e.sum_comp]
    rfl
  · rw [ite_eq_right hagree]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : p.1 = x ∘ wThetaEmb t s k ∧ p.2.1 = x ∘ wAuxEmb t s k ∧
        p.2.2.2 = x ∘ addrEmb t s k
    · have hne : ¬(y ∘ wThetaEmb t s k = p.1 ∧ y ∘ wAuxEmb t s k = p.2.1 ∧
          y ∘ addrEmb t s k = p.2.2.2) := by
        rintro ⟨h1, h2, h3⟩
        exact hagree ⟨h1.trans hp.1, h2.trans hp.2.1, h3.trans hp.2.2⟩
      simp [hne]
    · simp [hp]

private theorem exactCtrlRyMatrix_zero {t s k : ℕ} :
    exactCtrlRyMatrix (t := t) (s := s) (k := k) (fun _ ↦ 0) = 1 := by
  ext y x
  simp only [exactCtrlRyMatrix, Matrix.of_apply, ryGate_zero, Submonoid.coe_one, Matrix.one_apply]
  have hiff : y = x ↔ (y ∘ wThetaEmb t s k = x ∘ wThetaEmb t s k ∧
      y ∘ wAuxEmb t s k = x ∘ wAuxEmb t s k ∧
      y ∘ addrEmb t s k = x ∘ addrEmb t s k) ∧ y (vWire t s k) = x (vWire t s k) := by
    constructor
    · intro h; subst h; simp
    · rintro ⟨⟨h1, h2, h3⟩, hv⟩
      apply (regEquiv t s k).injective
      simp only [regEquiv, Equiv.coe_fn_mk, h1, h2, hv, h3]
  have h1 : (fun _ : Fin 1 ↦ y (vWire t s k)) = (fun _ : Fin 1 ↦ x (vWire t s k)) ↔
      y (vWire t s k) = x (vWire t s k) :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ by funext _; exact h⟩
  simp only [hiff, h1]
  by_cases hA : y ∘ wThetaEmb t s k = x ∘ wThetaEmb t s k ∧
      y ∘ wAuxEmb t s k = x ∘ wAuxEmb t s k ∧ y ∘ addrEmb t s k = x ∘ addrEmb t s k
  · simp [hA]
  · simp [hA]

private theorem exactCtrlRyMatrix_conjTranspose {t s k : ℕ} (θ : Fin (2 ^ k) → ℝ) :
    (exactCtrlRyMatrix (t := t) (s := s) θ)ᴴ = exactCtrlRyMatrix (fun z ↦ -θ z) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, exactCtrlRyMatrix, Matrix.of_apply]
  have hsym : (x ∘ wThetaEmb t s k = y ∘ wThetaEmb t s k ∧
      x ∘ wAuxEmb t s k = y ∘ wAuxEmb t s k ∧ x ∘ addrEmb t s k = y ∘ addrEmb t s k) ↔
      (y ∘ wThetaEmb t s k = x ∘ wThetaEmb t s k ∧
      y ∘ wAuxEmb t s k = x ∘ wAuxEmb t s k ∧ y ∘ addrEmb t s k = x ∘ addrEmb t s k) := by
    simp [eq_comm]
  rw [if_congr hsym rfl rfl]
  split_ifs with h
  · rw [h.2.2]
    simp only [ryGate_apply, neg_div, Real.cos_neg, Real.sin_neg]
    cases y (vWire t s k) <;> cases x (vWire t s k) <;>
      simp only [Complex.star_def, map_neg, Complex.conj_ofReal, Complex.ofReal_neg, neg_neg]
  · simp

/-- Exact continuous-angle address-controlled `R_y` unitary in `Matrix.unitaryGroup`. -/
noncomputable def exactCtrlRyUnitary {t s k : ℕ} (θ : Fin (2 ^ k) → ℝ) :
    unitaryGroup (BitString (t + s + 1 + k)) ℂ :=
  ⟨exactCtrlRyMatrix θ, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      exactCtrlRyMatrix_conjTranspose, exactCtrlRyMatrix_mul]
    have hzero : (fun z ↦ -θ z + θ z) = fun _ ↦ 0 := by funext z; ring
    rw [hzero, exactCtrlRyMatrix_zero]⟩

/-- Action of `exactCtrlRyUnitary θ` on any `packRegs` basis state with `v = false`. -/
theorem exactCtrlRyUnitary_eval_ket_false {t s k : ℕ} (θ : Fin (2 ^ k) → ℝ)
    (wθ : BitString t) (wAux : BitString s) (z : Fin (2 ^ k)) :
    unitaryEquiv (exactCtrlRyUnitary (t := t) (s := s) θ)
        (ket (packRegs wθ wAux false ((BitString.equivFin k).symm z))) =
      (Real.cos (θ z / 2) : ℂ) •
        ket (packRegs wθ wAux false ((BitString.equivFin k).symm z)) +
      (Real.sin (θ z / 2) : ℂ) •
        ket (packRegs wθ wAux true ((BitString.equivFin k).symm z)) := by
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change exactCtrlRyMatrix θ y (packRegs wθ wAux false ((BitString.equivFin k).symm z)) = _
  simp only [exactCtrlRyMatrix, Matrix.of_apply, packRegs_comp_wThetaEmb, packRegs_comp_wAuxEmb,
    packRegs_comp_addrEmb, packRegs_vWire, Equiv.apply_symm_apply]
  have heq : ∀ b : Bool,
      y = packRegs wθ wAux b ((BitString.equivFin k).symm z) ↔
        (y ∘ wThetaEmb t s k = wθ ∧ y ∘ wAuxEmb t s k = wAux ∧
          y ∘ addrEmb t s k = (BitString.equivFin k).symm z) ∧ y (vWire t s k) = b := by
    intro b
    constructor
    · intro h; subst h; simp
    · rintro ⟨⟨h1, h2, h3⟩, hv⟩
      apply (regEquiv t s k).injective
      simp only [regEquiv, Equiv.coe_fn_mk, packRegs_comp_wThetaEmb, packRegs_comp_wAuxEmb,
        packRegs_vWire, packRegs_comp_addrEmb, h1, h2, hv, h3]
  rw [if_congr (heq false) rfl rfl, if_congr (heq true) rfl rfl]
  by_cases hagree : y ∘ wThetaEmb t s k = wθ ∧ y ∘ wAuxEmb t s k = wAux ∧
      y ∘ addrEmb t s k = (BitString.equivFin k).symm z
  · rw [ite_eq_left hagree]
    cases hv : y (vWire t s k) <;> simp [hagree, ryGate_apply]
  · simp [hagree]

/-- Coordinate action of `exactCtrlRyUnitary` on any state `ψ` at a packed basis index. -/
theorem exactCtrlRyUnitary_apply_packRegs {t s k : ℕ} (α : Fin (2 ^ k) → ℝ)
    (ψ : Qubits (t + s + 1 + k)) (wθ : BitString t) (wAux : BitString s) (b : Bool)
    (a : BitString k) :
    (unitaryEquiv (exactCtrlRyUnitary (t := t) (s := s) α) ψ).ofLp (packRegs wθ wAux b a) =
      if b then
        (Real.sin (α (BitString.equivFin k a) / 2) : ℂ) * ψ.ofLp (packRegs wθ wAux false a) +
        (Real.cos (α (BitString.equivFin k a) / 2) : ℂ) * ψ.ofLp (packRegs wθ wAux true a)
      else
        (Real.cos (α (BitString.equivFin k a) / 2) : ℂ) * ψ.ofLp (packRegs wθ wAux false a) -
        (Real.sin (α (BitString.equivFin k a) / 2) : ℂ) * ψ.ofLp (packRegs wθ wAux true a) := by
  simp only [unitaryEquiv_apply, mulVec, dotProduct]
  rw [← (regEquiv t s k).symm.sum_comp]
  simp only [regEquiv_symm_apply, Fintype.sum_prod_type]
  change ∑ uθ, ∑ uAux, ∑ bv, ∑ ua,
      exactCtrlRyMatrix α (packRegs wθ wAux b a) (packRegs uθ uAux bv ua) *
        ψ.ofLp (packRegs uθ uAux bv ua) = _
  simp only [exactCtrlRyMatrix, Matrix.of_apply, packRegs_comp_wThetaEmb,
    packRegs_comp_wAuxEmb, packRegs_comp_addrEmb, packRegs_vWire]
  rw [Finset.sum_eq_single wθ]
  · rw [Finset.sum_eq_single wAux]
    · simp only [Fintype.sum_bool, ryGate_apply]
      cases b <;> simp <;> ring
    · intro uAux _ hne
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro uθ _ hne
    refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ ?_
    simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact continuous-angle single magnitude-preparation iteration unitary:
`exactMagnitudeIterUnitary θ = Shift ∘ exactCtrlRyUnitary θ`. -/
noncomputable def exactMagnitudeIterUnitary {t s k : ℕ} (θ : Fin (2 ^ k) → ℝ) :
    unitaryGroup (BitString (t + s + 1 + k)) ℂ :=
  (leftCircularShiftGate t s k).matrix * exactCtrlRyUnitary θ

/-- Action of `exactMagnitudeIterUnitary θ` on any state `ψ` as `Shift ∘ exactCtrlRyUnitary θ`. -/
theorem exactMagnitudeIterUnitary_eval_eq {t s k : ℕ} (θ : Fin (2 ^ k) → ℝ)
    (ψ : Qubits (t + s + 1 + k)) :
    unitaryEquiv (exactMagnitudeIterUnitary (t := t) (s := s) θ) ψ =
      (leftCircularShiftGate t s k).eval
        (unitaryEquiv (exactCtrlRyUnitary (t := t) (s := s) θ) ψ) := by
  rw [exactMagnitudeIterUnitary, unitaryEquiv_mul]
  rfl

/-- Action of `exactMagnitudeIterUnitary θ` on a clean basis state `|0⟩|0⟩|0⟩|z⟩`. -/
theorem exactMagnitudeIterUnitary_eval_ket {t s k : ℕ} (hk : 1 ≤ k) (θ : Fin (2 ^ k) → ℝ)
    (z : Fin (2 ^ k)) :
    let a := (BitString.equivFin k).symm z
    unitaryEquiv (exactMagnitudeIterUnitary (t := t) (s := s) θ)
        (ket (packRegs (0 : BitString t) (0 : BitString s) false a)) =
      (Real.cos (θ z / 2) : ℂ) •
        ket (packRegs 0 0 (a ⟨k - 1, by omega⟩) (shiftLeftAddr false a)) +
      (Real.sin (θ z / 2) : ℂ) •
        ket (packRegs 0 0 (a ⟨k - 1, by omega⟩) (shiftLeftAddr true a)) := by
  intro a
  rw [exactMagnitudeIterUnitary, unitaryEquiv_mul, exactCtrlRyUnitary_eval_ket_false,
    map_add, map_smul, map_smul]
  change (Real.cos (θ z / 2) : ℂ) • (leftCircularShiftGate t s k).eval _ +
    (Real.sin (θ z / 2) : ℂ) • (leftCircularShiftGate t s k).eval _ = _
  rw [leftCircularShiftGate_eval_ket hk, leftCircularShiftGate_eval_ket hk]

/-! ### Routing-marker invariant (`lem:routing_marker`) -/

/-- The initial QPU state `|0⟩^t_{w_θ} |0⟩^s_{w_aux} |0⟩_v |0^{k-1}1⟩_a`. -/
noncomputable def initialPrepState {t s k : ℕ} (hk : 1 ≤ k) : Qubits (t + s + 1 + k) :=
  ket (packRegs (0 : BitString t) (0 : BitString s) false
    ((BitString.equivFin k).symm ⟨1, by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega⟩))

/-- The initial preparation state is normalized (`‖initialPrepState hk‖ = 1`). -/
@[simp]
theorem norm_initialPrepState {t s k : ℕ} (hk : 1 ≤ k) :
    ‖initialPrepState (t := t) (s := s) hk‖ = 1 := by
  unfold initialPrepState
  exact norm_ket _

/-- Intermediate state of Lemma `lem:routing_marker` at level `h < m + n`:
`(1 / ‖A‖_F) ∑_{p=0}^{2^h - 1} √(T_{h,p}) |0⟩^t |0⟩^s |0⟩_v |0^{k-h-1}1 bin_h(p)⟩_a`. -/
noncomputable def routingMarkerState {m n t s : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) {h : ℕ} (hh : h < m + n) :
    Qubits (t + s + 1 + (m + n)) :=
  (((frobeniusNorm A)⁻¹ : ℝ) : ℂ) •
    ∑ p : Fin (2 ^ h),
      (Real.sqrt (segmentTree A h p.val) : ℂ) •
        ket (packRegs (0 : BitString t) (0 : BitString s) false
          ((BitString.equivFin (m + n)).symm
            ⟨2 ^ h + p.val, lt_of_lt_of_le (by rw [pow_succ]; omega)
              (Nat.pow_le_pow_right (by norm_num) hh)⟩))

/-- Linearity expansion of any `ℂ`-linear map on `routingMarkerState`. -/
theorem map_routingMarkerState {m n t s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : Qubits (t + s + 1 + (m + n)) →ₗ[ℂ] E)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) {h : ℕ} (hh : h < m + n) :
    f (routingMarkerState (t := t) (s := s) A hh) =
      (((frobeniusNorm A)⁻¹ : ℝ) : ℂ) •
        ∑ p : Fin (2 ^ h),
          (Real.sqrt (segmentTree A h p.val) : ℂ) •
            f (ket (packRegs (0 : BitString t) (0 : BitString s) false
              ((BitString.equivFin (m + n)).symm
                ⟨2 ^ h + p.val, lt_of_lt_of_le (by rw [pow_succ]; omega)
                  (Nat.pow_le_pow_right (by norm_num) hh)⟩))) := by
  simp only [routingMarkerState, map_smul, map_sum]

/-- Final leaf state of Lemma `lem:routing_marker` at `h = m + n`:
`(1 / ‖A‖_F) ∑_{p=0}^{K-1} √(T_{k,p}) |0⟩^t |0⟩^s |1⟩_v |bin_k(p)⟩_a`. -/
noncomputable def leafMagnitudeState {m n t s : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) : Qubits (t + s + 1 + (m + n)) :=
  (((frobeniusNorm A)⁻¹ : ℝ) : ℂ) •
    ∑ z : Fin (2 ^ (m + n)),
      (Real.sqrt (segmentTree A (m + n) z.val) : ℂ) •
        ket (packRegs (0 : BitString t) (0 : BitString s) true
          ((BitString.equivFin (m + n)).symm z))

/-- Linearity expansion of any `ℂ`-linear map on `leafMagnitudeState`. -/
theorem map_leafMagnitudeState {m n t s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : Qubits (t + s + 1 + (m + n)) →ₗ[ℂ] E)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    f (leafMagnitudeState (t := t) (s := s) A) =
      (((frobeniusNorm A)⁻¹ : ℝ) : ℂ) •
        ∑ z : Fin (2 ^ (m + n)),
          (Real.sqrt (segmentTree A (m + n) z.val) : ℂ) •
            f (ket (packRegs (0 : BitString t) (0 : BitString s) true
              ((BitString.equivFin (m + n)).symm z))) := by
  simp only [leafMagnitudeState, map_smul, map_sum]

/-- `leafMagnitudeState A` equals `embedCleanAddr true (magnitudeAmplitudeEncoding A)`. -/
theorem leafMagnitudeState_eq_embedCleanAddr {m n t s : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    leafMagnitudeState (t := t) (s := s) A =
      embedCleanAddr true (magnitudeAmplitudeEncoding A) := by
  rw [leafMagnitudeState, embedCleanAddr, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [magnitudeAmplitudeEncoding_apply, Equiv.apply_symm_apply, segmentTree_leaf,
    Real.sqrt_sq (norm_nonneg _), smul_smul]

private theorem sum_fin_two_pow_succ {M : Type*} [AddCommMonoid M] (h : ℕ)
    (f : Fin (2 ^ (h + 1)) → M) :
    ∑ q : Fin (2 ^ (h + 1)), f q =
      ∑ p : Fin (2 ^ h),
        (f ⟨2 * p.val, by rw [pow_succ]; omega⟩ +
         f ⟨2 * p.val + 1, by rw [pow_succ]; omega⟩) := by
  let e : Fin (2 ^ h) × Bool ≃ Fin (2 ^ (h + 1)) :=
    { toFun := fun ⟨p, b⟩ ↦ ⟨2 * p.val + b.toNat, by
        have hb : b.toNat ≤ 1 := by cases b <;> simp
        rw [pow_succ]; omega⟩
      invFun := fun q ↦ (⟨q.val / 2, by rw [pow_succ] at q; omega⟩, decide (q.val % 2 = 1))
      left_inv := fun ⟨p, b⟩ ↦ by
        ext
        · cases b <;> simp; omega
        · cases b <;> simp
      right_inv := fun q ↦ by
        ext
        by_cases hmod : q.val % 2 = 1
        · simp [hmod]; omega
        · simp [hmod]; omega }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk, Bool.toNat_true,
    Bool.toNat_false, add_zero]
  refine Finset.sum_congr rfl fun p _ ↦ add_comm _ _

/-- Unified induction proving **Lemma `lem:routing_marker` (Routing-marker invariant)** for any
linear step operator implementing the precomputed-angle rotation followed by the left circular
shift. -/
theorem routing_marker_invariant_of_step {m n t s : ℕ} (hk : 1 ≤ m + n)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ} (hA : A ≠ 0)
    (step : Qubits (t + s + 1 + (m + n)) →ₗ[ℂ] Qubits (t + s + 1 + (m + n)))
    (hstep : ∀ z : Fin (2 ^ (m + n)), 1 ≤ z.val →
      let a := (BitString.equivFin (m + n)).symm z
      step (ket (packRegs (0 : BitString t) (0 : BitString s) false a)) =
        (Real.cos (precomputedAngle A z.val / 2) : ℂ) •
          ket (packRegs 0 0 (a ⟨m + n - 1, by omega⟩) (shiftLeftAddr false a)) +
        (Real.sin (precomputedAngle A z.val / 2) : ℂ) •
          ket (packRegs 0 0 (a ⟨m + n - 1, by omega⟩) (shiftLeftAddr true a))) :
    (∀ (h : ℕ) (hh : h < m + n),
      step^[h] (initialPrepState hk) = routingMarkerState A hh) ∧
    step^[m + n] (initialPrepState hk) = leafMagnitudeState A := by
  have hbelow : ∀ (h : ℕ) (hh : h < m + n),
      step^[h] (initialPrepState hk) = routingMarkerState A hh := by
    intro h
    induction h with
    | zero =>
      intro hh
      simp only [Function.iterate_zero, id_eq, initialPrepState, routingMarkerState]
      have hsum0 :
          (∑ p : Fin (2 ^ 0),
            (Real.sqrt (segmentTree A 0 p.val) : ℂ) •
              ket (packRegs (0 : BitString t) (0 : BitString s) false
                ((BitString.equivFin (m + n)).symm
                  ⟨2 ^ 0 + p.val, lt_of_lt_of_le (by rw [pow_succ]; omega)
                    (Nat.pow_le_pow_right (by norm_num) hh)⟩))) =
          (Real.sqrt (segmentTree A 0 0) : ℂ) •
            ket (packRegs (0 : BitString t) (0 : BitString s) false
              ((BitString.equivFin (m + n)).symm
                ⟨1, by
                  have : 2 ^ 1 ≤ 2 ^ (m + n) := Nat.pow_le_pow_right (by norm_num) hk
                  omega⟩)) := by
        rw [Finset.sum_eq_single (⟨0, by norm_num⟩ : Fin (2 ^ 0))]
        · rfl
        · intro p _ hp; exact absurd (Fin.ext (by omega : p.val = 0)) hp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum0]
      have hpos : 0 < frobeniusNorm A := frobeniusNorm_pos_of_ne_zero hA
      rw [sqrt_segmentTree_root A, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
        Complex.ofReal_one, one_smul]
    | succ h ih =>
      intro hh
      have hh' : h < m + n := Nat.lt_of_succ_lt hh
      rw [Function.iterate_succ_apply', ih hh', routingMarkerState, map_smul, map_sum,
        routingMarkerState]
      congr 1
      rw [sum_fin_two_pow_succ]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      set z : Fin (2 ^ (m + n)) :=
        ⟨2 ^ h + p.val, lt_of_lt_of_le (by rw [pow_succ]; omega)
          (Nat.pow_le_pow_right (by norm_num) hh')⟩
      have hz1 : 1 ≤ z.val := le_trans Nat.one_le_two_pow (Nat.le_add_right _ _)
      rw [map_smul, hstep z hz1]
      have hsf := shiftLeft_intermediate (k := m + n) hh p.isLt false
      have hst := shiftLeft_intermediate (k := m + n) hh p.isLt true
      have haddr_f : shiftLeftAddr false ((BitString.equivFin (m + n)).symm z) =
          (BitString.equivFin (m + n)).symm ⟨2 ^ (h + 1) + (2 * p.val), by
            have h1 : 2 ^ (h + 1) + 2 * p.val < 2 ^ (h + 2) := by
              rw [pow_succ (2 : ℕ) (h + 1), pow_succ (2 : ℕ) h]; omega
            exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hh)⟩ :=
        (Equiv.eq_symm_apply (BitString.equivFin (m + n))).mpr (by simpa using hsf.2)
      have haddr_t : shiftLeftAddr true ((BitString.equivFin (m + n)).symm z) =
          (BitString.equivFin (m + n)).symm ⟨2 ^ (h + 1) + (2 * p.val + 1), by
            have h1 : 2 ^ (h + 1) + (2 * p.val + 1) < 2 ^ (h + 2) := by
              rw [pow_succ (2 : ℕ) (h + 1), pow_succ (2 : ℕ) h]; omega
            exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hh)⟩ :=
        (Equiv.eq_symm_apply (BitString.equivFin (m + n))).mpr (by simpa using hst.2)
      rw [hsf.1, haddr_f, haddr_t, smul_add, smul_smul, smul_smul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hcos := sqrt_segmentTree_mul_cos_half A hh' p.isLt
      have hsin := sqrt_segmentTree_mul_sin_half A hh' p.isLt
      rw [angleTree_eq_precomputedAngle] at hcos hsin
      have hzv : z.val = 2 ^ h + p.val := rfl
      rw [hzv, hcos, hsin]
  refine ⟨hbelow, ?_⟩
  have hkm1 : m + n - 1 < m + n := by omega
  have hsucc : (m + n - 1) + 1 = m + n := by omega
  have hiter_last :
      step^[m + n] (initialPrepState hk) = step (step^[m + n - 1] (initialPrepState hk)) := by
    have hgen : ∀ r : ℕ, r = (m + n - 1) + 1 →
        step^[r] (initialPrepState hk) = step (step^[m + n - 1] (initialPrepState hk)) := by
      rintro r rfl
      exact Function.iterate_succ_apply' _ _ _
    exact hgen (m + n) hsucc.symm
  rw [hiter_last, hbelow (m + n - 1) hkm1, routingMarkerState, map_smul, map_sum,
    leafMagnitudeState]
  congr 1
  have hsum_eq : ∑ z : Fin (2 ^ (m + n)),
      (Real.sqrt (segmentTree A (m + n) z.val) : ℂ) •
        ket (packRegs (0 : BitString t) (0 : BitString s) true
          ((BitString.equivFin (m + n)).symm z)) =
      ∑ p : Fin (2 ^ (m + n - 1)),
        ((Real.sqrt (segmentTree A (m + n) (2 * p.val)) : ℂ) •
            ket (packRegs (0 : BitString t) (0 : BitString s) true
              ((BitString.equivFin (m + n)).symm ⟨2 * p.val, by
                have hpow : 2 ^ (m + n) = 2 ^ (m + n - 1) * 2 := by
                  conv_lhs => rw [← hsucc, pow_succ]
                omega⟩)) +
         (Real.sqrt (segmentTree A (m + n) (2 * p.val + 1)) : ℂ) •
            ket (packRegs (0 : BitString t) (0 : BitString s) true
              ((BitString.equivFin (m + n)).symm ⟨2 * p.val + 1, by
                have hpow : 2 ^ (m + n) = 2 ^ (m + n - 1) * 2 := by
                  conv_lhs => rw [← hsucc, pow_succ]
                omega⟩))) := by
    have hpow : 2 ^ (m + n) = 2 ^ ((m + n - 1) + 1) := by rw [hsucc]
    let e : Fin (2 ^ ((m + n - 1) + 1)) ≃ Fin (2 ^ (m + n)) := Fin.castOrderIso hpow.symm |>.toEquiv
    rw [← e.sum_comp, sum_fin_two_pow_succ]
    refine Finset.sum_congr rfl fun p _ ↦ rfl
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  set z : Fin (2 ^ (m + n)) :=
    ⟨2 ^ (m + n - 1) + p.val, lt_of_lt_of_le (by rw [pow_succ]; omega)
      (Nat.pow_le_pow_right (by norm_num) hkm1)⟩
  have hz1 : 1 ≤ z.val := le_trans Nat.one_le_two_pow (Nat.le_add_right _ _)
  rw [map_smul, hstep z hz1]
  have hsf := shiftLeft_final hk p.isLt false
  have hst := shiftLeft_final hk p.isLt true
  have haddr_f : shiftLeftAddr false ((BitString.equivFin (m + n)).symm z) =
      (BitString.equivFin (m + n)).symm ⟨2 * p.val, by
        have hpow : 2 ^ (m + n) = 2 ^ (m + n - 1) * 2 := by
          conv_lhs => rw [← hsucc, pow_succ]
        omega⟩ :=
    (Equiv.eq_symm_apply (BitString.equivFin (m + n))).mpr (by simpa using hsf.2)
  have haddr_t : shiftLeftAddr true ((BitString.equivFin (m + n)).symm z) =
      (BitString.equivFin (m + n)).symm ⟨2 * p.val + 1, by
        have hpow : 2 ^ (m + n) = 2 ^ (m + n - 1) * 2 := by
          conv_lhs => rw [← hsucc, pow_succ]
        omega⟩ :=
    (Equiv.eq_symm_apply (BitString.equivFin (m + n))).mpr (by simpa using hst.2)
  rw [hsf.1, haddr_f, haddr_t, smul_add, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hcos := sqrt_segmentTree_mul_cos_half A hkm1 p.isLt
  have hsin := sqrt_segmentTree_mul_sin_half A hkm1 p.isLt
  rw [angleTree_eq_precomputedAngle, hsucc] at hcos hsin
  have hzv : z.val = 2 ^ (m + n - 1) + p.val := rfl
  rw [hzv, hcos, hsin]

/-- Exact angle table stored across BBQRAM cells (`prop:angle_tree_mapping`): dummy `0` at cell
`0`, and `θ_z = Θ_{l(z)-1, d(z)}` at every cell `z ≥ 1`. -/
noncomputable def exactAngleTable {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    (z : Fin (2 ^ (m + n))) : ℝ :=
  if z.val = 0 then 0 else precomputedAngle A z.val

/-- At dummy cell `0`, `exactAngleTable` equals `0`. -/
theorem exactAngleTable_zero {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    {z : Fin (2 ^ (m + n))} (hz : z.val = 0) :
    exactAngleTable A z = 0 := by
  simp [exactAngleTable, hz]

/-- At every nonzero cell `z ≥ 1`, `exactAngleTable` equals `precomputedAngle A z.val`. -/
theorem exactAngleTable_of_ne_zero {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    {z : Fin (2 ^ (m + n))} (hz : z.val ≠ 0) :
    exactAngleTable A z = precomputedAngle A z.val := by
  simp [exactAngleTable, hz]

/-- **Lemma `lem:routing_marker` (Exact unitary form)**: for every nonzero `A ∈ ℂ^{2^m × 2^n}`
with `k = m + n ≥ 1`, after `h` iterations of the exact precomputed-angle magnitude step, the
register state equals `routingMarkerState A` for `h < k`, and `leafMagnitudeState A` for `h = k`. -/
theorem routing_marker_invariant_exact {m n t s : ℕ} (hk : 1 ≤ m + n)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ} (hA : A ≠ 0) :
    let step := unitaryEquiv (exactMagnitudeIterUnitary (t := t) (s := s) (exactAngleTable A))
    (∀ (h : ℕ) (hh : h < m + n),
      (step : Qubits (t + s + 1 + (m + n)) → Qubits (t + s + 1 + (m + n)))^[h]
        (initialPrepState hk) = routingMarkerState A hh) ∧
    (step : Qubits (t + s + 1 + (m + n)) → Qubits (t + s + 1 + (m + n)))^[m + n]
      (initialPrepState hk) = leafMagnitudeState A :=
  routing_marker_invariant_of_step hk hA
    (unitaryEquiv (exactMagnitudeIterUnitary (t := t) (s := s)
      (exactAngleTable A))).toLinearIsometry.toLinearMap
    fun z hz ↦ by
      have hne : z.val ≠ 0 := by omega
      have h := exactMagnitudeIterUnitary_eval_ket (t := t) (s := s) hk (exactAngleTable A) z
      dsimp only at h
      simp only [exactAngleTable, hne, ↓reduceIte] at h
      exact h

/-- **Lemma `lem:routing_marker` (Concrete BBQRAM circuit form)**: when the `t`-bit angle cells of
`Q : BBQRAM (m + n) (t + s)` decode to `precomputedAngle A z.val` for `z ≥ 1`, the concrete
`magnitudeLoopCircuit Q h` satisfies the exact routing-marker invariant for all `h < m + n` and
`h = m + n`. -/
theorem routing_marker_invariant_circuit {m n t s : ℕ} (hk : 1 ≤ m + n)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ} (hA : A ≠ 0) (Q : BBQRAM (m + n) (t + s))
    (hQ : ∀ z : Fin (2 ^ (m + n)), 1 ≤ z.val →
      magnitudeDecode t (BitString.fstBits (Q.cell z)) = precomputedAngle A z.val) :
    (∀ (h : ℕ) (hh : h < m + n),
      Circuit.eval (magnitudeLoopCircuit Q h) (initialPrepState hk) = routingMarkerState A hh) ∧
    Circuit.eval (magnitudeLoopCircuit Q (m + n)) (initialPrepState hk) =
      leafMagnitudeState A := by
  have h := routing_marker_invariant_of_step hk hA
    (magnitudeIterCircuit Q).eval.toLinearIsometry.toLinearMap
    (fun z hz ↦ by
      have hm := magnitudeIterCircuit_eval_ket hk Q z
      dsimp only at hm
      rw [hQ z hz] at hm
      exact hm)
  exact ⟨fun h' hh' ↦ by rw [magnitudeLoopCircuit_eval]; exact h.1 h' hh',
    by rw [magnitudeLoopCircuit_eval]; exact h.2⟩

/-! ### Theorem `thm:magnitude_prep` (Magnitude preparation without `U_{2CR}`) -/

/-- Exact unitary `E_{|A|}` for magnitude preparation (`thm:magnitude_prep`) on `k + t + 1` QPU
qubits (`s = 0`). -/
noncomputable def exactMagnitudePrepUnitary {m n t : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    unitaryGroup (BitString (t + 0 + 1 + (m + n))) ℂ :=
  (exactMagnitudeIterUnitary (t := t) (s := 0) (exactAngleTable A)) ^ (m + n)

private theorem unitaryEquiv_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (h : ℕ) (ψ : EuclideanSpace ℂ ι) :
    unitaryEquiv (U ^ h) ψ = (unitaryEquiv U)^[h] ψ := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ', unitaryEquiv_mul, ih, Function.iterate_succ_apply']

/-- **Theorem `thm:magnitude_prep` (Magnitude preparation without `U_{2CR}`)**:
for every nonzero `A ∈ ℂ^{2^m × 2^n}` with `k = m + n ≥ 1`, the precomputed-angle procedure
prepares `|0⟩^t_{w_θ} |1⟩_v |(|A|)⟩_a` on `k + t + 1` QPU qubits using `K = 2^k` memory cells of
width `t`, `2k` BBQRAM queries (`O(log_2^2 K)` query time), and zero reversible arithmetic. -/
theorem magnitude_preparation_exact {m n t : ℕ} (hk : 1 ≤ m + n)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ} (hA : A ≠ 0) :
    unitaryEquiv (exactMagnitudePrepUnitary (t := t) A)
        (initialPrepState (t := t) (s := 0) hk) =
      embedCleanAddr (t := t) (s := 0) true (magnitudeAmplitudeEncoding A) ∧
    (t + 0 + 1 + (m + n) = (m + n) + t + 1) ∧
    (angleTreeBBQRAM (t := t) A).cellCount = 2 ^ (m + n) ∧
    (angleTreeBBQRAM (t := t) A).memoryBits = t * 2 ^ (m + n) := by
  refine ⟨?_, by omega, BBQRAM.cellCount_eq _, BBQRAM.memoryBits_eq _⟩
  rw [exactMagnitudePrepUnitary, unitaryEquiv_pow, ← leafMagnitudeState_eq_embedCleanAddr]
  exact (routing_marker_invariant_exact (t := t) (s := 0) hk hA).2

/-- Concrete BBQRAM circuit form of **Theorem `thm:magnitude_prep`**: on `k + t + 1` QPU qubits,
`magnitudeLoopCircuit` executes `2k` BBQRAM queries, `k · t` controlled `R_y` rotations, and `k`
circular shifts (zero reversible arithmetic) and prepares `|0⟩^t_{w_θ} |1⟩_v |(|A|)⟩_a` whenever
the `t`-bit angle cells encode `θ_z`. -/
theorem magnitude_preparation_circuit_exact_grid {m n t : ℕ} (hk : 1 ≤ m + n)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ} (hA : A ≠ 0) (Q : BBQRAM (m + n) (t + 0))
    (hQ : ∀ z : Fin (2 ^ (m + n)), 1 ≤ z.val →
      magnitudeDecode t (BitString.fstBits (Q.cell z)) = precomputedAngle A z.val) :
    Circuit.eval (magnitudeLoopCircuit Q (m + n)) (initialPrepState (t := t) (s := 0) hk) =
      embedCleanAddr (t := t) (s := 0) true (magnitudeAmplitudeEncoding A) ∧
    (magnitudeLoopCircuit Q (m + n)).length = (m + n) * (t + 3) := by
  refine ⟨?_, magnitudeLoopCircuit_length Q (m + n)⟩
  rw [← leafMagnitudeState_eq_embedCleanAddr]
  exact (routing_marker_invariant_circuit hk hA Q hQ).2

/-! ### Corollary `cor:real_signed` (Real signed data, Algorithm `alg:magnitude`) -/

/-- Step 3 sign-encoding circuit of Algorithm `alg:magnitude` (`cor:real_signed`):
BBQRAM query, controlled-`Z` from `w_s` to `v`, and reverse BBQRAM query. -/
noncomputable def realSignStepCircuit {t k : ℕ} (Q : BBQRAM k (t + 1)) :
    Circuit (t + 1 + 1 + k) :=
  [bbqramQuery Q (queryWireEmb t 1 k),
   PlacedGate.mk 2 (ctrlGate zGate) (pairWireEmb (wAuxEmb t 1 k 0) (vWire t 1 k)
     (wAuxEmb_ne_vWire t 1 k 0)),
   bbqramQuery Q (queryWireEmb t 1 k)]

/-- Complete Algorithm `alg:magnitude` circuit for real signed data (`cor:real_signed`):
magnitude loop (`k` iterations) followed by sign encoding (`realSignStepCircuit`). -/
noncomputable def realSignedPrepCircuit {t k : ℕ} (Q : BBQRAM k (t + 1)) :
    Circuit (t + 1 + 1 + k) :=
  magnitudeLoopCircuit Q k ++ realSignStepCircuit Q

/-- Exact action of `realSignStepCircuit` on `|0⟩_{w_θ} |0⟩_{w_s} |1⟩_v |z⟩_a`:
applies `(-1)^{s_z}` where `s_z = sndBits (Q.cell z) 0` and uncomputes both work registers. -/
theorem realSignStepCircuit_eval_ket {t k : ℕ} (Q : BBQRAM k (t + 1)) (z : Fin (2 ^ k)) :
    Circuit.eval (realSignStepCircuit Q)
        (ket (packRegs (0 : BitString t) (0 : BitString 1) true
          ((BitString.equivFin k).symm z))) =
      (if BitString.sndBits (Q.cell z) 0 then (-1 : ℂ) else 1) •
        ket (packRegs (0 : BitString t) (0 : BitString 1) true
          ((BitString.equivFin k).symm z)) := by
  simp only [realSignStepCircuit, Circuit.eval_cons, Circuit.eval_nil]
  rw [bbqramQuery_packRegs_eval_ket, zero_add, zero_add, placedCtrl_eval_ket]
  have hctrl : packRegs (BitString.fstBits (Q.cell z)) (BitString.sndBits (Q.cell z)) true
      ((BitString.equivFin k).symm z) (wAuxEmb t 1 k 0) = BitString.sndBits (Q.cell z) 0 :=
    congrFun (packRegs_comp_wAuxEmb _ _ _ _) 0
  rw [hctrl]
  cases hs : BitString.sndBits (Q.cell z) 0
  · simp only [Bool.false_eq_true, ↓reduceIte, PlacedGate.eval, PlacedGate.matrix, map_one,
      unitaryEquiv_one, one_smul]
    change (bbqramQuery Q (queryWireEmb t 1 k)).eval _ = _
    rw [bbqramQuery_packRegs_eval_ket, BitString.add_self, BitString.add_self]
  · simp only [↓reduceIte]
    rw [← phaseGate_pi_eq_zGate, placedSingle_eval_ket, packRegs_vWire]
    simp only [update_packRegs_vWire]
    have hfalse : (phaseGate Real.pi : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ false) (fun _ ↦ true) = 0 := by
      rw [phaseGate_apply]
      have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
        intro h; exact Bool.false_ne_true (congrFun h 0)
      simp [hne]
    have htrue : (phaseGate Real.pi : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ true) (fun _ ↦ true) = -1 := by
      rw [phaseGate_apply]
      simp [mul_comm Complex.I (Real.pi : ℂ)]
    rw [hfalse, htrue, zero_smul, zero_add, map_smul, bbqramQuery_packRegs_eval_ket,
      BitString.add_self, BitString.add_self]

/-- Exact unitary for Step 3 sign encoding (`cor:real_signed`) built directly from
`realSignStepCircuit`. -/
noncomputable def exactRealSignedPrepUnitary {m n t : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℝ) :
    unitaryGroup (BitString (t + 1 + 1 + (m + n))) ℂ :=
  Circuit.matrix (realSignStepCircuit (realSignedBBQRAMWith (nearestMagnitudeBits t) A)) *
    (exactMagnitudeIterUnitary (t := t) (s := 1)
      (exactAngleTable (A.map Complex.ofReal))) ^ (m + n)

/-- **Corollary `cor:real_signed` (Real signed data)**: for any nonzero real matrix
`A ∈ ℝ^{2^m × 2^n}` (`k = m + n ≥ 1`), storing one leaf sign bit `s_z = 1[a_z < 0]` per cell
and appending a BBQRAM query, controlled-`Z` on `v`, and reverse query prepares the signed real
amplitude encoding `|0⟩^t_{w_θ} |0⟩^1_{w_s} |1⟩_v |A⟩_a` on `k + t + 2` QPU qubits with cell
width `t + 1`, `2k + 2` BBQRAM queries (`O(log_2^2 K)` query time), and zero reversible
arithmetic. -/
theorem real_signed_preparation_exact {m n t : ℕ} (hk : 1 ≤ m + n)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℝ} (hA : A ≠ 0) :
    let AC : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ := A.map Complex.ofReal
    unitaryEquiv (exactRealSignedPrepUnitary (t := t) A)
        (initialPrepState (t := t) (s := 1) hk) =
      embedCleanAddr (t := t) (s := 1) true (matrixAmplitudeEncoding AC) ∧
    (t + 1 + 1 + (m + n) = (m + n) + t + 2) ∧
    (realSignedBBQRAMWith (nearestMagnitudeBits t) A).memoryBits = (t + 1) * 2 ^ (m + n) := by
  intro AC
  have hAC : AC ≠ 0 := by
    intro h0
    apply hA
    ext i j
    have hij := congrFun (congrFun h0 i) j
    simpa [AC] using hij
  refine ⟨?_, by omega, BBQRAM.memoryBits_eq _⟩
  rw [exactRealSignedPrepUnitary, unitaryEquiv_mul, unitaryEquiv_pow]
  have hmag := (routing_marker_invariant_exact (t := t) (s := 1) hk hAC).2
  change Circuit.eval (realSignStepCircuit (realSignedBBQRAMWith (nearestMagnitudeBits t) A))
      ((unitaryEquiv (exactMagnitudeIterUnitary (t := t) (s := 1)
        (exactAngleTable AC)))^[m + n] (initialPrepState hk)) = _
  rw [hmag, leafMagnitudeState, map_smul, map_sum, embedCleanAddr, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [map_smul, realSignStepCircuit_eval_ket, smul_smul, smul_smul,
    matrixAmplitudeEncoding_apply, Equiv.apply_symm_apply, segmentTree_leaf,
    Real.sqrt_sq (norm_nonneg _)]
  have hsign : BitString.sndBits ((realSignedBBQRAMWith (nearestMagnitudeBits t) A).cell z) 0 =
      realSignBit (rowMajorEntry AC z).re :=
    ((real_signed_memory_layout (nearestMagnitudeBits t) A).1 z).2
  have him : (rowMajorEntry AC z).im = 0 := rowMajorEntry_map_ofReal_im A z
  have hre : ((rowMajorEntry AC z).re : ℂ) = rowMajorEntry AC z := by
    apply Complex.ext <;> simp [him]
  rw [hsign]
  congr 1
  calc (((frobeniusNorm AC)⁻¹ : ℝ) : ℂ) * (‖rowMajorEntry AC z‖ : ℂ) *
        (if realSignBit (rowMajorEntry AC z).re then (-1 : ℂ) else 1)
      = (((frobeniusNorm AC)⁻¹ : ℝ) : ℂ) *
        ((‖((rowMajorEntry AC z).re : ℂ)‖ : ℂ) *
          (if realSignBit (rowMajorEntry AC z).re then (-1 : ℂ) else 1)) := by
          rw [hre]; ring
    _ = (((frobeniusNorm AC)⁻¹ : ℝ) : ℂ) * rowMajorEntry AC z := by
          rw [real_signed_reconstruction, hre]

/-- Concrete BBQRAM circuit form of **Corollary `cor:real_signed`** (Algorithm `alg:magnitude`):
for grid-exact angle encodings, `realSignedPrepCircuit` prepares `|0⟩^t |0⟩^1 |1⟩ |A⟩` with exact
gate count `(m + n) * (t + 3) + 3` (`2(m + n) + 2` BBQRAM queries, `(m + n) · t` controlled `R_y`
gates, `1` controlled `Z` gate, and `m + n` circular shifts). -/
theorem real_signed_preparation_circuit_exact_grid {m n t : ℕ} (hk : 1 ≤ m + n)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℝ} (hA : A ≠ 0) (enc : ℝ → BitString t)
    (henc : ∀ z : Fin (2 ^ (m + n)), 1 ≤ z.val →
      magnitudeDecode t (angleMemoryCellWith enc (A.map Complex.ofReal) z) =
        precomputedAngle (A.map Complex.ofReal) z.val) :
    let Q := realSignedBBQRAMWith enc A
    Circuit.eval (realSignedPrepCircuit Q) (initialPrepState (t := t) (s := 1) hk) =
      embedCleanAddr (t := t) (s := 1) true (matrixAmplitudeEncoding (A.map Complex.ofReal)) ∧
    (realSignedPrepCircuit Q).length = (m + n) * (t + 3) + 3 := by
  intro Q
  set AC : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ := A.map Complex.ofReal
  have hAC : AC ≠ 0 := by
    intro h0; apply hA; ext i j
    simpa [AC] using congrFun (congrFun h0 i) j
  have hQ : ∀ z : Fin (2 ^ (m + n)), 1 ≤ z.val →
      magnitudeDecode t (BitString.fstBits (Q.cell z)) = precomputedAngle AC z.val := by
    intro z hz
    rw [((real_signed_memory_layout enc A).1 z).1]
    exact henc z hz
  refine ⟨?_, ?_⟩
  · rw [realSignedPrepCircuit, Circuit.eval_append,
      (routing_marker_invariant_circuit hk hAC Q hQ).2, leafMagnitudeState, map_smul, map_sum,
      embedCleanAddr, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, realSignStepCircuit_eval_ket, smul_smul, smul_smul,
      matrixAmplitudeEncoding_apply, Equiv.apply_symm_apply, segmentTree_leaf,
      Real.sqrt_sq (norm_nonneg _)]
    have hsign : BitString.sndBits (Q.cell z) 0 = realSignBit (rowMajorEntry AC z).re :=
      ((real_signed_memory_layout enc A).1 z).2
    have him : (rowMajorEntry AC z).im = 0 := rowMajorEntry_map_ofReal_im A z
    have hre : ((rowMajorEntry AC z).re : ℂ) = rowMajorEntry AC z := by
      apply Complex.ext <;> simp [him]
    rw [hsign]
    congr 1
    calc (((frobeniusNorm AC)⁻¹ : ℝ) : ℂ) * (‖rowMajorEntry AC z‖ : ℂ) *
          (if realSignBit (rowMajorEntry AC z).re then (-1 : ℂ) else 1)
        = (((frobeniusNorm AC)⁻¹ : ℝ) : ℂ) *
          ((‖((rowMajorEntry AC z).re : ℂ)‖ : ℂ) *
            (if realSignBit (rowMajorEntry AC z).re then (-1 : ℂ) else 1)) := by
            rw [hre]; ring
      _ = (((frobeniusNorm AC)⁻¹ : ℝ) : ℂ) * rowMajorEntry AC z := by
            rw [real_signed_reconstruction, hre]
  · simp [realSignedPrepCircuit, realSignStepCircuit]

end Papers.arxiv_2604_25644
