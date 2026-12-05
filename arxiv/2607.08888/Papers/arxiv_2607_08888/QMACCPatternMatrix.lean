module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Mandar Juvekar, Samuel King, "QMA
   Lower Bounds for Batch Verification via Approximate Degree", arXiv:2607.08888,
   https://arxiv.org/abs/2607.08888, DOI: https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.69.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08888.QMADTBatchVer

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Section 5.1: QMA Communication Complexity and the Pattern Matrix Method

This module formalizes Section 5.1 of `arXiv:2607.08888`:

1. `linial_shraibman`: recall of **Lemma 5.1** (`lem:linial-shraibman`,
   `PaperLib.CommunicationComplexity.linial_shraibman_factorization`).
2. `pattern_matrix_method_exact`, `pattern_matrix_method`, and
   `pattern_matrix_method_unconstrained_counterexample`: **Lemma 5.2** (`l:pattern-matrix-method`,
   `qma-cc-batch-ver.tex:12-47`), proving the exact inequality `2 c' + w + 2 ≥ Q`, the sharp
   repaired asymptotic bound under `Q ≥ 2 (w + 2)`, and a compiling `c = 0, w = 0` counterexample.
-/

public section

open scoped BigOperators
open Finset Matrix Cslib Cslib.BitString PaperLib.QueryComplexity PaperLib.CommunicationComplexity

namespace Papers.arxiv_2607_08888

/-! ### Helper: `QuantumCommProtocol` Pullback, Exact Protocol, and `c = 0` Bound -/

/-- Pull back a `QuantumCommProtocol X' Y' w` along input maps `fX : X → X'` and `fY : Y → Y'`,
preserving `w`, `comm`, and exact acceptance probabilities. -/
@[expose] noncomputable def commProtocolComap {X Y X' Y' : Type*} {w : ℕ}
    (P : QuantumCommProtocol X' Y' w) (fX : X → X') (fY : Y → Y') :
    QuantumCommProtocol X Y w :=
  { WorkA := P.WorkA
    WorkB := P.WorkB
    EntA := P.EntA
    EntB := P.EntB
    comm := P.comm
    speaker := P.speaker
    aliceU := fun r x => P.aliceU r (fX x)
    bobU := fun r y => P.bobU r (fY y)
    finalBobU := fun y => P.finalBobU (fY y)
    initA := P.initA
    initB := P.initB
    entState := P.entState
    norm_entState := P.norm_entState
    accept := P.accept }

@[simp]
lemma comm_commProtocolComap {X Y X' Y' : Type*} {w : ℕ}
    (P : QuantumCommProtocol X' Y' w) (fX : X → X') (fY : Y → Y') :
    (commProtocolComap P fX fY).comm = P.comm := rfl

lemma acceptProb_commProtocolComap {X Y X' Y' : Type*} {w : ℕ}
    (P : QuantumCommProtocol X' Y' w) (fX : X → X') (fY : Y → Y')
    (x : X) (y : Y) (ψ : EuclideanSpace ℂ (BitString w)) :
    (commProtocolComap P fX fY).acceptProb x y ψ = P.acceptProb (fX x) (fY y) ψ := by
  have hinit : (commProtocolComap P fX fY).initState ψ = P.initState ψ := by
    ext p
    exact (QuantumCommProtocol.initState_apply _ ψ p).trans
      (QuantumCommProtocol.initState_apply P ψ p).symm
  have hliftA : ∀ U (χ : EuclideanSpace ℂ P.Joint),
      (commProtocolComap P fX fY).liftAlice U χ = P.liftAlice U χ := fun U χ => by
    ext p
    exact (QuantumCommProtocol.liftAlice_apply _ U χ p).trans
      (QuantumCommProtocol.liftAlice_apply P U χ p).symm
  have hliftB : ∀ U (χ : EuclideanSpace ℂ P.Joint),
      (commProtocolComap P fX fY).liftBob U χ = P.liftBob U χ := fun U χ => by
    ext p
    exact (QuantumCommProtocol.liftBob_apply _ U χ p).trans
      (QuantumCommProtocol.liftBob_apply P U χ p).symm
  have hrun : ∀ t (χ : EuclideanSpace ℂ P.Joint),
      (commProtocolComap P fX fY).runSteps x y t χ = P.runSteps (fX x) (fY y) t χ := by
    intro t
    induction t with
    | zero =>
      intro χ
      exact (QuantumCommProtocol.runSteps_zero (commProtocolComap P fX fY) x y χ).trans
        (QuantumCommProtocol.runSteps_zero P (fX x) (fY y) χ).symm
    | succ t ih =>
      intro χ
      refine (QuantumCommProtocol.runSteps_succ (commProtocolComap P fX fY) x y t χ).trans
        (Eq.trans ?_ (QuantumCommProtocol.runSteps_succ P (fX x) (fY y) t χ).symm)
      by_cases ht : t < P.comm
      · have ht' : t < (commProtocolComap P fX fY).comm := ht
        simp only [ht', ht, ↓reduceDIte]
        by_cases hsp : P.speaker ⟨t, ht⟩ = true
        · have hsp' : (commProtocolComap P fX fY).speaker ⟨t, ht'⟩ = true := hsp
          simp only [hsp', hsp, ↓reduceIte]
          exact (hliftB _ _).trans (congrArg (P.liftBob (P.bobU ⟨t, ht⟩ (fY y))) (ih χ))
        · have hsp' : ¬ (commProtocolComap P fX fY).speaker ⟨t, ht'⟩ = true := hsp
          simp only [hsp', hsp]
          exact (hliftA _ _).trans (congrArg (P.liftAlice (P.aliceU ⟨t, ht⟩ (fX x))) (ih χ))
      · have ht' : ¬ t < (commProtocolComap P fX fY).comm := ht
        simp only [ht', ht, ↓reduceDIte]
        exact ih χ
  have hfinal : (commProtocolComap P fX fY).finalState x y ψ = P.finalState (fX x) (fY y) ψ := by
    refine (QuantumCommProtocol.finalState_eq_liftBob_runSteps _ x y ψ).trans
      (Eq.trans ?_ (QuantumCommProtocol.finalState_eq_liftBob_runSteps P (fX x) (fY y) ψ).symm)
    exact (hliftB _ _).trans (congrArg (P.liftBob (P.finalBobU (fY y)))
      ((hrun P.comm _).trans (congrArg (P.runSteps (fX x) (fY y) P.comm) hinit)))
  refine (QuantumCommProtocol.acceptProb_eq_sum_norm_sq _ x y ψ).trans
    (Eq.trans ?_ (QuantumCommProtocol.acceptProb_eq_sum_norm_sq P (fX x) (fY y) ψ).symm)
  exact Finset.sum_congr rfl fun p _ =>
    congrArg (fun v : EuclideanSpace ℂ P.Joint => ‖v.ofLp p‖ ^ 2) hfinal

/-- Lift any literal bit restriction `φ : BitString M → BitString N` to Alice/Bob input maps for
the `k`-bit indexing gadget (`k ≥ 1`). -/
lemma gadget_comapLiteral {M N k : ℕ} (hk : 1 ≤ k) (φ : BitString M → BitString N)
    (hφ : ∀ i : Fin N, (∃ c : Bool, ∀ z, φ z i = c) ∨ (∃ j : Fin M, ∀ z, φ z i = z j)) :
    ∃ (fX : (Fin M → BitString k) → (Fin N → BitString k))
      (fY : (Fin M → Fin k × Bool) → (Fin N → Fin k × Bool)),
      ∀ x y, (fun i => indexGadget k (fX x i) (fY y i)) =
        φ (fun j => indexGadget k (x j) (y j)) := by
  classical
  let fX : (Fin M → BitString k) → (Fin N → BitString k) := fun x i =>
    if h : ∃ j : Fin M, ∀ z, φ z i = z j then x (Classical.choose h) else fun _ => false
  let fY : (Fin M → Fin k × Bool) → (Fin N → Fin k × Bool) := fun y i =>
    if h : ∃ j : Fin M, ∀ z, φ z i = z j then y (Classical.choose h)
    else if hc : ∃ c : Bool, ∀ z, φ z i = c then (⟨0, hk⟩, Classical.choose hc)
    else (⟨0, hk⟩, false)
  refine ⟨fX, fY, fun x y => funext fun i => ?_⟩
  simp only [fX, fY]
  by_cases hj : ∃ j : Fin M, ∀ z, φ z i = z j
  · simp only [hj, ↓reduceDIte]
    exact (Classical.choose_spec hj (fun j => indexGadget k (x j) (y j))).symm
  · have hc : ∃ c : Bool, ∀ z, φ z i = c := (hφ i).resolve_right hj
    simp only [hj, hc, ↓reduceDIte]
    rw [indexGadget_apply, Bool.false_xor]
    exact (Classical.choose_spec hc (fun j => indexGadget k (x j) (y j))).symm

/-- Every Boolean communication problem `F : X × Y → Bool` on finite `X` (`Nonempty X`) is
computed with error `0` by a witness-free (`w = 0`) protocol of communication `2 * ⌈log₂ |X|⌉`. -/
lemma exists_quantumCommProtocol_exact {X Y : Type} [Finite X] [Nonempty X]
    (F : X × Y → Bool) :
    ∃ P : QuantumCommProtocol X Y 0, P.Computes F 0 0 := by
  classical
  obtain ⟨n, ⟨eX⟩⟩ := Finite.exists_equiv_fin X
  let b : ℕ := Nat.clog 2 n
  let encX (x : X) : BitString b :=
    encodeFin b ⟨(eX x).1, lt_of_lt_of_le (eX x).2 (Nat.le_pow_clog (by norm_num : 1 < 2) n)⟩
  let decX (mem : BitString b) : X :=
    if h : (decodeFin b mem).1 < n then eX.symm ⟨(decodeFin b mem).1, h⟩
    else Classical.arbitrary X
  have hdec_enc : ∀ x : X, decX (encX x) = x := fun x => by
    simp only [decX, encX, decodeFin_encodeFin, (eX x).2, ↓reduceDIte, Fin.eta,
      Equiv.symm_apply_apply]
  let flipMsg (cond : Bool) : EuclideanSpace ℂ ((Unit × Unit) × Bool) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Unit × Unit) × Bool) :=
    let e : Equiv.Perm ((Unit × Unit) × Bool) :=
      { toFun := fun p => (p.1, p.2 ^^ cond)
        invFun := fun p => (p.1, p.2 ^^ cond)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    { toFun := fun v => WithLp.toLp 2 fun p => v.ofLp (e.symm p)
      invFun := fun v => WithLp.toLp 2 fun p => v.ofLp (e p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by ext p; simp
      right_inv := fun v => by ext p; simp
      norm_map' := fun v => by
        have hsq : ‖(WithLp.toLp 2 fun p => v.ofLp (e.symm p) :
            EuclideanSpace ℂ ((Unit × Unit) × Bool))‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let swapBob (i : Fin b) : EuclideanSpace ℂ ((BitString 0 × BitString b × Unit) × Bool) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((BitString 0 × BitString b × Unit) × Bool) :=
    let e : Equiv.Perm ((BitString 0 × BitString b × Unit) × Bool) :=
      { toFun := fun p => ((p.1.1, Function.update p.1.2.1 i p.2, ()), p.1.2.1 i)
        invFun := fun p => ((p.1.1, Function.update p.1.2.1 i p.2, ()), p.1.2.1 i)
        left_inv := fun ⟨⟨u, mem, ()⟩, m⟩ => by simp
        right_inv := fun ⟨⟨u, mem, ()⟩, m⟩ => by simp }
    { toFun := fun v => WithLp.toLp 2 fun p => v.ofLp (e.symm p)
      invFun := fun v => WithLp.toLp 2 fun p => v.ofLp (e p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by ext p; simp
      right_inv := fun v => by ext p; simp
      norm_map' := fun v => by
        have hsq : ‖(WithLp.toLp 2 fun p => v.ofLp (e.symm p) :
            EuclideanSpace ℂ ((BitString 0 × BitString b × Unit) × Bool))‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let finalBob (y : Y) : EuclideanSpace ℂ ((BitString 0 × BitString b × Unit) × Bool) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((BitString 0 × BitString b × Unit) × Bool) :=
    let e : Equiv.Perm ((BitString 0 × BitString b × Unit) × Bool) :=
      { toFun := fun p => (p.1, p.2 ^^ F (decX p.1.2.1, y))
        invFun := fun p => (p.1, p.2 ^^ F (decX p.1.2.1, y))
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    { toFun := fun v => WithLp.toLp 2 fun p => v.ofLp (e.symm p)
      invFun := fun v => WithLp.toLp 2 fun p => v.ofLp (e p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by ext p; simp
      right_inv := fun v => by ext p; simp
      norm_map' := fun v => by
        have hsq : ‖(WithLp.toLp 2 fun p => v.ofLp (e.symm p) :
            EuclideanSpace ℂ ((BitString 0 × BitString b × Unit) × Bool))‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hflip_apply : ∀ (cond : Bool) (v : EuclideanSpace ℂ ((Unit × Unit) × Bool)) p,
      (flipMsg cond v).ofLp p = v.ofLp (p.1, p.2 ^^ cond) := fun _ _ _ => rfl
  have hswap_apply : ∀ (i : Fin b)
      (v : EuclideanSpace ℂ ((BitString 0 × BitString b × Unit) × Bool)) p,
      (swapBob i v).ofLp p =
        v.ofLp ((p.1.1, Function.update p.1.2.1 i p.2, ()), p.1.2.1 i) := fun _ _ _ => rfl
  have hfinal_apply : ∀ (y : Y)
      (v : EuclideanSpace ℂ ((BitString 0 × BitString b × Unit) × Bool)) p,
      (finalBob y v).ofLp p = v.ofLp (p.1, p.2 ^^ F (decX p.1.2.1, y)) := fun _ _ _ => rfl
  let P : QuantumCommProtocol X Y 0 :=
    { WorkA := Unit
      WorkB := BitString b
      EntA := Unit
      EntB := Unit
      comm := 2 * b
      speaker := fun r => decide (r.1 % 2 = 1)
      aliceU := fun r x =>
        if h : r.1 / 2 < b then flipMsg (encX x ⟨r.1 / 2, h⟩) else LinearIsometryEquiv.refl ℂ _
      bobU := fun r _ =>
        if h : r.1 / 2 < b then swapBob ⟨r.1 / 2, h⟩ else LinearIsometryEquiv.refl ℂ _
      finalBobU := finalBob
      initA := ()
      initB := fun _ => false
      entState := WithLp.toLp 2 fun _ => 1
      norm_entState := by simp [EuclideanSpace.norm_eq]
      accept := Finset.univ.filter fun q => q.2 = true }
  have hrun_even : ∀ (x : X) (y : Y) (ψ : EuclideanSpace ℂ (BitString 0)) (k : ℕ) (hk : k ≤ b),
      P.runSteps x y (2 * k) (P.initState ψ) =
        WithLp.toLp 2 fun p : P.Joint =>
          if p.1.2.2.1 = (fun j : Fin b => if j.1 < k then encX x j else false) ∧ p.2 = false then
            ψ.ofLp p.1.2.1
          else 0 := by
    intro x y ψ k
    induction k with
    | zero =>
      intro _
      ext p
      rw [Nat.mul_zero, QuantumCommProtocol.runSteps_zero, QuantumCommProtocol.initState_apply]
      simp only [P, not_lt_zero, ↓reduceIte, mul_one, true_and]
    | succ k ih =>
      intro hk
      have hk' : k ≤ b := by omega
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [h2k]
      simp only [QuantumCommProtocol.runSteps_succ, P, show 2 * k + 1 < 2 * b by omega,
        show 2 * k < 2 * b by omega, ↓reduceDIte, show (2 * k + 1) % 2 = 1 by omega,
        show (2 * k) % 2 ≠ 1 by omega, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte, show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega,
        show k < b by omega]
      rw [ih hk']
      ext p
      rw [QuantumCommProtocol.liftBob_apply, hswap_apply, QuantumCommProtocol.liftAlice_apply,
        hflip_apply]
      dsimp only
      have hiff : (Function.update p.1.2.2.1 ⟨k, by omega⟩ p.2 =
            (fun j : Fin b => if j.1 < k then encX x j else false) ∧
          (p.1.2.2.1 ⟨k, by omega⟩ ^^ encX x ⟨k, by omega⟩) = false) ↔
          (p.1.2.2.1 = (fun j : Fin b => if j.1 < k + 1 then encX x j else false) ∧
            p.2 = false) := by
        constructor
        · rintro ⟨hupd, hxor⟩
          have h0 := congr_fun hupd ⟨k, by omega⟩
          simp only [Function.update_self, lt_self_iff_false, ↓reduceIte] at h0
          have hbit : p.1.2.2.1 ⟨k, by omega⟩ = encX x ⟨k, by omega⟩ := by
            cases hA : p.1.2.2.1 ⟨k, by omega⟩ <;> cases hB : encX x ⟨k, by omega⟩ <;> simp_all
          refine ⟨funext fun j => ?_, h0⟩
          by_cases hjk : j = ⟨k, by omega⟩
          · subst hjk; simp [hbit]
          · have h1 := congr_fun hupd j; rw [Function.update_of_ne hjk] at h1; rw [h1]
            have hne : j.1 ≠ k := fun hv => hjk (Fin.ext hv)
            by_cases hlt : j.1 < k
            · simp [hlt, show j.1 < k + 1 by omega]
            · simp [hlt, show ¬ (j.1 < k + 1) by omega]
        · rintro ⟨hmem, hp2⟩
          refine ⟨funext fun j => ?_, by rw [hmem]; simp⟩
          by_cases hjk : j = ⟨k, by omega⟩
          · subst hjk; simp [hp2]
          · rw [Function.update_of_ne hjk, hmem]
            have hne : j.1 ≠ k := fun hv => hjk (Fin.ext hv)
            by_cases hlt : j.1 < k
            · simp [hlt, show j.1 < k + 1 by omega]
            · simp [hlt, show ¬ (j.1 < k + 1) by omega]
      by_cases hrhs : p.1.2.2.1 = (fun j : Fin b => if j.1 < k + 1 then encX x j else false) ∧
        p.2 = false
      · have hlhs := hiff.mpr hrhs
        rw [hlhs.1, hlhs.2, hrhs.1, hrhs.2]
        simp only [and_self, ↓reduceIte]
      · simp only [hrhs, ↓reduceIte]
        by_cases h1 : Function.update p.1.2.2.1 ⟨k, by omega⟩ p.2 =
            fun j : Fin b => if j.1 < k then encX x j else false
        · have h2 : (p.1.2.2.1 ⟨k, by omega⟩ ^^ encX x ⟨k, by omega⟩) ≠ false :=
            fun h => hrhs (hiff.mp ⟨h1, h⟩)
          simp only [h1, h2, Bool.true_eq_false, and_false, ↓reduceIte]
        · simp only [h1, false_and, ↓reduceIte]
  have hfinal : ∀ (x : X) (y : Y) (ψ : EuclideanSpace ℂ (BitString 0)),
      P.finalState x y ψ =
        WithLp.toLp 2 fun p : P.Joint =>
          if p.1.2.2.1 = encX x ∧ p.2 = F (x, y) then ψ.ofLp p.1.2.1 else 0 := by
    intro x y ψ
    have hfull : (fun j : Fin b => if j.1 < b then encX x j else false) = encX x := by
      funext j; simp [j.2]
    have hrun_full := hrun_even x y ψ b le_rfl
    rw [hfull] at hrun_full
    rw [QuantumCommProtocol.finalState_eq_liftBob_runSteps, show P.comm = 2 * b from rfl,
      hrun_full]
    ext p
    rw [QuantumCommProtocol.liftBob_apply]
    change (finalBob y _).ofLp (p.1.2, p.2) = _
    rw [hfinal_apply]
    dsimp only
    by_cases h1 : p.1.2.2.1 = encX x
    · simp only [h1, true_and, hdec_enc]
      by_cases h2 : p.2 = F (x, y)
      · simp only [h2, Bool.xor_self, ↓reduceIte]
      · have hxor : (p.2 ^^ F (x, y)) ≠ false := by
          cases hA : p.2 <;> cases hB : F (x, y) <;> simp_all
        simp only [h2, hxor, Bool.true_eq_false, ↓reduceIte]
    · simp only [h1, false_and, ↓reduceIte]
  have hacc : ∀ q : P.HB × Bool, q ∈ P.accept ↔ q.2 = true := fun q => by
    change q ∈ Finset.univ.filter (fun q => q.2 = true) ↔ q.2 = true
    simp
  refine ⟨P, ⟨?_, ?_⟩⟩
  · intro x y hxy
    let u0 : BitString 0 := fun i => Fin.elim0 i
    let ψ0 : EuclideanSpace ℂ (BitString 0) := WithLp.toLp 2 fun _ => 1
    refine ⟨ψ0, by simp [ψ0, EuclideanSpace.norm_eq], ?_⟩
    rw [QuantumCommProtocol.acceptProb_eq_sum_norm_sq, hfinal, Finset.sum_filter]
    refine le_of_eq (Eq.trans (show (1 - 0 : ℝ) = 1 by norm_num) ?_)
    symm
    rw [Finset.sum_eq_single ((((), ()), (u0, encX x, ())), true)]
    · simp [hacc, ψ0, hxy]
    · intro p _ hp
      by_cases hc : p.1.2.2.1 = encX x ∧ p.2 = F (x, y)
      · exfalso; apply hp
        rcases p with ⟨⟨⟨⟨⟩, ⟨⟩⟩, ⟨u, mem, ⟨⟩⟩⟩, m⟩
        rcases hc with ⟨hmem, hm⟩
        dsimp only at hmem hm
        rw [hmem, hm, hxy, Subsingleton.elim u u0]
      · simp [hc]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · intro x y hxy ψ _
    rw [QuantumCommProtocol.acceptProb_eq_sum_norm_sq, hfinal, Finset.sum_filter]
    refine le_of_eq (Finset.sum_eq_zero fun p _ => ?_)
    by_cases hm : p.2 = true
    · simp [hacc, hm, hxy]
    · simp [hacc, hm]

/-- Lower bound helper for `qmaCommComplexity`. -/
lemma le_qmaCommComplexity {X Y : Type} [Finite X] [Nonempty X]
    {F : X × Y → Bool} {B : ℝ}
    (hB : ∀ {w : ℕ} (P : QuantumCommProtocol X Y w), P.Computes F (1 / 3) (1 / 3) →
      B ≤ (w + P.comm : ℝ)) :
    B ≤ (qmaCommComplexity F : ℝ) := by
  obtain ⟨P₀, hP₀⟩ := exists_quantumCommProtocol_exact F
  have hP₀' : P₀.Computes F (1 / 3) (1 / 3) :=
    ⟨fun x y hxy => let ⟨ψ, h1, h2⟩ := hP₀.1 x y hxy; ⟨ψ, h1, by linarith⟩,
     fun x y hxy ψ hψ => (hP₀.2 x y hxy ψ hψ).trans (by norm_num)⟩
  obtain ⟨w, P, hP, hEq⟩ := exists_protocol_eq_qmaCommComplexity ⟨0, P₀, hP₀'⟩
  have hle := hB P hP
  rw [← hEq]
  simpa [Nat.cast_add] using hle

/-- Any `QuantumCommProtocol` computing a communication function that depends on Alice's input `X`
with error `1/3` must communicate at least `1` qubit (`1 ≤ P.comm`). -/
lemma comm_pos_of_depends_on_fst {X Y : Type*} {w : ℕ} (P : QuantumCommProtocol X Y w)
    {F : X × Y → Bool} (hP : P.Computes F (1 / 3) (1 / 3))
    (hdep : ∃ x₁ x₂ y, F (x₁, y) = true ∧ F (x₂, y) = false) :
    1 ≤ P.comm := by
  by_contra h0
  have hc0 : P.comm = 0 := by omega
  obtain ⟨x₁, x₂, y, h1, h2⟩ := hdep
  obtain ⟨ψ, hψ, hacc1⟩ := hP.1 x₁ y h1
  have hacc2 := hP.2 x₂ y h2 ψ hψ
  have heq : P.acceptProb x₁ y ψ = P.acceptProb x₂ y ψ := by
    simp only [QuantumCommProtocol.acceptProb_eq_sum_norm_sq,
      QuantumCommProtocol.finalState_eq_liftBob_runSteps, hc0,
      QuantumCommProtocol.runSteps_zero]
  linarith

/-! ### Section 5.1: Lemmas `lem:linial-shraibman` and `l:pattern-matrix-method` -/

/-- Recall of **Lemma 5.1** (`lem:linial-shraibman`, `qma-cc-batch-ver.tex:5-10`):
Linial–Shraibman factorization for witness-free quantum communication protocols with unlimited
shared entanglement. -/
theorem linial_shraibman {X Y : Type*} [Fintype X] [Fintype Y]
    (P : QuantumCommProtocol X Y 0) :
    ∃ (Z : Type) (_ : Fintype Z) (A : Matrix X Z ℝ) (B : Matrix Z Y ℝ),
      A * B = P.acceptMatrix ∧
      frobeniusNorm A ≤ (2 : ℝ) ^ P.comm * Real.sqrt (Fintype.card X) ∧
      frobeniusNorm B ≤ (2 : ℝ) ^ P.comm * Real.sqrt (Fintype.card Y) :=
  linial_shraibman_factorization P

/-- **Lemma 5.2 (Exact Form)** (`l:pattern-matrix-method`, `qma-cc-batch-ver.tex:12-47`):
for `F : X × Y → Bool` and real matrix `Ψ` with `‖Ψ‖₁ = 1`, `α > 0`, `‖Ψ‖ > 0`, and
`β * 2^{w + 2} ≤ α`, every `QuantumCommProtocol X Y w` computing `F` with error `1/3` satisfies
`Q ≤ 2 * c' + w + 2` for some `c' ≤ 2 * P.comm * (⌈288 * log(1 / (α * 2^{-(w+2)}))⌉₊ + 1)`
with `P.comm = 0 → c' = 0`. -/
theorem pattern_matrix_method_exact {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (F : X × Y → Bool) (Ψ : Matrix X Y ℝ) (hΨ1 : matrixL1Norm Ψ = 1)
    {w : ℕ} (P : QuantumCommProtocol X Y w) (hP : P.Computes F (1 / 3) (1 / 3))
    (hα_pos : 0 < ∑ p : X × Y with F p = true ∧ Ψ p.1 p.2 ≤ 0, |Ψ p.1 p.2|)
    (hspec_pos : 0 < spectralNorm Ψ)
    (hw_cond : (∑ p : X × Y with F p = true ∧ 0 < Ψ p.1 p.2, |Ψ p.1 p.2|) *
        (2 : ℝ) ^ (w + 2) ≤
        ∑ p : X × Y with F p = true ∧ Ψ p.1 p.2 ≤ 0, |Ψ p.1 p.2|) :
    ∃ c' : ℕ,
      (P.comm = 0 → c' = 0) ∧
      c' ≤ 2 * P.comm *
        (⌈288 * Real.log (1 / ((∑ p : X × Y with F p = true ∧ Ψ p.1 p.2 ≤ 0, |Ψ p.1 p.2|) *
          (2 : ℝ) ^ (-((w : ℤ) + 2))))⌉₊ + 1) ∧
      Real.logb 2 ((∑ p : X × Y with F p = true ∧ Ψ p.1 p.2 ≤ 0, |Ψ p.1 p.2|) /
          (spectralNorm Ψ * Real.sqrt (Fintype.card X * Fintype.card Y))) ≤
        2 * (c' : ℝ) + (w : ℝ) + 2 := by
  classical
  set α : ℝ := ∑ p : X × Y with F p = true ∧ Ψ p.1 p.2 ≤ 0, |Ψ p.1 p.2|
  set β : ℝ := ∑ p : X × Y with F p = true ∧ 0 < Ψ p.1 p.2, |Ψ p.1 p.2|
  have hα_le1 : α ≤ 1 := by
    rw [← hΨ1, matrixL1Norm_eq_sum, ← Fintype.sum_prod_type']
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  have hαβ_le1 : α + β ≤ 1 := by
    have hdisj : Disjoint (Finset.univ.filter fun p : X × Y => F p = true ∧ Ψ p.1 p.2 ≤ 0)
        (Finset.univ.filter fun p : X × Y => F p = true ∧ 0 < Ψ p.1 p.2) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; linarith
    rw [← Finset.sum_union hdisj, ← hΨ1, matrixL1Norm_eq_sum, ← Fintype.sum_prod_type']
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  set δ : ℝ := α * (2 : ℝ) ^ (-((w : ℤ) + 2))
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 4 := by
    have hpow : (2 : ℝ) ^ (-((w : ℤ) + 2)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : δ ≤ 1 * (1 / 4) := by
      calc δ = α * (2 : ℝ) ^ (-((w : ℤ) + 2)) := rfl
        _ ≤ 1 * (2 : ℝ) ^ (-2 : ℤ) := mul_le_mul hα_le1 hpow (by positivity) (by norm_num)
        _ = 1 * (1 / 4) := by norm_num
    linarith
  obtain ⟨c', Pmat, Z, _, A, B, hc0, hc'_le, hAB, hnorm, hPmat_yes, hPmat_no⟩ :=
    qma_comm_amplified_factorization P hP hδ0 hδ1
  have hcard_pos : (0 : ℝ) < Real.sqrt (Fintype.card X * Fintype.card Y) := by
    have hX : 0 < Fintype.card X := by
      by_contra h0; have : Fintype.card X = 0 := by omega
      have hα0 : α = 0 := by
        have : IsEmpty X := Fintype.card_eq_zero_iff.mp this
        simp [α]
      linarith
    have hY : 0 < Fintype.card Y := by
      by_contra h0; have : Fintype.card Y = 0 := by omega
      have hα0 : α = 0 := by
        have : IsEmpty Y := Fintype.card_eq_zero_iff.mp this
        simp [α]
      linarith
    exact Real.sqrt_pos.mpr (by positivity)
  -- Lower bound `matrixInner Pmat (-Ψ) ≥ α * 2^{-(w+2)}`.
  have hinner_lo : α * (2 : ℝ) ^ (-((w : ℤ) + 2)) ≤ matrixInner Pmat (-Ψ) := by
    have hpt : ∀ p : X × Y,
        (if F p = true ∧ Ψ p.1 p.2 ≤ 0 then (1 - δ) * (2 : ℝ) ^ (-(w : ℤ)) * |Ψ p.1 p.2|
         else if F p = true ∧ 0 < Ψ p.1 p.2 then -|Ψ p.1 p.2|
         else -δ * |Ψ p.1 p.2|) ≤ Pmat p.1 p.2 * (-Ψ p.1 p.2) := by
      intro ⟨x, y⟩
      by_cases hF : F (x, y) = true
      · obtain ⟨hlo, hhi⟩ := hPmat_yes x y hF
        by_cases hΨ : Ψ x y ≤ 0
        · simp only [hF, hΨ, and_self, ↓reduceIte, abs_of_nonpos hΨ]
          exact mul_le_mul_of_nonneg_right hlo (by linarith)
        · push Not at hΨ
          simp only [hF, show ¬ (Ψ x y ≤ 0) by linarith, hΨ, and_false, and_self, ↓reduceIte,
            abs_of_pos hΨ]
          nlinarith
      · have hFf : F (x, y) = false := Bool.eq_false_iff.mpr hF
        obtain ⟨hlo, hhi⟩ := hPmat_no x y hFf
        dsimp only
        simp only [hFf, Bool.false_eq_true, false_and, ↓reduceIte]
        have h2 : |Pmat x y * Ψ x y| ≤ δ * |Ψ x y| := by
          rw [abs_mul, abs_of_nonneg hlo]
          exact mul_le_mul_of_nonneg_right hhi (abs_nonneg _)
        have h3 : Pmat x y * Ψ x y ≤ δ * |Ψ x y| := (le_abs_self _).trans h2
        rw [mul_neg, neg_mul]
        linarith
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hpt p
    have hlhs_eq : ∑ p : X × Y,
        (if F p = true ∧ Ψ p.1 p.2 ≤ 0 then (1 - δ) * (2 : ℝ) ^ (-(w : ℤ)) * |Ψ p.1 p.2|
         else if F p = true ∧ 0 < Ψ p.1 p.2 then -|Ψ p.1 p.2|
         else -δ * |Ψ p.1 p.2|) =
        (1 - δ) * (2 : ℝ) ^ (-(w : ℤ)) * α - β - δ * (1 - α - β) := by
      have h1 : ∑ p : X × Y,
          (if F p = true ∧ Ψ p.1 p.2 ≤ 0 then (1 - δ) * (2 : ℝ) ^ (-(w : ℤ)) * |Ψ p.1 p.2|
           else if F p = true ∧ 0 < Ψ p.1 p.2 then -|Ψ p.1 p.2|
           else -δ * |Ψ p.1 p.2|) =
          (∑ p : X × Y with F p = true ∧
            Ψ p.1 p.2 ≤ 0, (1 - δ) * (2 : ℝ) ^ (-(w : ℤ)) * |Ψ p.1 p.2|) +
          (∑ p : X × Y with F p = true ∧ 0 < Ψ p.1 p.2, -|Ψ p.1 p.2|) +
          (∑ p : X × Y with F p = false, -δ * |Ψ p.1 p.2|) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : X × Y => F p = true)]
        have hT : ∑ p : X × Y with F p = true,
            (if F p = true ∧ Ψ p.1 p.2 ≤ 0 then (1 - δ) * (2 : ℝ) ^ (-(w : ℤ)) * |Ψ p.1 p.2|
             else if F p = true ∧ 0 < Ψ p.1 p.2 then -|Ψ p.1 p.2|
             else -δ * |Ψ p.1 p.2|) =
            (∑ p : X × Y with F p = true ∧
              Ψ p.1 p.2 ≤ 0, (1 - δ) * (2 : ℝ) ^ (-(w : ℤ)) * |Ψ p.1 p.2|) +
            (∑ p : X × Y with F p = true ∧ 0 < Ψ p.1 p.2, -|Ψ p.1 p.2|) := by
          rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : X × Y => Ψ p.1 p.2 ≤ 0)]
          congr 1
          · refine Finset.sum_congr (by ext p; simp) fun p hp => ?_
            have h1 := (Finset.mem_filter.mp hp).2; simp [h1]
          · refine Finset.sum_congr (by ext p; simp) fun p hp => ?_
            rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
            simp [h1, show ¬ (Ψ p.1 p.2 ≤ 0) by linarith, h2]
        have hF : ∑ p : X × Y with ¬ F p = true,
            (if F p = true ∧ Ψ p.1 p.2 ≤ 0 then (1 - δ) * (2 : ℝ) ^ (-(w : ℤ)) * |Ψ p.1 p.2|
             else if F p = true ∧ 0 < Ψ p.1 p.2 then -|Ψ p.1 p.2|
             else -δ * |Ψ p.1 p.2|) =
            ∑ p : X × Y with F p = false, -δ * |Ψ p.1 p.2| := by
          refine Finset.sum_congr (by ext p; simp) fun p hp => ?_
          have h1 : F p = false := (Finset.mem_filter.mp hp).2
          simp [h1]
        rw [hT, hF]
      have hfalse_sum : ∑ p : X × Y with F p = false, |Ψ p.1 p.2| = 1 - α - β := by
        have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : X × Y => F p = true) (fun p => |Ψ p.1 p.2|)
        have hT : ∑ p : X × Y with F p = true, |Ψ p.1 p.2| = α + β := by
          rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : X × Y => Ψ p.1 p.2 ≤ 0)]
          congr 1
          · refine Finset.sum_congr (by ext p; simp) fun _ _ => rfl
          · refine Finset.sum_congr (by ext p; simp) fun _ _ => rfl
        have hF : ∑ p : X × Y with ¬ F p = true, |Ψ p.1 p.2| =
            ∑ p : X × Y with F p = false, |Ψ p.1 p.2| :=
          Finset.sum_congr (by ext p; simp) fun _ _ => rfl
        have htot : ∑ p : X × Y, |Ψ p.1 p.2| = 1 :=
          (Fintype.sum_prod_type (fun p : X × Y => |Ψ p.1 p.2|)).trans
            ((matrixL1Norm_eq_sum Ψ).symm.trans hΨ1)
        linarith
      rw [h1, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, hfalse_sum]
      simp only [α, β]; ring
    have hcalc : α * (2 : ℝ) ^ (-((w : ℤ) + 2)) ≤
        (1 - δ) * (2 : ℝ) ^ (-(w : ℤ)) * α - β - δ * (1 - α - β) := by
      have h1 : (3 / 4 : ℝ) * α * (2 : ℝ) ^ (-(w : ℤ)) ≤ (1 - δ) * (2 : ℝ) ^ (-(w : ℤ)) * α := by
        have := mul_le_mul_of_nonneg_right (show (3 / 4 : ℝ) ≤ 1 - δ by linarith)
          (show 0 ≤ (2 : ℝ) ^ (-(w : ℤ)) * α by positivity)
        linarith
      have h2 : δ * (1 - α - β) ≤ δ :=
        mul_le_of_le_one_right hδ0.le (by linarith [show 0 ≤ α + β by positivity])
      have h3 : (3 / 4 : ℝ) * α * (2 : ℝ) ^ (-(w : ℤ)) - δ = α * (2 : ℝ) ^ (-((w : ℤ) + 1)) := by
        simp only [δ, _root_.zpow_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      have h4 : β ≤ α * (2 : ℝ) ^ (-((w : ℤ) + 2)) := by
        have := mul_le_mul_of_nonneg_right hw_cond (show 0 ≤
          (2 : ℝ) ^ (-((w : ℤ) + 2)) by positivity)
        have hc : β * (2 : ℝ) ^ (w + 2) * (2 : ℝ) ^ (-((w : ℤ) + 2)) = β := by
          rw [_root_.zpow_neg, show (w : ℤ) + 2 = ((w + 2 : ℕ) : ℤ) by push_cast; ring,
            zpow_natCast]
          field_simp
        linarith
      have h5 : α * (2 : ℝ) ^ (-((w : ℤ) + 1)) = 2 * (α * (2 : ℝ) ^ (-((w : ℤ) + 2))) := by
        rw [_root_.zpow_neg, _root_.zpow_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num; ring
      linarith
    have hrhs_eq : ∑ p : X × Y, Pmat p.1 p.2 * (-Ψ p.1 p.2) = matrixInner Pmat (-Ψ) := by
      simp only [matrixInner_eq_sum, Matrix.neg_apply, Fintype.sum_prod_type]
    linarith
  -- Upper bound `matrixInner Pmat (-Ψ) ≤ 4^{c'} * ‖Ψ‖ * √(|X||Y|)`.
  have hinner_hi : matrixInner Pmat (-Ψ) ≤
      (4 : ℝ) ^ c' * spectralNorm Ψ * Real.sqrt (Fintype.card X * Fintype.card Y) := by
    have h1 : matrixInner Pmat (-Ψ) ≤ realTraceNorm Pmat * spectralNorm Ψ := by
      simpa [spectralNorm_neg] using matrixInner_le_realTraceNorm_mul_spectralNorm Pmat (-Ψ)
    have h2 : realTraceNorm Pmat ≤ (4 : ℝ) ^ c' * Real.sqrt (Fintype.card X * Fintype.card Y) := by
      rw [← hAB]
      exact (realTraceNorm_mul_le_frobeniusNorm A B).trans hnorm
    have := mul_le_mul_of_nonneg_right h2 (spectralNorm_nonneg Ψ)
    linarith
  refine ⟨c', hc0, hc'_le, ?_⟩
  have hcomb : α / (spectralNorm Ψ * Real.sqrt (Fintype.card X * Fintype.card Y)) ≤
      (2 : ℝ) ^ (2 * (c' : ℝ) + (w : ℝ) + 2) := by
    rw [div_le_iff₀ (mul_pos hspec_pos hcard_pos)]
    have hle := hinner_lo.trans hinner_hi
    have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ (2 : ℝ) ^ (w + 2) by positivity)
    have hcancel : α * (2 : ℝ) ^ (-((w : ℤ) + 2)) * (2 : ℝ) ^ (w + 2) = α := by
      rw [_root_.zpow_neg, show (w : ℤ) + 2 = ((w + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      field_simp
    have hpow : (4 : ℝ) ^ c' * (2 : ℝ) ^ (w + 2) = (2 : ℝ) ^ (2 * (c' : ℝ) + (w : ℝ) + 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← pow_add, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    rw [hcancel] at hmul
    calc α ≤ (4 : ℝ) ^ c' * spectralNorm Ψ * Real.sqrt (Fintype.card X * Fintype.card Y) *
            (2 : ℝ) ^ (w + 2) := hmul
      _ = (4 : ℝ) ^ c' * (2 : ℝ) ^ (w +
        2) * (spectralNorm Ψ * Real.sqrt (Fintype.card X * Fintype.card Y)) := by ring
      _ = (2 : ℝ) ^ (2 * (c' : ℝ) + (w : ℝ) +
        2) * (spectralNorm Ψ * Real.sqrt (Fintype.card X * Fintype.card Y)) := by
          rw [hpow]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos hα_pos (mul_pos hspec_pos hcard_pos)) hcomb
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog

/-- Sharp repair of **Lemma 5.2** (`l:pattern-matrix-method`, `qma-cc-batch-ver.tex:12-21`):
under the same hypotheses as `pattern_matrix_method_exact` together with `2 * (w + 2) ≤ Q`,
`P.comm ≥ (1 / 9600) * min (Q / max w 1) (Q / max (log₂(1/α)) 1)`. -/
theorem pattern_matrix_method {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (F : X × Y → Bool) (Ψ : Matrix X Y ℝ) (hΨ1 : matrixL1Norm Ψ = 1)
    {w : ℕ} (P : QuantumCommProtocol X Y w) (hP : P.Computes F (1 / 3) (1 / 3))
    (hα_pos : 0 < ∑ p : X × Y with F p = true ∧ Ψ p.1 p.2 ≤ 0, |Ψ p.1 p.2|)
    (hspec_pos : 0 < spectralNorm Ψ)
    (hw_cond : (∑ p : X × Y with F p = true ∧ 0 < Ψ p.1 p.2, |Ψ p.1 p.2|) *
        (2 : ℝ) ^ (w + 2) ≤
        ∑ p : X × Y with F p = true ∧ Ψ p.1 p.2 ≤ 0, |Ψ p.1 p.2|)
    (hQ : 2 * ((w : ℝ) + 2) ≤
      Real.logb 2 ((∑ p : X × Y with F p = true ∧ Ψ p.1 p.2 ≤ 0, |Ψ p.1 p.2|) /
        (spectralNorm Ψ * Real.sqrt (Fintype.card X * Fintype.card Y)))) :
    (1 / 9600 : ℝ) * min
      (Real.logb 2 ((∑ p : X × Y with F p = true ∧ Ψ p.1 p.2 ≤ 0, |Ψ p.1 p.2|) /
        (spectralNorm Ψ * Real.sqrt (Fintype.card X * Fintype.card Y))) / max (w : ℝ) 1)
      (Real.logb 2 ((∑ p : X × Y with F p = true ∧ Ψ p.1 p.2 ≤ 0, |Ψ p.1 p.2|) /
        (spectralNorm Ψ * Real.sqrt (Fintype.card X * Fintype.card Y))) /
        max (Real.logb 2 (1 / (∑ p : X × Y with F p = true ∧ Ψ p.1 p.2 ≤ 0, |Ψ p.1 p.2|))) 1) ≤
      (P.comm : ℝ) := by
  set α : ℝ := ∑ p : X × Y with F p = true ∧ Ψ p.1 p.2 ≤ 0, |Ψ p.1 p.2|
  set Q : ℝ := Real.logb 2 (α / (spectralNorm Ψ * Real.sqrt (Fintype.card X * Fintype.card Y)))
  obtain ⟨c', hc0, hc'_le, hQ_le⟩ :=
    pattern_matrix_method_exact F Ψ hΨ1 P hP hα_pos hspec_pos hw_cond
  have hQ_pos : 4 ≤ Q := by linarith
  have hc'_ge : Q / 4 ≤ (c' : ℝ) := by linarith
  have hα_le1 : α ≤ 1 := by
    rw [← hΨ1, matrixL1Norm_eq_sum, ← Fintype.sum_prod_type']
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  have hlog_inv_nn : 0 ≤ Real.logb 2 (1 / α) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hα_pos]; linarith)
  have hlog_δ : Real.log (1 / (α * (2 : ℝ) ^ (-((w : ℤ) + 2)))) ≤
      Real.log 2 * (Real.logb 2 (1 / α) + (w : ℝ) + 2) := by
    have h1 : 1 / (α * (2 : ℝ) ^ (-((w : ℤ) + 2))) = (1 / α) * (2 : ℝ) ^ (w + 2) := by
      rw [_root_.zpow_neg, show (w : ℤ) + 2 = ((w + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      field_simp
    rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      show Real.log (1 / α) = Real.log 2 * Real.logb 2 (1 / α) by
        rw [Real.logb]; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']]
    push_cast; ring_nf; exact le_rfl
  have hlog2_lt : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hceil_le : (⌈288 * Real.log (1 / (α * (2 : ℝ) ^ (-((w : ℤ) + 2))))⌉₊ : ℝ) + 1 ≤
      600 * (max (w : ℝ) 1 + max (Real.logb 2 (1 / α)) 1) := by
    have h1 : 288 * Real.log (1 / (α * (2 : ℝ) ^ (-((w : ℤ) + 2)))) ≤
        288 * (Real.logb 2 (1 / α) + (w : ℝ) + 2) := by
      have hlog_nn : 0 ≤ Real.logb 2 (1 / α) + (w : ℝ) + 2 := by positivity
      have := mul_le_mul_of_nonneg_right hlog2_lt hlog_nn
      linarith
    have h2 : (⌈288 * Real.log (1 / (α * (2 : ℝ) ^ (-((w : ℤ) + 2))))⌉₊ : ℝ) ≤
        288 * (Real.logb 2 (1 / α) + (w : ℝ) + 2) + 1 := by
      have hnn : 0 ≤ 288 * Real.log (1 / (α * (2 : ℝ) ^ (-((w : ℤ) + 2)))) := by
        have hge1 : 1 ≤ 1 / (α * (2 : ℝ) ^ (-((w : ℤ) + 2))) := by
          rw [le_div_iff₀ (by positivity)]
          have hpow : (2 : ℝ) ^ (-((w : ℤ) + 2)) ≤ 1 :=
            (zpow_le_zpow_right₀ (by norm_num) (by omega : -((w : ℤ) + 2) ≤ 0)).trans (by norm_num)
          nlinarith
        exact mul_nonneg (by norm_num) (Real.log_nonneg hge1)
      exact (Nat.ceil_lt_add_one hnn).le.trans (by linarith)
    have hw_m : (w : ℝ) ≤ max (w : ℝ) 1 := le_max_left _ _
    have h1_m : (1 : ℝ) ≤ max (w : ℝ) 1 := le_max_right _ _
    have hl_m : Real.logb 2 (1 / α) ≤ max (Real.logb 2 (1 / α)) 1 := le_max_left _ _
    have h1_l : (1 : ℝ) ≤ max (Real.logb 2 (1 / α)) 1 := le_max_right _ _
    linarith
  have hc'_r : (c' : ℝ) ≤ 1200 * (P.comm : ℝ) * (max (w : ℝ) 1 + max (Real.logb 2 (1 / α)) 1) := by
    have hc'_cast : (c' : ℝ) ≤ 2 * (P.comm : ℝ) *
        ((⌈288 * Real.log (1 / (α * (2 : ℝ) ^ (-((w : ℤ) + 2))))⌉₊ : ℝ) + 1) := by
      exact_mod_cast hc'_le
    have hmul := mul_le_mul_of_nonneg_left hceil_le (show (0 : ℝ) ≤ 2 * (P.comm : ℝ) by positivity)
    linarith
  have hsum_le : max (w : ℝ) 1 + max (Real.logb 2 (1 / α)) 1 ≤
      2 * max (max (w : ℝ) 1) (max (Real.logb 2 (1 / α)) 1) := by
    linarith [le_max_left (max (w : ℝ) 1) (max (Real.logb 2 (1 / α)) 1),
      le_max_right (max (w : ℝ) 1) (max (Real.logb 2 (1 / α)) 1)]
  have hQ_upper : Q ≤ 9600 * (P.comm : ℝ) * max (max (w : ℝ) 1) (max (Real.logb 2 (1 / α)) 1) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1200 * (P.comm : ℝ) by positivity)
    linarith
  have hmin_eq : min (Q / max (w : ℝ) 1) (Q / max (Real.logb 2 (1 / α)) 1) =
      Q / max (max (w : ℝ) 1) (max (Real.logb 2 (1 / α)) 1) := by
    by_cases hcmp : max (w : ℝ) 1 ≤ max (Real.logb 2 (1 / α)) 1
    · rw [max_eq_right hcmp, min_eq_right]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) hcmp
    · push Not at hcmp
      rw [max_eq_left hcmp.le, min_eq_left]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) hcmp.le
  rw [hmin_eq, mul_div_assoc', div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hQ_upper (by norm_num : (0 : ℝ) ≤ 1 / 9600)).trans_eq (by ring)

/-- Compiling counterexample to the literal unconstrained statement of **Lemma 5.2**
(`l:pattern-matrix-method`, `qma-cc-batch-ver.tex:12-21`): for `X = Y = Fin 10`, `F ≡ true`,
`Ψ = (10 I - 5 J) / 500`, we have `‖Ψ‖₁ = 1`, `α = 9/10`, `β = 1/10`, `0 ≤ log₂(α/β) - 2`,
`Q ≥ log₂(9/8) > 0`, yet `F` is computed by a `w = 0`, `c = 0` `QuantumCommProtocol`,
refuting `c ≥ min(Ω(Q/w), Ω(Q/log(1/α)))` when `Q < 2 (w + 2)`. -/
theorem pattern_matrix_method_unconstrained_counterexample :
    ∃ (Ψ : Matrix (Fin 10) (Fin 10) ℝ) (P : QuantumCommProtocol (Fin 10) (Fin 10) 0),
      matrixL1Norm Ψ = 1 ∧
      (∑ p : Fin 10 × Fin 10 with (fun _ : Fin 10 × Fin 10 => true) p = true ∧ Ψ p.1 p.2 ≤ 0,
        |Ψ p.1 p.2|) = 9 / 10 ∧
      (∑ p : Fin 10 × Fin 10 with (fun _ : Fin 10 × Fin 10 => true) p = true ∧ 0 < Ψ p.1 p.2,
        |Ψ p.1 p.2|) = 1 / 10 ∧
      (0 : ℝ) ≤ Real.logb 2 ((9 / 10 : ℝ) / (1 / 10 : ℝ)) - 2 ∧
      0 < Real.logb 2 ((9 / 10 : ℝ) /
        (spectralNorm Ψ * Real.sqrt (Fintype.card (Fin 10) * Fintype.card (Fin 10)))) ∧
      P.Computes (fun _ => true) (1 / 3) (1 / 3) ∧
      P.comm = 0 := by
  classical
  let Ψ : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j => if i = j then 1 / 100 else -(1 / 100)
  let P : QuantumCommProtocol (Fin 10) (Fin 10) 0 :=
    { WorkA := Unit
      WorkB := Unit
      EntA := Unit
      EntB := Unit
      comm := 0
      speaker := fun r => Fin.elim0 r
      aliceU := fun r => Fin.elim0 r
      bobU := fun r => Fin.elim0 r
      finalBobU := fun _ => LinearIsometryEquiv.refl ℂ _
      initA := ()
      initB := ()
      entState := WithLp.toLp 2 fun _ => 1
      norm_entState := by simp [EuclideanSpace.norm_eq]
      accept := Finset.univ }
  have hl1 : matrixL1Norm Ψ = 1 := by
    have hpt : ∀ i j : Fin 10, |Ψ i j| = (1 / 100 : ℝ) := fun i j => by
      simp only [Ψ, Matrix.of_apply]; split_ifs <;> norm_num
    simp only [matrixL1Norm_eq_sum, hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have hα : (∑ p : Fin 10 × Fin 10 with (fun _ : Fin 10 × Fin 10 => true) p = true ∧ Ψ p.1 p.2 ≤ 0,
      |Ψ p.1 p.2|) = 9 / 10 := by
    have hfilt : (Finset.univ.filter fun p : Fin 10 × Fin 10 => true = true ∧ Ψ p.1 p.2 ≤ 0) =
        Finset.univ.filter fun p : Fin 10 × Fin 10 => p.1 ≠ p.2 := by
      ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ψ, Matrix.of_apply]
      by_cases h : i = j <;> simp [h]
    rw [hfilt]
    have hpt : ∀ p ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 => p.1 ≠ p.2),
        |Ψ p.1 p.2| = (1 / 100 : ℝ) := fun p _ => by
      simp only [Ψ, Matrix.of_apply]; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have hcard : #(Finset.univ.filter fun p : Fin 10 × Fin 10 => p.1 ≠ p.2) = 90 := by
      have htot := Finset.card_filter_add_card_filter_not (s :=
        (Finset.univ : Finset (Fin 10 × Fin 10)))
        (fun p => p.1 = p.2)
      have hne_eq : #(Finset.univ.filter fun p : Fin 10 × Fin 10 => p.1 ≠ p.2) =
          #(Finset.univ.filter fun p : Fin 10 × Fin 10 => ¬ p.1 = p.2) := rfl
      have heq : #(Finset.univ.filter fun p : Fin 10 × Fin 10 => p.1 = p.2) = 10 := by
        have hbij : (Finset.univ.filter fun p : Fin 10 × Fin 10 => p.1 = p.2) =
            Finset.univ.image (fun i : Fin 10 => (i, i)) := by
          ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.mk.injEq]; constructor
          · intro h; exact ⟨i, rfl, h⟩
          · rintro ⟨k, rfl, rfl⟩; rfl
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]
      have huniv : #(Finset.univ : Finset (Fin 10 × Fin 10)) = 100 := by simp
      omega
    rw [hcard]; norm_num
  have hβ : (∑ p : Fin 10 × Fin 10 with (fun _ : Fin 10 × Fin 10 => true) p = true ∧ 0 < Ψ p.1 p.2,
      |Ψ p.1 p.2|) = 1 / 10 := by
    have hfilt : (Finset.univ.filter fun p : Fin 10 × Fin 10 => true = true ∧ 0 < Ψ p.1 p.2) =
        Finset.univ.filter fun p : Fin 10 × Fin 10 => p.1 = p.2 := by
      ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ψ, Matrix.of_apply]
      by_cases h : i = j <;> simp [h]
    rw [hfilt]
    have hpt : ∀ p ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 => p.1 = p.2),
        |Ψ p.1 p.2| = (1 / 100 : ℝ) := fun p _ => by
      simp only [Ψ, Matrix.of_apply]; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have heq : #(Finset.univ.filter fun p : Fin 10 × Fin 10 => p.1 = p.2) = 10 := by
      have hbij : (Finset.univ.filter fun p : Fin 10 × Fin 10 => p.1 = p.2) =
          Finset.univ.image (fun i : Fin 10 => (i, i)) := by
        ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]; constructor
        · intro h; exact ⟨i, rfl, h⟩
        · rintro ⟨k, rfl, rfl⟩; rfl
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    rw [heq]; norm_num
  have hw_ok : (0 : ℝ) ≤ Real.logb 2 ((9 / 10 : ℝ) / (1 / 10 : ℝ)) - 2 := by
    have h1 : (9 / 10 : ℝ) / (1 / 10 : ℝ) = 9 := by norm_num
    rw [h1, sub_nonneg]
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.logb_pow]; simp
      _ = Real.logb 2 4 := by norm_num
      _ ≤ Real.logb 2 9 := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hspec_le : spectralNorm Ψ ≤ 2 / 25 := by
    refine spectralNorm_le_of_mulVec_le (by norm_num) fun v => ?_
    have hsq : ‖Matrix.toEuclideanLin Ψ v‖ ^ 2 ≤ ((2 / 25 : ℝ) * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      have hmul : ∀ i : Fin 10, (Matrix.toEuclideanLin Ψ v).ofLp i =
          (1 / 50 : ℝ) * v.ofLp i - (1 / 100 : ℝ) * ∑ j : Fin 10, v.ofLp j := by
        intro i
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Ψ, Matrix.of_apply]
        have hsplit : ∑ j : Fin 10, (if i = j then (1 / 100 : ℝ) else -(1 / 100)) * v.ofLp j =
            ∑ j : Fin 10, ((if i =
              j then (1 / 50 : ℝ) else 0) * v.ofLp j - (1 / 100 : ℝ) * v.ofLp j) :=
          Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · simp
      set s : ℝ := ∑ j : Fin 10, v.ofLp j
      have hsum_eq : ∑ i : Fin 10, ‖(Matrix.toEuclideanLin Ψ v).ofLp i‖ ^ 2 =
          (1 / 2500 : ℝ) * (∑ i : Fin 10, (v.ofLp i) ^ 2) + (3 / 5000 : ℝ) * s ^ 2 := by
        simp_rw [hmul, Real.norm_eq_abs, sq_abs]
        have hexp : ∑ i : Fin 10, ((1 / 50 : ℝ) * v.ofLp i - (1 / 100 : ℝ) * s) ^ 2 =
            (1 / 2500 : ℝ) * (∑ i : Fin 10, (v.ofLp i) ^ 2) -
              (1 / 2500 : ℝ) * s * (∑ i : Fin 10, v.ofLp i) +
            (1 / 10000 : ℝ) * (10 : ℝ) * s ^ 2 := by
          have h1 : ∀ i : Fin 10, ((1 / 50 : ℝ) * v.ofLp i - (1 / 100 : ℝ) * s) ^ 2 =
              (1 / 2500 : ℝ) * (v.ofLp i) ^ 2 - (1 / 2500 : ℝ) * s * v.ofLp i +
                (1 / 10000 : ℝ) * s ^ 2 :=
            fun i => by ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        rw [hexp]; simp only [s]; ring
      have hcs : s ^ 2 ≤ 10 * ∑ i : Fin 10, (v.ofLp i) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 10))
          (fun _ => (1 : ℝ)) (fun i => v.ofLp i)
        simpa [s, Finset.sum_const, Fintype.card_fin] using h
      rw [hsum_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg (Matrix.toEuclideanLin Ψ v), norm_nonneg v]
  have hspec_pos : 0 < spectralNorm Ψ := by
    by_contra h0
    have hz : spectralNorm Ψ = 0 := le_antisymm (not_lt.mp h0) (spectralNorm_nonneg Ψ)
    have hnorm0 : ‖Matrix.toEuclideanLin Ψ (EuclideanSpace.single 0 1)‖ = 0 := by
      have := spectralNorm_mulVec_le Ψ (EuclideanSpace.single 0 1)
      have hle : ‖Matrix.toEuclideanLin Ψ (EuclideanSpace.single 0 1)‖ ≤ 0 := by
        simpa [hz] using this
      exact le_antisymm hle (norm_nonneg _)
    have hcoord0 := norm_eq_zero.mp hnorm0
    have hc0 : (Matrix.toEuclideanLin Ψ (EuclideanSpace.single 0 1)).ofLp 0 = 0 := by
      rw [hcoord0]; rfl
    simp [Matrix.toLpLin_apply, Ψ] at hc0
    norm_num [Function.swap] at hc0
  have hQ_pos : 0 < Real.logb 2 ((9 / 10 : ℝ) /
      (spectralNorm Ψ * Real.sqrt (Fintype.card (Fin 10) * Fintype.card (Fin 10)))) := by
    refine Real.logb_pos (by norm_num) ?_
    rw [one_lt_div (mul_pos hspec_pos (Real.sqrt_pos.mpr (by simp)))]
    have hsqrt : Real.sqrt (Fintype.card (Fin 10) * Fintype.card (Fin 10)) = (10 : ℝ) := by
      simp [show (10 : ℝ) * 10 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    rw [hsqrt]; linarith
  have hP_comp : P.Computes (fun _ => true) (1 / 3) (1 / 3) := by
    refine ⟨fun x y _ => ?_, fun _ _ h => absurd h.symm Bool.false_ne_true⟩
    let u0 : BitString 0 := fun i => Fin.elim0 i
    let ψ0 : EuclideanSpace ℂ (BitString 0) := WithLp.toLp 2 fun _ => 1
    refine ⟨ψ0, by simp [ψ0, EuclideanSpace.norm_eq], ?_⟩
    have hacc : P.acceptProb x y ψ0 = 1 := by
      rw [QuantumCommProtocol.acceptProb_eq_sum_norm_sq,
        QuantumCommProtocol.finalState_eq_liftBob_runSteps]
      change ∑ p : P.Joint with (p.1.2, p.2) ∈ Finset.univ,
        ‖(P.liftBob (LinearIsometryEquiv.refl ℂ _)
          (P.runSteps x y 0 (P.initState ψ0))).ofLp p‖ ^ 2 = 1
      rw [QuantumCommProtocol.liftBob_refl, QuantumCommProtocol.runSteps_zero]
      simp only [QuantumCommProtocol.initState_apply, P, Finset.mem_univ, Finset.filter_true,
        mul_one]
      have hsum : ∑ p : (((Unit × Unit) × (BitString 0 × Unit × Unit)) × Bool),
          ‖(WithLp.toLp 2 fun p : (((Unit × Unit) × (BitString 0 × Unit × Unit)) × Bool) =>
            if p.1.1.1 = () ∧ p.1.2.2.1 = () ∧ p.2 = false then
              ψ0.ofLp p.1.2.1 else 0).ofLp p‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single ((((), ()), (u0, (), ())), false)]
        · simp [ψ0]
        · intro p _ hp
          by_cases hc : p.1.1.1 = () ∧ p.1.2.2.1 = () ∧ p.2 = false
          · exfalso; apply hp
            rcases p with ⟨⟨⟨⟨⟩, ⟨⟩⟩, ⟨u, ⟨⟩, ⟨⟩⟩⟩, m⟩
            simp only at hc
            rw [hc.2.2, Subsingleton.elim u u0]
          · have hne : p.2 ≠ false := fun h => hc ⟨rfl, rfl, h⟩
            simp [hne]
        · simp
      simpa using hsum
    rw [hacc]; norm_num
  exact ⟨Ψ, P, hl1, hα, hβ, hw_ok, hQ_pos, hP_comp, rfl⟩


end Papers.arxiv_2607_08888
