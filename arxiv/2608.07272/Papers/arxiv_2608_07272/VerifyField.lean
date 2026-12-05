module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youlong Ding, "Linear-Time Verification of
   Rings and Fields", arXiv:2608.07272, https://arxiv.org/abs/2608.07272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07272.VerifyRing
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Field Verification: Algorithm 4, Theorem 6.1, and Corollary 1.2

This module implements and certifies Algorithm 4 (`alg:field`, `main.tex:771-786`) of
Youlong Ding, *"Linear-Time Verification of Rings and Fields"* (`arXiv:2608.07272`), establishing
Theorem 6.1 (`thm:field`, `main.tex:748-751`), Corollary 1.2 (`cor:intro-field`,
`main.tex:124-126`), and a `Cslib.WordRAM.UniformLinearTime` certificate for finite field
verification.

## Main definitions

* `Papers.arxiv_2608_07272.findMulOneProg`: scans `u ∈ [n] \ {z}` for a multiplicative identity
  `M(u, x) = M(x, u) = x` in `O(n²)` operations (Algorithm 4, line 3).
* `Papers.arxiv_2608_07272.checkMulCommProg`: checks `M(x, y) = M(y, x)` for all `x, y ∈ [n]`
  in `O(n²)` operations (Algorithm 4, line 4).
* `Papers.arxiv_2608_07272.checkMulInvProg`: checks `∃ y, M(x, y) = u` for every `x ∈ [n] \ {z}`
  in `O(n²)` operations (Algorithm 4, lines 5–7).
* `Papers.arxiv_2608_07272.verifyFieldCore`, `Papers.arxiv_2608_07272.verifyFieldProg`:
  complete Word-RAM implementation of Algorithm 4 (`alg:field`).

## Main results

* `Papers.arxiv_2608_07272.verifyFieldCore_spec`: exact soundness and completeness of Algorithm 4
  (`res = 1 ↔ IsFieldTable A M`).
* `Papers.arxiv_2608_07272.thm_field`: Theorem 6.1 (`thm:field`, `main.tex:748-751`).
* `Papers.arxiv_2608_07272.cor_intro_field`: Corollary 1.2 (`cor:intro-field`,
  `main.tex:124-126`).
* `Papers.arxiv_2608_07272.uniformLinearTime_field`: `UniformLinearTime .standard` certificate
  for finite field verification.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ### 1. Field Table Characterization Helper -/

private structure FieldCarrier (n : ℕ) where
  val : Fin n

private theorem isFieldTable_iff_parts {n : ℕ} (A M : Fin n → Fin n → Fin n) :
    IsFieldTable A M ↔
      IsRingTable A M ∧
      (∀ x y, M x y = M y x) ∧
      ∃ z u : Fin n,
        (∀ x, A x z = x ∧ A z x = x) ∧
        u ≠ z ∧
        (∀ x, M u x = x ∧ M x u = x) ∧
        ∀ x, x ≠ z → ∃ y, M x y = u := by
  classical
  rw [isFieldTable_iff_nonempty_field]
  constructor
  · rintro ⟨F, hA, hM⟩
    have h10 : F.one ≠ F.zero := by
      intro h
      obtain ⟨a, b, hab⟩ := F.exists_pair_ne
      apply hab
      calc a = F.mul F.one a := (F.one_mul a).symm
        _ = F.mul F.zero a := by rw [h]
        _ = F.zero := F.zero_mul a
        _ = F.mul F.zero b := (F.zero_mul b).symm
        _ = F.mul F.one b := by rw [h]
        _ = b := F.one_mul b
    refine ⟨(isRingTable_iff_nonempty_nonUnitalRing A M).mpr ⟨F.toNonUnitalRing, hA, hM⟩,
      fun x y => by simp only [← hM]; exact F.mul_comm x y,
      F.zero, F.one,
      fun x => by simp only [← hA]; exact ⟨F.add_zero x, F.zero_add x⟩,
      h10,
      fun x => by simp only [← hM]; exact ⟨F.one_mul x, F.mul_one x⟩,
      fun x hx => ⟨F.inv x, by simp only [← hM]; exact F.mul_inv_cancel x hx⟩⟩
  · rintro ⟨hRing, hComm, z, u, hz, huz, hu, hinv⟩
    obtain ⟨R, hA, hM⟩ := (isRingTable_iff_nonempty_nonUnitalRing A M).mp hRing
    have hzR : z = R.zero := by
      calc z = A z R.zero := by rw [← hA]; exact (R.add_zero z).symm
        _ = R.zero := (hz R.zero).2
    subst hzR
    let invFn : Fin n → Fin n := fun x =>
      if hx : x = R.zero then R.zero else Classical.choose (hinv x hx)
    have hinv_spec : ∀ x, x ≠ R.zero → M x (invFn x) = u := fun x hx => by
      have heq : invFn x = Classical.choose (hinv x hx) := dite_eq_right (fun h => absurd h hx)
      rw [heq]; exact Classical.choose_spec (hinv x hx)
    let e : Fin n ≃ FieldCarrier n :=
      ⟨FieldCarrier.mk, FieldCarrier.val, fun _ => rfl, fun _ => rfl⟩
    let G0 : AddCommGroup (FieldCarrier n) :=
      { add := fun x y => ⟨A x.val y.val⟩
        zero := ⟨R.zero⟩
        neg := fun x => ⟨R.neg x.val⟩
        sub := fun x y => ⟨R.sub x.val y.val⟩
        sub_eq_add_neg := fun x y => congrArg FieldCarrier.mk
          (by change R.sub x.val y.val = A x.val (R.neg y.val)
              rw [← hA]; exact R.sub_eq_add_neg x.val y.val)
        add_assoc := fun x y w => congrArg FieldCarrier.mk
          (by change A (A x.val y.val) w.val = A x.val (A y.val w.val)
              simp only [← hA]; exact R.add_assoc x.val y.val w.val)
        zero_add := fun x => congrArg FieldCarrier.mk
          (by change A R.zero x.val = x.val; rw [← hA]; exact R.zero_add x.val)
        add_zero := fun x => congrArg FieldCarrier.mk
          (by change A x.val R.zero = x.val; rw [← hA]; exact R.add_zero x.val)
        add_comm := fun x y => congrArg FieldCarrier.mk
          (by simp only [← hA]; exact R.add_comm x.val y.val)
        neg_add_cancel := fun x => congrArg FieldCarrier.mk
          (by change A (R.neg x.val) x.val = R.zero; rw [← hA]; exact R.neg_add_cancel x.val)
        nsmul := fun k x => ⟨R.nsmul k x.val⟩
        nsmul_zero := fun x => congrArg FieldCarrier.mk (R.nsmul_zero x.val)
        nsmul_succ := fun k x => congrArg FieldCarrier.mk
          (by change R.nsmul (k + 1) x.val = A (R.nsmul k x.val) x.val
              rw [← hA]; exact R.nsmul_succ k x.val)
        zsmul := fun k x => ⟨R.zsmul k x.val⟩
        zsmul_zero' := fun x => congrArg FieldCarrier.mk (R.zsmul_zero' x.val)
        zsmul_succ' := fun k x => congrArg FieldCarrier.mk
          (by change R.zsmul (Int.ofNat (k + 1)) x.val = A (R.zsmul (Int.ofNat k) x.val) x.val
              rw [← hA]; exact R.zsmul_succ' k x.val)
        zsmul_neg' := fun k x => congrArg FieldCarrier.mk (R.zsmul_neg' k x.val) }
    let _ : AddCommGroup (FieldCarrier n) := G0
    let _ : One (FieldCarrier n) := ⟨⟨u⟩⟩
    let _ : Mul (FieldCarrier n) := ⟨fun x y => ⟨M x.val y.val⟩⟩
    let _ : Inv (FieldCarrier n) := ⟨fun x => ⟨invFn x.val⟩⟩
    let CR0 : CommRing (FieldCarrier n) :=
      { G0 with
        mul := fun x y => ⟨M x.val y.val⟩
        one := ⟨u⟩
        mul_assoc := fun x y w => congrArg FieldCarrier.mk
          (by change M (M x.val y.val) w.val = M x.val (M y.val w.val)
              simp only [← hM]; exact R.mul_assoc x.val y.val w.val)
        one_mul := fun x => congrArg FieldCarrier.mk (hu x.val).1
        mul_one := fun x => congrArg FieldCarrier.mk (hu x.val).2
        mul_comm := fun x y => congrArg FieldCarrier.mk (hComm x.val y.val)
        left_distrib := fun x y w => congrArg FieldCarrier.mk
          (by change M x.val (A y.val w.val) = A (M x.val y.val) (M x.val w.val)
              simp only [← hA, ← hM]; exact R.left_distrib x.val y.val w.val)
        right_distrib := fun x y w => congrArg FieldCarrier.mk
          (by change M (A x.val y.val) w.val = A (M x.val w.val) (M y.val w.val)
              simp only [← hA, ← hM]; exact R.right_distrib x.val y.val w.val)
        zero_mul := fun x => congrArg FieldCarrier.mk
          (by change M R.zero x.val = R.zero; rw [← hM]; exact R.zero_mul x.val)
        mul_zero := fun x => congrArg FieldCarrier.mk
          (by change M x.val R.zero = R.zero; rw [← hM]; exact R.mul_zero x.val)
        npow := npowRec
        npow_zero := fun _ => rfl
        npow_succ := fun _ _ => rfl }
    let F0 : Field (FieldCarrier n) :=
      { CR0 with
        inv := fun x => ⟨invFn x.val⟩
        div := fun x y => ⟨M x.val (invFn y.val)⟩
        div_eq_mul_inv := fun _ _ => rfl
        exists_pair_ne := ⟨⟨u⟩, ⟨R.zero⟩, fun h => huz (congrArg FieldCarrier.val h)⟩
        mul_inv_cancel := fun x hx =>
          congrArg FieldCarrier.mk (hinv_spec x.val (fun h => hx (congrArg FieldCarrier.mk h)))
        inv_zero := congrArg FieldCarrier.mk (by change invFn R.zero = R.zero; simp [invFn])
        zpow := zpowRec
        zpow_zero' := fun _ => rfl
        zpow_succ' := fun _ _ => rfl
        zpow_neg' := fun _ _ => rfl
        nnqsmul := _
        nnqsmul_def := fun _ _ => rfl
        qsmul := _
        qsmul_def := fun _ _ => rfl }
    let F : Field (Fin n) :=
      { add := A
        zero := R.zero
        neg := R.neg
        sub := R.sub
        sub_eq_add_neg := fun x y => congrArg FieldCarrier.val (F0.sub_eq_add_neg (e x) (e y))
        add_assoc := fun x y w => congrArg FieldCarrier.val (F0.add_assoc (e x) (e y) (e w))
        zero_add := fun x => congrArg FieldCarrier.val (F0.zero_add (e x))
        add_zero := fun x => congrArg FieldCarrier.val (F0.add_zero (e x))
        add_comm := fun x y => congrArg FieldCarrier.val (F0.add_comm (e x) (e y))
        neg_add_cancel := fun x => congrArg FieldCarrier.val (F0.neg_add_cancel (e x))
        nsmul := R.nsmul
        nsmul_zero := R.nsmul_zero
        nsmul_succ := fun k x => congrArg FieldCarrier.val (F0.nsmul_succ k (e x))
        zsmul := R.zsmul
        zsmul_zero' := R.zsmul_zero'
        zsmul_succ' := fun k x => congrArg FieldCarrier.val (F0.zsmul_succ' k (e x))
        zsmul_neg' := fun k x => congrArg FieldCarrier.val (F0.zsmul_neg' k (e x))
        mul := M
        one := u
        mul_assoc := fun x y w => congrArg FieldCarrier.val (F0.mul_assoc (e x) (e y) (e w))
        one_mul := fun x => (hu x).1
        mul_one := fun x => (hu x).2
        mul_comm := hComm
        left_distrib := fun x y w => congrArg FieldCarrier.val (F0.left_distrib (e x) (e y) (e w))
        right_distrib := fun x y w => congrArg FieldCarrier.val (F0.right_distrib (e x) (e y) (e w))
        zero_mul := fun x => congrArg FieldCarrier.val (F0.zero_mul (e x))
        mul_zero := fun x => congrArg FieldCarrier.val (F0.mul_zero (e x))
        inv := invFn
        div := fun x y => M x (invFn y)
        div_eq_mul_inv := fun _ _ => rfl
        exists_pair_ne := ⟨u, R.zero, huz⟩
        mul_inv_cancel := fun x hx => hinv_spec x hx
        inv_zero := by change invFn R.zero = R.zero; simp [invFn]
        natCast := fun k => (F0.natCast k).val
        natCast_zero := congrArg FieldCarrier.val F0.natCast_zero
        natCast_succ := fun k => congrArg FieldCarrier.val (F0.natCast_succ k)
        intCast := fun k => (F0.intCast k).val
        intCast_ofNat := fun k => congrArg FieldCarrier.val (F0.intCast_ofNat k)
        intCast_negSucc := fun k => congrArg FieldCarrier.val (F0.intCast_negSucc k)
        npow := fun k x => (F0.npow k (e x)).val
        npow_zero := fun x => congrArg FieldCarrier.val (F0.npow_zero (e x))
        npow_succ := fun k x => congrArg FieldCarrier.val (F0.npow_succ k (e x))
        zpow := fun k x => (F0.zpow k (e x)).val
        zpow_zero' := fun x => congrArg FieldCarrier.val (F0.zpow_zero' (e x))
        zpow_succ' := fun k x => congrArg FieldCarrier.val (F0.zpow_succ' k (e x))
        zpow_neg' := fun k x => congrArg FieldCarrier.val (F0.zpow_neg' k (e x))
        nnqsmul := fun q x => (F0.nnqsmul q (e x)).val
        nnqsmul_def := fun q x => congrArg FieldCarrier.val (F0.nnqsmul_def q (e x))
        qsmul := fun q x => (F0.qsmul q (e x)).val
        qsmul_def := fun q x => congrArg FieldCarrier.val (F0.qsmul_def q (e x)) }
    exact ⟨F, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ### 2. Field Subroutines (Algorithm 4 Lines 3–7) -/

/-- Inner loop step of `findMulOneProg`: checks `M(u, x) = x` and `M(x, u) = x`. -/
@[expose] def checkOneInnerStep : ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | ((n, u), (x, ok)) => do
    let _ ← Memory.read 0
    if ok = 1 then do
      let mux ← Memory.read (mulAddr n u x)
      let mxu ← Memory.read (mulAddr n x u)
      if mux = x ∧ mxu = x then pure (x + 1, 1)
      else pure (x + 1, 0)
    else pure (x + 1, 0)

/-- Outer loop step of `findMulOneProg`: tests candidate multiplicative identity `u ≠ z`. -/
@[expose] def findMulOneOuterStep : ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((n, z), (u, (found, oneVal))) => do
    let _ ← Memory.read 0
    if found = 0 then
      if u ≠ z then do
        let st ← iterate checkOneInnerStep (n, u) n (0, 1)
        if st.2 = 1 then pure (u + 1, (1, u))
        else pure (u + 1, (0, 0))
      else pure (u + 1, (0, 0))
    else pure (u + 1, (1, oneVal))

/-- Algorithm 4 line 3 (`main.tex:778-779`): searches `u ∈ [n] \ {z}` for a multiplicative
identity `M(u, x) = M(x, u) = x` for all `x ∈ [n]`, returning `(1, u)` if found or `(0, 0)`. -/
@[expose] def findMulOneProg : (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (n, z) => do
    if 1 ≤ n ∧ z < n then do
      let st ← iterate findMulOneOuterStep (n, z) n (0, (0, 0))
      pure st.2
    else pure (0, 0)

/-- Inner loop step of `checkMulCommProg`: checks `M(x, y) = M(y, x)`. -/
@[expose] def checkMulCommInner : ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | ((n, x), (y, ok)) => do
    let _ ← Memory.read 0
    if ok = 1 then do
      let mxy ← Memory.read (mulAddr n x y)
      let myx ← Memory.read (mulAddr n y x)
      if mxy = myx then pure (y + 1, 1)
      else pure (y + 1, 0)
    else pure (y + 1, 0)

/-- Outer loop step of `checkMulCommProg`: sweeps `y = 0, …, n - 1` for fixed `x`. -/
@[expose] def checkMulCommOuter : (ℕ × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (n, (x, ok)) => do
    let _ ← Memory.read 0
    if ok = 1 then do
      let st ← iterate checkMulCommInner (n, x) n (0, 1)
      pure (x + 1, st.2)
    else pure (x + 1, 0)

/-- Algorithm 4 line 4 (`main.tex:780`): checks `M(x, y) = M(y, x)` for all `x, y ∈ [n]` in
`O(n²)` operations. -/
@[expose] def checkMulCommProg : ℕ → Memory.Prog ℕ
  | n => do
    if 1 ≤ n then do
      let st ← iterate checkMulCommOuter n n (0, 1)
      pure st.2
    else pure 0

/-- Inner loop step of `checkMulInvProg`: scans `y` for a right inverse `M(x, y) = u`. -/
@[expose] def checkInvInner : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((n, u), x), (y, found)) => do
    let _ ← Memory.read 0
    if found = 0 then do
      let mxy ← Memory.read (mulAddr n x y)
      if mxy = u then pure (y + 1, 1)
      else pure (y + 1, 0)
    else pure (y + 1, 1)

/-- Outer loop step of `checkMulInvProg`: verifies every `x ≠ z` has a multiplicative inverse. -/
@[expose] def checkInvOuter : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((n, z), u), (x, ok)) => do
    let _ ← Memory.read 0
    if ok = 1 then
      if x ≠ z then do
        let st ← iterate checkInvInner ((n, u), x) n (0, 0)
        pure (x + 1, st.2)
      else pure (x + 1, 1)
    else pure (x + 1, 0)

/-- Algorithm 4 lines 5–7 (`main.tex:781-783`): verifies that every `x ∈ [n] \ {z}` admits
some `y ∈ [n]` with `M(x, y) = u` in `O(n²)` operations. -/
@[expose] def checkMulInvProg : ((ℕ × ℕ) × ℕ) → Memory.Prog ℕ
  | ((n, z), u) => do
    if 1 ≤ n ∧ z < n ∧ u < n then do
      let st ← iterate checkInvOuter ((n, z), u) n (0, 1)
      pure st.2
    else pure 0

/-- Complete Word-RAM implementation of Algorithm 4 (`alg:field`, `main.tex:771-786`):
runs Algorithm 3 (`verifyRingCore`), reads the certified additive identity `z = meta[1]`,
searches for a multiplicative identity `u ≠ z`, verifies commutativity of `M`, and checks
multiplicative inverses for all `x ≠ z`. -/
@[expose] def verifyFieldCore : (ℕ × ℕ) → Memory.Prog ℕ
  | (base, n) => do
    let okR ← verifyRingCore (base, n)
    if okR = 1 ∧ 1 ≤ n then do
      let z ← Memory.read (metaBase base n + 1)
      if z < n then do
        let resU ← findMulOneProg (n, z)
        if resU.1 = 1 ∧ resU.2 < n then do
          let okC ← checkMulCommProg n
          if okC = 1 then
            checkMulInvProg ((n, z), resU.2)
          else pure 0
        else pure 0
      else pure 0
    else pure 0

/-- Standalone Word-RAM entry point for Algorithm 4 (`alg:field`), reading `n` from cell `1`
and allocating `ringScratch n` dirty scratch words starting at `frontier = 2 + 2 * n²`. -/
@[expose] def verifyFieldProg : Unit → Memory.Prog ℕ
  | () => do
    let n ← Memory.read 1
    let base ← Memory.allocDirty (ringScratch n)
    verifyFieldCore (base, n)

/-! ### 3. Realization Certificates -/

private theorem checkOneInnerStep_realizes :
    Realizes .exact checkOneInnerStep
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (2 + 2 * (d.1.1 * d.1.1)) ∧ d.1.2 < d.1.1 ∧ d.2.1 < d.1.1)
      (fun _ _ => 0) := by
  unfold checkOneInnerStep
  realize
  all_goals
    rcases d with ⟨⟨n, u⟩, ⟨x, ok⟩⟩
    dsimp only at *
    exact h.1.of_le (by nlinarith)

private theorem findMulOneOuterStep_realizes :
    Realizes .exact findMulOneOuterStep
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ => Fits w (2 + 2 * (d.1.1 * d.1.1)) ∧ d.2.1 < d.1.1)
      (fun _ _ => 0) := by
  unfold findMulOneOuterStep
  realize [checkOneInnerStep_realizes]
  all_goals
    rcases d with ⟨⟨n, z⟩, ⟨u, ⟨found, oneVal⟩⟩⟩
    dsimp only at *
    first
    | exact h.1.of_le (by nlinarith)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × ℕ) _ => st.1 + rem = n) ?_ (n := n) (a := (0, 1)) (s := _)
         (Nat.zero_add _)
       intro rem ⟨x, ok⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h.1, h.2, by omega⟩, ?_⟩
       unfold checkOneInnerStep; dsimp only
       rw [clientResult_bind_read]
       by_cases h1 : ok = 1
       · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read]
         split_ifs <;> (rw [clientResult_pure]; dsimp only; omega)
       · rw [ite_eq_right h1, clientResult_pure]; dsimp only; omega)

theorem findMulOneProg_realizes :
    Realizes .exact findMulOneProg
      (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (2 + 2 * (d.1 * d.1)))
      (fun _ _ => 0) := by
  unfold findMulOneProg
  realize [findMulOneOuterStep_realizes]
  all_goals
    rcases d with ⟨n, z⟩
    dsimp only at *
    first
    | exact h.of_le (by omega)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × (ℕ × ℕ)) _ => st.1 + rem = n) ?_ (n := n) (a := (0, (0, 0))) (s := _)
         (Nat.zero_add _)
       intro rem ⟨u, ⟨found, oneVal⟩⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h, by omega⟩, ?_⟩
       unfold findMulOneOuterStep; dsimp only
       rw [clientResult_bind_read]
       by_cases h1 : found = 0
       · rw [ite_eq_left h1]
         by_cases h2 : u ≠ z
         · rw [ite_eq_left h2, clientResult_bind]
           split_ifs <;> (rw [clientResult_pure]; dsimp only; omega)
         · rw [ite_eq_right h2, clientResult_pure]; dsimp only; omega
       · rw [ite_eq_right h1, clientResult_pure]; dsimp only; omega)

private theorem checkMulCommInner_realizes :
    Realizes .exact checkMulCommInner
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (2 + 2 * (d.1.1 * d.1.1)) ∧ d.1.2 < d.1.1 ∧ d.2.1 < d.1.1)
      (fun _ _ => 0) := by
  unfold checkMulCommInner
  realize
  all_goals
    rcases d with ⟨⟨n, x⟩, ⟨y, ok⟩⟩
    dsimp only at *
    exact h.1.of_le (by nlinarith)

private theorem checkMulCommOuter_realizes :
    Realizes .exact checkMulCommOuter
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (2 + 2 * (d.1 * d.1)) ∧ d.2.1 < d.1)
      (fun _ _ => 0) := by
  unfold checkMulCommOuter
  realize [checkMulCommInner_realizes]
  all_goals
    rcases d with ⟨n, ⟨x, ok⟩⟩
    dsimp only at *
    first
    | exact h.1.of_le (by nlinarith)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × ℕ) _ => st.1 + rem = n) ?_ (n := n) (a := (0, 1)) (s := _)
         (Nat.zero_add _)
       intro rem ⟨y, ok'⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h.1, h.2, by omega⟩, ?_⟩
       unfold checkMulCommInner; dsimp only
       rw [clientResult_bind_read]
       by_cases h1 : ok' = 1
       · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read]
         split_ifs <;> (rw [clientResult_pure]; dsimp only; omega)
       · rw [ite_eq_right h1, clientResult_pure]; dsimp only; omega)

theorem checkMulCommProg_realizes :
    Realizes .exact checkMulCommProg
      (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (2 + 2 * (d * d)))
      (fun _ _ => 0) := by
  unfold checkMulCommProg
  realize [checkMulCommOuter_realizes]
  all_goals
    first
    | exact h.of_le (by omega)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × ℕ) _ => st.1 + rem = d) ?_ (n := d) (a := (0, 1)) (s := _)
         (Nat.zero_add _)
       intro rem ⟨x, ok⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h, by omega⟩, ?_⟩
       unfold checkMulCommOuter; dsimp only
       rw [clientResult_bind_read]
       by_cases h1 : ok = 1
       · rw [ite_eq_left h1, clientResult_bind, clientResult_pure]; dsimp only; omega
       · rw [ite_eq_right h1, clientResult_pure]; dsimp only; omega)

private theorem checkInvInner_realizes :
    Realizes .exact checkInvInner
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (2 + 2 * (d.1.1.1 * d.1.1.1)) ∧ d.1.2 < d.1.1.1 ∧ d.2.1 < d.1.1.1)
      (fun _ _ => 0) := by
  unfold checkInvInner
  realize
  all_goals
    rcases d with ⟨⟨⟨n, u⟩, x⟩, ⟨y, found⟩⟩
    dsimp only at *
    exact h.1.of_le (by nlinarith)

private theorem checkInvOuter_realizes :
    Realizes .exact checkInvOuter
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (2 + 2 * (d.1.1.1 * d.1.1.1)) ∧ d.2.1 < d.1.1.1)
      (fun _ _ => 0) := by
  unfold checkInvOuter
  realize [checkInvInner_realizes]
  all_goals
    rcases d with ⟨⟨⟨n, z⟩, u⟩, ⟨x, ok⟩⟩
    dsimp only at *
    first
    | exact h.1.of_le (by nlinarith)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × ℕ) _ => st.1 + rem = n) ?_ (n := n) (a := (0, 0)) (s := _)
         (Nat.zero_add _)
       intro rem ⟨y, found⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h.1, h.2, by omega⟩, ?_⟩
       unfold checkInvInner; dsimp only
       rw [clientResult_bind_read]
       by_cases h1 : found = 0
       · rw [ite_eq_left h1, clientResult_bind_read]
         split_ifs <;> (rw [clientResult_pure]; dsimp only; omega)
       · rw [ite_eq_right h1, clientResult_pure]; dsimp only; omega)

theorem checkMulInvProg_realizes :
    Realizes .exact checkMulInvProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (2 + 2 * (d.1.1 * d.1.1)))
      (fun _ _ => 0) := by
  unfold checkMulInvProg
  realize [checkInvOuter_realizes]
  all_goals
    rcases d with ⟨⟨n, z⟩, u⟩
    dsimp only at *
    first
    | exact h.of_le (by omega)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × ℕ) _ => st.1 + rem = n) ?_ (n := n) (a := (0, 1)) (s := _)
         (Nat.zero_add _)
       intro rem ⟨x, ok⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h, by omega⟩, ?_⟩
       unfold checkInvOuter; dsimp only
       rw [clientResult_bind_read]
       by_cases h1 : ok = 1
       · rw [ite_eq_left h1]
         by_cases h2 : x ≠ z
         · rw [ite_eq_left h2, clientResult_bind, clientResult_pure]; dsimp only; omega
         · rw [ite_eq_right h2, clientResult_pure]; dsimp only; omega
       · rw [ite_eq_right h1, clientResult_pure]; dsimp only; omega)

theorem verifyFieldCore_realizes :
    Realizes .exact verifyFieldCore
      (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        2 + 2 * (d.2 * d.2) ≤ d.1 ∧ Fits w (d.1 + ringScratch d.2))
      (fun _ _ => 0) := by
  unfold verifyFieldCore
  realize [verifyRingCore_realizes, findMulOneProg_realizes,
    checkMulCommProg_realizes, checkMulInvProg_realizes]
  all_goals
    rcases d with ⟨base, n⟩
    dsimp only at *
    first
    | omega
    | exact h.2.of_le (by grind)

theorem verifyFieldProg_realizes :
    Realizes .exact verifyFieldProg
      (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        2 + 2 * (s.mem 1 * s.mem 1) ≤ s.frontier ∧
        Fits w (s.frontier + ringScratch (s.mem 1)))
      (fun _ _ => 0) := by
  unfold verifyFieldProg
  realize [verifyFieldCore_realizes]
  all_goals
    first
    | exact h.1
    | exact h.2
    | exact h.2.of_le (by grind)

/-! ### 4. Read-Only State Preservation, ValidHistory & `O(n²)` Memory Cost -/

private theorem clientState_findMulOneProg (n z : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (findMulOneProg (n, z)) = s := by
  have hin : ∀ u a t, (Memory.spec 0).clientState t (checkOneInnerStep ((n, u), a)) = t :=
    fun u ⟨x, ok⟩ t => by
    unfold checkOneInnerStep; dsimp only
    rw [clientState_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientState_bind_read, clientState_bind_read]
      split_ifs <;> rw [clientState_pure]
    · rw [ite_eq_right h1, clientState_pure]
  have hout : ∀ a t, (Memory.spec 0).clientState t (findMulOneOuterStep ((n, z), a)) = t :=
    fun ⟨u, ⟨found, oneVal⟩⟩ t => by
    unfold findMulOneOuterStep; dsimp only
    rw [clientState_bind_read]
    by_cases h1 : found = 0
    · rw [ite_eq_left h1]
      by_cases h2 : u ≠ z
      · rw [ite_eq_left h2, clientState_bind]
        split_ifs <;>
          (rw [clientState_pure]; exact clientState_iterate_eq_of _ _ (hin u) n (0, 1) t)
      · rw [ite_eq_right h2, clientState_pure]
    · rw [ite_eq_right h1, clientState_pure]
  unfold findMulOneProg; dsimp only
  by_cases hc : 1 ≤ n ∧ z < n
  · rw [ite_eq_left hc, clientState_bind, clientState_pure]
    exact clientState_iterate_eq_of _ _ hout n (0, (0, 0)) s
  · rw [ite_eq_right hc, clientState_pure]

private theorem clientState_checkMulCommProg (n : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (checkMulCommProg n) = s := by
  have hin : ∀ x a t, (Memory.spec 0).clientState t (checkMulCommInner ((n, x), a)) = t :=
    fun x ⟨y, ok⟩ t => by
    unfold checkMulCommInner; dsimp only
    rw [clientState_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientState_bind_read, clientState_bind_read]
      split_ifs <;> rw [clientState_pure]
    · rw [ite_eq_right h1, clientState_pure]
  have hout : ∀ a t, (Memory.spec 0).clientState t (checkMulCommOuter (n, a)) = t :=
    fun ⟨x, ok⟩ t => by
    unfold checkMulCommOuter; dsimp only
    rw [clientState_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientState_bind, clientState_pure]
      exact clientState_iterate_eq_of _ _ (hin x) n (0, 1) t
    · rw [ite_eq_right h1, clientState_pure]
  unfold checkMulCommProg; dsimp only
  by_cases hc : 1 ≤ n
  · rw [ite_eq_left hc, clientState_bind, clientState_pure]
    exact clientState_iterate_eq_of _ _ hout n (0, 1) s
  · rw [ite_eq_right hc, clientState_pure]

private theorem validHistory_findMulOneProg {w base n z : ℕ} {s : Memory.State}
    (hs : RingMemReady w base n s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (findMulOneProg (n, z))) := by
  unfold findMulOneProg
  refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_iterate_stateInv (w := w) findMulOneOuterStep (n, z)
    (fun rem (st : ℕ × (ℕ × ℕ)) u => RingMemReady w base n u ∧ st.1 + rem = n) ?_ n (0, (0, 0)) s
    ⟨hs, Nat.zero_add _⟩
  rintro rem ⟨u, ⟨found, oneVal⟩⟩ t ⟨ht, hsum⟩
  dsimp only at hsum
  have hin : (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (iterate checkOneInnerStep (n, u) n (0, 1))) := by
    refine validHistory_iterate_stateInv (w := w) checkOneInnerStep (n, u)
      (fun rem' (st : ℕ × ℕ) v => RingMemReady w base n v ∧ st.1 + rem' = n) ?_ n (0, 1) t
      ⟨ht, Nat.zero_add _⟩
    rintro rem' ⟨x, ok⟩ v ⟨hv, hsum'⟩
    dsimp only at hsum'
    have hfr := hv.2.2; have hbase := hv.2.1
    unfold checkOneInnerStep; dsimp only
    refine ⟨?_, ?_⟩
    · refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind
        (by nlinarith) ?_
      refine validHistory_read_bind
        (by nlinarith) ?_
      exact validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)
    · rw [clientResult_bind_read, clientState_bind_read]
      by_cases h1 : ok = 1
      · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
          clientResult_bind_read, clientState_bind_read]
        split_ifs <;> (rw [clientResult_pure, clientState_pure]; exact ⟨hv, by dsimp only; omega⟩)
      · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨hv, by dsimp only; omega⟩
  unfold findMulOneOuterStep; dsimp only
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind
      (by have := ht.2.2; grind) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_bind_step hin ?_
    exact validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases h1 : found = 0
    · rw [ite_eq_left h1]
      by_cases h2 : u ≠ z
      · rw [ite_eq_left h2, clientResult_bind, clientState_bind]
        split_ifs <;>
          (rw [clientResult_pure, clientState_pure]
           exact ⟨MonotoneMemInv.pres ht hin, by dsimp only; omega⟩)
      · rw [ite_eq_right h2, clientResult_pure, clientState_pure]; exact ⟨ht, by dsimp only; omega⟩
    · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨ht, by dsimp only; omega⟩

private theorem validHistory_checkMulCommProg {w base n : ℕ} {s : Memory.State}
    (hs : RingMemReady w base n s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (checkMulCommProg n)) := by
  unfold checkMulCommProg
  refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_iterate_stateInv (w := w) checkMulCommOuter n
    (fun rem (st : ℕ × ℕ) u => RingMemReady w base n u ∧ st.1 + rem = n) ?_ n (0, 1) s
    ⟨hs, Nat.zero_add _⟩
  rintro rem ⟨x, ok⟩ t ⟨ht, hsum⟩
  dsimp only at hsum
  have hin : (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (iterate checkMulCommInner (n, x) n (0, 1))) := by
    refine validHistory_iterate_stateInv (w := w) checkMulCommInner (n, x)
      (fun rem' (st : ℕ × ℕ) v => RingMemReady w base n v ∧ st.1 + rem' = n) ?_ n (0, 1) t
      ⟨ht, Nat.zero_add _⟩
    rintro rem' ⟨y, ok'⟩ v ⟨hv, hsum'⟩
    dsimp only at hsum'
    have hfr := hv.2.2; have hbase := hv.2.1
    unfold checkMulCommInner; dsimp only
    refine ⟨?_, ?_⟩
    · refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind
        (by nlinarith) ?_
      refine validHistory_read_bind
        (by nlinarith) ?_
      exact validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)
    · rw [clientResult_bind_read, clientState_bind_read]
      by_cases h1 : ok' = 1
      · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
          clientResult_bind_read, clientState_bind_read]
        split_ifs <;> (rw [clientResult_pure, clientState_pure]; exact ⟨hv, by dsimp only; omega⟩)
      · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨hv, by dsimp only; omega⟩
  unfold checkMulCommOuter; dsimp only
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind
      (by have := ht.2.2; grind) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_bind_step hin (validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
      exact ⟨MonotoneMemInv.pres ht hin, by dsimp only; omega⟩
    · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨ht, by dsimp only; omega⟩

private theorem validHistory_checkMulInvProg {w base n z u : ℕ} {s : Memory.State}
    (hs : RingMemReady w base n s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (checkMulInvProg ((n, z), u))) := by
  unfold checkMulInvProg
  refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_iterate_stateInv (w := w) checkInvOuter ((n, z), u)
    (fun rem (st : ℕ × ℕ) t => RingMemReady w base n t ∧ st.1 + rem = n) ?_ n (0, 1) s
    ⟨hs, Nat.zero_add _⟩
  rintro rem ⟨x, ok⟩ t ⟨ht, hsum⟩
  dsimp only at hsum
  have hin : (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (iterate checkInvInner ((n, u), x) n (0, 0))) := by
    refine validHistory_iterate_stateInv (w := w) checkInvInner ((n, u), x)
      (fun rem' (st : ℕ × ℕ) v => RingMemReady w base n v ∧ st.1 + rem' = n) ?_ n (0, 0) t
      ⟨ht, Nat.zero_add _⟩
    rintro rem' ⟨y, found⟩ v ⟨hv, hsum'⟩
    dsimp only at hsum'
    have hfr := hv.2.2; have hbase := hv.2.1
    unfold checkInvInner; dsimp only
    refine ⟨?_, ?_⟩
    · refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind
        (by nlinarith) ?_
      exact validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)
    · rw [clientResult_bind_read, clientState_bind_read]
      by_cases h1 : found = 0
      · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read]
        split_ifs <;> (rw [clientResult_pure, clientState_pure]; exact ⟨hv, by dsimp only; omega⟩)
      · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨hv, by dsimp only; omega⟩
  unfold checkInvOuter; dsimp only
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind
      (by have := ht.2.2; grind) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_bind_step hin (validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1]
      by_cases h2 : x ≠ z
      · rw [ite_eq_left h2, clientResult_bind, clientState_bind,
          clientResult_pure, clientState_pure]
        exact ⟨MonotoneMemInv.pres ht hin, by dsimp only; omega⟩
      · rw [ite_eq_right h2, clientResult_pure, clientState_pure]; exact ⟨ht, by dsimp only; omega⟩
    · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨ht, by dsimp only; omega⟩

theorem validHistory_verifyFieldCore {w base n : ℕ} {s : Memory.State}
    (hs : RingMemReady w base n s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (verifyFieldCore (base, n))) := by
  unfold verifyFieldCore
  refine validHistory_bind_ringReady hs (validHistory_verifyRingCore hs) fun _ s1 hs1 => ?_
  refine validHistory_ite (fun hR => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have := hs1.2.2; grind) ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_ringReady hs1 (validHistory_findMulOneProg hs1) fun _ s2 hs2 => ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_ringReady hs2 (validHistory_checkMulCommProg hs2) fun _ s3 hs3 => ?_
  exact validHistory_ite (fun _ => validHistory_checkMulInvProg hs3)
    (fun _ => validHistory_pure _ _ _)

private theorem memoryCost_findMulOneProg_le (n z : ℕ) (s : Memory.State) :
    memoryCost (findMulOneProg (n, z)) s ≤ 3 * (n * n) + n := by
  unfold findMulOneProg; dsimp only
  by_cases hc : 1 ≤ n ∧ z < n
  · rw [ite_eq_left hc, memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have hin : ∀ u a t, memoryCost (checkOneInnerStep ((n, u), a)) t ≤ 3 :=
      fun u ⟨x, ok⟩ t => by
      unfold checkOneInnerStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read]
      by_cases h1 : ok = 1
      · rw [ite_eq_left h1, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
        split_ifs <;> rw [memoryCost_pure]
      · rw [ite_eq_right h1, memoryCost_pure]; omega
    have hout : ∀ a t, memoryCost (findMulOneOuterStep ((n, z), a)) t ≤ 3 * n + 1 :=
      fun ⟨u, ⟨found, oneVal⟩⟩ t => by
      unfold findMulOneOuterStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read]
      by_cases h1 : found = 0
      · rw [ite_eq_left h1]
        by_cases h2 : u ≠ z
        · rw [ite_eq_left h2, memoryCost_bind']
          have hi := memoryCost_iterate_le_of checkOneInnerStep 3 (n, u) (hin u) n (0, 1) t
          split_ifs <;> (rw [memoryCost_pure]; omega)
        · rw [ite_eq_right h2, memoryCost_pure]; omega
      · rw [ite_eq_right h1, memoryCost_pure]; omega
    have hall := memoryCost_iterate_le_of findMulOneOuterStep (3 * n + 1) (n, z) hout
      n (0, (0, 0)) s
    have hmul : (3 * n + 1) * n = 3 * (n * n) + n := by ring
    omega
  · rw [ite_eq_right hc, memoryCost_pure]; omega

private theorem memoryCost_checkMulCommProg_le (n : ℕ) (s : Memory.State) :
    memoryCost (checkMulCommProg n) s ≤ 3 * (n * n) + n := by
  unfold checkMulCommProg; dsimp only
  by_cases hc : 1 ≤ n
  · rw [ite_eq_left hc, memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have hin : ∀ x a t, memoryCost (checkMulCommInner ((n, x), a)) t ≤ 3 :=
      fun x ⟨y, ok⟩ t => by
      unfold checkMulCommInner; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read]
      by_cases h1 : ok = 1
      · rw [ite_eq_left h1, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
        split_ifs <;> rw [memoryCost_pure]
      · rw [ite_eq_right h1, memoryCost_pure]; omega
    have hout : ∀ a t, memoryCost (checkMulCommOuter (n, a)) t ≤ 3 * n + 1 :=
      fun ⟨x, ok⟩ t => by
      unfold checkMulCommOuter; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read]
      by_cases h1 : ok = 1
      · rw [ite_eq_left h1, memoryCost_bind', memoryCost_pure, Nat.add_zero]
        have hi := memoryCost_iterate_le_of checkMulCommInner 3 (n, x) (hin x) n (0, 1) t
        omega
      · rw [ite_eq_right h1, memoryCost_pure]; omega
    have hall := memoryCost_iterate_le_of checkMulCommOuter (3 * n + 1) n hout n (0, 1) s
    have hmul : (3 * n + 1) * n = 3 * (n * n) + n := by ring
    omega
  · rw [ite_eq_right hc, memoryCost_pure]; omega

private theorem memoryCost_checkMulInvProg_le (n z u : ℕ) (s : Memory.State) :
    memoryCost (checkMulInvProg ((n, z), u)) s ≤ 2 * (n * n) + n := by
  unfold checkMulInvProg; dsimp only
  by_cases hc : 1 ≤ n ∧ z < n ∧ u < n
  · rw [ite_eq_left hc, memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have hin : ∀ x a t, memoryCost (checkInvInner (((n, u), x), a)) t ≤ 2 :=
      fun x ⟨y, found⟩ t => by
      unfold checkInvInner; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read]
      by_cases h1 : found = 0
      · rw [ite_eq_left h1, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
        split_ifs <;> rw [memoryCost_pure]
      · rw [ite_eq_right h1, memoryCost_pure]; omega
    have hout : ∀ a t, memoryCost (checkInvOuter (((n, z), u), a)) t ≤ 2 * n + 1 :=
      fun ⟨x, ok⟩ t => by
      unfold checkInvOuter; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read]
      by_cases h1 : ok = 1
      · rw [ite_eq_left h1]
        by_cases h2 : x ≠ z
        · rw [ite_eq_left h2, memoryCost_bind', memoryCost_pure, Nat.add_zero]
          have hi := memoryCost_iterate_le_of checkInvInner 2 ((n, u), x) (hin x) n (0, 0) t
          omega
        · rw [ite_eq_right h2, memoryCost_pure]; omega
      · rw [ite_eq_right h1, memoryCost_pure]; omega
    have hall := memoryCost_iterate_le_of checkInvOuter (2 * n + 1) ((n, z), u) hout n (0, 1) s
    have hmul : (2 * n + 1) * n = 2 * (n * n) + n := by ring
    omega
  · rw [ite_eq_right hc, memoryCost_pure]; omega

/-- Unconditional `O(n²)` memory-operation bound for `verifyFieldCore` on EVERY memory state. -/
theorem memoryCost_verifyFieldCore_le (base n : ℕ) (s : Memory.State) :
    memoryCost (verifyFieldCore (base, n)) s ≤ 2420 * (n * n + 1) := by
  unfold verifyFieldCore; dsimp only
  rw [memoryCost_bind']
  have hcR := memoryCost_verifyRingCore_le base n s
  have hn_le : n ≤ n * n := Nat.le_mul_self n
  split_ifs
  · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
    split_ifs
    · rw [memoryCost_bind']
      have hc1 := memoryCost_findMulOneProg_le n
        (((Memory.spec 0).clientState s (verifyRingCore (base, n))).mem (metaBase base n + 1))
        ((Memory.spec 0).clientState s (verifyRingCore (base, n)))
      split_ifs
      · rw [memoryCost_bind']
        have hc2 := memoryCost_checkMulCommProg_le n
          ((Memory.spec 0).clientState
            ((Memory.spec 0).clientState s (verifyRingCore (base, n)))
            (findMulOneProg (n,
              ((Memory.spec 0).clientState s (verifyRingCore (base, n))).mem
                (metaBase base n + 1))))
        split_ifs
        · have hc3 := memoryCost_checkMulInvProg_le n
            (((Memory.spec 0).clientState s (verifyRingCore (base, n))).mem (metaBase base n + 1))
            (((Memory.spec 0).clientResult
              ((Memory.spec 0).clientState s (verifyRingCore (base, n)))
              (findMulOneProg (n,
                ((Memory.spec 0).clientState s (verifyRingCore (base, n))).mem
                  (metaBase base n + 1)))).2)
            ((Memory.spec 0).clientState
              ((Memory.spec 0).clientState
                ((Memory.spec 0).clientState s (verifyRingCore (base, n)))
                (findMulOneProg (n,
                  ((Memory.spec 0).clientState s (verifyRingCore (base, n))).mem
                    (metaBase base n + 1))))
              (checkMulCommProg n))
          omega
        · rw [memoryCost_pure]; omega
      · rw [memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

theorem memoryCost_verifyFieldProg_le {n : ℕ} (s : Memory.State) (hn : s.mem 1 = n) :
    memoryCost (verifyFieldProg ()) s ≤ 2420 * (n * n + 1) + 2 := by
  unfold verifyFieldProg
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hn,
    memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty]
  have hc := memoryCost_verifyFieldCore_le s.frontier n ⟨s.mem, s.frontier + ringScratch n⟩
  omega

/-! ### 5. Functional Specifications & Theorem 6.1, Corollary 1.2, `UniformLinearTime` -/

private theorem findMulOneProg_spec {n z : ℕ} {A M : Fin n → Fin n → Fin n}
    (hc : 1 ≤ n ∧ z < n) {s : Memory.State} (hR : RingTablesLoaded A M s) :
    let res := (Memory.spec 0).clientResult s (findMulOneProg (n, z))
    res.1 ≤ 1 ∧
    (res.1 = 1 →
      ∃ hu : res.2 < n, res.2 ≠ z ∧
        ∀ x : Fin n, M ⟨res.2, hu⟩ x = x ∧ M x ⟨res.2, hu⟩ = x) ∧
    ((∃ u : Fin n, u.1 ≠ z ∧ ∀ x : Fin n, M u x = x ∧ M x u = x) → res.1 = 1) := by
  have hin : ∀ (u : Fin n),
      let r := ((Memory.spec 0).clientResult s (iterate checkOneInnerStep (n, u.1) n (0, 1))).2
      r ≤ 1 ∧ (r = 1 ↔ ∀ x : Fin n, M u x = x ∧ M x u = x) := by
    intro u
    let InvI (rem : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop :=
      st.1 + rem = n ∧ st.2 ≤ 1 ∧ t = s ∧
      (st.2 = 1 ↔ ∀ x : Fin n, x.1 < st.1 → M u x = x ∧ M x u = x)
    have hinv := iterate_invariant_of checkOneInnerStep (n, u.1) InvI
      (fun rem ⟨x, ok⟩ t ⟨hsum, _, ht, hiff⟩ => by
        dsimp only at hsum ht hiff; subst t
        have hx : x < n := by omega
        let xF : Fin n := ⟨x, hx⟩
        unfold checkOneInnerStep; dsimp only
        rw [clientResult_bind_read, clientState_bind_read]
        by_cases h1 : ok = 1
        · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
            clientResult_bind_read, clientState_bind_read, hR.2 u xF, hR.2 xF u]
          by_cases h2 : (M u xF).1 = x ∧ (M xF u).1 = x
          · rw [ite_eq_left h2, clientResult_pure, clientState_pure]
            refine ⟨by dsimp only; omega, le_rfl, rfl, ⟨fun _ x' hx' => ?_, fun _ => rfl⟩⟩
            by_cases heq : x'.1 = x
            · have hx'eq : x' = xF := Fin.ext heq; subst hx'eq
              exact ⟨Fin.ext h2.1, Fin.ext h2.2⟩
            · exact hiff.mp h1 x' (by omega)
          · rw [ite_eq_right h2, clientResult_pure, clientState_pure]
            refine ⟨by dsimp only; omega, Nat.zero_le 1, rfl,
              ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩⟩
            have hux := hall xF (Nat.lt_succ_self x)
            exact absurd ⟨congrArg Fin.val hux.1, congrArg Fin.val hux.2⟩ h2
        · rw [ite_eq_right h1, clientResult_pure, clientState_pure]
          refine ⟨by dsimp only; omega, Nat.zero_le 1, rfl,
            ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩⟩
          exact absurd (hiff.mpr fun x' hx' => hall x' (by omega)) h1)
      (n := n) (a := (0, 1)) (s := s)
      ⟨Nat.zero_add _, le_rfl, rfl, ⟨fun _ x hx => by omega, fun _ => rfl⟩⟩
    rcases hinv with ⟨hsum0, hok_le, _, hiff⟩
    have hfst : ((Memory.spec 0).clientResult s
        (iterate checkOneInnerStep (n, u.1) n (0, 1))).1 = n := by omega
    rw [hfst] at hiff
    exact ⟨hok_le, hiff.trans ⟨fun h x => h x x.2, fun h x _ => h x⟩⟩
  unfold findMulOneProg; dsimp only
  rw [ite_eq_left hc, clientResult_bind, clientResult_pure]
  let InvO (rem : ℕ) (st : ℕ × (ℕ × ℕ)) (t : Memory.State) : Prop :=
    st.1 + rem = n ∧ st.2.1 ≤ 1 ∧ t = s ∧
    (st.2.1 = 1 →
      ∃ hu : st.2.2 < n, st.2.2 ≠ z ∧
        ∀ x : Fin n, M ⟨st.2.2, hu⟩ x = x ∧ M x ⟨st.2.2, hu⟩ = x) ∧
    ((∃ u : Fin n, u.1 < st.1 ∧ u.1 ≠ z ∧ ∀ x : Fin n, M u x = x ∧ M x u = x) → st.2.1 = 1)
  have hinv := iterate_invariant_of findMulOneOuterStep (n, z) InvO
    (fun rem ⟨u, ⟨found, oneVal⟩⟩ t ⟨hsum, hfle, ht, hsound, hcomp⟩ => by
      dsimp only at hsum hfle ht hsound hcomp; subst t
      have hu : u < n := by omega
      let uF : Fin n := ⟨u, hu⟩
      unfold findMulOneOuterStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read]
      by_cases hf0 : found = 0
      · rw [ite_eq_left hf0]
        by_cases huz : u ≠ z
        · rw [ite_eq_left huz, clientResult_bind, clientState_bind]
          have hstI : (Memory.spec 0).clientState s (iterate checkOneInnerStep (n, u) n (0, 1)) =
              s := by
            refine clientState_iterate_eq_of _ _ (fun ⟨x, ok⟩ v => ?_) n (0, 1) s
            unfold checkOneInnerStep; dsimp only
            rw [clientState_bind_read]
            by_cases h1 : ok = 1
            · rw [ite_eq_left h1, clientState_bind_read, clientState_bind_read]
              split_ifs <;> rw [clientState_pure]
            · rw [ite_eq_right h1, clientState_pure]
          have hI := hin uF
          dsimp only at hI
          by_cases h1 : ((Memory.spec 0).clientResult s
              (iterate checkOneInnerStep (n, u) n (0, 1))).2 = 1
          · rw [ite_eq_left h1, clientResult_pure, clientState_pure]
            exact ⟨by dsimp only; omega, le_rfl, hstI,
              fun _ => ⟨hu, huz, hI.2.mp h1⟩, fun _ => rfl⟩
          · rw [ite_eq_right h1, clientResult_pure, clientState_pure]
            refine ⟨by dsimp only; omega, Nat.zero_le 1, hstI,
              fun h => absurd h Nat.zero_ne_one, ?_⟩
            rintro ⟨u', hu'lt, hu'z, hu'id⟩
            by_cases heq : u'.1 = u
            · have hu'eq : u' = uF := Fin.ext heq; subst hu'eq
              exact absurd (hI.2.mpr hu'id) h1
            · exact absurd (hcomp ⟨u', by omega, hu'z, hu'id⟩) (by omega)
        · rw [ite_eq_right huz, clientResult_pure, clientState_pure]
          refine ⟨by dsimp only; omega, Nat.zero_le 1, rfl,
            fun h => absurd h Nat.zero_ne_one, ?_⟩
          rintro ⟨u', hu'lt, hu'z, hu'id⟩
          have hne : u'.1 ≠ u := fun h => hu'z (h.trans (not_ne_iff.mp huz))
          exact absurd (hcomp ⟨u', by omega, hu'z, hu'id⟩) (by omega)
      · rw [ite_eq_right hf0, clientResult_pure, clientState_pure]
        have hf1 : found = 1 := by omega
        exact ⟨by dsimp only; omega, le_rfl, rfl, fun _ => hsound hf1, fun _ => rfl⟩)
    (n := n) (a := (0, (0, 0))) (s := s)
    ⟨Nat.zero_add _, Nat.zero_le 1, rfl, fun h => absurd h Nat.zero_ne_one,
      fun ⟨_, h, _⟩ => by omega⟩
  rcases hinv with ⟨hsum0, hfle, _, hsound, hcomp⟩
  have hfst : ((Memory.spec 0).clientResult s
      (iterate findMulOneOuterStep (n, z) n (0, (0, 0)))).1 = n := by omega
  exact ⟨hfle, hsound, fun ⟨u, huz, huid⟩ => hcomp ⟨u, by omega, huz, huid⟩⟩

private theorem checkMulCommProg_spec {n : ℕ} {A M : Fin n → Fin n → Fin n}
    (hn : 1 ≤ n) {s : Memory.State} (hR : RingTablesLoaded A M s) :
    let res := (Memory.spec 0).clientResult s (checkMulCommProg n)
    res ≤ 1 ∧ (res = 1 ↔ ∀ x y : Fin n, M x y = M y x) := by
  have hin : ∀ (x : Fin n),
      let r := ((Memory.spec 0).clientResult s (iterate checkMulCommInner (n, x.1) n (0, 1))).2
      r ≤ 1 ∧ (r = 1 ↔ ∀ y : Fin n, M x y = M y x) := by
    intro x
    let InvI (rem : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop :=
      st.1 + rem = n ∧ st.2 ≤ 1 ∧ t = s ∧
      (st.2 = 1 ↔ ∀ y : Fin n, y.1 < st.1 → M x y = M y x)
    have hinv := iterate_invariant_of checkMulCommInner (n, x.1) InvI
      (fun rem ⟨y, ok⟩ t ⟨hsum, _, ht, hiff⟩ => by
        dsimp only at hsum ht hiff; subst t
        have hy : y < n := by omega
        let yF : Fin n := ⟨y, hy⟩
        unfold checkMulCommInner; dsimp only
        rw [clientResult_bind_read, clientState_bind_read]
        by_cases h1 : ok = 1
        · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
            clientResult_bind_read, clientState_bind_read, hR.2 x yF, hR.2 yF x]
          by_cases h2 : (M x yF).1 = (M yF x).1
          · rw [ite_eq_left h2, clientResult_pure, clientState_pure]
            refine ⟨by dsimp only; omega, le_rfl, rfl, ⟨fun _ y' hy' => ?_, fun _ => rfl⟩⟩
            by_cases heq : y'.1 = y
            · have hy'eq : y' = yF := Fin.ext heq; subst hy'eq; exact Fin.ext h2
            · exact hiff.mp h1 y' (by omega)
          · rw [ite_eq_right h2, clientResult_pure, clientState_pure]
            refine ⟨by dsimp only; omega, Nat.zero_le 1, rfl,
              ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩⟩
            exact absurd (congrArg Fin.val (hall yF (Nat.lt_succ_self y))) h2
        · rw [ite_eq_right h1, clientResult_pure, clientState_pure]
          refine ⟨by dsimp only; omega, Nat.zero_le 1, rfl,
            ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩⟩
          exact absurd (hiff.mpr fun y' hy' => hall y' (by omega)) h1)
      (n := n) (a := (0, 1)) (s := s)
      ⟨Nat.zero_add _, le_rfl, rfl, ⟨fun _ y hy => by omega, fun _ => rfl⟩⟩
    rcases hinv with ⟨hsum0, hok_le, _, hiff⟩
    have hfst : ((Memory.spec 0).clientResult s
        (iterate checkMulCommInner (n, x.1) n (0, 1))).1 = n := by omega
    rw [hfst] at hiff
    exact ⟨hok_le, hiff.trans ⟨fun h y => h y y.2, fun h y _ => h y⟩⟩
  unfold checkMulCommProg; dsimp only
  rw [ite_eq_left hn, clientResult_bind, clientResult_pure]
  let InvO (rem : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop :=
    st.1 + rem = n ∧ st.2 ≤ 1 ∧ t = s ∧
    (st.2 = 1 ↔ ∀ x : Fin n, x.1 < st.1 → ∀ y : Fin n, M x y = M y x)
  have hinv := iterate_invariant_of checkMulCommOuter n InvO
    (fun rem ⟨x, ok⟩ t ⟨hsum, _, ht, hiff⟩ => by
      dsimp only at hsum ht hiff; subst t
      have hx : x < n := by omega
      let xF : Fin n := ⟨x, hx⟩
      unfold checkMulCommOuter; dsimp only
      rw [clientResult_bind_read, clientState_bind_read]
      by_cases h1 : ok = 1
      · rw [ite_eq_left h1, clientResult_bind, clientState_bind,
          clientResult_pure, clientState_pure]
        have hstI : (Memory.spec 0).clientState s (iterate checkMulCommInner (n, x) n (0, 1)) =
            s := by
          refine clientState_iterate_eq_of _ _ (fun ⟨y, ok'⟩ v => ?_) n (0, 1) s
          unfold checkMulCommInner; dsimp only
          rw [clientState_bind_read]
          by_cases h2 : ok' = 1
          · rw [ite_eq_left h2, clientState_bind_read, clientState_bind_read]
            split_ifs <;> rw [clientState_pure]
          · rw [ite_eq_right h2, clientState_pure]
        have hI := hin xF
        dsimp only at hI
        refine ⟨by dsimp only; omega, hI.1, hstI, ?_⟩
        dsimp only; rw [hI.2]
        constructor
        · intro hy x' hx' y
          by_cases heq : x'.1 = x
          · have hx'eq : x' = xF := Fin.ext heq; subst hx'eq; exact hy y
          · exact hiff.mp h1 x' (by omega) y
        · intro hall y; exact hall xF (Nat.lt_succ_self x) y
      · rw [ite_eq_right h1, clientResult_pure, clientState_pure]
        refine ⟨by dsimp only; omega, Nat.zero_le 1, rfl,
          ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩⟩
        exact absurd (hiff.mpr fun x' hx' y => hall x' (by omega) y) h1)
    (n := n) (a := (0, 1)) (s := s)
    ⟨Nat.zero_add _, le_rfl, rfl, ⟨fun _ x hx => by omega, fun _ => rfl⟩⟩
  rcases hinv with ⟨hsum0, hok_le, _, hiff⟩
  have hfst : ((Memory.spec 0).clientResult s
      (iterate checkMulCommOuter n n (0, 1))).1 = n := by omega
  rw [hfst] at hiff
  exact ⟨hok_le, hiff.trans ⟨fun h x y => h x x.2 y, fun h x _ y => h x y⟩⟩

private theorem checkMulInvProg_spec {n z u : ℕ} {A M : Fin n → Fin n → Fin n}
    (hc : 1 ≤ n ∧ z < n ∧ u < n) {s : Memory.State} (hR : RingTablesLoaded A M s) :
    let res := (Memory.spec 0).clientResult s (checkMulInvProg ((n, z), u))
    res ≤ 1 ∧ (res = 1 ↔ ∀ x : Fin n, x.1 ≠ z → ∃ y : Fin n, (M x y).1 = u) := by
  have hin : ∀ (x : Fin n),
      let r := ((Memory.spec 0).clientResult s (iterate checkInvInner ((n, u), x.1) n (0, 0))).2
      r ≤ 1 ∧ (r = 1 ↔ ∃ y : Fin n, (M x y).1 = u) := by
    intro x
    let InvI (rem : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop :=
      st.1 + rem = n ∧ st.2 ≤ 1 ∧ t = s ∧
      (st.2 = 1 ↔ ∃ y : Fin n, y.1 < st.1 ∧ (M x y).1 = u)
    have hinv := iterate_invariant_of checkInvInner ((n, u), x.1) InvI
      (fun rem ⟨y, found⟩ t ⟨hsum, hfle, ht, hiff⟩ => by
        dsimp only at hsum hfle ht hiff; subst t
        have hy : y < n := by omega
        let yF : Fin n := ⟨y, hy⟩
        unfold checkInvInner; dsimp only
        rw [clientResult_bind_read, clientState_bind_read]
        by_cases hf0 : found = 0
        · rw [ite_eq_left hf0, clientResult_bind_read, clientState_bind_read, hR.2 x yF]
          by_cases h2 : (M x yF).1 = u
          · rw [ite_eq_left h2, clientResult_pure, clientState_pure]
            exact ⟨by dsimp only; omega, le_rfl, rfl,
              ⟨fun _ => ⟨yF, Nat.lt_succ_self y, h2⟩, fun _ => rfl⟩⟩
          · rw [ite_eq_right h2, clientResult_pure, clientState_pure]
            refine ⟨by dsimp only; omega, Nat.zero_le 1, rfl,
              ⟨fun h => absurd h Nat.zero_ne_one, ?_⟩⟩
            rintro ⟨y', hy'lt, hy'eq⟩
            by_cases heq : y'.1 = y
            · have hy'f : y' = yF := Fin.ext heq; subst hy'f; exact absurd hy'eq h2
            · exact absurd (hiff.mpr ⟨y', by omega, hy'eq⟩) (by omega)
        · rw [ite_eq_right hf0, clientResult_pure, clientState_pure]
          have hf1 : found = 1 := by omega
          obtain ⟨y', hy'lt, hy'eq⟩ := hiff.mp hf1
          exact ⟨by dsimp only; omega, le_rfl, rfl,
            ⟨fun _ => ⟨y', by omega, hy'eq⟩, fun _ => rfl⟩⟩)
      (n := n) (a := (0, 0)) (s := s)
      ⟨Nat.zero_add _, Nat.zero_le 1, rfl,
        ⟨fun h => absurd h Nat.zero_ne_one, fun ⟨_, h, _⟩ => by omega⟩⟩
    rcases hinv with ⟨hsum0, hfle, _, hiff⟩
    have hfst : ((Memory.spec 0).clientResult s
        (iterate checkInvInner ((n, u), x.1) n (0, 0))).1 = n := by omega
    rw [hfst] at hiff
    exact ⟨hfle, hiff.trans ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, y.2, hy⟩⟩⟩
  unfold checkMulInvProg; dsimp only
  rw [ite_eq_left hc, clientResult_bind, clientResult_pure]
  let InvO (rem : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop :=
    st.1 + rem = n ∧ st.2 ≤ 1 ∧ t = s ∧
    (st.2 = 1 ↔ ∀ x : Fin n, x.1 < st.1 → x.1 ≠ z → ∃ y : Fin n, (M x y).1 = u)
  have hinv := iterate_invariant_of checkInvOuter ((n, z), u) InvO
    (fun rem ⟨x, ok⟩ t ⟨hsum, _, ht, hiff⟩ => by
      dsimp only at hsum ht hiff; subst t
      have hx : x < n := by omega
      let xF : Fin n := ⟨x, hx⟩
      unfold checkInvOuter; dsimp only
      rw [clientResult_bind_read, clientState_bind_read]
      by_cases h1 : ok = 1
      · rw [ite_eq_left h1]
        by_cases hxz : x ≠ z
        · rw [ite_eq_left hxz, clientResult_bind, clientState_bind,
            clientResult_pure, clientState_pure]
          have hstI : (Memory.spec 0).clientState s (iterate checkInvInner ((n, u), x) n (0, 0)) =
              s := by
            refine clientState_iterate_eq_of _ _ (fun ⟨y, found⟩ v => ?_) n (0, 0) s
            unfold checkInvInner; dsimp only
            rw [clientState_bind_read]
            by_cases hf0 : found = 0
            · rw [ite_eq_left hf0, clientState_bind_read]; split_ifs <;> rw [clientState_pure]
            · rw [ite_eq_right hf0, clientState_pure]
          have hI := hin xF
          dsimp only at hI
          refine ⟨by dsimp only; omega, hI.1, hstI, ?_⟩
          dsimp only; rw [hI.2]
          constructor
          · intro hex x' hx'lt hx'z
            by_cases heq : x'.1 = x
            · have hx'eq : x' = xF := Fin.ext heq; subst hx'eq; exact hex
            · exact hiff.mp h1 x' (by omega) hx'z
          · intro hall; exact hall xF (Nat.lt_succ_self x) hxz
        · rw [ite_eq_right hxz, clientResult_pure, clientState_pure]
          refine ⟨by dsimp only; omega, le_rfl, rfl, ⟨fun _ x' hx'lt hx'z => ?_, fun _ => rfl⟩⟩
          have hne : x'.1 ≠ x := fun h => hx'z (h.trans (not_ne_iff.mp hxz))
          exact hiff.mp h1 x' (by omega) hx'z
      · rw [ite_eq_right h1, clientResult_pure, clientState_pure]
        refine ⟨by dsimp only; omega, Nat.zero_le 1, rfl,
          ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩⟩
        exact absurd (hiff.mpr fun x' hx'lt hx'z => hall x' (by omega) hx'z) h1)
    (n := n) (a := (0, 1)) (s := s)
    ⟨Nat.zero_add _, le_rfl, rfl, ⟨fun _ x hx => by omega, fun _ => rfl⟩⟩
  rcases hinv with ⟨hsum0, hok_le, _, hiff⟩
  have hfst : ((Memory.spec 0).clientResult s
      (iterate checkInvOuter ((n, z), u) n (0, 1))).1 = n := by omega
  rw [hfst] at hiff
  exact ⟨hok_le, hiff.trans ⟨fun h x hx => h x x.2 hx, fun h x _ hx => h x hx⟩⟩

/-- Full soundness and completeness of `verifyFieldCore` (Algorithm 4, `alg:field`):
returns a `0`/`1` bit equal to `1` iff `IsFieldTable A M`. -/
theorem verifyFieldCore_spec {n base : ℕ} {A M : Fin n → Fin n → Fin n}
    (hbase : 2 + 2 * (n * n) ≤ base) {s : Memory.State} (hR : RingTablesLoaded A M s) :
    let res := (Memory.spec 0).clientResult s (verifyFieldCore (base, n))
    res ≤ 1 ∧ (res = 1 ↔ IsFieldTable A M) := by
  unfold verifyFieldCore; dsimp only
  rw [clientResult_bind]
  have hRingSpec := verifyRingCore_spec hbase hR
  dsimp only at hRingSpec
  let s1 := (Memory.spec 0).clientState s (verifyRingCore (base, n))
  by_cases hokR : (Memory.spec 0).clientResult s (verifyRingCore (base, n)) = 1
  · obtain ⟨hR1, hCert1⟩ := hRingSpec.2.2 hokR
    have hRingT : IsRingTable A M := hRingSpec.2.1.mp hokR
    have hn1 : 1 ≤ n := hCert1.1
    have hz_lt : s1.mem (metaBase base n + 1) < n := hCert1.2.2.1
    rw [ite_eq_left ⟨hokR, hn1⟩, clientResult_bind_read, ite_eq_left hz_lt,
      clientResult_bind, clientState_findMulOneProg]
    let z := s1.mem (metaBase base n + 1)
    let zF : Fin n := ⟨z, hz_lt⟩
    have hz_id : ∀ x : Fin n, A x zF = x ∧ A zF x = x := by
      rcases hCert1 with ⟨_, _, _, _, _, _, _, _, σ, _, _, h0, _, hhom⟩
      have hz_eq : zF = σ.symm 0 := Fin.ext h0.symm
      intro x
      constructor
      · apply σ.injective; rw [hhom, hz_eq, σ.apply_symm_apply]; exact add_zero (σ x)
      · apply σ.injective; rw [hhom, hz_eq, σ.apply_symm_apply]; exact zero_add (σ x)
    have hz_uniq : ∀ z' : Fin n, (∀ x : Fin n, A x z' = x ∧ A z' x = x) → z' = zF :=
      fun z' hz' => by calc z' = A z' zF := (hz_id z').1.symm
        _ = zF := (hz' zF).2
    have hOne := findMulOneProg_spec ⟨hn1, hz_lt⟩ hR1
    dsimp only at hOne
    let resU := (Memory.spec 0).clientResult s1 (findMulOneProg (n, z))
    by_cases hU : resU.1 = 1 ∧ resU.2 < n
    · rw [ite_eq_left hU, clientResult_bind, clientState_checkMulCommProg]
      obtain ⟨hu_lt, huz, huid⟩ := hOne.2.1 hU.1
      let uF : Fin n := ⟨resU.2, hu_lt⟩
      have hu_uniq : ∀ u' : Fin n, (∀ x : Fin n, M u' x = x ∧ M x u' = x) → u' = uF :=
        fun u' hu' => by calc u' = M u' uF := (huid u').2.symm
          _ = uF := (hu' uF).1
      have hCommSpec := checkMulCommProg_spec hn1 hR1
      dsimp only at hCommSpec
      by_cases hC : (Memory.spec 0).clientResult s1 (checkMulCommProg n) = 1
      · rw [ite_eq_left hC]
        have hComm : ∀ x y : Fin n, M x y = M y x := hCommSpec.2.mp hC
        have hInvSpec := checkMulInvProg_spec ⟨hn1, hz_lt, hu_lt⟩ hR1
        dsimp only at hInvSpec
        refine ⟨hInvSpec.1, hInvSpec.2.trans ?_⟩
        rw [isFieldTable_iff_parts]
        constructor
        · intro hinv
          refine ⟨hRingT, hComm, zF, uF, hz_id, fun h => huz (congrArg Fin.val h), huid,
            fun x hx => ?_⟩
          obtain ⟨y, hy⟩ := hinv x (fun h => hx (Fin.ext h))
          exact ⟨y, Fin.ext hy⟩
        · rintro ⟨_, _, z', u', hz', _, hu', hinv'⟩ x hxz
          obtain rfl : z' = zF := hz_uniq z' hz'
          obtain rfl : u' = uF := hu_uniq u' hu'
          obtain ⟨y, hy⟩ := hinv' x (fun h => hxz (congrArg Fin.val h))
          exact ⟨y, congrArg Fin.val hy⟩
      · rw [ite_eq_right hC, clientResult_pure]
        refine ⟨Nat.zero_le 1, ⟨fun h => absurd h Nat.zero_ne_one, fun hF => ?_⟩⟩
        exact absurd (hCommSpec.2.mpr ((isFieldTable_iff_parts A M).mp hF).2.1) hC
    · rw [ite_eq_right hU, clientResult_pure]
      refine ⟨Nat.zero_le 1, ⟨fun h => absurd h Nat.zero_ne_one, fun hF => ?_⟩⟩
      obtain ⟨_, _, z', u', hz', huz', hu', _⟩ := (isFieldTable_iff_parts A M).mp hF
      obtain rfl : z' = zF := hz_uniq z' hz'
      have hU1 : resU.1 = 1 := hOne.2.2 ⟨u', fun h => huz' (Fin.ext h), hu'⟩
      obtain ⟨hu_lt, _, _⟩ := hOne.2.1 hU1
      exact absurd ⟨hU1, hu_lt⟩ hU
  · have hnot : ¬((Memory.spec 0).clientResult s (verifyRingCore (base, n)) = 1 ∧ 1 ≤ n) :=
      fun h => hokR h.1
    rw [ite_eq_right hnot, clientResult_pure]
    refine ⟨Nat.zero_le 1, ⟨fun h => absurd h Nat.zero_ne_one, fun hF => ?_⟩⟩
    exact absurd (hRingSpec.2.1.mpr ((isFieldTable_iff_parts A M).mp hF).1) hokR

/-- **Theorem 6.1 (`thm:field`, `main.tex:748-751`)**:
There exists a fixed, width-blind (`¬prog.ReadsWidth`), rand-free (`prog.IsRandFree`),
deterministic standard-basis Word-RAM program `prog : Program .standard r` and constant `C` such
that for every `n`, every pair of `n × n` tables `A, M : Fin n → Fin n → Fin n`, and every word
size `w` with `Fits w (ringWorkspace n)`, `prog` (Algorithm 4, `alg:field`) halts within
`C * (n * n + 1)` instructions with output `v ≤ 1` satisfying `v = 1 ↔ IsFieldTable A M`. -/
theorem thm_field :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {n : ℕ} (A M : Fin n → Fin n → Fin n) (w : ℕ),
        Fits w (ringWorkspace n) →
        ∃ v y steps,
          Runs w prog (State.init (encodeRingInput A M)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt v ∧
          steps + 1 ≤ C * (n * n + 1) ∧
          v ≤ 1 ∧ (v = 1 ↔ IsFieldTable A M) := by
  obtain ⟨r, C₀, pc, prog₀, hnw₀, _fr, _out, hrun⟩ :=
    verifyFieldProg_realizes.exists_standard_basis_init_program_state_from_words
      (i := ⟨0, by decide⟩)
  refine ⟨r, C₀ * 2425 + 10, pc, stripRand prog₀,
    not_readsWidth_stripRand hnw₀, isRandFree_stripRand prog₀, ?_⟩
  intro n A M w hw
  set words := encodeRingInput A M
  have hlen : words.length = 1 + 2 * (n * n) := length_encodeRingInput A M
  have hfr_init : (Memory.State.init words).frontier = 2 + 2 * (n * n) := by
    change words.length + 1 = 2 + 2 * (n * n); omega
  have hfit_len : Fits w (words.length + 1) :=
    hw.of_le (by grind)
  have hin : InputFits w words := inputFits_encodeRingInput A M hw
  have hL0 : RingTablesLoaded A M (Memory.State.init words) := ringTablesLoaded_init A M
  have hsafe :
      2 + 2 * ((Memory.State.init words).mem 1 * (Memory.State.init words).mem 1) ≤
        (Memory.State.init words).frontier ∧
      Fits w ((Memory.State.init words).frontier +
        ringScratch ((Memory.State.init words).mem 1)) := by
    rw [hL0.1.1, hfr_init]; exact ⟨le_rfl, hw⟩
  have hvh : (Memory.spec w).ValidHistory (Memory.State.init words)
      ((Memory.spec w).clientHistory (Memory.State.init words) (verifyFieldProg ())) := by
    unfold verifyFieldProg
    refine validHistory_read_bind (by rw [hfr_init]; omega) ?_
    rw [hL0.1.1]
    refine validHistory_allocDirty_bind (by rw [hfr_init]; exact hw) ?_
    rw [hfr_init]
    have hready : RingMemReady w (2 + 2 * (n * n)) n
        ⟨(Memory.State.init words).mem, 2 + 2 * (n * n) + ringScratch n⟩ :=
      ⟨⟨hw, (Memory.wellFormed_init hin hfit_len).mem_fits⟩, le_rfl, le_rfl⟩
    exact validHistory_verifyFieldCore hready
  obtain ⟨y, steps, hruns, hhalt, _, _, hsteps_le⟩ :=
    hrun w () words (fun j => Fin.elim0 j) (Nat.zero_le _) hfit_len hin hsafe hvh
  let sAlloc : Memory.State :=
    ⟨(Memory.State.init words).mem, 2 + 2 * (n * n) + ringScratch n⟩
  have heval :
      (Memory.spec 0).clientResult (Memory.State.init words) (verifyFieldProg ()) =
        (Memory.spec 0).clientResult sAlloc (verifyFieldCore (2 + 2 * (n * n), n)) := by
    unfold verifyFieldProg
    rw [clientResult_bind_read, hL0.1.1,
      clientResult_bind, clientResult_allocDirty, clientState_allocDirty, hfr_init]
  have hspec := verifyFieldCore_spec (A := A) (M := M) (base := 2 + 2 * (n * n))
    le_rfl (s := sAlloc) hL0
  have hres_eq : (Memory.spec w).clientResult (Memory.State.init words) (verifyFieldProg ()) =
      (Memory.spec 0).clientResult sAlloc (verifyFieldCore (2 + 2 * (n * n), n)) :=
    (memory_clientResult_width_indep w _ _).trans heval
  have hcost_prog : memoryCost (verifyFieldProg ()) (Memory.State.init words) ≤
      2420 * (n * n + 1) + 2 := memoryCost_verifyFieldProg_le _ hL0.1.1
  have hstep_bound : steps + 1 ≤ (C₀ * 2425 + 10) * (n * n + 1) := by
    have h1 : memoryCost (verifyFieldProg ()) (Memory.State.init words) + 0 + 1 ≤
        2425 * (n * n + 1) := by omega
    have h2 : C₀ * (memoryCost (verifyFieldProg ()) (Memory.State.init words) + 0 + 1) ≤
        C₀ * (2425 * (n * n + 1)) := Nat.mul_le_mul_left C₀ h1
    nlinarith
  refine ⟨(Memory.spec 0).clientResult sAlloc (verifyFieldCore (2 + 2 * (n * n), n)),
    y, steps, runs_stripRand hruns, ?_, hstep_bound, hspec.1, hspec.2⟩
  have hhalt' := step_stripRand_of_halt hhalt
  rw [hres_eq] at hhalt'
  exact hhalt'

/-- **Corollary 1.2 (`cor:intro-field`, `main.tex:124-126`)**:
Given a finite set `S` of `n` elements (indexed by `Fin n`) together with binary operation tables
`A, M : Fin n → Fin n → Fin n`, there exists a deterministic, width-blind, rand-free
standard-basis Word-RAM algorithm deciding whether `(S, A, M)` forms a field in `O(n²)` time. -/
theorem cor_intro_field :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {n : ℕ} (A M : Fin n → Fin n → Fin n) (w : ℕ),
        Fits w (ringWorkspace n) →
        ∃ v y steps,
          Runs w prog (State.init (encodeRingInput A M)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt v ∧
          steps + 1 ≤ C * (n * n + 1) ∧
          v ≤ 1 ∧ (v = 1 ↔ IsFieldTable A M) :=
  thm_field

/-- `Cslib.WordRAM.UniformLinearTime` certificate for finite field verification
(Corollary 1.2 & Theorem 6.1, `cor:intro-field` & `thm:field`). -/
theorem uniformLinearTime_field :
    UniformLinearTime .standard RingTableInstance.FieldYes
      (fun _ => RingTableInstance.encode) (fun x => x.encode.length) := by
  obtain ⟨r, C, pc, prog, _, _, hthm⟩ := thm_field
  refine ⟨C, 6, by decide, r, prog, ?_,
    inputAdmissible_of_widthIndependent RingTableInstance.encode
      (fun x => logWidth 6 x.encode.length)⟩
  intro x w hw _
  have hfit : Fits w (ringWorkspace x.n) := by
    have h1 : Fits (logWidth 6 x.encode.length) (ringWorkspace x.n) :=
      fits_of_lt_pow (by
        change ringWorkspace x.n < ((encodeRingInput x.A x.M).length + 1) ^ 6
        rw [length_encodeRingInput]; exact ringWorkspace_lt_pow x.n)
    exact h1.mono hw
  obtain ⟨v, y, steps, hruns, hhalt, hsteps, hv1, hiff⟩ := hthm x.A x.M w hfit
  have hsz : x.n * x.n + 1 ≤ x.encode.length + 1 := by
    change x.n * x.n + 1 ≤ (encodeRingInput x.A x.M).length + 1
    rw [length_encodeRingInput]; omega
  exact ⟨v, steps + 1, ⟨⟨pc, y⟩, steps, hruns, hhalt, rfl⟩,
    hsteps.trans (Nat.mul_le_mul_left C hsz), hv1, hiff⟩

end Papers.arxiv_2608_07272
