module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wang, Guodong Zhou, "A Symmetric
   Counterexample to the Snashall--Solberg Conjecture", arXiv:2608.17706,
   https://arxiv.org/abs/2608.17706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17706.KoszulPullback

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.RingTheory.HochschildCohomology.Coboundary

/-!
# Dualized Bar Operations on Hochschild Cochains

This module defines the dualized bar-complex operators (`leftPrecomp`, `curryHead`, `sBarDual`,
`postMulLeft`, `bimodToRight`, `dBarDual`) on `HochschildCochain K (XuSnashallAlgebra K)` and
proves their commutation and differential identities (`dBarDual² = 0`, `curryHead ∘ dBarDual`,
`dBarDual ∘ bimodToRight`).

## Main definitions

* `Papers.arxiv_2608_17706.leftPrecomp`, `Papers.arxiv_2608_17706.curryHead`,
  `Papers.arxiv_2608_17706.sBarDual`, `Papers.arxiv_2608_17706.postMulLeft`: head-slot
  precomposition, head currying, dual bar contracting map, and left post-multiplication.
* `Papers.arxiv_2608_17706.bimodToRight`: embedding of `n`-cochains as `(n + 1)`-cochains.
* `Papers.arxiv_2608_17706.dBarDual`: dualized right-linear bar differential.

## Main results

* `Papers.arxiv_2608_17706.dBarDual_bimodToRight`: `dBarDual` intertwines `bimodToRight` with
  `hochschildCoboundaryDeg` up to sign `(-1) ^ (n + 1)`.
* `Papers.arxiv_2608_17706.dBarDual_comp_dBarDual`: `dBarDual K (n + 1) (dBarDual K n α) = 0`.
* `Papers.arxiv_2608_17706.curryHead_dBarDual`,
  `Papers.arxiv_2608_17706.sBarDual_dBarDual_leftPrecomp`: homotopy identities for `sBarDual`
  and `curryHead` against `dBarDual`.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Supports `thm:xu-snashall` (`Counterexample.tex`, lines 86--100)
by establishing the dualized bar-resolution identities used in the comparison quasi-isomorphism.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17706

open MulOpposite RingTheory

/-! ### 1. Tuple update helpers -/

/-- Updating coordinate `0` leaves `Fin.tail` unchanged. -/
theorem tail_update_zero {α : Type*} {n : ℕ} [DecidableEq (Fin (n + 1))]
    (u : Fin (n + 1) → α) (z : α) :
    Fin.tail (Function.update u 0 z) = Fin.tail u := by
  funext j; simp [Fin.tail]

/-- Taking `Fin.tail` commutes with updating a successor coordinate. -/
theorem tail_update_succ {α : Type*} {n : ℕ} [DecidableEq (Fin (n + 1))]
    (u : Fin (n + 1) → α) (j : Fin n) (z : α) :
    Fin.tail (Function.update u j.succ z) = Function.update (Fin.tail u) j z := by
  funext k
  by_cases h : k = j
  · subst h; simp [Fin.tail]
  · simp [Fin.tail, Function.update_of_ne (Fin.succ_inj.ne.mpr h), Function.update_of_ne h]

/-- `Fin.cons` intertwines tuple update at coordinate `i` with update at `i.succ`. -/
theorem fin_cons_update {α : Type*} {n : ℕ} [DecidableEq (Fin n)]
    [DecidableEq (Fin (n + 1))] (l : α) (u : Fin n → α) (i : Fin n) (z : α) :
    Fin.cons l (Function.update u i z) =
      Function.update (Fin.cons l u : Fin (n + 1) → α) i.succ z := by
  funext k
  cases k using Fin.cases with
  | zero => simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
  | succ j =>
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, Function.update_of_ne (Fin.succ_inj.ne.mpr hj)]

/-- Replacing the head of `Fin.cons b u` with `a` gives `Fin.cons a u`. -/
theorem fin_cons_eq_update_zero {α : Type*} {n : ℕ} [DecidableEq (Fin (n + 1))]
    (a b : α) (u : Fin n → α) :
    Fin.cons a u = Function.update (Fin.cons b u : Fin (n + 1) → α) 0 a := by
  funext k
  cases k using Fin.cases with
  | zero => simp
  | succ j => simp

/-- Left `XuSnashallAlgebra K` multiplication on `KoszulChain K n` commutes with `K`-scaling. -/
theorem smul_K_comm_left_chain {K : Type*} [CommRing K] {n : ℕ} (c : K)
    (a : XuSnashallAlgebra K) (x : KoszulChain K n) : a • (c • x) = c • (a • x) := by
  rw [← algebraMap_smul (XuSnashallAlgebra K) c x,
    ← algebraMap_smul (XuSnashallAlgebra K) c (a • x), ← smul_assoc, ← smul_assoc,
    smul_eq_mul, smul_eq_mul, Algebra.commutes]

/-! ### 2. Dualized bar operators and `dBarDual` identities -/

/-- Precomposition of coordinate `0` of an `(n + 1)`-cochain by left multiplication with `l`. -/
noncomputable def leftPrecomp (K : Type*) [CommRing K] (n : ℕ) (l : XuSnashallAlgebra K) :
    HochschildCochain K (XuSnashallAlgebra K) (n + 1) →ₗ[K]
      HochschildCochain K (XuSnashallAlgebra K) (n + 1) where
  toFun α :=
    ⟨α.toMultilinearMap.compLinearMap
      (fun i ↦ if i = 0 then LinearMap.mulLeft K l else LinearMap.id)⟩
  map_add' _ _ := HochschildCochain.ext_apply fun _ ↦ rfl
  map_smul' _ _ := HochschildCochain.ext_apply fun _ ↦ rfl

/-- Evaluation formula for `leftPrecomp`. -/
theorem leftPrecomp_apply {K : Type*} [CommRing K] {n : ℕ} (l : XuSnashallAlgebra K)
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1))
    (u : Fin (n + 1) → XuSnashallAlgebra K) :
    leftPrecomp K n l α u = α (Function.update u 0 (l * u 0)) := by
  change α (fun i ↦ (if i = 0 then LinearMap.mulLeft K l else LinearMap.id) (u i)) = _
  congr 1; funext i
  cases i using Fin.cases with
  | zero => simp
  | succ j => simp [Fin.succ_ne_zero]

/-- Evaluation of `leftPrecomp` on a `Fin.cons` tuple. -/
theorem leftPrecomp_cons {K : Type*} [CommRing K] {n : ℕ} (l x : XuSnashallAlgebra K)
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1)) (t : Fin n → XuSnashallAlgebra K) :
    leftPrecomp K n l α (Fin.cons x t) = α (Fin.cons (l * x) t) := by
  rw [leftPrecomp_apply, Fin.cons_zero, ← fin_cons_eq_update_zero]

/-- Precomposition by `1` is the identity map. -/
theorem leftPrecomp_one {K : Type*} [CommRing K] {n : ℕ}
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1)) :
    leftPrecomp K n 1 α = α := by
  ext u; rw [leftPrecomp_apply, one_mul, Function.update_eq_self]

/-- Fixing coordinate `0` of an `(n + 2)`-cochain at `l` to yield an `(n + 1)`-cochain. -/
noncomputable def curryHead (K : Type*) [CommRing K] (n : ℕ) :
    XuSnashallAlgebra K →ₗ[K]
      HochschildCochain K (XuSnashallAlgebra K) (n + 2) →ₗ[K]
        HochschildCochain K (XuSnashallAlgebra K) (n + 1) where
  toFun l :=
    { toFun := fun α ↦
        { toMultilinearMap :=
            { toFun := fun u ↦ α (Fin.cons l u)
              map_update_add' := fun u i x y ↦ by
                simp only [fin_cons_update, ← HochschildCochain.coe_toMultilinearMap,
                  MultilinearMap.map_update_add]
              map_update_smul' := fun u i c x ↦ by
                simp only [fin_cons_update, ← HochschildCochain.coe_toMultilinearMap,
                  MultilinearMap.map_update_smul] } }
      map_add' _ _ := HochschildCochain.ext_apply fun _ ↦ rfl
      map_smul' _ _ := HochschildCochain.ext_apply fun _ ↦ rfl }
  map_add' l₁ l₂ := LinearMap.ext fun α ↦ HochschildCochain.ext_apply fun u ↦ by
    classical
    change α (Fin.cons (l₁ + l₂) u) = α (Fin.cons l₁ u) + α (Fin.cons l₂ u)
    rw [fin_cons_eq_update_zero (l₁ + l₂) 0 u, fin_cons_eq_update_zero l₁ 0 u,
      fin_cons_eq_update_zero l₂ 0 u, ← HochschildCochain.coe_toMultilinearMap,
      MultilinearMap.map_update_add]
  map_smul' c l := LinearMap.ext fun α ↦ HochschildCochain.ext_apply fun u ↦ by
    classical
    change α (Fin.cons (c • l) u) = c • α (Fin.cons l u)
    rw [fin_cons_eq_update_zero (c • l) 0 u, fin_cons_eq_update_zero l 0 u,
      ← HochschildCochain.coe_toMultilinearMap, MultilinearMap.map_update_smul,
      RingHom.id_apply]

/-- Evaluation formula for `curryHead`. -/
theorem curryHead_apply {K : Type*} [CommRing K] {n : ℕ} (l : XuSnashallAlgebra K)
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 2))
    (u : Fin (n + 1) → XuSnashallAlgebra K) :
    curryHead K n l α u = α (Fin.cons l u) := by rfl

/-- Compatibility of `curryHead` with `leftPrecomp`. -/
theorem curryHead_leftPrecomp {K : Type*} [CommRing K] {n : ℕ}
    (l x : XuSnashallAlgebra K) (α : HochschildCochain K (XuSnashallAlgebra K) (n + 2)) :
    curryHead K n x (leftPrecomp K (n + 1) l α) = curryHead K n (l * x) α := by
  ext u; rw [curryHead_apply, leftPrecomp_cons, curryHead_apply]

/-- Dual bar contracting map inserting `1` at coordinate `0`. -/
noncomputable def sBarDual (K : Type*) [CommRing K] (n : ℕ) :
    HochschildCochain K (XuSnashallAlgebra K) (n + 2) →ₗ[K]
      HochschildCochain K (XuSnashallAlgebra K) (n + 1) :=
  curryHead K n 1

/-- Evaluation formula for `sBarDual`. -/
theorem sBarDual_apply {K : Type*} [CommRing K] {n : ℕ}
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 2))
    (u : Fin (n + 1) → XuSnashallAlgebra K) :
    sBarDual K n α u = α (Fin.cons 1 u) := by rfl

/-- Left post-multiplication of cochain outputs by `l`. -/
noncomputable def postMulLeft (K : Type*) [CommRing K] (n : ℕ) (l : XuSnashallAlgebra K) :
    HochschildCochain K (XuSnashallAlgebra K) n →ₗ[K]
      HochschildCochain K (XuSnashallAlgebra K) n where
  toFun α := ⟨(LinearMap.mulLeft K l).compMultilinearMap α.toMultilinearMap⟩
  map_add' _ _ := HochschildCochain.ext_apply fun _ ↦ mul_add _ _ _
  map_smul' _ _ := HochschildCochain.ext_apply fun _ ↦ mul_smul_comm _ _ _

/-- Evaluation formula for `postMulLeft`. -/
theorem postMulLeft_apply {K : Type*} [CommRing K] {n : ℕ} (l : XuSnashallAlgebra K)
    (α : HochschildCochain K (XuSnashallAlgebra K) n) (u : Fin n → XuSnashallAlgebra K) :
    postMulLeft K n l α u = l * α u := by rfl

/-- `curryHead` commutes with `postMulLeft`. -/
theorem curryHead_postMulLeft {K : Type*} [CommRing K] {n : ℕ}
    (l x : XuSnashallAlgebra K) (α : HochschildCochain K (XuSnashallAlgebra K) (n + 2)) :
    curryHead K n x (postMulLeft K (n + 2) l α) = postMulLeft K (n + 1) l (curryHead K n x α) := by
  ext u; rfl

/-- `sBarDual` commutes with `postMulLeft`. -/
theorem sBarDual_postMulLeft {K : Type*} [CommRing K] {n : ℕ}
    (l : XuSnashallAlgebra K) (α : HochschildCochain K (XuSnashallAlgebra K) (n + 2)) :
    sBarDual K n (postMulLeft K (n + 2) l α) = postMulLeft K (n + 1) l (sBarDual K n α) :=
  curryHead_postMulLeft l 1 α

/-- Embed an `n`-cochain `f` as a right-linear `(n + 1)`-cochain `(a, u) ↦ a * f u`. -/
noncomputable def bimodToRight (K : Type*) [CommRing K] (n : ℕ) :
    HochschildCochain K (XuSnashallAlgebra K) n →ₗ[K]
      HochschildCochain K (XuSnashallAlgebra K) (n + 1) where
  toFun f :=
    { toMultilinearMap :=
        { toFun := fun u ↦ u 0 * f (Fin.tail u)
          map_update_add' := fun u i x y ↦ by
            cases i using Fin.cases with
            | zero => simp [tail_update_zero, add_mul]
            | succ j =>
              have h0 : Function.update u j.succ (x + y) 0 = u 0 :=
                Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
              have h1 : Function.update u j.succ x 0 = u 0 :=
                Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
              have h2 : Function.update u j.succ y 0 = u 0 :=
                Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
              simp only [h0, h1, h2, tail_update_succ, ← HochschildCochain.coe_toMultilinearMap,
                MultilinearMap.map_update_add, mul_add]
          map_update_smul' := fun u i c x ↦ by
            cases i using Fin.cases with
            | zero => simp [tail_update_zero]
            | succ j =>
              have h0 : Function.update u j.succ (c • x) 0 = u 0 :=
                Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
              have h1 : Function.update u j.succ x 0 = u 0 :=
                Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
              simp only [h0, h1, tail_update_succ, ← HochschildCochain.coe_toMultilinearMap,
                MultilinearMap.map_update_smul, mul_smul_comm] } }
  map_add' _ _ := HochschildCochain.ext_apply fun _ ↦ mul_add _ _ _
  map_smul' _ _ := HochschildCochain.ext_apply fun _ ↦ by
    simp only [HochschildCochain.coe_mk, MultilinearMap.coe_mk, RingHom.id_apply,
      HochschildCochain.smul_apply, mul_smul_comm]

/-- Evaluation formula for `bimodToRight`. -/
theorem bimodToRight_apply {K : Type*} [CommRing K] {n : ℕ}
    (f : HochschildCochain K (XuSnashallAlgebra K) n)
    (u : Fin (n + 1) → XuSnashallAlgebra K) :
    bimodToRight K n f u = u 0 * f (Fin.tail u) := by rfl

/-- `bimodToRight K n` is injective. -/
theorem bimodToRight_injective {K : Type*} [CommRing K] (n : ℕ) :
    Function.Injective (bimodToRight K n) := by
  intro f g h
  ext t
  have hcons := congrFun (congrArg DFunLike.coe h) (Fin.cons 1 t)
  simpa [bimodToRight_apply] using hcons

/-- `bimodToRight` intertwines `leftPrecomp` with `postMulLeft`. -/
theorem leftPrecomp_bimodToRight {K : Type*} [CommRing K] {n : ℕ}
    (l : XuSnashallAlgebra K) (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    leftPrecomp K n l (bimodToRight K n f) = postMulLeft K (n + 1) l (bimodToRight K n f) := by
  ext u
  rw [leftPrecomp_apply, bimodToRight_apply, postMulLeft_apply, bimodToRight_apply,
    Function.update_self, tail_update_zero, mul_assoc]

/-- Currying `bimodToRight` at `l` gives `postMulLeft`. -/
theorem curryHead_bimodToRight {K : Type*} [CommRing K] {n : ℕ}
    (l : XuSnashallAlgebra K) (f : HochschildCochain K (XuSnashallAlgebra K) (n + 1)) :
    curryHead K n l (bimodToRight K (n + 1) f) = postMulLeft K (n + 1) l f := by
  ext u; rw [curryHead_apply, bimodToRight_apply, postMulLeft_apply, Fin.cons_zero, Fin.tail_cons]

private theorem negOnePow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  obtain ⟨k, hk⟩ := h
  have hab : (-1 : ℤ) ^ (a + b) = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℤ) ^ a = (-1 : ℤ) ^ a * ((-1 : ℤ) ^ b * (-1 : ℤ) ^ b) := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
    _ = (-1 : ℤ) ^ (a + b) * (-1 : ℤ) ^ b := by rw [← mul_assoc, ← pow_add]
    _ = (-1 : ℤ) ^ b := by rw [hab, one_mul]

/-- Dualized right-linear bar differential on `(n + 1)`-cochains. -/
noncomputable def dBarDual (K : Type*) [CommRing K] (n : ℕ) :
    HochschildCochain K (XuSnashallAlgebra K) (n + 1) →ₗ[K]
      HochschildCochain K (XuSnashallAlgebra K) (n + 2) :=
  (-1 : ℤ) ^ (n + 1) •
    (hochschildCoboundaryDeg K (XuSnashallAlgebra K) (n + 1) -
      (-1 : ℤ) ^ (n + 2) • bimodToRight K (n + 1))

/-- Explicit evaluation formula for `dBarDual`. -/
theorem dBarDual_apply {K : Type*} [CommRing K] {n : ℕ}
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1))
    (u : Fin (n + 2) → XuSnashallAlgebra K) :
    dBarDual K n α u =
      (∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • α (Fin.contractNth j.castSucc (· * ·) u)) +
        (-1 : ℤ) ^ (n + 1) • (α (Fin.init u) * u (Fin.last (n + 1))) := by
  rw [dBarDual, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    HochschildCochain.zsmul_apply, HochschildCochain.sub_apply, HochschildCochain.zsmul_apply,
    hochschildCoboundaryDeg_apply, bimodToRight_apply,
    show (-1 : ℤ) ^ (n + 1 + 1) = (-1 : ℤ) ^ (n + 2) from rfl,
    add_assoc, add_sub_cancel_left, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, ← pow_add]
  congr 1
  exact negOnePow_eq_of_even_add ⟨n + 1, by have := j.isLt; omega⟩

/-- `dBarDual` commutes with `postMulLeft`. -/
theorem dBarDual_postMulLeft {K : Type*} [CommRing K] {n : ℕ} (l : XuSnashallAlgebra K)
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1)) :
    dBarDual K n (postMulLeft K (n + 1) l α) = postMulLeft K (n + 2) l (dBarDual K n α) := by
  ext u
  simp only [dBarDual_apply, postMulLeft_apply, mul_add, Finset.mul_sum, mul_smul_comm, mul_assoc]

/-- `dBarDual` intertwines `bimodToRight` with `hochschildCoboundaryDeg`. -/
theorem dBarDual_bimodToRight {K : Type*} [CommRing K] (n : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    dBarDual K n (bimodToRight K n f) =
      (-1 : ℤ) ^ (n + 1) • bimodToRight K (n + 1) (hochschildCoboundaryDeg K _ n f) := by
  ext u
  rw [dBarDual_apply, HochschildCochain.zsmul_apply,
    bimodToRight_apply (K := K) (n := n + 1), hochschildCoboundaryDeg_apply,
    mul_add, mul_add, Finset.mul_sum, smul_add, smul_add, Finset.smul_sum]
  have hsum :
      (∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
          bimodToRight K n f (Fin.contractNth j.castSucc (· * ·) u)) =
        bimodToRight K n f (Fin.contractNth (0 : Fin (n + 1)).castSucc (· * ·) u) +
          ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) •
            bimodToRight K n f (Fin.contractNth j.succ.castSucc (· * ·) u) := by
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_zsmul]
    simp only [Fin.val_succ]
  have h0 : bimodToRight K n f (Fin.contractNth (0 : Fin (n + 1)).castSucc (· * ·) u) =
      (-1 : ℤ) ^ (n + 1) •
        (u 0 * ((-1 : ℤ) ^ (n + 1) • (Fin.tail u 0 * f (Fin.tail (Fin.tail u))))) := by
    have ht : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
    conv_lhs => rw [← ht]
    rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, Fin.contractNth_zero_cons,
      bimodToRight_apply, Fin.cons_zero, Fin.tail_cons, mul_smul_comm, smul_smul, ← pow_add,
      show n + 1 + (n + 1) = 2 * (n + 1) by omega, pow_mul]
    norm_num; rw [mul_assoc]
  have hj : ∀ j : Fin n,
      (-1 : ℤ) ^ ((j : ℕ) + 1) •
          bimodToRight K n f (Fin.contractNth j.succ.castSucc (· * ·) u) =
        (-1 : ℤ) ^ (n + 1) •
          (u 0 * ((-1 : ℤ) ^ (n - (j : ℕ)) •
            f (Fin.contractNth j.castSucc (· * ·) (Fin.tail u)))) := by
    intro j
    have ht : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
    conv_lhs => rw [← ht]
    rw [← Fin.succ_castSucc, Fin.contractNth_succ_cons, bimodToRight_apply, Fin.cons_zero,
      Fin.tail_cons, mul_smul_comm, smul_smul, ← pow_add]
    congr 1
    exact negOnePow_eq_of_even_add ⟨n + 1, by have := j.isLt; omega⟩
  have hlast :
      (-1 : ℤ) ^ (n + 1) • (bimodToRight K n f (Fin.init u) * u (Fin.last (n + 1))) =
        (-1 : ℤ) ^ (n + 1) • (u 0 * (f (Fin.init (Fin.tail u)) * Fin.tail u (Fin.last n))) := by
    rw [bimodToRight_apply, mul_assoc]
    rfl
  rw [hsum, h0, Finset.sum_congr rfl (fun j _ ↦ hj j), hlast]

private theorem dBarDual_eq_neg_sum_cofaceFun {K : Type*} [CommRing K] (n : ℕ)
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1))
    (u : Fin (n + 2) → XuSnashallAlgebra K) :
    dBarDual K n α u =
      -∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) •
        TauCeti.hochschildBimoduleCofaceFun (fun _ _ ↦ (0 : XuSnashallAlgebra K))
          (fun b x ↦ x * b) α i u := by
  rw [Fin.sum_univ_succ, TauCeti.hochschildBimoduleCofaceFun_zero, smul_zero, zero_add,
    Fin.sum_univ_castSucc, Fin.succ_last, TauCeti.hochschildBimoduleCofaceFun_last]
  have hsum :
      (∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j.castSucc.succ : Fin (n + 3)) : ℕ) •
          TauCeti.hochschildBimoduleCofaceFun (fun _ _ ↦ (0 : XuSnashallAlgebra K))
            (fun b x ↦ x * b) α j.castSucc.succ u) =
        -(∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
          α (Fin.contractNth j.castSucc (· * ·) u)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.hochschildBimoduleCofaceFun_castSucc_succ, Fin.val_succ, Fin.val_castSucc,
      pow_succ, mul_comm, mul_smul, neg_one_zsmul]
  have hlast :
      (-1 : ℤ) ^ ((Fin.last (n + 2) : Fin (n + 3)) : ℕ) • (α (Fin.init u) * u (Fin.last (n + 1))) =
        -((-1 : ℤ) ^ (n + 1) • (α (Fin.init u) * u (Fin.last (n + 1)))) := by
    rw [Fin.val_last, pow_succ, mul_comm, mul_smul, neg_one_zsmul]
  rw [hsum, hlast, ← neg_add, neg_neg, dBarDual_apply]

/-- Square-zero differential identity `dBarDual K (n + 1) (dBarDual K n α) = 0`. -/
theorem dBarDual_comp_dBarDual {K : Type*} [CommRing K] (n : ℕ)
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1)) :
    dBarDual K (n + 1) (dBarDual K n α) = 0 := by
  ext u
  rw [dBarDual_eq_neg_sum_cofaceFun (n + 1), HochschildCochain.zero_apply, neg_eq_zero]
  set l : XuSnashallAlgebra K → XuSnashallAlgebra K → XuSnashallAlgebra K := fun _ _ ↦ 0
  set r : XuSnashallAlgebra K → XuSnashallAlgebra K → XuSnashallAlgebra K := fun b x ↦ x * b
  have hcoface : ∀ i : Fin (n + 4),
      TauCeti.hochschildBimoduleCofaceFun l r (dBarDual K n α) i u =
        -(∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) •
          TauCeti.hochschildBimoduleCofaceFun l r
            (TauCeti.hochschildBimoduleCofaceFun l r α j) i u) := by
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [TauCeti.hochschildBimoduleCofaceFun_zero, l, smul_zero, Finset.sum_const_zero,
        neg_zero]
    | succ i' =>
      cases i' using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, TauCeti.hochschildBimoduleCofaceFun_last,
          dBarDual_eq_neg_sum_cofaceFun n α (Fin.init u)]
        dsimp only [r]
        rw [neg_mul, Finset.sum_mul, neg_inj]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [TauCeti.hochschildBimoduleCofaceFun_last, smul_mul_assoc]
      | cast k =>
        rw [TauCeti.hochschildBimoduleCofaceFun_castSucc_succ,
          dBarDual_eq_neg_sum_cofaceFun n α (Fin.contractNth k.castSucc (· * ·) u), neg_inj]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [TauCeti.hochschildBimoduleCofaceFun_castSucc_succ]
  simp_rw [hcoface, smul_neg, Finset.sum_neg_distrib, neg_eq_zero]
  refine TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ TauCeti.hochschildBimoduleCofaceFun l r
      (TauCeti.hochschildBimoduleCofaceFun l r α j) i u)
    fun i j hij ↦ ?_
  exact congrFun (TauCeti.hochschildBimoduleCofaceFun_hochschildBimoduleCofaceFun (⇑α)
    (fun _ _ _ ↦ rfl) (fun a b x ↦ (mul_assoc x a b).symm)
    (fun _ b _ ↦ (zero_mul b).symm) hij) u

/-- Commutation of `curryHead` and `dBarDual`. -/
theorem curryHead_dBarDual {K : Type*} [CommRing K] (n : ℕ) (l : XuSnashallAlgebra K)
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 2)) :
    curryHead K (n + 1) l (dBarDual K (n + 1) α) =
      leftPrecomp K (n + 1) l α - dBarDual K n (curryHead K n l α) := by
  ext w
  rw [curryHead_apply, dBarDual_apply, HochschildCochain.sub_apply, leftPrecomp_apply,
    dBarDual_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_zsmul]
  have h0 : α (Fin.contractNth (0 : Fin (n + 2)).castSucc (· * ·) (Fin.cons l w)) =
      α (Function.update w 0 (l * w 0)) := by
    rw [show (0 : Fin (n + 2)).castSucc = 0 from rfl, Fin.contractNth_zero_cons,
      fin_cons_eq_update_zero _ (w 0), Fin.cons_self_tail]
  have hsum :
      (∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j.succ : Fin (n + 2)) : ℕ) •
          α (Fin.contractNth j.succ.castSucc (· * ·) (Fin.cons l w))) =
        -(∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
          curryHead K n l α (Fin.contractNth j.castSucc (· * ·) w)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Fin.succ_castSucc, Fin.contractNth_succ_cons, curryHead_apply, Fin.val_succ, pow_succ,
      mul_comm, mul_smul, neg_one_zsmul]
  have hlast :
      (-1 : ℤ) ^ (n + 1 + 1) •
          (α (Fin.init (Fin.cons l w : Fin (n + 3) → _)) *
            (Fin.cons l w : Fin (n + 3) → _) (Fin.last (n + 2))) =
        -((-1 : ℤ) ^ (n + 1) • (curryHead K n l α (Fin.init w) * w (Fin.last (n + 1)))) := by
    have hinit : Fin.init (Fin.cons l w : Fin (n + 3) → _) = Fin.cons l (Fin.init w) := by
      funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
    have hlast_w : (Fin.cons l w : Fin (n + 3) → _) (Fin.last (n + 2)) = w (Fin.last (n + 1)) :=
      rfl
    rw [hinit, hlast_w, curryHead_apply, pow_succ, mul_comm, mul_smul, neg_one_zsmul]
  rw [h0, hsum, hlast]
  abel

/-- Action of `sBarDual ∘ dBarDual ∘ leftPrecomp` on a tuple `t`. -/
theorem sBarDual_dBarDual_leftPrecomp {K : Type*} [CommRing K] (n : ℕ)
    (l : XuSnashallAlgebra K) (γ : HochschildCochain K (XuSnashallAlgebra K) (n + 1))
    (t : Fin (n + 1) → XuSnashallAlgebra K) :
    sBarDual K n (dBarDual K n (leftPrecomp K n l γ)) t = dBarDual K n γ (Fin.cons l t) := by
  rw [sBarDual_apply, dBarDual_apply, dBarDual_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul]
  have h0 :
      leftPrecomp K n l γ
          (Fin.contractNth (0 : Fin (n + 1)).castSucc (· * ·) (Fin.cons 1 t)) =
        γ (Fin.contractNth (0 : Fin (n + 1)).castSucc (· * ·) (Fin.cons l t)) := by
    rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, Fin.contractNth_zero_cons,
      Fin.contractNth_zero_cons, one_mul, leftPrecomp_cons]
  have hsum :
      (∑ j : Fin n, (-1 : ℤ) ^ ((j.succ : Fin (n + 1)) : ℕ) •
          leftPrecomp K n l γ (Fin.contractNth j.succ.castSucc (· * ·) (Fin.cons 1 t))) =
        ∑ j : Fin n, (-1 : ℤ) ^ ((j.succ : Fin (n + 1)) : ℕ) •
          γ (Fin.contractNth j.succ.castSucc (· * ·) (Fin.cons l t)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Fin.succ_castSucc, Fin.contractNth_succ_cons, Fin.contractNth_succ_cons,
      leftPrecomp_cons, mul_one]
  have hlast :
      (-1 : ℤ) ^ (n + 1) •
          (leftPrecomp K n l γ (Fin.init (Fin.cons 1 t : Fin (n + 2) → _)) *
            (Fin.cons 1 t : Fin (n + 2) → _) (Fin.last (n + 1))) =
        (-1 : ℤ) ^ (n + 1) •
          (γ (Fin.init (Fin.cons l t : Fin (n + 2) → _)) *
            (Fin.cons l t : Fin (n + 2) → _) (Fin.last (n + 1))) := by
    have hi1 : Fin.init (Fin.cons 1 t : Fin (n + 2) → _) = Fin.cons 1 (Fin.init t) := by
      funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
    have hi2 : Fin.init (Fin.cons l t : Fin (n + 2) → _) = Fin.cons l (Fin.init t) := by
      funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
    have hl1 : (Fin.cons 1 t : Fin (n + 2) → _) (Fin.last (n + 1)) = t (Fin.last n) := rfl
    have hl2 : (Fin.cons l t : Fin (n + 2) → _) (Fin.last (n + 1)) = t (Fin.last n) := rfl
    rw [hi1, hi2, hl1, hl2, leftPrecomp_cons, mul_one]
  rw [h0, hsum, hlast]

end Papers.arxiv_2608_17706
