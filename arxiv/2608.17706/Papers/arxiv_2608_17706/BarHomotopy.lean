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

public import Papers.arxiv_2608_17706.BarProjection

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Bar-to-Koszul Contracting Cochain Homotopy

This module constructs the dualized bar contracting homotopy `hDualFun` and the induced Hochschild
cochain homotopy `barHomotopyDual`, and proves that every Hochschild cocycle of positive degree is
cohomologous to the pullback `koszulToHochschild` of its Koszul projection `hochschildToKoszul`.

## Main definitions

* `Papers.arxiv_2608_17706.barHomotopyDual`: contracting cochain homotopy
  `HochschildCochain K (XuSnashallAlgebra K) (m + 1) →ₗ[K] HochschildCochain K _ m`.

## Main results

* `Papers.arxiv_2608_17706.hochschildCoboundaryDeg_barHomotopyDual`: explicit homotopy identity
  for `barHomotopyDual` on Hochschild cocycles in degree `m + 1`.
* `Papers.arxiv_2608_17706.koszulToHochschild_hochschildToKoszul_sub_mem_coboundariesDeg`:
  every Hochschild cocycle `f` of degree `m + 1` differs from
  `koszulToHochschild K (m + 1) (hochschildToKoszul K (m + 1) f)` by a Hochschild coboundary.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Supports `thm:xu-snashall` (`Counterexample.tex`, lines 86--100)
by proving that `koszulToHochschild` is a quasi-isomorphism in positive degree.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17706

open MulOpposite RingTheory

/-! ### 1. Comparison projectors `phiDual` and `psiBarDual` -/

private noncomputable def phiDual (K : Type*) [CommRing K] (n : ℕ) :
    HochschildCochain K (XuSnashallAlgebra K) (n + 1) →ₗ[K]
      HochschildCochain K (XuSnashallAlgebra K) (n + 1) where
  toFun α :=
    { toMultilinearMap :=
        { toFun := fun u ↦ psiDual K n α (u 0 • barToKoszul K n (Fin.tail u))
          map_update_add' := fun u i x y ↦ by
            cases i using Fin.cases with
            | zero => simp [tail_update_zero, add_smul, map_add]
            | succ j =>
              have h0 : Function.update u j.succ (x + y) 0 = u 0 :=
                Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
              have h1 : Function.update u j.succ x 0 = u 0 :=
                Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
              have h2 : Function.update u j.succ y 0 = u 0 :=
                Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
              simp only [h0, h1, h2, tail_update_succ,
                MultilinearMap.map_update_add, smul_add, map_add]
          map_update_smul' := fun u i c x ↦ by
            cases i using Fin.cases with
            | zero => simp [tail_update_zero, smul_assoc, map_smul]
            | succ j =>
              have h0 : Function.update u j.succ (c • x) 0 = u 0 :=
                Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
              have h1 : Function.update u j.succ x 0 = u 0 :=
                Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
              simp only [h0, h1, tail_update_succ,
                MultilinearMap.map_update_smul, smul_K_comm_left_chain, map_smul] } }
  map_add' _ _ := HochschildCochain.ext_apply fun _ ↦ by
    simp only [HochschildCochain.add_apply, map_add, LinearMap.add_apply]
    rfl
  map_smul' _ _ := HochschildCochain.ext_apply fun _ ↦ by
    simp only [HochschildCochain.smul_apply, map_smul, LinearMap.smul_apply]
    rfl

private theorem phiDual_apply {K : Type*} [CommRing K] {n : ℕ}
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1))
    (u : Fin (n + 1) → XuSnashallAlgebra K) :
    phiDual K n α u = psiDual K n α (u 0 • barToKoszul K n (Fin.tail u)) := by rfl

private theorem phiDual_cons_one {K : Type*} [CommRing K] {n : ℕ}
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1))
    (t : Fin n → XuSnashallAlgebra K) :
    phiDual K n α (Fin.cons 1 t) = psiDual K n α (barToKoszul K n t) := by
  rw [phiDual_apply, Fin.cons_zero, Fin.tail_cons, one_smul]

private theorem phiDual_bimodToRight {K : Type*} [CommRing K] (n : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) n) :
    phiDual K n (bimodToRight K n f) =
      bimodToRight K n (koszulToHochschild K n (hochschildToKoszul K n f)) := by
  ext u
  rw [phiDual_apply, bimodToRight_apply, koszulToHochschild_apply,
    koszulCochainEval_hochschildToKoszul, psiDual_bimodToRight_smul_left]

private theorem psiDual_koszulDiff_barToKoszul {K : Type*} [CommRing K] (n : ℕ)
    (γ : HochschildCochain K (XuSnashallAlgebra K) (n + 1))
    (t : Fin (n + 1) → XuSnashallAlgebra K) :
    psiDual K n γ (koszulDiff K n (barToKoszul K (n + 1) t)) =
      sBarDual K n (dBarDual K n (phiDual K n γ)) t := by
  rw [koszulDiff_comp_barToKoszul, map_add, map_add, map_sum, sBarDual_apply, dBarDual_apply,
    Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_zsmul]
  simp_rw [map_zsmul]
  rw [psiDual_smul_right]
  have hp0 : psiDual K n γ (t 0 • barToKoszul K n (Fin.tail t)) =
      phiDual K n γ (Fin.contractNth (0 : Fin (n + 1)).castSucc (· * ·) (Fin.cons 1 t)) := by
    rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, Fin.contractNth_zero_cons, one_mul,
      Fin.cons_self_tail, phiDual_apply]
  have hsum :
      (∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) •
          psiDual K n γ (barToKoszul K n (Fin.contractNth j.castSucc (· * ·) t))) =
        ∑ j : Fin n, (-1 : ℤ) ^ ((j.succ : Fin (n + 1)) : ℕ) •
          phiDual K n γ (Fin.contractNth j.succ.castSucc (· * ·) (Fin.cons 1 t)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Fin.succ_castSucc, Fin.contractNth_succ_cons, phiDual_cons_one, Fin.val_succ]
  have hlast :
      (-1 : ℤ) ^ (n + 1) • (psiDual K n γ (barToKoszul K n (Fin.init t)) * t (Fin.last n)) =
        (-1 : ℤ) ^ (n + 1) •
          (phiDual K n γ (Fin.init (Fin.cons 1 t : Fin (n + 2) → _)) *
            (Fin.cons 1 t : Fin (n + 2) → _) (Fin.last (n + 1))) := by
    have hi : Fin.init (Fin.cons 1 t : Fin (n + 2) → _) = Fin.cons 1 (Fin.init t) := by
      funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
    have hl : (Fin.cons 1 t : Fin (n + 2) → _) (Fin.last (n + 1)) = t (Fin.last n) := rfl
    rw [hi, hl, phiDual_cons_one]
  rw [hp0, hsum, hlast]

private noncomputable def psiBarDual (K : Type*) [CommRing K] (n : ℕ) :
    HochschildCochain K (XuSnashallAlgebra K) (n + 1) →ₗ[K]
      HochschildCochain K (XuSnashallAlgebra K) n where
  toFun α :=
    { toMultilinearMap :=
        { toFun := fun t ↦ psiDual K n α (barToKoszul K n t)
          map_update_add' := fun t i x y ↦ by
            simp only [MultilinearMap.map_update_add, map_add]
          map_update_smul' := fun t i c x ↦ by
            simp only [MultilinearMap.map_update_smul, map_smul] } }
  map_add' _ _ := HochschildCochain.ext_apply fun _ ↦ by
    simp only [HochschildCochain.add_apply, map_add, LinearMap.add_apply]
    rfl
  map_smul' _ _ := HochschildCochain.ext_apply fun _ ↦ by
    simp only [HochschildCochain.smul_apply, map_smul, LinearMap.smul_apply]
    rfl

private theorem psiBarDual_apply {K : Type*} [CommRing K] {n : ℕ}
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1))
    (t : Fin n → XuSnashallAlgebra K) :
    psiBarDual K n α t = psiDual K n α (barToKoszul K n t) := by rfl

private theorem psiBarDual_postMulLeft {K : Type*} [CommRing K] {n : ℕ}
    (l : XuSnashallAlgebra K) (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1)) :
    psiBarDual K n (postMulLeft K (n + 1) l α) = postMulLeft K n l (psiBarDual K n α) := by
  ext t
  rw [psiBarDual_apply, postMulLeft_apply, psiBarDual_apply, psiDual_postMulLeft]

private theorem psiBarDual_leftPrecomp {K : Type*} [CommRing K] {n : ℕ}
    (l : XuSnashallAlgebra K) (α : HochschildCochain K (XuSnashallAlgebra K) (n + 1))
    (t : Fin n → XuSnashallAlgebra K) :
    psiBarDual K n (leftPrecomp K n l α) t = phiDual K n α (Fin.cons l t) := by
  rw [psiBarDual_apply, psiDual_leftPrecomp, phiDual_apply, Fin.cons_zero, Fin.tail_cons]

private theorem psiBarDual_dBarDual {K : Type*} [CommRing K] (n : ℕ)
    (γ : HochschildCochain K (XuSnashallAlgebra K) (n + 1)) :
    psiBarDual K (n + 1) (dBarDual K n γ) = sBarDual K n (dBarDual K n (phiDual K n γ)) := by
  ext t
  rw [psiBarDual_apply, psiDual_dBarDual, psiDual_koszulDiff_barToKoszul]

/-! ### 2. Inductive dualized contracting homotopy `hDualFun` -/

private noncomputable def headTailCochain (K : Type*) [CommRing K] (m : ℕ)
    (G : XuSnashallAlgebra K →ₗ[K] HochschildCochain K (XuSnashallAlgebra K) m) :
    HochschildCochain K (XuSnashallAlgebra K) (m + 1) where
  toMultilinearMap :=
    { toFun := fun u ↦ G (u 0) (Fin.tail u)
      map_update_add' := fun u i x y ↦ by
        cases i using Fin.cases with
        | zero => simp [tail_update_zero]
        | succ j =>
          have h0 : Function.update u j.succ (x + y) 0 = u 0 :=
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          have h1 : Function.update u j.succ x 0 = u 0 :=
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          have h2 : Function.update u j.succ y 0 = u 0 :=
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          simp only [h0, h1, h2, tail_update_succ, ← HochschildCochain.coe_toMultilinearMap,
            MultilinearMap.map_update_add]
      map_update_smul' := fun u i c x ↦ by
        cases i using Fin.cases with
        | zero => simp [tail_update_zero]
        | succ j =>
          have h0 : Function.update u j.succ (c • x) 0 = u 0 :=
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          have h1 : Function.update u j.succ x 0 = u 0 :=
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          simp only [h0, h1, tail_update_succ, ← HochschildCochain.coe_toMultilinearMap,
            MultilinearMap.map_update_smul] }

private noncomputable def headTailCochainHom (K : Type*) [CommRing K] (m : ℕ) :
    (XuSnashallAlgebra K →ₗ[K] HochschildCochain K (XuSnashallAlgebra K) m) →ₗ[K]
      HochschildCochain K (XuSnashallAlgebra K) (m + 1) where
  toFun := headTailCochain K m
  map_add' _ _ := HochschildCochain.ext_apply fun _ ↦ rfl
  map_smul' _ _ := HochschildCochain.ext_apply fun _ ↦ rfl

private theorem headTailCochainHom_apply {K : Type*} [CommRing K] {m : ℕ}
    (G : XuSnashallAlgebra K →ₗ[K] HochschildCochain K (XuSnashallAlgebra K) m)
    (u : Fin (m + 1) → XuSnashallAlgebra K) :
    headTailCochainHom K m G u = G (u 0) (Fin.tail u) := by rfl

private noncomputable def cochainEval (K : Type*) [CommRing K] (m : ℕ)
    (v : Fin m → XuSnashallAlgebra K) :
    HochschildCochain K (XuSnashallAlgebra K) m →ₗ[K] XuSnashallAlgebra K where
  toFun γ := γ v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def hDualStepZero (K : Type*) [CommRing K] :
    HochschildCochain K (XuSnashallAlgebra K) 1 →ₗ[K]
      HochschildCochain K (XuSnashallAlgebra K) 0 :=
  (HochschildCochain.constOfIsEmpty K (XuSnashallAlgebra K)).toLinearMap ∘ₗ
    (cochainEval K 1 (fun _ ↦ 1) - cochainEval K 0 0 ∘ₗ psiBarDual K 0)

private noncomputable def hDualFun (K : Type*) [CommRing K] :
    (n : ℕ) → HochschildCochain K (XuSnashallAlgebra K) (n + 2) →ₗ[K]
      HochschildCochain K (XuSnashallAlgebra K) (n + 1)
  | 0 =>
      headTailCochainHom K 0 ∘ₗ
        LinearMap.llcomp K _ _ _ (hDualStepZero K) ∘ₗ LinearMap.flip (curryHead K 0)
  | n + 1 =>
      headTailCochainHom K (n + 1) ∘ₗ
        LinearMap.llcomp K _ _ _
          (sBarDual K n - psiBarDual K (n + 1) - sBarDual K n ∘ₗ dBarDual K n ∘ₗ hDualFun K n) ∘ₗ
        LinearMap.flip (curryHead K (n + 1))

private noncomputable def hDualStep (K : Type*) [CommRing K] :
    (n : ℕ) → HochschildCochain K (XuSnashallAlgebra K) (n + 1) →ₗ[K]
      HochschildCochain K (XuSnashallAlgebra K) n
  | 0 => hDualStepZero K
  | n + 1 =>
      sBarDual K n - psiBarDual K (n + 1) - sBarDual K n ∘ₗ dBarDual K n ∘ₗ hDualFun K n

private theorem hDualStepZero_apply {K : Type*} [CommRing K]
    (γ : HochschildCochain K (XuSnashallAlgebra K) 1) (t : Fin 0 → XuSnashallAlgebra K) :
    hDualStepZero K γ t = γ (fun _ ↦ 1) - psiDual K 0 γ (barToKoszul K 0 0) := by
  change (HochschildCochain.constOfIsEmpty K (XuSnashallAlgebra K)
    (γ (fun _ ↦ 1) - psiBarDual K 0 γ 0)) t = _
  rw [HochschildCochain.constOfIsEmpty_apply, psiBarDual_apply]

private theorem hDualStep_succ_apply {K : Type*} [CommRing K] {n : ℕ}
    (γ : HochschildCochain K (XuSnashallAlgebra K) (n + 2))
    (t : Fin (n + 1) → XuSnashallAlgebra K) :
    hDualStep K (n + 1) γ t =
      sBarDual K n γ t - psiBarDual K (n + 1) γ t -
        sBarDual K n (dBarDual K n (hDualFun K n γ)) t := by
  rfl

private theorem hDualFun_apply {K : Type*} [CommRing K] (n : ℕ)
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 2))
    (u : Fin (n + 1) → XuSnashallAlgebra K) :
    hDualFun K n α u = hDualStep K n (curryHead K n (u 0) α) (Fin.tail u) := by
  cases n <;> rfl

private theorem hDualFun_cons {K : Type*} [CommRing K] (n : ℕ) (l : XuSnashallAlgebra K)
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 2))
    (t : Fin n → XuSnashallAlgebra K) :
    hDualFun K n α (Fin.cons l t) = hDualStep K n (curryHead K n l α) t := by
  rw [hDualFun_apply, Fin.cons_zero, Fin.tail_cons]

private theorem hDualFun_leftPrecomp {K : Type*} [CommRing K] (n : ℕ) (l : XuSnashallAlgebra K)
    (α : HochschildCochain K (XuSnashallAlgebra K) (n + 2)) :
    hDualFun K n (leftPrecomp K (n + 1) l α) = leftPrecomp K n l (hDualFun K n α) := by
  ext u
  rw [leftPrecomp_apply, hDualFun_apply, hDualFun_apply, curryHead_leftPrecomp,
    Function.update_self, tail_update_zero]

private theorem hDualStep_postMulLeft {K : Type*} [CommRing K] :
    ∀ (n : ℕ) (l : XuSnashallAlgebra K) (γ : HochschildCochain K (XuSnashallAlgebra K) (n + 1)),
      hDualStep K n (postMulLeft K (n + 1) l γ) = postMulLeft K n l (hDualStep K n γ)
  | 0, l, γ => by
    ext t
    rw [postMulLeft_apply, hDualStep, hDualStepZero_apply, hDualStepZero_apply, postMulLeft_apply,
      psiDual_postMulLeft, mul_sub]
  | n + 1, l, γ => by
    have hfun : hDualFun K n (postMulLeft K (n + 2) l γ) =
        postMulLeft K (n + 1) l (hDualFun K n γ) := by
      ext u
      rw [postMulLeft_apply, hDualFun_apply, hDualFun_apply, curryHead_postMulLeft,
        hDualStep_postMulLeft n, postMulLeft_apply]
    ext t
    rw [postMulLeft_apply, hDualStep_succ_apply, hDualStep_succ_apply, sBarDual_postMulLeft,
      psiBarDual_postMulLeft, hfun, dBarDual_postMulLeft, sBarDual_postMulLeft, postMulLeft_apply,
      postMulLeft_apply, postMulLeft_apply, mul_sub, mul_sub]

private theorem hDualFun_bimodToRight {K : Type*} [CommRing K] (n : ℕ)
    (f : HochschildCochain K (XuSnashallAlgebra K) (n + 1)) :
    hDualFun K n (bimodToRight K (n + 1) f) = bimodToRight K n (hDualStep K n f) := by
  ext u
  rw [hDualFun_apply, bimodToRight_apply, curryHead_bimodToRight, hDualStep_postMulLeft,
    postMulLeft_apply]

/-! ### 3. Contracting homotopy equation and cochain equivalence -/

private theorem hDualFun_zero_dBarDual_zero {K : Type*} [CommRing K]
    (β : HochschildCochain K (XuSnashallAlgebra K) 1) :
    hDualFun K 0 (dBarDual K 0 β) = β - phiDual K 0 β := by
  ext u
  have hu : u = fun _ ↦ u 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  have h1 : curryHead K 0 (u 0) (dBarDual K 0 β) (fun _ ↦ 1) = 0 := by
    rw [curryHead_apply, dBarDual_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_zsmul,
      pow_one, neg_one_zsmul]
    have hc : Fin.contractNth (0 : Fin 1).castSucc (· * ·)
        (Fin.cons (u 0) (fun _ : Fin 1 ↦ (1 : XuSnashallAlgebra K))) = fun _ ↦ u 0 := by
      rw [show (0 : Fin 1).castSucc = 0 from rfl, Fin.contractNth_zero_cons]
      funext k; rw [Fin.eq_zero k, mul_one]; rfl
    have hi : Fin.init (Fin.cons (u 0) (fun _ : Fin 1 ↦ (1 : XuSnashallAlgebra K)) :
        Fin 2 → _) = fun _ ↦ u 0 := by
      funext k; rw [Fin.eq_zero k]; rfl
    have hl : (Fin.cons (u 0) (fun _ : Fin 1 ↦ (1 : XuSnashallAlgebra K)) : Fin 2 → _)
        (Fin.last 1) = 1 := rfl
    rw [hc, hi, hl, mul_one, add_neg_cancel]
  have h2 : psiDual K 0 (curryHead K 0 (u 0) (dBarDual K 0 β)) (barToKoszul K 0 0) =
      phiDual K 0 β u - β u := by
    rw [barToKoszul_zero_eq, map_add, ← one_smul (XuSnashallAlgebra K) (koszulGen0₁ K),
      ← one_smul (XuSnashallAlgebra K) (koszulGen0₂ K),
      psiDual_zero_smul_left_gen0₁, psiDual_zero_smul_left_gen0₂]
    have hpair : ∀ e : XuSnashallAlgebra K,
        curryHead K 0 (u 0) (dBarDual K 0 β) (fun _ ↦ e) =
          β (fun _ ↦ u 0 * e) - β (fun _ ↦ u 0) * e := fun e ↦ by
      rw [curryHead_apply, dBarDual_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_zsmul,
        pow_one, neg_one_zsmul, ← sub_eq_add_neg]
      have hc : Fin.contractNth (0 : Fin 1).castSucc (· * ·)
          (Fin.cons (u 0) (fun _ : Fin 1 ↦ e)) = fun _ ↦ u 0 * e := by
        rw [show (0 : Fin 1).castSucc = 0 from rfl, Fin.contractNth_zero_cons]
        funext k; rw [Fin.eq_zero k]; rfl
      have hi : Fin.init (Fin.cons (u 0) (fun _ : Fin 1 ↦ e) : Fin 2 → _) =
          fun _ ↦ u 0 := by
        funext k; rw [Fin.eq_zero k]; rfl
      have hl : (Fin.cons (u 0) (fun _ : Fin 1 ↦ e) : Fin 2 → _) (Fin.last 1) = e := rfl
      rw [hc, hi, hl]
    have he1 : (1 : XuSnashallAlgebra K) * XuSnashallAlgebra.e₁ = XuSnashallAlgebra.e₁ :=
      one_mul _
    have he2 : (1 : XuSnashallAlgebra K) * XuSnashallAlgebra.e₂ = XuSnashallAlgebra.e₂ :=
      one_mul _
    rw [he1, he2, hpair, hpair, sub_mul, sub_mul, mul_assoc, mul_assoc,
      XuSnashallAlgebra.e₁_mul_e₁, XuSnashallAlgebra.e₂_mul_e₂]
    have hphi : phiDual K 0 β u =
        β (fun _ ↦ u 0 * XuSnashallAlgebra.e₁) * XuSnashallAlgebra.e₁ +
          β (fun _ ↦ u 0 * XuSnashallAlgebra.e₂) * XuSnashallAlgebra.e₂ := by
      rw [phiDual_apply, barToKoszul_zero_eq, smul_add, map_add,
        psiDual_zero_smul_left_gen0₁, psiDual_zero_smul_left_gen0₂]
    have hbeta : β (fun _ ↦ u 0) * XuSnashallAlgebra.e₁ +
        β (fun _ ↦ u 0) * XuSnashallAlgebra.e₂ = β u := by
      rw [← mul_add, XuSnashallAlgebra.e₁_add_e₂, mul_one, ← hu]
    rw [hphi]
    calc
      (β (fun _ ↦ u 0 * XuSnashallAlgebra.e₁) * XuSnashallAlgebra.e₁ -
          β (fun _ ↦ u 0) * XuSnashallAlgebra.e₁) +
        (β (fun _ ↦ u 0 * XuSnashallAlgebra.e₂) * XuSnashallAlgebra.e₂ -
          β (fun _ ↦ u 0) * XuSnashallAlgebra.e₂)
        = (β (fun _ ↦ u 0 * XuSnashallAlgebra.e₁) * XuSnashallAlgebra.e₁ +
            β (fun _ ↦ u 0 * XuSnashallAlgebra.e₂) * XuSnashallAlgebra.e₂) -
          (β (fun _ ↦ u 0) * XuSnashallAlgebra.e₁ +
            β (fun _ ↦ u 0) * XuSnashallAlgebra.e₂) := by abel
      _ = (β (fun _ ↦ u 0 * XuSnashallAlgebra.e₁) * XuSnashallAlgebra.e₁ +
            β (fun _ ↦ u 0 * XuSnashallAlgebra.e₂) * XuSnashallAlgebra.e₂) - β u := by rw [hbeta]
  rw [hDualFun_apply, hDualStep, hDualStepZero_apply, h1, h2, HochschildCochain.sub_apply]
  abel

private theorem hDualFun_homotopy {K : Type*} [CommRing K] :
    ∀ (n : ℕ) (α : HochschildCochain K (XuSnashallAlgebra K) (n + 2)),
      dBarDual K n (hDualFun K n α) + hDualFun K (n + 1) (dBarDual K (n + 1) α) =
        α - phiDual K (n + 1) α
  | n, α => by
    ext u
    rw [HochschildCochain.add_apply, HochschildCochain.sub_apply]
    have hu : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
    let l : XuSnashallAlgebra K := u 0
    let t : Fin (n + 1) → XuSnashallAlgebra K := Fin.tail u
    let γ : HochschildCochain K (XuSnashallAlgebra K) (n + 1) := curryHead K n l α
    have hleft :
        hDualFun K (n + 1) (dBarDual K (n + 1) α) (Fin.cons l t) =
          hDualStep K (n + 1) (leftPrecomp K (n + 1) l α) t -
            hDualStep K (n + 1) (dBarDual K n γ) t := by
      rw [hDualFun_cons, curryHead_dBarDual, map_sub, HochschildCochain.sub_apply]
    have hstep1 :
        hDualStep K (n + 1) (leftPrecomp K (n + 1) l α) t =
          α (Fin.cons l t) - phiDual K (n + 1) α (Fin.cons l t) -
            dBarDual K n (hDualFun K n α) (Fin.cons l t) := by
      rw [hDualStep_succ_apply, sBarDual_apply, leftPrecomp_cons, mul_one,
        psiBarDual_leftPrecomp, hDualFun_leftPrecomp, sBarDual_dBarDual_leftPrecomp]
    have hzero : hDualStep K (n + 1) (dBarDual K n γ) t = 0 := by
      rw [hDualStep_succ_apply, psiBarDual_dBarDual]
      have hker : dBarDual K n (γ - phiDual K n γ - hDualFun K n (dBarDual K n γ)) = 0 := by
        cases n with
        | zero =>
          rw [hDualFun_zero_dBarDual_zero, sub_self, map_zero]
        | succ m =>
          have ih := hDualFun_homotopy m γ
          have hdiff : γ - phiDual K (m + 1) γ - hDualFun K (m + 1) (dBarDual K (m + 1) γ) =
              dBarDual K m (hDualFun K m γ) := by
            rw [← ih]; abel
          rw [hdiff, dBarDual_comp_dBarDual]
      have hs : sBarDual K n (dBarDual K n γ) t -
            sBarDual K n (dBarDual K n (phiDual K n γ)) t -
            sBarDual K n (dBarDual K n (hDualFun K n (dBarDual K n γ))) t =
          sBarDual K n (dBarDual K n (γ - phiDual K n γ - hDualFun K n (dBarDual K n γ))) t := by
        simp only [map_sub, HochschildCochain.sub_apply]
      simp [hs, hker]
    have hmain := hleft.trans (by rw [hstep1, hzero, sub_zero])
    rw [← hu] at hmain
    rw [hmain]
    abel

/-- Explicit contracting cochain homotopy from `(m + 1)`-cochains to `m`-cochains on
`XuSnashallAlgebra K`. -/
noncomputable def barHomotopyDual (K : Type*) [CommRing K] (m : ℕ) :
    HochschildCochain K (XuSnashallAlgebra K) (m + 1) →ₗ[K]
      HochschildCochain K (XuSnashallAlgebra K) m :=
  (-1 : ℤ) ^ (m + 1) • hDualStep K m

/-- Homotopy coboundary formula for `barHomotopyDual` on any Hochschild `(m + 1)`-cocycle. -/
theorem hochschildCoboundaryDeg_barHomotopyDual {K : Type*} [CommRing K] (m : ℕ)
    {f : HochschildCochain K (XuSnashallAlgebra K) (m + 1)}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) (m + 1) f = 0) :
    hochschildCoboundaryDeg K (XuSnashallAlgebra K) m (barHomotopyDual K m f) =
      f - koszulToHochschild K (m + 1) (hochschildToKoszul K (m + 1) f) := by
  refine bimodToRight_injective (K := K) (m + 1) ?_
  have h1 : bimodToRight K (m + 1)
      (hochschildCoboundaryDeg K (XuSnashallAlgebra K) m (barHomotopyDual K m f)) =
      dBarDual K m (hDualFun K m (bimodToRight K (m + 1) f)) := by
    rw [barHomotopyDual, LinearMap.smul_apply, map_zsmul, map_zsmul, hDualFun_bimodToRight,
      dBarDual_bimodToRight]
  have hd : dBarDual K (m + 1) (bimodToRight K (m + 1) f) = 0 := by
    rw [dBarDual_bimodToRight, hf, map_zero, smul_zero]
  have h2 := hDualFun_homotopy m (bimodToRight K (m + 1) f)
  rw [hd, map_zero, add_zero, phiDual_bimodToRight, ← map_sub] at h2
  exact h1.trans h2

/-- Every Hochschild cocycle `f` of positive degree `m + 1` differs from the Koszul pullback
`koszulToHochschild K (m + 1) (hochschildToKoszul K (m + 1) f)` by a Hochschild coboundary. -/
theorem koszulToHochschild_hochschildToKoszul_sub_mem_coboundariesDeg {K : Type*} [CommRing K]
    (m : ℕ) {f : HochschildCochain K (XuSnashallAlgebra K) (m + 1)}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) (m + 1) f = 0) :
    f - koszulToHochschild K (m + 1) (hochschildToKoszul K (m + 1) f) ∈
      hochschildCoboundariesDeg K (XuSnashallAlgebra K) (m + 1) := by
  rw [mem_hochschildCoboundariesDeg_succ]
  exact ⟨barHomotopyDual K m f, hochschildCoboundaryDeg_barHomotopyDual m hf⟩

end Papers.arxiv_2608_17706
