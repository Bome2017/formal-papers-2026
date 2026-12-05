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

public import Papers.arxiv_2608_17706.KoszulComplex

import Mathlib.Tactic.FinCases

/-!
# Unperturbed Discrete Morse Homotopy and Error Operator on Koszul Chains

This module defines the right-`A`-linear section `koszulSec`, the unperturbed discrete Morse
homotopy `koszulHomotopy0`, and the perturbation error operator `koszulErr = id - koszulPhi` on
`KoszulChain K n`, together with exact formulas for `koszulErr` on all basis generators.

## Main definitions

* `Papers.arxiv_2608_17706.koszulSec`: right-`A`-linear section `σ : A → P₀`.
* `Papers.arxiv_2608_17706.koszulHomotopy0`: unperturbed discrete Morse homotopy
  `s⁰ₙ : Pₙ → P_{n+1}`.
* `Papers.arxiv_2608_17706.koszulPhi`, `Papers.arxiv_2608_17706.koszulErr`:
  unperturbed homotopy sum `Φₙ` and perturbation error `errₙ = id - Φₙ`.

## Main results

* `Papers.arxiv_2608_17706.koszulAug_koszulSec`,
  `Papers.arxiv_2608_17706.koszulSec_smul_right`: section property and right `A`-linearity.
* `Papers.arxiv_2608_17706.koszulHomotopy0_a_gen0orG`,
  `Papers.arxiv_2608_17706.koszulHomotopy0_b_gen0orG`,
  `Papers.arxiv_2608_17706.koszulHomotopy0_c_gen0₂`,
  `Papers.arxiv_2608_17706.koszulHomotopy0_a_genK`,
  `Papers.arxiv_2608_17706.koszulHomotopy0_b_genK`: explicit basis actions of `koszulHomotopy0`.
* `Papers.arxiv_2608_17706.koszulAug_comp_koszulErr`,
  `Papers.arxiv_2608_17706.koszulErr_comp_koszulSec`,
  `Papers.arxiv_2608_17706.koszulDiff_comp_koszulErr`: chain-map properties of `koszulErr`.
* `Papers.arxiv_2608_17706.koszulErr_zero_one`,
  `Papers.arxiv_2608_17706.koszulErr_zero_two`,
  `Papers.arxiv_2608_17706.koszulErr_succ_genG`,
  `Papers.arxiv_2608_17706.koszulErr_succ_genK`: explicit formulas for `koszulErr` on all
  left-`A` basis generators.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Supports `thm:xu-snashall` (`Counterexample.tex`, lines 86--100)
by constructing the unperturbed discrete Morse contracting data for the Koszul resolution.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17706

open MulOpposite

/-! ### 1. Section `koszulSec` and unperturbed discrete Morse homotopy `koszulHomotopy0` -/

/-- Right-`A`-linear section `σ : A → P₀` sending `x ↦ op x • (e₁ ⊗ e₁ + e₂ ⊗ e₂)`. -/
noncomputable def koszulSec (K : Type*) [CommRing K] :
    XuSnashallAlgebra K →ₗ[K] KoszulChain K 0 where
  toFun x := op x • (koszulGen0₁ K + koszulGen0₂ K)
  map_add' x y := by simp only [op_add, add_smul]
  map_smul' c x := by simp only [op_smul, smul_assoc, RingHom.id_apply]

/-- Application formula for `koszulSec`. -/
theorem koszulSec_apply {K : Type*} [CommRing K] (x : XuSnashallAlgebra K) :
    koszulSec K x = op x • (koszulGen0₁ K + koszulGen0₂ K) := by rfl

@[simp] theorem koszulAug_koszulSec (K : Type*) [CommRing K] (x : XuSnashallAlgebra K) :
    koszulAug K (koszulSec K x) = x := by
  rw [koszulSec_apply, koszulAug_smul_right, map_add, koszulAug_koszulGen0₁,
    koszulAug_koszulGen0₂, XuSnashallAlgebra.e₁_add_e₂, op_smul_eq_mul, one_mul]

/-- Right `A`-linearity of `koszulSec`. -/
theorem koszulSec_smul_right (K : Type*) [CommRing K] (x y : XuSnashallAlgebra K) :
    koszulSec K (x * y) = op y • koszulSec K x := by
  rw [koszulSec_apply, koszulSec_apply, op_mul, mul_smul]

private noncomputable def h0ZeroOne (K : Type*) [CommRing K] :
    KoszulLeftBasis .one → KoszulChain K 1
  | .e1 => 0
  | .a => koszulGenG K 1 0
  | .b => koszulGenG K 1 1
  | .ab => XuSnashallAlgebra.b (K := K) • koszulGenG K 1 0

private noncomputable def h0ZeroTwo (K : Type*) [CommRing K] :
    KoszulLeftBasis .two → KoszulChain K 1
  | .e2 => 0
  | .c => koszulGenK K 1
  | .bc => XuSnashallAlgebra.b (K := K) • koszulGenK K 1

private noncomputable def h0SuccOne (K : Type*) [CommRing K] (n : ℕ) (q : Fin (n + 2)) :
    KoszulLeftBasis .one → KoszulChain K (n + 1 + 1)
  | .e1 => 0
  | .a => koszulGenG K (n + 1 + 1) ⟨q, Nat.lt_succ_of_lt q.isLt⟩
  | .b => if (q : ℕ) = n + 1 then
      koszulGenG K (n + 1 + 1) ⟨q + 1, Nat.succ_lt_succ q.isLt⟩ else 0
  | .ab => XuSnashallAlgebra.b (K := K) •
      koszulGenG K (n + 1 + 1) ⟨q, Nat.lt_succ_of_lt q.isLt⟩

private noncomputable def h0SuccTwo (K : Type*) [CommRing K] (n : ℕ) :
    KoszulLeftBasis .one → KoszulChain K (n + 1 + 1)
  | .e1 => 0
  | .a => koszulGenK K (n + 1 + 1)
  | .b => 0
  | .ab => XuSnashallAlgebra.b (K := K) • koszulGenK K (n + 1 + 1)

/-- Unperturbed right-`A`-linear discrete Morse homotopy `s⁰ₙ : Pₙ → P_{n+1}`. -/
noncomputable def koszulHomotopy0 (K : Type*) [CommRing K] :
    (n : ℕ) → KoszulChain K n →ₗ[K] KoszulChain K (n + 1)
  | 0 =>
    { toFun := fun x ↦ liftRight K .one .one (h0ZeroOne K) x.rep.1 +
        liftRight K .two .two (h0ZeroTwo K) x.rep.2
      map_add' := fun x y ↦ by
        simp only [KoszulChain.rep_zero_add, Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun c x ↦ by simp [smul_add] }
  | n + 1 =>
    { toFun := fun x ↦
        (∑ q : Fin (n + 2), liftRight K .one .one (h0SuccOne K n q) (x.rep.1 q)) +
          liftRight K .one .two (h0SuccTwo K n) x.rep.2
      map_add' := fun x y ↦ by
        simp only [KoszulChain.rep_succ_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
          Finset.sum_add_distrib]; abel
      map_smul' := fun c x ↦ by simp [Finset.smul_sum, smul_add] }

private theorem koszulHomotopy0_zero_apply {K : Type*} [CommRing K] (x : KoszulChain K 0) :
    koszulHomotopy0 K 0 x = liftRight K .one .one (h0ZeroOne K) x.rep.1 +
      liftRight K .two .two (h0ZeroTwo K) x.rep.2 := by rfl

private theorem koszulHomotopy0_succ_apply {K : Type*} [CommRing K] (n : ℕ)
    (x : KoszulChain K (n + 1)) :
    koszulHomotopy0 K (n + 1) x =
      (∑ q : Fin (n + 2), liftRight K .one .one (h0SuccOne K n q) (x.rep.1 q)) +
        liftRight K .one .two (h0SuccTwo K n) x.rep.2 := by rfl

/-- Right `A`-linearity of `koszulHomotopy0`. -/
theorem koszulHomotopy0_smul_right (K : Type*) [CommRing K] (n : ℕ) (y : XuSnashallAlgebra K)
    (x : KoszulChain K n) :
    koszulHomotopy0 K n (op y • x) = op y • koszulHomotopy0 K n x := by
  cases n with
  | zero => simp [koszulHomotopy0_zero_apply, liftRight_smul_right, smul_add]
  | succ m =>
    simp [koszulHomotopy0_succ_apply, liftRight_smul_right, smul_add, Finset.smul_sum]

private theorem koszulHomotopy0_zero_one (K : Type*) [CommRing K] (idx : KoszulLeftBasis .one) :
    koszulHomotopy0 K 0 (leftBasisVal K .one idx • koszulGen0₁ K) = h0ZeroOne K idx := by
  rw [koszulHomotopy0_zero_apply]
  simp only [KoszulChain.rep_zero_smul, koszulGen0₁_rep, Prod.smul_fst, Prod.smul_snd, smul_zero,
    map_zero, add_zero]
  exact liftRight_leftBasisVal_smul_bimodGen K .one .one (h0ZeroOne K) idx
    (by cases idx <;> simp [h0ZeroOne, op_smul_left_smul])

private theorem koszulHomotopy0_zero_two (K : Type*) [CommRing K] (idx : KoszulLeftBasis .two) :
    koszulHomotopy0 K 0 (leftBasisVal K .two idx • koszulGen0₂ K) = h0ZeroTwo K idx := by
  rw [koszulHomotopy0_zero_apply]
  simp only [KoszulChain.rep_zero_smul, koszulGen0₂_rep, Prod.smul_fst, Prod.smul_snd, smul_zero,
    map_zero, zero_add]
  exact liftRight_leftBasisVal_smul_bimodGen K .two .two (h0ZeroTwo K) idx
    (by cases idx <;> simp [h0ZeroTwo, op_smul_left_smul])

private theorem koszulHomotopy0_succ_genG (K : Type*) [CommRing K] (n : ℕ) (q : Fin (n + 2))
    (idx : KoszulLeftBasis .one) :
    koszulHomotopy0 K (n + 1) (leftBasisVal K .one idx • koszulGenG K (n + 1) q) =
      h0SuccOne K n q idx := by
  rw [koszulHomotopy0_succ_apply, Finset.sum_eq_single q]
  · simp only [KoszulChain.rep_succ_smul, koszulGenG_succ_rep, Prod.smul_fst, Pi.smul_apply,
      ↓reduceIte, Prod.smul_snd, smul_zero, map_zero, add_zero]
    refine liftRight_leftBasisVal_smul_bimodGen K .one .one (h0SuccOne K n q) idx ?_
    cases idx <;> simp [h0SuccOne, op_smul_left_smul]
  · intro r _ hr; simp [KoszulChain.rep_succ_smul, koszulGenG_succ_rep, hr]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem koszulHomotopy0_succ_genK (K : Type*) [CommRing K] (n : ℕ)
    (idx : KoszulLeftBasis .one) :
    koszulHomotopy0 K (n + 1) (leftBasisVal K .one idx • koszulGenK K (n + 1)) =
      h0SuccTwo K n idx := by
  rw [koszulHomotopy0_succ_apply]
  simp only [KoszulChain.rep_succ_smul, koszulGenK_succ_rep, Prod.smul_fst, Pi.zero_apply,
    smul_zero, map_zero, Finset.sum_const_zero, zero_add, Prod.smul_snd]
  exact liftRight_leftBasisVal_smul_bimodGen K .one .two (h0SuccTwo K n) idx
    (by cases idx <;> simp [h0SuccTwo, op_smul_left_smul])

private theorem koszulHomotopy0_left_gen0orG {K : Type*} [CommRing K] (n : ℕ) (q : Fin (n + 1))
    (idx : KoszulLeftBasis .one) :
    koszulHomotopy0 K n (leftBasisVal K .one idx • koszulGen0orG K n q) =
      match idx with
      | .e1 => 0
      | .a => koszulGenG K (n + 1) ⟨q, Nat.lt_succ_of_lt q.isLt⟩
      | .b => if (q : ℕ) = n then koszulGenG K (n + 1) ⟨q + 1, by omega⟩ else 0
      | .ab => XuSnashallAlgebra.b (K := K) •
          koszulGenG K (n + 1) ⟨q, Nat.lt_succ_of_lt q.isLt⟩ := by
  cases n with
  | zero =>
    fin_cases q
    have h := koszulHomotopy0_zero_one K idx
    cases idx <;> simpa [h0ZeroOne, koszulGen0orG_def] using h
  | succ m =>
    have h := koszulHomotopy0_succ_genG K m q idx
    cases idx <;> simpa [h0SuccOne, koszulGen0orG_def] using h

/-- `koszulHomotopy0 K n (koszulGen0orG K n q) = 0`. -/
theorem koszulHomotopy0_e1_gen0orG {K : Type*} [CommRing K] (n : ℕ) (q : Fin (n + 1)) :
    koszulHomotopy0 K n (koszulGen0orG K n q) = 0 := by
  simpa using koszulHomotopy0_left_gen0orG n q .e1 (K := K)

/-- `koszulHomotopy0 K n (a • koszulGen0orG K n q)`. -/
theorem koszulHomotopy0_a_gen0orG {K : Type*} [CommRing K] (n : ℕ) (q : Fin (n + 1)) :
    koszulHomotopy0 K n (XuSnashallAlgebra.a (K := K) • koszulGen0orG K n q) =
      koszulGenG K (n + 1) ⟨q, Nat.lt_succ_of_lt q.isLt⟩ := by
  simpa using koszulHomotopy0_left_gen0orG n q .a (K := K)

/-- `koszulHomotopy0 K n (b • koszulGen0orG K n q)`. -/
theorem koszulHomotopy0_b_gen0orG {K : Type*} [CommRing K] (n : ℕ) (q : Fin (n + 1)) :
    koszulHomotopy0 K n (XuSnashallAlgebra.b (K := K) • koszulGen0orG K n q) =
      if (q : ℕ) = n then koszulGenG K (n + 1) ⟨q + 1, by omega⟩ else 0 := by
  simpa using koszulHomotopy0_left_gen0orG n q .b (K := K)

/-- `koszulHomotopy0 K n (ab • koszulGen0orG K n q)`. -/
theorem koszulHomotopy0_ab_gen0orG {K : Type*} [CommRing K] (n : ℕ) (q : Fin (n + 1)) :
    koszulHomotopy0 K n (XuSnashallAlgebra.ab (K := K) • koszulGen0orG K n q) =
      XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨q, Nat.lt_succ_of_lt q.isLt⟩ := by
  simpa using koszulHomotopy0_left_gen0orG n q .ab (K := K)

/-- `koszulHomotopy0 K 0 (c • koszulGen0₂ K) = koszulGenK K 1`. -/
theorem koszulHomotopy0_c_gen0₂ {K : Type*} [CommRing K] :
    koszulHomotopy0 K 0 (XuSnashallAlgebra.c (K := K) • koszulGen0₂ K) = koszulGenK K 1 := by
  simpa [h0ZeroTwo] using koszulHomotopy0_zero_two K .c

/-- `koszulHomotopy0 K 0 (bc • koszulGen0₂ K) = b • koszulGenK K 1`. -/
theorem koszulHomotopy0_bc_gen0₂ {K : Type*} [CommRing K] :
    koszulHomotopy0 K 0 (XuSnashallAlgebra.bc (K := K) • koszulGen0₂ K) =
      XuSnashallAlgebra.b (K := K) • koszulGenK K 1 := by
  simpa [h0ZeroTwo] using koszulHomotopy0_zero_two K .bc

/-- `koszulHomotopy0 K 0 (koszulGen0₂ K) = 0`. -/
theorem koszulHomotopy0_e2_gen0₂ {K : Type*} [CommRing K] :
    koszulHomotopy0 K 0 (koszulGen0₂ K) = 0 := by
  simpa [h0ZeroTwo] using koszulHomotopy0_zero_two K .e2

/-- `koszulHomotopy0 K (n + 1) (koszulGenK K (n + 1)) = 0`. -/
theorem koszulHomotopy0_e1_genK {K : Type*} [CommRing K] (n : ℕ) :
    koszulHomotopy0 K (n + 1) (koszulGenK K (n + 1)) = 0 := by
  simpa [h0SuccTwo] using koszulHomotopy0_succ_genK K n .e1

/-- `koszulHomotopy0 K (n + 1) (a • koszulGenK K (n + 1)) = koszulGenK K (n + 2)`. -/
theorem koszulHomotopy0_a_genK {K : Type*} [CommRing K] (n : ℕ) :
    koszulHomotopy0 K (n + 1) (XuSnashallAlgebra.a (K := K) • koszulGenK K (n + 1)) =
      koszulGenK K (n + 2) := by
  simpa [h0SuccTwo] using koszulHomotopy0_succ_genK K n .a

/-- `koszulHomotopy0 K (n + 1) (b • koszulGenK K (n + 1)) = 0`. -/
theorem koszulHomotopy0_b_genK {K : Type*} [CommRing K] (n : ℕ) :
    koszulHomotopy0 K (n + 1) (XuSnashallAlgebra.b (K := K) • koszulGenK K (n + 1)) = 0 := by
  simpa [h0SuccTwo] using koszulHomotopy0_succ_genK K n .b

/-- `koszulHomotopy0 K (n + 1) (ab • koszulGenK K (n + 1)) = b • koszulGenK K (n + 2)`. -/
theorem koszulHomotopy0_ab_genK {K : Type*} [CommRing K] (n : ℕ) :
    koszulHomotopy0 K (n + 1) (XuSnashallAlgebra.ab (K := K) • koszulGenK K (n + 1)) =
      XuSnashallAlgebra.b (K := K) • koszulGenK K (n + 2) := by
  simpa [h0SuccTwo] using koszulHomotopy0_succ_genK K n .ab

/-! ### 2. Perturbation error `koszulErr = id - koszulPhi` on generators -/

/-- Unperturbed chain homotopy sum `Φₙ : Pₙ → Pₙ` (`d₀ s⁰₀ + σ ε` or
`dₙ s⁰ₙ + s⁰_{n-1} d_{n-1}`). -/
noncomputable def koszulPhi (K : Type*) [CommRing K] :
    (n : ℕ) → KoszulChain K n →ₗ[K] KoszulChain K n
  | 0 => koszulDiff K 0 ∘ₗ koszulHomotopy0 K 0 + koszulSec K ∘ₗ koszulAug K
  | n + 1 => koszulDiff K (n + 1) ∘ₗ koszulHomotopy0 K (n + 1) +
      koszulHomotopy0 K n ∘ₗ koszulDiff K n

/-- Perturbation error `errₙ = id - Φₙ : Pₙ → Pₙ`. -/
noncomputable def koszulErr (K : Type*) [CommRing K] (n : ℕ) :
    KoszulChain K n →ₗ[K] KoszulChain K n :=
  LinearMap.id - koszulPhi K n

/-- Application formula for `koszulErr K 0`. -/
theorem koszulErr_zero_apply {K : Type*} [CommRing K] (x : KoszulChain K 0) :
    koszulErr K 0 x =
      x - (koszulDiff K 0 (koszulHomotopy0 K 0 x) + koszulSec K (koszulAug K x)) := by rfl

/-- Application formula for `koszulErr K (n + 1)`. -/
theorem koszulErr_succ_apply {K : Type*} [CommRing K] (n : ℕ) (x : KoszulChain K (n + 1)) :
    koszulErr K (n + 1) x =
      x - (koszulDiff K (n + 1) (koszulHomotopy0 K (n + 1) x) +
        koszulHomotopy0 K n (koszulDiff K n x)) := by rfl

/-- Right `A`-linearity of `koszulErr`. -/
theorem koszulErr_smul_right (K : Type*) [CommRing K] (n : ℕ) (y : XuSnashallAlgebra K)
    (x : KoszulChain K n) : koszulErr K n (op y • x) = op y • koszulErr K n x := by
  cases n with
  | zero =>
    simp [koszulErr, koszulPhi, koszulDiff_smul_right, koszulHomotopy0_smul_right,
      koszulAug_smul_right, koszulSec_smul_right, smul_sub, smul_add]
  | succ m =>
    simp [koszulErr, koszulPhi, koszulDiff_smul_right, koszulHomotopy0_smul_right, smul_sub,
      smul_add]

/-- Augmentation kills `koszulErr K 0`. -/
theorem koszulAug_comp_koszulErr (K : Type*) [CommRing K] :
    koszulAug K ∘ₗ koszulErr K 0 = 0 := by
  apply LinearMap.ext; intro x
  have h1 : koszulAug K (koszulDiff K 0 (koszulHomotopy0 K 0 x)) = 0 := by
    have h := LinearMap.congr_fun (koszulAug_comp_koszulDiff_zero K) (koszulHomotopy0 K 0 x)
    simpa using h
  simp [koszulErr, koszulPhi, h1]

/-- `koszulErr K 0` vanishes on the section `koszulSec K`. -/
theorem koszulErr_comp_koszulSec (K : Type*) [CommRing K] :
    koszulErr K 0 ∘ₗ koszulSec K = 0 := by
  apply LinearMap.ext; intro x
  have hs0 : koszulHomotopy0 K 0 (koszulSec K x) = 0 := by
    rw [koszulSec_apply, koszulHomotopy0_smul_right, map_add,
      (koszulGenG_zero K 0).symm, koszulHomotopy0_e1_gen0orG,
      koszulHomotopy0_e2_gen0₂, add_zero, smul_zero]
  simp [koszulErr, koszulPhi, hs0]

/-- `koszulErr` is a chain map commuting with `koszulDiff`. -/
theorem koszulDiff_comp_koszulErr (K : Type*) [CommRing K] (n : ℕ) :
    koszulDiff K n ∘ₗ koszulErr K (n + 1) = koszulErr K n ∘ₗ koszulDiff K n := by
  apply LinearMap.ext; intro x
  have hd : koszulDiff K n (koszulDiff K (n + 1) (koszulHomotopy0 K (n + 1) x)) = 0 := by
    have h := LinearMap.congr_fun (koszulDiff_comp_koszulDiff K n) (koszulHomotopy0 K (n + 1) x)
    simpa using h
  cases n with
  | zero =>
    have ha : koszulAug K (koszulDiff K 0 x) = 0 := by
      have h := LinearMap.congr_fun (koszulAug_comp_koszulDiff_zero K) x; simpa using h
    simp [koszulErr, koszulPhi, hd, ha]
  | succ m =>
    have hd2 : koszulDiff K m (koszulDiff K (m + 1) x) = 0 := by
      have h := LinearMap.congr_fun (koszulDiff_comp_koszulDiff K m) x; simpa using h
    simp [koszulErr, koszulPhi, hd, hd2]

private theorem negOnePow_add_negOnePow {M : Type*} [AddCommGroup M]
    {i j : ℕ} (h : (i + j) % 2 = 1) (x : M) :
    (-1 : ℤ) ^ i • x + (-1 : ℤ) ^ j • x = 0 := by
  rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]
  simp only [Nat.even_iff]
  split_ifs <;> simp <;> omega

private theorem negOnePow_add_self_succ (n : ℕ) : (-1 : ℤ) ^ (n + 1 + n) = -1 := by
  rw [show n + 1 + n = 2 * n + 1 by omega, pow_add, pow_mul]; norm_num

private theorem negOnePow_succ_add_succ (n : ℕ) : (-1 : ℤ) ^ (n + 1 + 1 + (n + 1)) = -1 := by
  rw [show n + 1 + 1 + (n + 1) = 2 * (n + 1) + 1 by omega, pow_add, pow_mul]; norm_num

private theorem op_leftOne_smul_gen0₂ {K : Type*} [CommRing K] (idx : KoszulLeftBasis .one) :
    op (leftBasisVal K .one idx) • koszulGen0₂ K = 0 := by
  rw [← op_e₂_smul_koszulGen0₂ K, ← mul_smul, ← op_mul]; cases idx <;> simp

/-- Action of `koszulErr K 0` on the `A e₁ ⊗ e₁ A` generators. -/
theorem koszulErr_zero_one (K : Type*) [CommRing K] (idx : KoszulLeftBasis .one) :
    koszulErr K 0 (leftBasisVal K .one idx • koszulGen0₁ K) = match idx with
      | .ab => op (XuSnashallAlgebra.a (K := K)) •
          (XuSnashallAlgebra.b (K := K) • koszulGen0₁ K) -
          op (XuSnashallAlgebra.ab (K := K)) • koszulGen0₁ K
      | _ => 0 := by
  simp only [koszulErr, LinearMap.sub_apply, LinearMap.id_apply, koszulPhi, LinearMap.add_apply,
    LinearMap.comp_apply, koszulHomotopy0_zero_one, koszulAug_smul_left, koszulAug_koszulGen0₁,
    smul_eq_mul, ← vertexIdemp_one K, leftBasisVal_mul_vertexIdemp, koszulSec_apply, smul_add,
    op_leftOne_smul_gen0₂, add_zero]
  cases idx <;> simp [h0ZeroOne, koszulDiff_smul_left, ← mul_smul, op_smul_left_smul]
  abel

/-- Action of `koszulErr K 0` on the `A e₂ ⊗ e₂ A` generators. -/
theorem koszulErr_zero_two (K : Type*) [CommRing K] (idx : KoszulLeftBasis .two) :
    koszulErr K 0 (leftBasisVal K .two idx • koszulGen0₂ K) = match idx with
      | .bc => op (XuSnashallAlgebra.c (K := K)) •
          (XuSnashallAlgebra.b (K := K) • koszulGen0₁ K) -
          op (XuSnashallAlgebra.bc (K := K)) • koszulGen0₁ K
      | _ => 0 := by
  simp only [koszulErr, LinearMap.sub_apply, LinearMap.id_apply, koszulPhi, LinearMap.add_apply,
    LinearMap.comp_apply, koszulHomotopy0_zero_two, koszulAug_smul_left, koszulAug_koszulGen0₂,
    smul_eq_mul, ← vertexIdemp_two K, leftBasisVal_mul_vertexIdemp, koszulSec_apply, smul_add]
  have hc2 : op (XuSnashallAlgebra.c (K := K)) • koszulGen0₂ K = 0 := by
    rw [← op_e₂_smul_koszulGen0₂ K, ← mul_smul, ← op_mul]; simp
  have hbc2 : op (XuSnashallAlgebra.bc (K := K)) • koszulGen0₂ K = 0 := by
    rw [← op_e₂_smul_koszulGen0₂ K, ← mul_smul, ← op_mul]; simp
  have he21 : op (XuSnashallAlgebra.e₂ (K := K)) • koszulGen0₁ K = 0 := by
    rw [← op_e₁_smul_koszulGen0₁ K, ← mul_smul, ← op_mul]; simp
  cases idx
  · simp [h0ZeroTwo, he21]
  · simp [h0ZeroTwo, hc2]
  · simp only [leftBasisVal_two_bc, h0ZeroTwo, koszulDiff_smul_left, koszulDiff_koszulGenK_zero,
      smul_sub, ← mul_smul, XuSnashallAlgebra.b_mul_c, hbc2, add_zero]
    rw [← op_smul_left_smul, ← XuSnashallAlgebra.b_mul_c, op_mul, mul_smul, op_smul_left_smul]
    abel

private theorem koszulErr_succ_genG_e1 (K : Type*) [CommRing K] (n : ℕ) (q : Fin (n + 2)) :
    koszulErr K (n + 1) (leftBasisVal K .one .e1 • koszulGenG K (n + 1) q) = 0 := by
  simp only [leftBasisVal_one_e1, e₁_smul_koszulGenG, koszulErr_succ_apply,
    show koszulGenG K (n + 1) q = koszulGen0orG K (n + 1) q from rfl, koszulHomotopy0_e1_gen0orG,
    map_zero, zero_add, koszulDiff_koszulGenG, map_add]
  by_cases hqn : (q : ℕ) < n + 1
  · simp only [hqn, ↓reduceDIte, map_add, map_zsmul, koszulHomotopy0_smul_right,
      koszulHomotopy0_a_gen0orG, koszulHomotopy0_e1_gen0orG, smul_zero, add_zero]
    by_cases h0 : 0 < (q : ℕ)
    · have hne : (q : ℕ) - 1 ≠ n := by omega
      simp [h0, hne, map_add, map_zsmul, koszulHomotopy0_smul_right, koszulHomotopy0_b_gen0orG,
        koszulHomotopy0_e1_gen0orG, koszulGen0orG_def, Fin.eta]
    · simp [h0, koszulGen0orG_def, Fin.eta]
  · have hqe : (q : ℕ) = n + 1 := by omega
    have h0 : 0 < (q : ℕ) := by omega
    have hqn1 : (q : ℕ) - 1 = n := by omega
    have hsub : (-1 : ℤ) ^ (n + 1 - (q : ℕ)) = 1 := by rw [hqe, Nat.sub_self, pow_zero]
    simp only [hqn, ↓reduceDIte, h0, hsub, one_zsmul, map_zero, zero_add, map_add, map_zsmul,
      koszulHomotopy0_smul_right, koszulHomotopy0_b_gen0orG, koszulHomotopy0_e1_gen0orG,
      smul_zero, add_zero, hqn1, ↓reduceIte, koszulGen0orG_def]
    rw [show (⟨n + 1, by omega⟩ : Fin (n + 2)) = q from Fin.ext hqe.symm, sub_self]

private theorem koszulErr_succ_genG_a (K : Type*) [CommRing K] (n : ℕ) (q : Fin (n + 2)) :
    koszulErr K (n + 1) (leftBasisVal K .one .a • koszulGenG K (n + 1) q) =
      if (q : ℕ) = n + 1 then
        op (XuSnashallAlgebra.a (K := K)) • koszulGenG K (n + 1) q else 0 := by
  rw [leftBasisVal_one_a, koszulErr_succ_apply]
  have h1 : koszulDiff K (n + 1) (koszulHomotopy0 K (n + 1)
      (XuSnashallAlgebra.a (K := K) • koszulGenG K (n + 1) q)) =
      XuSnashallAlgebra.a (K := K) • koszulGenG K (n + 1) q +
        (-1 : ℤ) ^ (n + 2 + (q : ℕ)) •
          (op (XuSnashallAlgebra.a (K := K)) • koszulGenG K (n + 1) q) +
      (if 0 < (q : ℕ) then (-1 : ℤ) ^ (n + 2 - (q : ℕ)) •
          (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩) +
          (-1 : ℤ) ^ (n + 2) •
            (op (XuSnashallAlgebra.b (K := K)) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩)
        else 0) := by
    rw [show koszulGenG K (n + 1) q = koszulGen0orG K (n + 1) q from rfl,
      koszulHomotopy0_a_gen0orG, koszulDiff_koszulGenG, dite_eq_left q.isLt]
    simp only [show n + 1 + 1 = n + 2 from Nat.add_assoc n 1 1, koszulGen0orG_def, Fin.eta]
    by_cases h0 : 0 < (q : ℕ) <;> simp [h0]
  rw [h1]
  by_cases hqn : (q : ℕ) < n + 1
  · have h2 : koszulHomotopy0 K n (koszulDiff K n
        (XuSnashallAlgebra.a (K := K) • koszulGenG K (n + 1) q)) =
        (-1 : ℤ) ^ (n + 1 + (q : ℕ)) •
          (op (XuSnashallAlgebra.a (K := K)) • koszulGenG K (n + 1) q) +
        (if 0 < (q : ℕ) then (-1 : ℤ) ^ (n + 1 - (q : ℕ)) •
            (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩) +
            (-1 : ℤ) ^ (n + 1) •
              (op (XuSnashallAlgebra.b (K := K)) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩)
          else 0) := by
      rw [koszulDiff_smul_left, koszulDiff_koszulGenG, dite_eq_left hqn]
      by_cases h0 : 0 < (q : ℕ)
      · rw [dite_eq_left h0]
        simp only [smul_add, left_smul_zsmul, ← op_smul_left_smul, ← mul_smul,
          XuSnashallAlgebra.a_mul_a, XuSnashallAlgebra.a_mul_b, zero_smul, zero_add, map_add,
          map_zsmul, koszulHomotopy0_smul_right, koszulHomotopy0_a_gen0orG,
          koszulHomotopy0_ab_gen0orG, Fin.eta, h0, ↓reduceIte]
      · rw [dite_eq_right h0]
        simp only [add_zero, smul_add, left_smul_zsmul, ← op_smul_left_smul, ← mul_smul,
          XuSnashallAlgebra.a_mul_a, zero_smul, zero_add, map_zsmul,
          koszulHomotopy0_smul_right, koszulHomotopy0_a_gen0orG, Fin.eta, h0, ↓reduceIte]
    rw [h2, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hqn)]
    by_cases h0 : 0 < (q : ℕ)
    · simp only [h0, ↓reduceIte]
      have p1 := negOnePow_add_negOnePow (i := n + 2 + (q : ℕ)) (j := n + 1 + (q : ℕ)) (by omega)
        (op (XuSnashallAlgebra.a (K := K)) • koszulGenG K (n + 1) q)
      have p2 := negOnePow_add_negOnePow (i := n + 2 - (q : ℕ)) (j := n + 1 - (q : ℕ)) (by omega)
        (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩)
      have p3 := negOnePow_add_negOnePow (i := n + 2) (j := n + 1) (by omega)
        (op (XuSnashallAlgebra.b (K := K)) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩)
      calc
        _ = -((-1 : ℤ) ^ (n + 2 + (q : ℕ)) •
                (op (XuSnashallAlgebra.a (K := K)) • koszulGenG K (n + 1) q) +
              (-1 : ℤ) ^ (n + 1 + (q : ℕ)) •
                (op (XuSnashallAlgebra.a (K := K)) • koszulGenG K (n + 1) q)) -
            ((-1 : ℤ) ^ (n + 2 - (q : ℕ)) •
                (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩) +
              (-1 : ℤ) ^ (n + 1 - (q : ℕ)) •
                (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩)) -
            ((-1 : ℤ) ^ (n + 2) •
                (op (XuSnashallAlgebra.b (K := K)) •
                  koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩) +
              (-1 : ℤ) ^ (n + 1) •
                (op (XuSnashallAlgebra.b (K := K)) •
                  koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩)) := by abel
        _ = 0 := by rw [p1, p2, p3]; abel
    · simp only [h0, ↓reduceIte, add_zero]
      have p1 := negOnePow_add_negOnePow (i := n + 2 + (q : ℕ)) (j := n + 1 + (q : ℕ)) (by omega)
        (op (XuSnashallAlgebra.a (K := K)) • koszulGenG K (n + 1) q)
      calc
        _ = -((-1 : ℤ) ^ (n + 2 + (q : ℕ)) •
                (op (XuSnashallAlgebra.a (K := K)) • koszulGenG K (n + 1) q) +
              (-1 : ℤ) ^ (n + 1 + (q : ℕ)) •
                (op (XuSnashallAlgebra.a (K := K)) • koszulGenG K (n + 1) q)) := by abel
        _ = 0 := by rw [p1, neg_zero]
  · have hqe : (q : ℕ) = n + 1 := by omega
    have h0 : 0 < (q : ℕ) := by omega
    have h2 : koszulHomotopy0 K n (koszulDiff K n
        (XuSnashallAlgebra.a (K := K) • koszulGenG K (n + 1) q)) =
        (-1 : ℤ) ^ (n + 1 - (q : ℕ)) •
          (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩) +
        (-1 : ℤ) ^ (n + 1) •
          (op (XuSnashallAlgebra.b (K := K)) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩) := by
      rw [koszulDiff_smul_left, koszulDiff_koszulGenG, dite_eq_right hqn, dite_eq_left h0]
      simp only [zero_add, smul_add, left_smul_zsmul, ← op_smul_left_smul, ← mul_smul,
        XuSnashallAlgebra.a_mul_b, map_add, map_zsmul, koszulHomotopy0_smul_right,
        koszulHomotopy0_ab_gen0orG, koszulHomotopy0_a_gen0orG]
    rw [h2, ite_eq_left_iff.mpr fun h ↦ absurd hqe h, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    have hs : (-1 : ℤ) ^ (n + 2 + (q : ℕ)) = -1 := by rw [hqe]; exact negOnePow_succ_add_succ n
    have p2 := negOnePow_add_negOnePow (i := n + 2 - (q : ℕ)) (j := n + 1 - (q : ℕ)) (by omega)
      (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩)
    have p3 := negOnePow_add_negOnePow (i := n + 2) (j := n + 1) (by omega)
      (op (XuSnashallAlgebra.b (K := K)) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩)
    calc
      _ = op (XuSnashallAlgebra.a (K := K)) • koszulGenG K (n + 1) q -
          ((-1 : ℤ) ^ (n + 2 - (q : ℕ)) •
              (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩) +
            (-1 : ℤ) ^ (n + 1 - (q : ℕ)) •
              (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩)) -
          ((-1 : ℤ) ^ (n + 2) •
              (op (XuSnashallAlgebra.b (K := K)) •
                koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩) +
            (-1 : ℤ) ^ (n + 1) •
              (op (XuSnashallAlgebra.b (K := K)) •
                koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩)) := by rw [hs]; abel
      _ = op (XuSnashallAlgebra.a (K := K)) • koszulGenG K (n + 1) q := by rw [p2, p3]; abel

private theorem koszulErr_succ_genG_b (K : Type*) [CommRing K] (n : ℕ) (q : Fin (n + 2)) :
    koszulErr K (n + 1) (leftBasisVal K .one .b • koszulGenG K (n + 1) q) =
      if (q : ℕ) = n then
        op (XuSnashallAlgebra.a (K := K)) • koszulGenG K (n + 1) ⟨n + 1, by omega⟩ else 0 := by
  rw [leftBasisVal_one_b, koszulErr_succ_apply]
  by_cases hqn : (q : ℕ) < n + 1
  · have hne : (q : ℕ) ≠ n + 1 := Nat.ne_of_lt hqn
    have h1 : koszulDiff K (n + 1) (koszulHomotopy0 K (n + 1)
        (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q)) = 0 := by
      rw [show koszulGenG K (n + 1) q = koszulGen0orG K (n + 1) q from rfl,
        koszulHomotopy0_b_gen0orG, ite_eq_right_iff.mpr fun h ↦ absurd h hne, map_zero]
    have h2 : koszulHomotopy0 K n (koszulDiff K n
        (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q)) =
        XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q +
        (if (q : ℕ) = n then (-1 : ℤ) ^ (n + 1 + (q : ℕ)) •
            (op (XuSnashallAlgebra.a (K := K)) • koszulGenG K (n + 1) ⟨n + 1, by omega⟩)
          else 0) := by
      rw [koszulDiff_smul_left, koszulDiff_koszulGenG, dite_eq_left hqn]
      by_cases h0 : 0 < (q : ℕ)
      · rw [dite_eq_left h0]
        have hne' : (q : ℕ) - 1 ≠ n := by omega
        simp only [smul_add, left_smul_zsmul, ← op_smul_left_smul, ← mul_smul,
          XuSnashallAlgebra.b_mul_a, XuSnashallAlgebra.b_mul_b, zero_smul, map_add, map_zsmul,
          koszulHomotopy0_smul_right, koszulHomotopy0_ab_gen0orG, koszulHomotopy0_b_gen0orG,
          Fin.eta, hne', ↓reduceIte, smul_zero, add_zero]
        by_cases hqn' : (q : ℕ) = n <;> simp [hqn']
      · rw [dite_eq_right h0]
        simp only [add_zero, smul_add, left_smul_zsmul, ← op_smul_left_smul, ← mul_smul,
          XuSnashallAlgebra.b_mul_a, map_add, map_zsmul, koszulHomotopy0_smul_right,
          koszulHomotopy0_ab_gen0orG, koszulHomotopy0_b_gen0orG, Fin.eta]
        by_cases hqn' : (q : ℕ) = n <;> simp [hqn']
    rw [h1, h2, zero_add]
    by_cases hqn' : (q : ℕ) = n
    · simp only [hqn', ↓reduceIte]
      rw [negOnePow_add_self_succ n, neg_one_smul]; abel
    · simp [hqn']
  · have hqe : (q : ℕ) = n + 1 := by omega
    have h0 : 0 < (q : ℕ) := by omega
    have h1 : koszulDiff K (n + 1) (koszulHomotopy0 K (n + 1)
        (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q)) =
        XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q +
          (-1 : ℤ) ^ (n + 2) • (op (XuSnashallAlgebra.b (K := K)) • koszulGenG K (n + 1) q) := by
      rw [show koszulGenG K (n + 1) q = koszulGen0orG K (n + 1) q from rfl,
        koszulHomotopy0_b_gen0orG, ite_eq_left_iff.mpr fun h ↦ absurd hqe h, koszulDiff_koszulGenG]
      have hnot : ¬((⟨(q : ℕ) + 1, Nat.succ_lt_succ q.isLt⟩ : Fin (n + 3)) : ℕ) < n + 1 + 1 := by
        change ¬(q : ℕ) + 1 < n + 2; omega
      have hpos : 0 < ((⟨(q : ℕ) + 1, Nat.succ_lt_succ q.isLt⟩ : Fin (n + 3)) : ℕ) := by
        change 0 < (q : ℕ) + 1; omega
      have hsub : n + 1 + 1 - ((⟨(q : ℕ) + 1, Nat.succ_lt_succ q.isLt⟩ : Fin (n + 3)) : ℕ) = 0 := by
        change n + 2 - ((q : ℕ) + 1) = 0; omega
      have hpow : (-1 : ℤ) ^ (n + 1 + 1) = (-1 : ℤ) ^ (n + 2) :=
        congrArg ((-1 : ℤ) ^ ·) (Nat.add_assoc n 1 1)
      have hq1 : (⟨((⟨(q : ℕ) + 1, Nat.succ_lt_succ q.isLt⟩ : Fin (n + 3)) : ℕ) - 1,
          by change (q : ℕ) + 1 - 1 < n + 2; omega⟩ : Fin (n + 2)) = q :=
        Fin.ext (by change (q : ℕ) + 1 - 1 = q; omega)
      rw [dite_eq_right hnot, dite_eq_left hpos, hsub, pow_zero, one_zsmul, zero_add, hpow,
        koszulGen0orG_def, hq1]
    have h2 : koszulHomotopy0 K n (koszulDiff K n
        (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q)) =
        (-1 : ℤ) ^ (n + 1) • (op (XuSnashallAlgebra.b (K := K)) • koszulGenG K (n + 1) q) := by
      rw [koszulDiff_smul_left, koszulDiff_koszulGenG, dite_eq_right hqn, dite_eq_left h0]
      simp only [zero_add, smul_add, left_smul_zsmul, ← op_smul_left_smul, ← mul_smul,
        XuSnashallAlgebra.b_mul_b, zero_smul, smul_zero, map_zsmul,
        koszulHomotopy0_smul_right, koszulHomotopy0_b_gen0orG]
      have hqn1 : (q : ℕ) - 1 = n := by omega
      simp only [hqn1, ↓reduceIte]
      rw [show (⟨n + 1, by omega⟩ : Fin (n + 2)) = q from Fin.ext hqe.symm]
    rw [h1, h2, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have p1 := negOnePow_add_negOnePow (i := n + 2) (j := n + 1) (by omega)
      (op (XuSnashallAlgebra.b (K := K)) • koszulGenG K (n + 1) q)
    calc
      _ = -((-1 : ℤ) ^ (n + 2) • (op (XuSnashallAlgebra.b (K := K)) • koszulGenG K (n + 1) q) +
            (-1 : ℤ) ^ (n + 1) •
              (op (XuSnashallAlgebra.b (K := K)) • koszulGenG K (n + 1) q)) := by abel
      _ = 0 := by rw [p1, neg_zero]

private theorem koszulErr_succ_genG_ab (K : Type*) [CommRing K] (n : ℕ) (q : Fin (n + 2)) :
    koszulErr K (n + 1) (leftBasisVal K .one .ab • koszulGenG K (n + 1) q) =
      if (q : ℕ) = n + 1 then op (XuSnashallAlgebra.a (K := K)) •
        (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q) else 0 := by
  rw [leftBasisVal_one_ab, koszulErr_succ_apply]
  have h1 : koszulDiff K (n + 1) (koszulHomotopy0 K (n + 1)
      (XuSnashallAlgebra.ab (K := K) • koszulGenG K (n + 1) q)) =
      XuSnashallAlgebra.ab (K := K) • koszulGenG K (n + 1) q + (-1 : ℤ) ^ (n + 2 + (q : ℕ)) •
        (op (XuSnashallAlgebra.a (K := K)) •
          (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q)) +
      (if 0 < (q : ℕ) then (-1 : ℤ) ^ (n + 2) •
          (op (XuSnashallAlgebra.b (K := K)) •
            (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩))
        else 0) := by
    rw [show koszulGenG K (n + 1) q = koszulGen0orG K (n + 1) q from rfl,
      koszulHomotopy0_ab_gen0orG, koszulDiff_smul_left, koszulDiff_koszulGenG, dite_eq_left q.isLt]
    by_cases h0 : 0 < (q : ℕ)
    · rw [dite_eq_left h0]
      simp only [smul_add, left_smul_zsmul, ← op_smul_left_smul, ← mul_smul,
        XuSnashallAlgebra.b_mul_a, XuSnashallAlgebra.b_mul_b, zero_smul, smul_zero, zero_add,
        koszulGen0orG_def, Fin.eta, h0, ↓reduceIte, show n + 1 + 1 = n + 2 from Nat.add_assoc n 1 1]
    · rw [dite_eq_right h0]
      simp only [add_zero, smul_add, left_smul_zsmul, ← op_smul_left_smul, ← mul_smul,
        XuSnashallAlgebra.b_mul_a, koszulGen0orG_def, Fin.eta, h0, ↓reduceIte,
        show n + 1 + 1 = n + 2 from Nat.add_assoc n 1 1]
  rw [h1]
  by_cases hqn : (q : ℕ) < n + 1
  · have h2 : koszulHomotopy0 K n (koszulDiff K n
        (XuSnashallAlgebra.ab (K := K) • koszulGenG K (n + 1) q)) =
        (-1 : ℤ) ^ (n + 1 + (q : ℕ)) •
          (op (XuSnashallAlgebra.a (K := K)) •
            (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q)) +
        (if 0 < (q : ℕ) then (-1 : ℤ) ^ (n + 1) •
            (op (XuSnashallAlgebra.b (K := K)) •
              (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩))
          else 0) := by
      rw [koszulDiff_smul_left, koszulDiff_koszulGenG, dite_eq_left hqn]
      by_cases h0 : 0 < (q : ℕ)
      · rw [dite_eq_left h0]
        simp only [smul_add, left_smul_zsmul, ← op_smul_left_smul, ← mul_smul,
          XuSnashallAlgebra.ab_mul_a, XuSnashallAlgebra.ab_mul_b, zero_smul, zero_add, map_add,
          map_zsmul, smul_zero, koszulHomotopy0_smul_right, koszulHomotopy0_ab_gen0orG,
          Fin.eta, h0, ↓reduceIte]
      · rw [dite_eq_right h0]
        simp only [add_zero, smul_add, left_smul_zsmul, ← op_smul_left_smul, ← mul_smul,
          XuSnashallAlgebra.ab_mul_a, zero_smul, zero_add, map_zsmul,
          koszulHomotopy0_smul_right, koszulHomotopy0_ab_gen0orG, Fin.eta, h0, ↓reduceIte]
    rw [h2, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hqn)]
    by_cases h0 : 0 < (q : ℕ)
    · simp only [h0, ↓reduceIte]
      have p1 := negOnePow_add_negOnePow (i := n + 2 + (q : ℕ)) (j := n + 1 + (q : ℕ)) (by omega)
        (op (XuSnashallAlgebra.a (K := K)) •
          (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q))
      have p2 := negOnePow_add_negOnePow (i := n + 2) (j := n + 1) (by omega)
        (op (XuSnashallAlgebra.b (K := K)) •
          (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩))
      calc
        _ = -((-1 : ℤ) ^ (n + 2 + (q : ℕ)) •
                (op (XuSnashallAlgebra.a (K := K)) •
                  (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q)) +
              (-1 : ℤ) ^ (n + 1 + (q : ℕ)) •
                (op (XuSnashallAlgebra.a (K := K)) •
                  (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q))) -
            ((-1 : ℤ) ^ (n + 2) •
                (op (XuSnashallAlgebra.b (K := K)) •
                  (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩)) +
              (-1 : ℤ) ^ (n + 1) •
                (op (XuSnashallAlgebra.b (K := K)) •
                  (XuSnashallAlgebra.b (K := K) •
                    koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩))) := by
          abel
        _ = 0 := by rw [p1, p2]; abel
    · simp only [h0, ↓reduceIte, add_zero]
      have p1 := negOnePow_add_negOnePow (i := n + 2 + (q : ℕ)) (j := n + 1 + (q : ℕ)) (by omega)
        (op (XuSnashallAlgebra.a (K := K)) •
          (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q))
      calc
        _ = -((-1 : ℤ) ^ (n + 2 + (q : ℕ)) •
                (op (XuSnashallAlgebra.a (K := K)) •
                  (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q)) +
              (-1 : ℤ) ^ (n + 1 + (q : ℕ)) •
                (op (XuSnashallAlgebra.a (K := K)) •
                  (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q))) := by abel
        _ = 0 := by rw [p1, neg_zero]
  · have hqe : (q : ℕ) = n + 1 := by omega
    have h0 : 0 < (q : ℕ) := by omega
    have h2 : koszulHomotopy0 K n (koszulDiff K n
        (XuSnashallAlgebra.ab (K := K) • koszulGenG K (n + 1) q)) =
        (-1 : ℤ) ^ (n + 1) • (op (XuSnashallAlgebra.b (K := K)) •
          (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩)) := by
      rw [koszulDiff_smul_left, koszulDiff_koszulGenG, dite_eq_right hqn, dite_eq_left h0]
      simp only [zero_add, smul_add, left_smul_zsmul, ← op_smul_left_smul, ← mul_smul,
        XuSnashallAlgebra.ab_mul_b, zero_smul, smul_zero, map_zsmul,
        koszulHomotopy0_smul_right, koszulHomotopy0_ab_gen0orG]
    rw [h2, ite_eq_left_iff.mpr fun h ↦ absurd hqe h, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    have hs : (-1 : ℤ) ^ (n + 2 + (q : ℕ)) = -1 := by rw [hqe]; exact negOnePow_succ_add_succ n
    have p2 := negOnePow_add_negOnePow (i := n + 2) (j := n + 1) (by omega)
      (op (XuSnashallAlgebra.b (K := K)) •
        (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩))
    calc
      _ = op (XuSnashallAlgebra.a (K := K)) •
            (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q) -
          ((-1 : ℤ) ^ (n + 2) •
              (op (XuSnashallAlgebra.b (K := K)) •
                (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩)) +
            (-1 : ℤ) ^ (n + 1) •
              (op (XuSnashallAlgebra.b (K := K)) •
                (XuSnashallAlgebra.b (K := K) •
                  koszulGenG K (n + 1) ⟨(q : ℕ) - 1, by omega⟩))) := by
        rw [hs]; abel
      _ = op (XuSnashallAlgebra.a (K := K)) •
            (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q) := by
        rw [p2, sub_zero]

/-- Action of `koszulErr K (n + 1)` on the `g_{n+1-q, q}` generators. -/
theorem koszulErr_succ_genG (K : Type*) [CommRing K] (n : ℕ) (q : Fin (n + 2))
    (idx : KoszulLeftBasis .one) :
    koszulErr K (n + 1) (leftBasisVal K .one idx • koszulGenG K (n + 1) q) = match idx with
      | .e1 => 0
      | .a => if (q : ℕ) = n + 1 then
          op (XuSnashallAlgebra.a (K := K)) • koszulGenG K (n + 1) q else 0
      | .b => if (q : ℕ) = n then
          op (XuSnashallAlgebra.a (K := K)) • koszulGenG K (n + 1) ⟨n + 1, by omega⟩ else 0
      | .ab => if (q : ℕ) = n + 1 then
          op (XuSnashallAlgebra.a (K := K)) •
            (XuSnashallAlgebra.b (K := K) • koszulGenG K (n + 1) q) else 0 := by
  cases idx
  · exact koszulErr_succ_genG_e1 K n q
  · exact koszulErr_succ_genG_a K n q
  · exact koszulErr_succ_genG_b K n q
  · exact koszulErr_succ_genG_ab K n q

/-- Action of `koszulErr K (n + 1)` on the `k_{n+1}` generator. -/
theorem koszulErr_succ_genK (K : Type*) [CommRing K] (n : ℕ)
    (idx : KoszulLeftBasis .one) :
    koszulErr K (n + 1) (leftBasisVal K .one idx • koszulGenK K (n + 1)) = match idx with
      | .b => if h : n = 0 then h ▸ (op (XuSnashallAlgebra.c (K := K)) • koszulGenG K 1 1) else 0
      | _ => 0 := by
  simp only [koszulErr_succ_apply, koszulDiff_smul_left]
  cases n with
  | zero =>
    rw [koszulDiff_koszulGenK_zero]
    have hg0 : koszulGen0₁ K = koszulGen0orG K 0 0 := (koszulGenG_zero K 0).symm
    cases idx
    · simp only [leftBasisVal_one_e1, e₁_smul_koszulGenK, koszulHomotopy0_e1_genK, map_zero,
        zero_add, smul_sub, ← op_smul_left_smul, ← mul_smul, XuSnashallAlgebra.e₁_mul_c,
        map_sub, koszulHomotopy0_smul_right, koszulHomotopy0_c_gen0₂, hg0, e₁_smul_koszulGenG,
        koszulHomotopy0_e1_gen0orG, smul_zero, sub_zero, sub_self]
    · simp only [leftBasisVal_one_a, koszulHomotopy0_a_genK, koszulDiff_koszulGenK_succ,
        ← op_smul_left_smul, ← mul_smul, XuSnashallAlgebra.a_mul_c, zero_smul, zero_add, smul_sub,
        zero_sub, map_neg, koszulHomotopy0_smul_right, hg0, koszulHomotopy0_a_gen0orG]
      rw [show (-1 : ℤ) ^ (0 + 2) = 1 by norm_num, one_zsmul,
        show (⟨((0 : Fin 1) : ℕ), Nat.zero_lt_succ 1⟩ : Fin 2) = 0 from Fin.ext rfl]
      abel
    · simp only [leftBasisVal_one_b, koszulHomotopy0_b_genK, map_zero, zero_add, smul_sub,
        ← mul_smul, ← op_smul_left_smul, XuSnashallAlgebra.b_mul_c, map_sub,
        koszulHomotopy0_smul_right, koszulHomotopy0_bc_gen0₂, hg0, koszulHomotopy0_b_gen0orG,
        Fin.val_zero, ↓reduceIte, show (⟨0 + 1, by omega⟩ : Fin 2) = 1 from rfl, sub_sub_cancel]
      simp
    · simp only [leftBasisVal_one_ab, koszulHomotopy0_ab_genK, koszulDiff_smul_left,
        koszulDiff_koszulGenK_succ, ← op_smul_left_smul, ← mul_smul, XuSnashallAlgebra.ab_mul_c,
        zero_smul, smul_sub, zero_sub, map_neg, koszulHomotopy0_smul_right, hg0,
        koszulHomotopy0_ab_gen0orG]
      rw [show (-1 : ℤ) ^ (0 + 2) = 1 by norm_num, one_zsmul,
        show (⟨((0 : Fin 1) : ℕ), Nat.zero_lt_succ 1⟩ : Fin 2) = 0 from Fin.ext rfl]
      simp only [smul_add, ← mul_smul, XuSnashallAlgebra.b_mul_a, ← op_smul_left_smul]
      abel
  | succ m =>
    rw [koszulDiff_koszulGenK_succ]
    have hg0 : koszulGenG K (m + 1) 0 = koszulGen0orG K (m + 1) 0 := rfl
    cases idx
    · simp only [leftBasisVal_one_e1, e₁_smul_koszulGenK, koszulHomotopy0_e1_genK, map_zero,
        zero_add, smul_add, left_smul_zsmul, ← op_smul_left_smul, ← mul_smul,
        XuSnashallAlgebra.e₁_mul_a, e₁_smul_koszulGenG, map_add, map_zsmul,
        koszulHomotopy0_smul_right, koszulHomotopy0_a_genK, hg0, koszulHomotopy0_e1_gen0orG,
        smul_zero, add_zero, sub_self]
    · simp only [leftBasisVal_one_a, koszulHomotopy0_a_genK, koszulDiff_koszulGenK_succ, smul_add,
        left_smul_zsmul, ← op_smul_left_smul, ← mul_smul, XuSnashallAlgebra.a_mul_a, zero_smul,
        zero_add, map_zsmul, koszulHomotopy0_smul_right, koszulHomotopy0_a_genK, hg0,
        koszulHomotopy0_a_gen0orG, Fin.val_zero]
      have hfin0 : koszulGenG K (m + 1 + 1) ⟨0, Nat.zero_lt_succ (m + 2)⟩ =
          koszulGenG K (m + 1 + 1) 0 := congrArg (koszulGenG K (m + 1 + 1)) (Fin.ext rfl)
      have p := negOnePow_add_negOnePow (i := m + 1 + 2) (j := m + 2) (by omega)
        (op (XuSnashallAlgebra.c (K := K)) • koszulGenG K (m + 1 + 1) 0)
      rw [hfin0]
      calc
        _ = -((-1 : ℤ) ^ (m + 1 + 2) •
                (op (XuSnashallAlgebra.c (K := K)) • koszulGenG K (m + 1 + 1) 0) +
              (-1 : ℤ) ^ (m + 2) •
                (op (XuSnashallAlgebra.c (K := K)) • koszulGenG K (m + 1 + 1) 0)) := by abel
        _ = 0 := by rw [p, neg_zero]
    · rw [leftBasisVal_one_b, koszulHomotopy0_b_genK, map_zero, zero_add, smul_add,
        left_smul_zsmul, ← op_smul_left_smul, ← mul_smul, XuSnashallAlgebra.b_mul_a, map_add,
        map_zsmul, koszulHomotopy0_smul_right, koszulHomotopy0_ab_genK, hg0,
        koszulHomotopy0_b_gen0orG]
      simp
    · simp only [leftBasisVal_one_ab, koszulHomotopy0_ab_genK, koszulDiff_smul_left,
        koszulDiff_koszulGenK_succ, smul_add, left_smul_zsmul, ← op_smul_left_smul, ← mul_smul,
        XuSnashallAlgebra.ab_mul_a, XuSnashallAlgebra.b_mul_a, zero_smul, zero_add,
        map_zsmul, koszulHomotopy0_smul_right, koszulHomotopy0_ab_genK, hg0,
        koszulHomotopy0_ab_gen0orG, Fin.val_zero]
      have hfin0 : koszulGenG K (m + 1 + 1) ⟨0, Nat.zero_lt_succ (m + 2)⟩ =
          koszulGenG K (m + 1 + 1) 0 := congrArg (koszulGenG K (m + 1 + 1)) (Fin.ext rfl)
      have p := negOnePow_add_negOnePow (i := m + 1 + 2) (j := m + 2) (by omega)
        (op (XuSnashallAlgebra.c (K := K)) •
          (XuSnashallAlgebra.b (K := K) • koszulGenG K (m + 1 + 1) 0))
      rw [hfin0]
      calc
        _ = -((-1 : ℤ) ^ (m + 1 + 2) •
                (op (XuSnashallAlgebra.c (K := K)) •
                  (XuSnashallAlgebra.b (K := K) • koszulGenG K (m + 1 + 1) 0)) +
              (-1 : ℤ) ^ (m + 2) •
                (op (XuSnashallAlgebra.c (K := K)) •
                  (XuSnashallAlgebra.b (K := K) • koszulGenG K (m + 1 + 1) 0))) := by abel
        _ = 0 := by rw [p, neg_zero]

end Papers.arxiv_2608_17706
