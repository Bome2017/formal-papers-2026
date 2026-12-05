module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Vaughn, "A Simple Las Vegas
   Algorithm for Sparse Nonnegative Convolution", arXiv:2608.16123,
   https://arxiv.org/abs/2608.16123. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16123.DenseFFT

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moment Convolutions, `RecoveryPass`, and Mass Certification

Second half of Section 4 (`sec:isolated_terms`) of Trevor Vaughn,
"A Simple Las Vegas Algorithm for Sparse Nonnegative Convolution" (`arXiv:2608.16123`).

## Main definitions

- `hashMoment0`, `hashMomentCoord`, `hashMomentL2`, `BucketStats`: hashed input moments.
- `computeMomentsM`, `subtractRecoveredM`, `recoveryPassM`: cost-tracked implementations of
  Lemma `lem:moment_convolution` and Algorithm 1 (`alg:recovery_pass`).
- `RecoveredList`, `ValidRecovered`, `residualVec`: soundness invariant and residual vector.

## Main results

- `moment_convolution_identities`, `computeMomentsM_time_le`, `subtractRecoveredM_time`
  (`lem:moment_convolution`): algebraic identities and $O(d(a+b) + dp\log(p+2))$ bound.
- `recoveryPassM_sound`, `recoveryPassM_recovers_isolated`, `mass_certificate_iff`
  (`lem:mass_certificate`): soundness, isolation recovery, and $\ell_1$-mass certification.
-/

public section

namespace Papers.arxiv_2608_16123

open Cslib.Algorithms.Lean

/-! ### Lemma `lem:moment_convolution`: Computing bucket statistics by cyclic convolution -/

/-- Zeroth hashed input vector $A^{(0)}_r = \sum_{h(\mathbf{x}) = r} \widehat{A}_{\mathbf{x}}$
indexed by `Fin p`. -/
def hashMoment0 {β d n p : ℕ} (V : Fin n → ℕ) (α : Fin d → ZMod p) (r : Fin p) : ℕ :=
  ∑ x : DigitBox β d, if linearHash α (digitBoxVal x) = finToZMod r then liftedVec β d V x else 0

/-- Coordinate hashed input vector
$A^{(j)}_r = \sum_{h(\mathbf{x}) = r} x_j \widehat{A}_{\mathbf{x}}$ indexed by `Fin p`. -/
def hashMomentCoord {β d n p : ℕ} (V : Fin n → ℕ) (α : Fin d → ZMod p)
    (j : Fin d) (r : Fin p) : ℕ :=
  ∑ x : DigitBox β d,
    if linearHash α (digitBoxVal x) = finToZMod r then (x j).val * liftedVec β d V x else 0

/-- Squared-norm hashed input vector
$A^{(\ell_2)}_r = \sum_{h(\mathbf{x}) = r} \|\mathbf{x}\|_2^2 \widehat{A}_{\mathbf{x}}$. -/
def hashMomentL2 {β d n p : ℕ} (V : Fin n → ℕ) (α : Fin d → ZMod p) (r : Fin p) : ℕ :=
  ∑ x : DigitBox β d,
    if linearHash α (digitBoxVal x) = finToZMod r
    then sqNorm (digitBoxVal x) * liftedVec β d V x else 0

/-- General bilinear convolution identity for hashed lifted inputs. -/
private theorem cyclicConvNat_hashMoment {β d n p : ℕ} [NeZero p]
    (A B : Fin n → ℕ) (α : Fin d → ZMod p) (f g : DigitBox β d → ℕ) (r : Fin p) :
    cyclicConvNat
      (fun r' ↦ ∑ x : DigitBox β d,
        if linearHash α (digitBoxVal x) = finToZMod r' then f x * liftedVec β d A x else 0)
      (fun r' ↦ ∑ y : DigitBox β d,
        if linearHash α (digitBoxVal y) = finToZMod r' then g y * liftedVec β d B y else 0)
      r =
    ∑ x : DigitBox β d, ∑ y : DigitBox β d,
      if linearHash α (liftedBoxVal (addDigitBox x y)) = finToZMod r
      then f x * g y * (liftedVec β d A x * liftedVec β d B y) else 0 := by
  rw [cyclicConvNat_eq_sum]
  have hpair : ∀ x y : DigitBox β d,
      (∑ r₁ : Fin p, ∑ r₂ : Fin p,
        if r₁ + r₂ = r then
          (if linearHash α (digitBoxVal x) = finToZMod r₁ then f x * liftedVec β d A x else 0) *
          (if linearHash α (digitBoxVal y) = finToZMod r₂ then g y * liftedVec β d B y else 0)
        else 0) =
      if linearHash α (liftedBoxVal (addDigitBox x y)) = finToZMod r
      then f x * g y * (liftedVec β d A x * liftedVec β d B y) else 0 := by
    intro x y
    let rx : Fin p := zmodToFin (linearHash α (digitBoxVal x))
    let ry : Fin p := zmodToFin (linearHash α (digitBoxVal y))
    rw [Finset.sum_eq_single rx]
    · rw [Finset.sum_eq_single ry]
      · have hrx : linearHash α (digitBoxVal x) = finToZMod rx := (finToZMod_zmodToFin _).symm
        have hry : linearHash α (digitBoxVal y) = finToZMod ry := (finToZMod_zmodToFin _).symm
        have hadd_iff : rx + ry = r ↔
            linearHash α (liftedBoxVal (addDigitBox x y)) = finToZMod r := by
          have hlin : linearHash α (liftedBoxVal (addDigitBox x y)) =
              linearHash α (digitBoxVal x) + linearHash α (digitBoxVal y) := by
            have hval : liftedBoxVal (addDigitBox x y) =
                fun j ↦ digitBoxVal x j + digitBoxVal y j := by
              funext j
              rw [liftedBoxVal_apply, addDigitBox_val, digitBoxVal_apply, digitBoxVal_apply]
            rw [hval]
            exact linearHash_add α (digitBoxVal x) (digitBoxVal y)
          rw [hlin, hrx, hry, ← finToZMod_add]
          exact ⟨fun h ↦ by rw [h], fun h ↦ finToZMod_injective h⟩
        simp only [hrx, hry, ↓reduceIte, hadd_iff]
        split_ifs <;> ring
      · intro r₂ _ hne
        have : linearHash α (digitBoxVal y) ≠ finToZMod r₂ := fun h ↦
          hne (by rw [← zmodToFin_finToZMod r₂, ← h])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r₁ _ hne
      apply Finset.sum_eq_zero
      intro r₂ _
      have : linearHash α (digitBoxVal x) ≠ finToZMod r₁ := fun h ↦
        hne (by rw [← zmodToFin_finToZMod r₁, ← h])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [← hpair]
  have hswap1 : ∀ r₁ r₂ : Fin p,
      (if r₁ + r₂ = r then
        (∑ x : DigitBox β d,
          if linearHash α (digitBoxVal x) = finToZMod r₁ then f x * liftedVec β d A x else 0) *
        (∑ y : DigitBox β d,
          if linearHash α (digitBoxVal y) = finToZMod r₂ then g y * liftedVec β d B y else 0)
      else 0) =
      ∑ x : DigitBox β d, ∑ y : DigitBox β d,
        if r₁ + r₂ = r then
          (if linearHash α (digitBoxVal x) = finToZMod r₁ then f x * liftedVec β d A x else 0) *
          (if linearHash α (digitBoxVal y) = finToZMod r₂ then g y * liftedVec β d B y else 0)
        else 0 := by
    intro r₁ r₂
    split_ifs
    · rw [Finset.sum_mul_sum]
    · simp
  simp_rw [hswap1]
  trans ∑ x : DigitBox β d, ∑ r₁ : Fin p, ∑ r₂ : Fin p, ∑ y : DigitBox β d,
      if r₁ + r₂ = r then
        (if linearHash α (digitBoxVal x) = finToZMod r₁ then f x * liftedVec β d A x else 0) *
        (if linearHash α (digitBoxVal y) = finToZMod r₂ then g y * liftedVec β d B y else 0)
      else 0
  · trans ∑ r₁ : Fin p, ∑ x : DigitBox β d, ∑ r₂ : Fin p, ∑ y : DigitBox β d,
        if r₁ + r₂ = r then
          (if linearHash α (digitBoxVal x) = finToZMod r₁ then f x * liftedVec β d A x else 0) *
          (if linearHash α (digitBoxVal y) = finToZMod r₂ then g y * liftedVec β d B y else 0)
        else 0
    · refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    trans ∑ r₁ : Fin p, ∑ y : DigitBox β d, ∑ r₂ : Fin p,
        if r₁ + r₂ = r then
          (if linearHash α (digitBoxVal x) = finToZMod r₁ then f x * liftedVec β d A x else 0) *
          (if linearHash α (digitBoxVal y) = finToZMod r₂ then g y * liftedVec β d B y else 0)
        else 0
    · refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_comm
    · exact Finset.sum_comm

/-- Helper expanding `∑ u, if h u = z then w u * D u else 0` over pairs `(x, y)`. -/
private theorem sum_liftedConv_weighted {β d n p : ℕ}
    (A B : Fin n → ℕ) (α : Fin d → ZMod p) (w : LiftedBox β d → ℕ) (z : ZMod p) :
    (∑ u : LiftedBox β d,
      if linearHash α (liftedBoxVal u) = z then w u * liftedConv β d A B u else 0) =
    ∑ x : DigitBox β d, ∑ y : DigitBox β d,
      if linearHash α (liftedBoxVal (addDigitBox x y)) = z
      then w (addDigitBox x y) * (liftedVec β d A x * liftedVec β d B y) else 0 := by
  simp_rw [liftedConv_apply]
  have h1 : ∀ u : LiftedBox β d,
      (if linearHash α (liftedBoxVal u) = z then
        w u * ∑ x : DigitBox β d, ∑ y : DigitBox β d,
          if addDigitBox x y = u then liftedVec β d A x * liftedVec β d B y else 0
      else 0) =
      ∑ x : DigitBox β d, ∑ y : DigitBox β d,
        if addDigitBox x y = u then
          (if linearHash α (liftedBoxVal u) = z
           then w u * (liftedVec β d A x * liftedVec β d B y) else 0)
        else 0 := by
    intro u
    split_ifs with hz
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp
    · simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  trans ∑ x : DigitBox β d, ∑ y : DigitBox β d, ∑ u : LiftedBox β d,
      if addDigitBox x y = u then
        (if linearHash α (liftedBoxVal u) = z
         then w u * (liftedVec β d A x * liftedVec β d B y) else 0)
      else 0
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single (addDigitBox x y)]
    · simp
    · intro u _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Lemma `lem:moment_convolution` (Algebraic identities, Vaughn `main.tex:377-389`)**:
For `D = liftedConv β d A B` and `h(u) = linearHash α (liftedBoxVal u)`, the bucket moments
`X, Y_j, Z` satisfy:
- `X = A^(0) ⋆_p B^(0)`,
- `Y_j = A^(j) ⋆_p B^(0) + A^(0) ⋆_p B^(j)`,
- `Z = A^(ℓ₂) ⋆_p B^(0) + A^(0) ⋆_p B^(ℓ₂) + 2 ∑_j A^(j) ⋆_p B^(j)`. -/
theorem moment_convolution_identities {β d n p : ℕ} [NeZero p]
    (A B : Fin n → ℕ) (α : Fin d → ZMod p) (r : Fin p) :
    let D := liftedConv β d A B
    let h := fun u : LiftedBox β d ↦ linearHash α (liftedBoxVal u)
    let A0 := hashMoment0 (β := β) A α
    let B0 := hashMoment0 (β := β) B α
    let Aj := hashMomentCoord (β := β) A α
    let Bj := hashMomentCoord (β := β) B α
    let Al2 := hashMomentL2 (β := β) A α
    let Bl2 := hashMomentL2 (β := β) B α
    bucketX D h (finToZMod r) = cyclicConvNat A0 B0 r ∧
    (∀ j : Fin d, bucketY D h j (finToZMod r) =
      cyclicConvNat (Aj j) B0 r + cyclicConvNat A0 (Bj j) r) ∧
    bucketZ D h (finToZMod r) =
      cyclicConvNat Al2 B0 r + cyclicConvNat A0 Bl2 r +
        2 * ∑ j : Fin d, cyclicConvNat (Aj j) (Bj j) r := by
  dsimp only
  have hA0_fn : hashMoment0 (β := β) A α = fun r' ↦
      ∑ x : DigitBox β d,
        if linearHash α (digitBoxVal x) = finToZMod r' then 1 * liftedVec β d A x else 0 := by
    funext r'; simp [hashMoment0]
  have hB0_fn : hashMoment0 (β := β) B α = fun r' ↦
      ∑ y : DigitBox β d,
        if linearHash α (digitBoxVal y) = finToZMod r' then 1 * liftedVec β d B y else 0 := by
    funext r'; simp [hashMoment0]
  have hAj_fn : ∀ j : Fin d, hashMomentCoord (β := β) A α j = fun r' ↦
      ∑ x : DigitBox β d,
        if linearHash α (digitBoxVal x) = finToZMod r' then (x j).val * liftedVec β d A x else 0 :=
    fun _ ↦ rfl
  have hBj_fn : ∀ j : Fin d, hashMomentCoord (β := β) B α j = fun r' ↦
      ∑ y : DigitBox β d,
        if linearHash α (digitBoxVal y) = finToZMod r' then (y j).val * liftedVec β d B y else 0 :=
    fun _ ↦ rfl
  have hAl2_fn : hashMomentL2 (β := β) A α = fun r' ↦
      ∑ x : DigitBox β d,
        if linearHash α (digitBoxVal x) = finToZMod r'
        then sqNorm (digitBoxVal x) * liftedVec β d A x else 0 := rfl
  have hBl2_fn : hashMomentL2 (β := β) B α = fun r' ↦
      ∑ y : DigitBox β d,
        if linearHash α (digitBoxVal y) = finToZMod r'
        then sqNorm (digitBoxVal y) * liftedVec β d B y else 0 := rfl
  have hX : bucketX (liftedConv β d A B) (fun u ↦ linearHash α (liftedBoxVal u)) (finToZMod r) =
      cyclicConvNat (hashMoment0 (β := β) A α) (hashMoment0 (β := β) B α) r := by
    have h1 := sum_liftedConv_weighted (β := β) A B α (fun _ ↦ 1) (finToZMod r)
    have h2 := cyclicConvNat_hashMoment (β := β) A B α (fun _ ↦ 1) (fun _ ↦ 1) r
    rw [bucketX_eq_sum, hA0_fn, hB0_fn]
    simpa using h1.trans h2.symm
  have hY : ∀ j : Fin d,
      bucketY (liftedConv β d A B) (fun u ↦ linearHash α (liftedBoxVal u)) j (finToZMod r) =
      cyclicConvNat (hashMomentCoord (β := β) A α j) (hashMoment0 (β := β) B α) r +
      cyclicConvNat (hashMoment0 (β := β) A α) (hashMomentCoord (β := β) B α j) r := by
    intro j
    have h1 := sum_liftedConv_weighted (β := β) A B α (fun u ↦ (u j).val) (finToZMod r)
    have h2 := cyclicConvNat_hashMoment (β := β) A B α (fun x ↦ (x j).val) (fun _ ↦ 1) r
    have h3 := cyclicConvNat_hashMoment (β := β) A B α (fun _ ↦ 1) (fun y ↦ (y j).val) r
    rw [bucketY_eq_sum, h1]
    have h2' : cyclicConvNat (hashMomentCoord (β := β) A α j) (hashMoment0 (β := β) B α) r =
        ∑ x : DigitBox β d, ∑ y : DigitBox β d,
          if linearHash α (liftedBoxVal (addDigitBox x y)) = finToZMod r
          then (x j).val * (liftedVec β d A x * liftedVec β d B y) else 0 := by
      rw [hAj_fn, hB0_fn]; simpa using h2
    have h3' : cyclicConvNat (hashMoment0 (β := β) A α) (hashMomentCoord (β := β) B α j) r =
        ∑ x : DigitBox β d, ∑ y : DigitBox β d,
          if linearHash α (liftedBoxVal (addDigitBox x y)) = finToZMod r
          then (y j).val * (liftedVec β d A x * liftedVec β d B y) else 0 := by
      rw [hA0_fn, hBj_fn]; simpa using h3
    rw [h2', h3', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [addDigitBox_val]
    split_ifs <;> ring
  have hZ : bucketZ (liftedConv β d A B) (fun u ↦ linearHash α (liftedBoxVal u)) (finToZMod r) =
      cyclicConvNat (hashMomentL2 (β := β) A α) (hashMoment0 (β := β) B α) r +
      cyclicConvNat (hashMoment0 (β := β) A α) (hashMomentL2 (β := β) B α) r +
      2 * ∑ j : Fin d,
        cyclicConvNat (hashMomentCoord (β := β) A α j) (hashMomentCoord (β := β) B α j) r := by
    have h1 := sum_liftedConv_weighted (β := β) A B α (fun u ↦ sqNorm (liftedBoxVal u))
      (finToZMod r)
    have h2 := cyclicConvNat_hashMoment (β := β) A B α (fun x ↦ sqNorm (digitBoxVal x))
      (fun _ ↦ 1) r
    have h3 := cyclicConvNat_hashMoment (β := β) A B α (fun _ ↦ 1)
      (fun y ↦ sqNorm (digitBoxVal y)) r
    have h4 : ∀ j : Fin d,
        cyclicConvNat (hashMomentCoord (β := β) A α j) (hashMomentCoord (β := β) B α j) r =
        ∑ x : DigitBox β d, ∑ y : DigitBox β d,
          if linearHash α (liftedBoxVal (addDigitBox x y)) = finToZMod r
          then (x j).val * (y j).val * (liftedVec β d A x * liftedVec β d B y) else 0 :=
      fun j ↦ by
        rw [hAj_fn, hBj_fn]
        exact cyclicConvNat_hashMoment (β := β) A B α (fun x ↦ (x j).val) (fun y ↦ (y j).val) r
    have h2' : cyclicConvNat (hashMomentL2 (β := β) A α) (hashMoment0 (β := β) B α) r =
        ∑ x : DigitBox β d, ∑ y : DigitBox β d,
          if linearHash α (liftedBoxVal (addDigitBox x y)) = finToZMod r
          then sqNorm (digitBoxVal x) * (liftedVec β d A x * liftedVec β d B y) else 0 := by
      rw [hAl2_fn, hB0_fn]; simpa using h2
    have h3' : cyclicConvNat (hashMoment0 (β := β) A α) (hashMomentL2 (β := β) B α) r =
        ∑ x : DigitBox β d, ∑ y : DigitBox β d,
          if linearHash α (liftedBoxVal (addDigitBox x y)) = finToZMod r
          then sqNorm (digitBoxVal y) * (liftedVec β d A x * liftedVec β d B y) else 0 := by
      rw [hA0_fn, hBl2_fn]; simpa using h3
    rw [bucketZ_eq_sum, h1, h2', h3']
    simp_rw [h4]
    have hcross : 2 * ∑ j : Fin d, ∑ x : DigitBox β d, ∑ y : DigitBox β d,
        (if linearHash α (liftedBoxVal (addDigitBox x y)) = finToZMod r
         then (x j).val * (y j).val * (liftedVec β d A x * liftedVec β d B y) else 0) =
        ∑ x : DigitBox β d, ∑ y : DigitBox β d,
          if linearHash α (liftedBoxVal (addDigitBox x y)) = finToZMod r
          then (2 * ∑ j : Fin d, (x j).val * (y j).val) *
            (liftedVec β d A x * liftedVec β d B y) else 0 := by
      rw [Finset.mul_sum]
      trans ∑ x : DigitBox β d, ∑ y : DigitBox β d, ∑ j : Fin d,
          2 * (if linearHash α (liftedBoxVal (addDigitBox x y)) = finToZMod r
            then (x j).val * (y j).val * (liftedVec β d A x * liftedVec β d B y) else 0)
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs
        · rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        · simp
    rw [hcross, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs
    · have hnorm : sqNorm (liftedBoxVal (addDigitBox x y)) =
          sqNorm (digitBoxVal x) + sqNorm (digitBoxVal y) +
            2 * ∑ j : Fin d, (x j).val * (y j).val := by
        simp_rw [sqNorm_eq_sum, liftedBoxVal_apply, digitBoxVal_apply, addDigitBox_val]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hnorm]; ring
    · ring
  exact ⟨hX, hY, hZ⟩

/-! ### Cost-tracked moment computation, subtraction, and `RecoveryPass` (`alg:recovery_pass`) -/

/-- Bundled bucket statistics `(X, Y, Z)` indexed by `Fin p`. -/
structure BucketStats (d p : ℕ) where
  /-- Zeroth moments `X_r`. -/
  X : Fin p → ℕ
  /-- First coordinate moments `Y_{j, r}`. -/
  Y : Fin d → Fin p → ℕ
  /-- Squared-norm moments `Z_r`. -/
  Z : Fin p → ℕ

/-- Cost-tracked sparse accumulation of `(V^(0), V^(j), V^(ℓ₂))` from a sparse vector `L`. -/
def buildHashedMomentsM (β d p : ℕ) [NeZero p] (α : Fin d → ZMod p) (L : SparseVec) :
    TimeM ℕ ((Fin p → ℕ) × (Fin d → Fin p → ℕ) × (Fin p → ℕ)) :=
  let zero0 : Fin p → ℕ := fun _ ↦ 0
  let zeroJ : Fin d → Fin p → ℕ := fun _ _ ↦ 0
  let zeroL2 : Fin p → ℕ := fun _ ↦ 0
  let step : (Fin p → ℕ) × (Fin d → Fin p → ℕ) × (Fin p → ℕ) → ℕ × ℕ →
      (Fin p → ℕ) × (Fin d → Fin p → ℕ) × (Fin p → ℕ) :=
    fun acc kv ↦
      let digs := toDigits β d kv.1
      let r := zmodToFin (linearHash α digs)
      let n2 := sqNorm digs
      ( fun q ↦ acc.1 q + if q = r then kv.2 else 0,
        fun j q ↦ acc.2.1 j q + if q = r then digs j * kv.2 else 0,
        fun q ↦ acc.2.2 q + if q = r then n2 * kv.2 else 0 )
  { ret := L.foldl step (zero0, zeroJ, zeroL2)
    time := (d + 2) * p + (4 * d + 4) * L.length }

private theorem buildHashedMomentsM_ret_foldl {β d p : ℕ} [NeZero p]
    (α : Fin d → ZMod p) (L : SparseVec) :
    let res := (buildHashedMomentsM β d p α L).ret
    (∀ r : Fin p, res.1 r =
      ((L.filter fun kv ↦ zmodToFin (linearHash α (toDigits β d kv.1)) = r).map Prod.snd).sum) ∧
    (∀ j : Fin d, ∀ r : Fin p, res.2.1 j r =
      ((L.filter fun kv ↦ zmodToFin (linearHash α (toDigits β d kv.1)) = r).map
        fun kv ↦ toDigits β d kv.1 j * kv.2).sum) ∧
    (∀ r : Fin p, res.2.2 r =
      ((L.filter fun kv ↦ zmodToFin (linearHash α (toDigits β d kv.1)) = r).map
        fun kv ↦ sqNorm (toDigits β d kv.1) * kv.2).sum) := by
  unfold buildHashedMomentsM
  dsimp only
  let step : (Fin p → ℕ) × (Fin d → Fin p → ℕ) × (Fin p → ℕ) → ℕ × ℕ →
      (Fin p → ℕ) × (Fin d → Fin p → ℕ) × (Fin p → ℕ) :=
    fun acc kv ↦
      let digs := toDigits β d kv.1
      let r := zmodToFin (linearHash α digs)
      let n2 := sqNorm digs
      ( fun q ↦ acc.1 q + if q = r then kv.2 else 0,
        fun j q ↦ acc.2.1 j q + if q = r then digs j * kv.2 else 0,
        fun q ↦ acc.2.2 q + if q = r then n2 * kv.2 else 0 )
  suffices hgen : ∀ (M : SparseVec) (acc : (Fin p → ℕ) × (Fin d → Fin p → ℕ) × (Fin p → ℕ)),
      (∀ r, (M.foldl step acc).1 r = acc.1 r +
        ((M.filter fun kv ↦ zmodToFin (linearHash α (toDigits β d kv.1)) = r).map Prod.snd).sum) ∧
      (∀ j r, (M.foldl step acc).2.1 j r = acc.2.1 j r +
        ((M.filter fun kv ↦ zmodToFin (linearHash α (toDigits β d kv.1)) = r).map
          fun kv ↦ toDigits β d kv.1 j * kv.2).sum) ∧
      (∀ r, (M.foldl step acc).2.2 r = acc.2.2 r +
        ((M.filter fun kv ↦ zmodToFin (linearHash α (toDigits β d kv.1)) = r).map
          fun kv ↦ sqNorm (toDigits β d kv.1) * kv.2).sum) by
    simpa using hgen L (fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0)
  intro M
  induction M with
  | nil => intro acc; simp
  | cons kv rest ih =>
    intro acc
    have ⟨h1, h2, h3⟩ := ih (step acc kv)
    refine ⟨fun r ↦ ?_, fun j r ↦ ?_, fun r ↦ ?_⟩
    · rw [List.foldl_cons, h1 r]
      dsimp only [step]
      by_cases hr : zmodToFin (linearHash α (toDigits β d kv.1)) = r
      · simp [hr]; omega
      · have hr' : r ≠ zmodToFin (linearHash α (toDigits β d kv.1)) := Ne.symm hr
        simp [hr, hr']
    · rw [List.foldl_cons, h2 j r]
      dsimp only [step]
      by_cases hr : zmodToFin (linearHash α (toDigits β d kv.1)) = r
      · simp [hr]; omega
      · have hr' : r ≠ zmodToFin (linearHash α (toDigits β d kv.1)) := Ne.symm hr
        simp [hr, hr']
    · rw [List.foldl_cons, h3 r]
      dsimp only [step]
      by_cases hr : zmodToFin (linearHash α (toDigits β d kv.1)) = r
      · simp [hr]; omega
      · have hr' : r ≠ zmodToFin (linearHash α (toDigits β d kv.1)) := Ne.symm hr
        simp [hr, hr']

private theorem sum_filter_represents {n : ℕ} {L : SparseVec} {V : Fin n → ℕ}
    (hL : Represents L V) (f : ℕ → ℕ) :
    ((L.map fun kv ↦ f kv.1 * kv.2).sum) = ∑ x : Fin n, f x.val * V x := by
  have hgen : ∀ (M : SparseVec), (∀ kv ∈ M, kv.1 < n) →
      (M.map fun kv ↦ f kv.1 * kv.2).sum = ∑ x : Fin n, f x.val * sparseEval M x.val := by
    intro M
    induction M with
    | nil => intro _; simp
    | cons kv rest ih =>
      intro hlt
      rw [List.map_cons, List.sum_cons, ih (fun q hq ↦ hlt q (List.mem_cons_of_mem _ hq))]
      simp_rw [sparseEval_cons, mul_add, Finset.sum_add_distrib]
      congr 1
      have hkv : kv.1 < n := hlt kv List.mem_cons_self
      symm
      rw [Finset.sum_eq_single ⟨kv.1, hkv⟩]
      · simp
      · intro x _ hne
        have : kv.1 ≠ x.val := fun h ↦ hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hgen L (fun kv hkv ↦ (hL.valid.bounds hkv).1)]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hL.eval x]

/-- Operation count of `buildHashedMomentsM`. -/
private theorem buildHashedMomentsM_time (β d p : ℕ) [NeZero p] (α : Fin d → ZMod p)
    (L : SparseVec) :
    (buildHashedMomentsM β d p α L).time = (d + 2) * p + (4 * d + 4) * L.length := rfl

/-- When `L` represents `V : Fin n → ℕ` and `n ≤ β ^ d`, `buildHashedMomentsM` computes
`(hashMoment0, hashMomentCoord, hashMomentL2)`. -/
theorem buildHashedMomentsM_ret {β d n p : ℕ} [NeZero p] (hβ : 0 < β) (hn : n ≤ β ^ d)
    {L : SparseVec} {V : Fin n → ℕ} (hL : Represents L V) (α : Fin d → ZMod p) :
    (buildHashedMomentsM β d p α L).ret =
      (hashMoment0 (β := β) V α, hashMomentCoord (β := β) V α, hashMomentL2 (β := β) V α) := by
  have ⟨h1, h2, h3⟩ := buildHashedMomentsM_ret_foldl (β := β) α L
  have hbridge : ∀ (w : ℕ → ℕ) (r : Fin p),
      ((L.filter fun kv ↦ zmodToFin (linearHash α (toDigits β d kv.1)) = r).map
        fun kv ↦ w kv.1 * kv.2).sum =
      ∑ x : DigitBox β d,
        if linearHash α (digitBoxVal x) = finToZMod r
        then w (digitVal β (digitBoxVal x)) * liftedVec β d V x else 0 := by
    intro w r
    have hfilt : ((L.filter fun kv ↦ zmodToFin (linearHash α (toDigits β d kv.1)) = r).map
        fun kv ↦ w kv.1 * kv.2).sum =
        (L.map fun kv ↦
          (if zmodToFin (linearHash α (toDigits β d kv.1)) = r then w kv.1 else 0) * kv.2).sum := by
      clear h1 h2 h3 hL
      induction L with
      | nil => simp
      | cons kv rest ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hcond : zmodToFin (linearHash α (toDigits β d kv.1)) = r
        · simp [hcond, ih]
        · simp [hcond, ih]
    rw [hfilt, sum_filter_represents hL
      (fun k ↦ if zmodToFin (linearHash α (toDigits β d k)) = r then w k else 0)]
    have hRHS : (∑ x : DigitBox β d,
        if linearHash α (digitBoxVal x) = finToZMod r
        then w (digitVal β (digitBoxVal x)) * liftedVec β d V x else 0) =
        ∑ x : DigitBox β d, liftedVec β d V x *
          (if linearHash α (digitBoxVal x) = finToZMod r
           then w (digitVal β (digitBoxVal x)) else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> ring
    rw [hRHS, sum_liftedVec_eq hβ hn V]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hdig : digitBoxVal (toDigitBox hβ d x.val) = toDigits β d x.val :=
      digitBoxVal_toDigitBox hβ d x.val
    have hval : digitVal β (digitBoxVal (toDigitBox hβ d x.val)) = x.val := by
      rw [hdig]; exact digitVal_toDigits (lt_of_lt_of_le x.isLt hn)
    have hiff : zmodToFin (linearHash α (toDigits β d x.val)) = r ↔
        linearHash α (digitBoxVal (toDigitBox hβ d x.val)) = finToZMod r := by
      rw [hdig]
      exact ⟨fun h ↦ by rw [← h, finToZMod_zmodToFin],
        fun h ↦ by rw [h, zmodToFin_finToZMod]⟩
    rw [hval]
    by_cases c1 : zmodToFin (linearHash α (toDigits β d x.val)) = r
    · have c2 := hiff.mp c1
      simp only [c1, c2, ↓reduceIte]; ring
    · have c2 : linearHash α (digitBoxVal (toDigitBox hβ d x.val)) ≠ finToZMod r :=
        fun h ↦ c1 (hiff.mpr h)
      simp only [c1, c2, ↓reduceIte]; ring
  apply Prod.ext
  · ext r
    rw [h1 r]
    have hb := hbridge (fun _ ↦ 1) r
    simpa [hashMoment0] using hb
  · apply Prod.ext
    · ext j r
      rw [h2 j r]
      have hb := hbridge (fun k ↦ toDigits β d k j) r
      have hconv : (∑ x : DigitBox β d,
          if linearHash α (digitBoxVal x) = finToZMod r
          then toDigits β d (digitVal β (digitBoxVal x)) j * liftedVec β d V x else 0) =
          hashMomentCoord (β := β) V α j r := by
        unfold hashMomentCoord
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hlt : ∀ i : Fin d, digitBoxVal x i < β := fun i ↦ by
          rw [digitBoxVal_apply]; exact (x i).isLt
        have hx := congrFun (toDigits_digitVal (u := digitBoxVal x) hlt) j
        rw [digitBoxVal_apply] at hx
        simp [hx]
      exact hb.trans hconv
    · ext r
      rw [h3 r]
      have hb := hbridge (fun k ↦ sqNorm (toDigits β d k)) r
      have hconv : (∑ x : DigitBox β d,
          if linearHash α (digitBoxVal x) = finToZMod r
          then sqNorm (toDigits β d (digitVal β (digitBoxVal x))) * liftedVec β d V x else 0) =
          hashMomentL2 (β := β) V α r := by
        unfold hashMomentL2
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hlt : ∀ i : Fin d, digitBoxVal x i < β := fun i ↦ by
          rw [digitBoxVal_apply]; exact (x i).isLt
        have hx := toDigits_digitVal (u := digitBoxVal x) hlt
        simp [hx]
      exact hb.trans hconv

/-- Cost-tracked computation of `BucketStats` for `D = liftedConv β d A B` using `3 * d + 3`
calls to `denseCyclicConvM` (`lem:moment_convolution`). -/
noncomputable def computeMomentsM (β d p : ℕ) (hp : 0 < p) [NeZero p]
    (α : Fin d → ZMod p) (A_sp B_sp : SparseVec) : TimeM ℕ (BucketStats d p) := do
  let mA ← buildHashedMomentsM β d p α A_sp
  let mB ← buildHashedMomentsM β d p α B_sp
  let A0 := mA.1; let Aj := mA.2.1; let Al2 := mA.2.2
  let B0 := mB.1; let Bj := mB.2.1; let Bl2 := mB.2.2
  let cX ← denseCyclicConvM p hp A0 B0
  let cAl2B0 ← denseCyclicConvM p hp Al2 B0
  let cA0Bl2 ← denseCyclicConvM p hp A0 Bl2
  let cAjB0 : Fin d → TimeM ℕ (Fin p → ℕ) := fun j ↦ denseCyclicConvM p hp (Aj j) B0
  let cA0Bj : Fin d → TimeM ℕ (Fin p → ℕ) := fun j ↦ denseCyclicConvM p hp A0 (Bj j)
  let cAjBj : Fin d → TimeM ℕ (Fin p → ℕ) := fun j ↦ denseCyclicConvM p hp (Aj j) (Bj j)
  let convTime : ℕ := ∑ j : Fin d, ((cAjB0 j).time + (cA0Bj j).time + (cAjBj j).time)
  let combineTime : ℕ := (2 * d + 3) * p
  TimeM.tick (convTime + combineTime)
  return {
    X := cX
    Y := fun j r ↦ (cAjB0 j).ret r + (cA0Bj j).ret r
    Z := fun r ↦ cAl2B0 r + cA0Bl2 r + 2 * ∑ j : Fin d, (cAjBj j).ret r }

/-- Correctness of `computeMomentsM` (`lem:moment_convolution`). -/
theorem computeMomentsM_ret {β d n p : ℕ} (hp : 0 < p) [NeZero p]
    (hβ : 0 < β) (hn : n ≤ β ^ d) {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B) (α : Fin d → ZMod p) :
    let st := (computeMomentsM β d p hp α A_sp B_sp).ret
    let D := liftedConv β d A B
    let h := fun u : LiftedBox β d ↦ linearHash α (liftedBoxVal u)
    (∀ r : Fin p, st.X r = bucketX D h (finToZMod r)) ∧
    (∀ j : Fin d, ∀ r : Fin p, st.Y j r = bucketY D h j (finToZMod r)) ∧
    (∀ r : Fin p, st.Z r = bucketZ D h (finToZMod r)) := by
  unfold computeMomentsM
  simp only [TimeM.ret_bind, TimeM.ret_pure, buildHashedMomentsM_ret hβ hn hA,
    buildHashedMomentsM_ret hβ hn hB, denseCyclicConvM_ret]
  refine ⟨fun r ↦ ?_, fun j r ↦ ?_, fun r ↦ ?_⟩
  · exact (moment_convolution_identities A B α r).1.symm
  · exact (moment_convolution_identities A B α r).2.1 j |>.symm
  · exact (moment_convolution_identities A B α r).2.2.symm

/-- Operation count of `computeMomentsM`: $O(d(a + b) + d p \log(p + 2))$
(`lem:moment_convolution`). -/
theorem computeMomentsM_time_le {β d p : ℕ} (hp : 0 < p) [NeZero p] (hd : 1 ≤ d)
    (α : Fin d → ZMod p) (A_sp B_sp : SparseVec) :
    (computeMomentsM β d p hp α A_sp B_sp).time ≤
      8 * d * (A_sp.length + B_sp.length) + 575 * d * p * Nat.log 2 (p + 2) := by
  unfold computeMomentsM
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, buildHashedMomentsM_time]
  have hlog : 1 ≤ Nat.log 2 (p + 2) := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega)
  have h1 := denseCyclicConvM_time_le hp
    (buildHashedMomentsM β d p α A_sp).ret.1 (buildHashedMomentsM β d p α B_sp).ret.1
  have h2 := denseCyclicConvM_time_le hp
    (buildHashedMomentsM β d p α A_sp).ret.2.2 (buildHashedMomentsM β d p α B_sp).ret.1
  have h3 := denseCyclicConvM_time_le hp
    (buildHashedMomentsM β d p α A_sp).ret.1 (buildHashedMomentsM β d p α B_sp).ret.2.2
  have hsum : (∑ j : Fin d,
      ((denseCyclicConvM p hp ((buildHashedMomentsM β d p α A_sp).ret.2.1 j)
          (buildHashedMomentsM β d p α B_sp).ret.1).time +
       (denseCyclicConvM p hp (buildHashedMomentsM β d p α A_sp).ret.1
          ((buildHashedMomentsM β d p α B_sp).ret.2.1 j)).time +
       (denseCyclicConvM p hp ((buildHashedMomentsM β d p α A_sp).ret.2.1 j)
          ((buildHashedMomentsM β d p α B_sp).ret.2.1 j)).time)) ≤
      d * (3 * (94 * p * Nat.log 2 (p + 2))) := by
    calc _ ≤ ∑ _j : Fin d, (3 * (94 * p * Nat.log 2 (p + 2))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have ha := denseCyclicConvM_time_le hp
            ((buildHashedMomentsM β d p α A_sp).ret.2.1 j) (buildHashedMomentsM β d p α B_sp).ret.1
          have hb := denseCyclicConvM_time_le hp
            (buildHashedMomentsM β d p α A_sp).ret.1 ((buildHashedMomentsM β d p α B_sp).ret.2.1 j)
          have hc := denseCyclicConvM_time_le hp
            ((buildHashedMomentsM β d p α A_sp).ret.2.1 j)
            ((buildHashedMomentsM β d p α B_sp).ret.2.1 j)
          omega
      _ = d * (3 * (94 * p * Nat.log 2 (p + 2))) := by simp
  have hdp2 : d * p ≤ d * p * Nat.log 2 (p + 2) := Nat.le_mul_of_pos_right _ hlog
  have hdp : p ≤ d * p * Nat.log 2 (p + 2) := le_trans (Nat.le_mul_of_pos_left p hd) hdp2
  have hplog : p * Nat.log 2 (p + 2) ≤ d * p * Nat.log 2 (p + 2) := by
    have : 1 * (p * Nat.log 2 (p + 2)) ≤ d * (p * Nat.log 2 (p + 2)) :=
      Nat.mul_le_mul_right _ hd
    simpa [mul_assoc] using this
  have hab : (4 * d + 4) * A_sp.length + (4 * d + 4) * B_sp.length ≤
      8 * d * (A_sp.length + B_sp.length) := by
    have h4 : 4 * d + 4 ≤ 8 * d := by omega
    calc (4 * d + 4) * A_sp.length + (4 * d + 4) * B_sp.length
        = (4 * d + 4) * (A_sp.length + B_sp.length) := by ring
      _ ≤ (8 * d) * (A_sp.length + B_sp.length) := Nat.mul_le_mul_right _ h4
  have hcomb : (d + 2) * p + (d + 2) * p + (2 * d + 3) * p ≤ 11 * (d * p * Nat.log 2 (p + 2)) := by
    have h1 : (d + 2) * p + (d + 2) * p + (2 * d + 3) * p = 4 * (d * p) + 7 * p := by ring
    omega
  have hsum' : d * (3 * (94 * p * Nat.log 2 (p + 2))) = 282 * (d * p * Nat.log 2 (p + 2)) := by
    ring
  have h94 : 94 * p * Nat.log 2 (p + 2) = 94 * (p * Nat.log 2 (p + 2)) := by ring
  have h575 : 575 * d * p * Nat.log 2 (p + 2) = 575 * (d * p * Nat.log 2 (p + 2)) := by ring
  omega

/-- List of recovered lifted terms `(u, D_u)`. -/
abbrev RecoveredList (β d : ℕ) := List (LiftedBox β d × ℕ)

/-- Soundness invariant for a list `R` of recovered terms of `D`: every `(u, w) ∈ R` satisfies
`w = D u > 0`, and all stored indices `u` are pairwise distinct. -/
def ValidRecovered {β d : ℕ} (D : LiftedBox β d → ℕ) (R : RecoveredList β d) : Prop :=
  (∀ kv ∈ R, kv.2 = D kv.1 ∧ 0 < kv.2) ∧ (R.map Prod.fst).Nodup

/-- Characterization of `ValidRecovered D R`. -/
theorem validRecovered_iff {β d : ℕ} (D : LiftedBox β d → ℕ) (R : RecoveredList β d) :
    ValidRecovered D R ↔ (∀ kv ∈ R, kv.2 = D kv.1 ∧ 0 < kv.2) ∧ (R.map Prod.fst).Nodup := by
  rfl

/-- Every entry of a valid recovered list matches `D` and is positive. -/
theorem ValidRecovered.mem {β d : ℕ} {D : LiftedBox β d → ℕ} {R : RecoveredList β d}
    (hR : ValidRecovered D R) {kv : LiftedBox β d × ℕ} (hkv : kv ∈ R) :
    kv.2 = D kv.1 ∧ 0 < kv.2 :=
  hR.1 kv hkv

/-- Keys of a valid recovered list are pairwise distinct. -/
theorem ValidRecovered.nodup {β d : ℕ} {D : LiftedBox β d → ℕ} {R : RecoveredList β d}
    (hR : ValidRecovered D R) : (R.map Prod.fst).Nodup :=
  hR.2

/-- The empty list is a valid recovered list. -/
theorem validRecovered_nil {β d : ℕ} (D : LiftedBox β d → ℕ) : ValidRecovered D [] :=
  ⟨by simp, by simp⟩

/-- The residual vector $D - \mathcal{R}$ after removing the recovered terms `R`. -/
def residualVec {β d : ℕ} (D : LiftedBox β d → ℕ) (R : RecoveredList β d)
    (u : LiftedBox β d) : ℕ :=
  if u ∈ R.map Prod.fst then 0 else D u

/-- When no terms have been recovered, the residual vector is `D` itself. -/
theorem residualVec_nil {β d : ℕ} (D : LiftedBox β d → ℕ) : residualVec D [] = D := by
  funext u; simp [residualVec]

/-- Support of the residual vector is `liftedSupp D \ R.keys`. -/
theorem mem_liftedSupp_residualVec_iff {β d : ℕ} {D : LiftedBox β d → ℕ}
    {R : RecoveredList β d} {u : LiftedBox β d} :
    u ∈ liftedSupp (residualVec D R) ↔ u ∈ liftedSupp D ∧ u ∉ R.map Prod.fst := by
  simp only [mem_liftedSupp_iff, residualVec]
  split_ifs with h <;> simp [h]

/-- Cost-tracked subtraction of recovered terms `R` from `BucketStats` in $O(d)$ time per term
(`lem:moment_convolution`). -/
def subtractRecoveredM {β d p : ℕ} [NeZero p] (α : Fin d → ZMod p)
    (st : BucketStats d p) (R : RecoveredList β d) : TimeM ℕ (BucketStats d p) :=
  let step : BucketStats d p → LiftedBox β d × ℕ → BucketStats d p :=
    fun acc kv ↦
      let r := zmodToFin (linearHash α (liftedBoxVal kv.1))
      let n2 := sqNorm (liftedBoxVal kv.1)
      { X := fun q ↦ acc.X q - if q = r then kv.2 else 0
        Y := fun j q ↦ acc.Y j q - if q = r then (kv.1 j).val * kv.2 else 0
        Z := fun q ↦ acc.Z q - if q = r then n2 * kv.2 else 0 }
  { ret := R.foldl step st
    time := (4 * d + 4) * R.length }

/-- Operation count of `subtractRecoveredM`: `(4 * d + 4) * R.length`, i.e., $O(d)$ per term. -/
theorem subtractRecoveredM_time {β d p : ℕ} [NeZero p] (α : Fin d → ZMod p)
    (st : BucketStats d p) (R : RecoveredList β d) :
    (subtractRecoveredM α st R).time = (4 * d + 4) * R.length := by
  simp [subtractRecoveredM]

private theorem foldl_sub_eq {α' : Type*} (f : α' → ℕ) (L : List α') (x : ℕ) :
    L.foldl (fun acc a ↦ acc - f a) x = x - (L.map f).sum := by
  induction L generalizing x with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Nat.sub_sub]

private theorem sum_recovered_bucket {β d p : ℕ} [NeZero p] {D : LiftedBox β d → ℕ}
    {R : RecoveredList β d} (hR : ValidRecovered D R) (α : Fin d → ZMod p)
    (w : LiftedBox β d → ℕ) (r : Fin p) :
    (R.map fun kv ↦ if r = zmodToFin (linearHash α (liftedBoxVal kv.1))
      then w kv.1 * kv.2 else 0).sum +
    (∑ u : LiftedBox β d,
      if linearHash α (liftedBoxVal u) = finToZMod r
      then w u * residualVec D R u else 0) =
    ∑ u : LiftedBox β d,
      if linearHash α (liftedBoxVal u) = finToZMod r then w u * D u else 0 := by
  induction R with
  | nil => simp [residualVec]
  | cons kv rest ih =>
    have hnd := List.nodup_cons.mp hR.2
    have hrest : ValidRecovered D rest :=
      ⟨fun q hq ↦ hR.1 q (List.mem_cons_of_mem _ hq), hnd.2⟩
    have hkv := hR.1 kv List.mem_cons_self
    rw [List.map_cons, List.sum_cons]
    have hdiff : (∑ u : LiftedBox β d,
        if linearHash α (liftedBoxVal u) = finToZMod r
        then w u * residualVec D rest u else 0) =
        (if r = zmodToFin (linearHash α (liftedBoxVal kv.1)) then w kv.1 * kv.2 else 0) +
        (∑ u : LiftedBox β d,
          if linearHash α (liftedBoxVal u) = finToZMod r
          then w u * residualVec D (kv :: rest) u else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kv.1)]
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kv.1)]
      have htail : ∑ u ∈ Finset.univ.erase kv.1,
          (if linearHash α (liftedBoxVal u) = finToZMod r
           then w u * residualVec D (kv :: rest) u else 0) =
          ∑ u ∈ Finset.univ.erase kv.1,
          (if linearHash α (liftedBoxVal u) = finToZMod r
           then w u * residualVec D rest u else 0) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hne : u ≠ kv.1 := (Finset.mem_erase.mp hu).1
        have hres_eq : residualVec D (kv :: rest) u = residualVec D rest u := by
          simp only [residualVec, List.map_cons, List.mem_cons, hne, false_or]
        rw [hres_eq]
      rw [htail]
      have h0 : residualVec D (kv :: rest) kv.1 = 0 := by simp [residualVec]
      have h1 : residualVec D rest kv.1 = D kv.1 := by simp [residualVec, hnd.1]
      have hiff : r = zmodToFin (linearHash α (liftedBoxVal kv.1)) ↔
          linearHash α (liftedBoxVal kv.1) = finToZMod r :=
        ⟨fun h ↦ by rw [h, finToZMod_zmodToFin], fun h ↦ by rw [h, zmodToFin_finToZMod]⟩
      rw [h0, h1, hkv.1]
      by_cases c1 : r = zmodToFin (linearHash α (liftedBoxVal kv.1))
      · have c2 := hiff.mp c1
        have hA : (if r = zmodToFin (linearHash α (liftedBoxVal kv.1))
            then w kv.1 * D kv.1 else 0) = w kv.1 * D kv.1 := by simp [c1]
        have hB : (if linearHash α (liftedBoxVal kv.1) = finToZMod r
            then w kv.1 * 0 else 0) = 0 := by simp
        have hC : (if linearHash α (liftedBoxVal kv.1) = finToZMod r
            then w kv.1 * D kv.1 else 0) = w kv.1 * D kv.1 := by simp [c2]
        rw [hA, hB, hC, zero_add]
      · have c2 : linearHash α (liftedBoxVal kv.1) ≠ finToZMod r := fun h ↦ c1 (hiff.mpr h)
        have hA : (if r = zmodToFin (linearHash α (liftedBoxVal kv.1))
            then w kv.1 * D kv.1 else 0) = 0 := by simp [c1]
        have hB : (if linearHash α (liftedBoxVal kv.1) = finToZMod r
            then w kv.1 * 0 else 0) = 0 := by simp
        have hC : (if linearHash α (liftedBoxVal kv.1) = finToZMod r
            then w kv.1 * D kv.1 else 0) = 0 := by simp [c2]
        rw [hA, hB, hC, zero_add, zero_add]
    have hrec := ih hrest
    omega

/-- Correctness of `subtractRecoveredM`: subtracting a valid `R` from the moments of `D` yields
the exact bucket moments of `residualVec D R`. -/
theorem subtractRecoveredM_ret {β d p : ℕ} [NeZero p] {D : LiftedBox β d → ℕ}
    {R : RecoveredList β d} (hR : ValidRecovered D R) (α : Fin d → ZMod p)
    {st : BucketStats d p}
    (hX : ∀ r : Fin p, st.X r = bucketX D (fun u ↦ linearHash α (liftedBoxVal u)) (finToZMod r))
    (hY : ∀ j : Fin d, ∀ r : Fin p,
      st.Y j r = bucketY D (fun u ↦ linearHash α (liftedBoxVal u)) j (finToZMod r))
    (hZ : ∀ r : Fin p, st.Z r = bucketZ D (fun u ↦ linearHash α (liftedBoxVal u)) (finToZMod r)) :
    let res := (subtractRecoveredM α st R).ret
    let h := fun u : LiftedBox β d ↦ linearHash α (liftedBoxVal u)
    (∀ r : Fin p, res.X r = bucketX (residualVec D R) h (finToZMod r)) ∧
    (∀ j : Fin d, ∀ r : Fin p, res.Y j r = bucketY (residualVec D R) h j (finToZMod r)) ∧
    (∀ r : Fin p, res.Z r = bucketZ (residualVec D R) h (finToZMod r)) := by
  unfold subtractRecoveredM
  dsimp only
  let step : BucketStats d p → LiftedBox β d × ℕ → BucketStats d p :=
    fun acc kv ↦
      let r := zmodToFin (linearHash α (liftedBoxVal kv.1))
      let n2 := sqNorm (liftedBoxVal kv.1)
      { X := fun q ↦ acc.X q - if q = r then kv.2 else 0
        Y := fun j q ↦ acc.Y j q - if q = r then (kv.1 j).val * kv.2 else 0
        Z := fun q ↦ acc.Z q - if q = r then n2 * kv.2 else 0 }
  have hprojX : ∀ (M : RecoveredList β d) (acc : BucketStats d p) (r : Fin p),
      (M.foldl step acc).X r =
        acc.X r - (M.map fun kv ↦ if r = zmodToFin (linearHash α (liftedBoxVal kv.1))
          then kv.2 else 0).sum := by
    intro M
    induction M with
    | nil => intro acc r; simp
    | cons kv rest ih =>
      intro acc r
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      dsimp only [step]
      rw [Nat.sub_sub]
  have hprojY : ∀ (M : RecoveredList β d) (acc : BucketStats d p) (j : Fin d) (r : Fin p),
      (M.foldl step acc).Y j r =
        acc.Y j r - (M.map fun kv ↦ if r = zmodToFin (linearHash α (liftedBoxVal kv.1))
          then (kv.1 j).val * kv.2 else 0).sum := by
    intro M
    induction M with
    | nil => intro acc j r; simp
    | cons kv rest ih =>
      intro acc j r
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      dsimp only [step]
      rw [Nat.sub_sub]
  have hprojZ : ∀ (M : RecoveredList β d) (acc : BucketStats d p) (r : Fin p),
      (M.foldl step acc).Z r =
        acc.Z r - (M.map fun kv ↦ if r = zmodToFin (linearHash α (liftedBoxVal kv.1))
          then sqNorm (liftedBoxVal kv.1) * kv.2 else 0).sum := by
    intro M
    induction M with
    | nil => intro acc r; simp
    | cons kv rest ih =>
      intro acc r
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      dsimp only [step]
      rw [Nat.sub_sub]
  refine ⟨fun r ↦ ?_, fun j r ↦ ?_, fun r ↦ ?_⟩
  · rw [hprojX, hX r]
    have hsum := sum_recovered_bucket hR α (fun _ ↦ 1) r
    simp only [one_mul] at hsum
    rw [bucketX_eq_sum, bucketX_eq_sum]
    omega
  · rw [hprojY, hY j r]
    have hsum := sum_recovered_bucket hR α (fun u ↦ (u j).val) r
    rw [bucketY_eq_sum, bucketY_eq_sum]
    omega
  · rw [hprojZ, hZ r]
    have hsum := sum_recovered_bucket hR α (fun u ↦ sqNorm (liftedBoxVal u)) r
    rw [bucketZ_eq_sum, bucketZ_eq_sum]
    omega

/-- **Algorithm 1 (`alg:recovery_pass`, Vaughn `main.tex:407-430`)**:
Computes bucket moments of `D - R` using `computeMomentsM` and `subtractRecoveredM`, tests
each bucket `r ∈ Fin p` with the singleton variance test, and returns all newly recovered
terms `(u, X_r)`. -/
noncomputable def recoveryPassM (β d p : ℕ) (hp : 0 < p) [NeZero p]
    (α : Fin d → ZMod p) (A_sp B_sp : SparseVec) (R : RecoveredList β d) :
    TimeM ℕ (RecoveredList β d) := do
  let fullStats ← computeMomentsM β d p hp α A_sp B_sp
  let st ← subtractRecoveredM α fullStats R
  let scanRes : RecoveredList β d := (List.finRange p).filterMap fun r ↦
    let xr := st.X r
    let zr := st.Z r
    if 0 < xr then
      if xr * zr = ∑ j : Fin d, (st.Y j r) ^ 2 then
        if ∀ j : Fin d, st.Y j r % xr = 0 then
          if hbox : ∀ j : Fin d, st.Y j r / xr < 2 * β - 1 then
            let u : LiftedBox β d := fun j ↦ ⟨st.Y j r / xr, hbox j⟩
            if linearHash α (liftedBoxVal u) = finToZMod r then
              some (u, xr)
            else none
          else none
        else none
      else none
    else none
  TimeM.tick ((5 * d + 4) * p)
  return scanRes

/-- Operation count of `recoveryPassM`: $O(d(a + b + |R|) + d p \log(p + 2))$. -/
theorem recoveryPassM_time_le {β d p : ℕ} (hp : 0 < p) [NeZero p] (hd : 1 ≤ d)
    (α : Fin d → ZMod p) (A_sp B_sp : SparseVec) (R : RecoveredList β d) :
    (recoveryPassM β d p hp α A_sp B_sp R).time ≤
      8 * d * (A_sp.length + B_sp.length + R.length) + 585 * d * p * Nat.log 2 (p + 2) := by
  unfold recoveryPassM
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, subtractRecoveredM_time]
  have hcm := computeMomentsM_time_le (β := β) hp hd α A_sp B_sp
  have hlog : 1 ≤ Nat.log 2 (p + 2) := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega)
  have hdp : d * p ≤ d * p * Nat.log 2 (p + 2) := Nat.le_mul_of_pos_right _ hlog
  have hp_le : p ≤ d * p * Nat.log 2 (p + 2) := le_trans (Nat.le_mul_of_pos_left p hd) hdp
  have hR : (4 * d + 4) * R.length ≤ 8 * d * R.length :=
    Nat.mul_le_mul_right _ (by omega)
  have hscan : (5 * d + 4) * p ≤ 9 * (d * p * Nat.log 2 (p + 2)) := by
    rw [add_mul, mul_assoc]; omega
  have hmul : 8 * d * (A_sp.length + B_sp.length + R.length) =
      8 * d * (A_sp.length + B_sp.length) + 8 * d * R.length := by ring
  have h575 : 575 * d * p * Nat.log 2 (p + 2) = 575 * (d * p * Nat.log 2 (p + 2)) := by ring
  have h585 : 585 * d * p * Nat.log 2 (p + 2) = 585 * (d * p * Nat.log 2 (p + 2)) := by ring
  omega

/-- Soundness of `recoveryPassM` (first part of Lemma `lem:mass_certificate`, `main.tex:432-440`):
every term returned by `recoveryPassM` is a correct, previously unrecovered term of `D`, and
returned indices are pairwise distinct. -/
theorem recoveryPassM_sound {β d n p : ℕ} (hp : 0 < p) [NeZero p]
    (hβ : 0 < β) (hn : n ≤ β ^ d) {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B) (α : Fin d → ZMod p)
    {R : RecoveredList β d} (hR : ValidRecovered (liftedConv β d A B) R) :
    let D := liftedConv β d A B
    let N := (recoveryPassM β d p hp α A_sp B_sp R).ret
    (∀ kv ∈ N, kv.2 = D kv.1 ∧ 0 < kv.2 ∧ kv.1 ∉ R.map Prod.fst) ∧
    (N.map Prod.fst).Nodup ∧
    ValidRecovered D (N ++ R) := by
  set D := liftedConv β d A B
  set h := fun u : LiftedBox β d ↦ linearHash α (liftedBoxVal u)
  have hcm := computeMomentsM_ret (β := β) hp hβ hn hA hB α
  have hst := subtractRecoveredM_ret hR α hcm.1 hcm.2.1 hcm.2.2
  unfold recoveryPassM
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  set st := (subtractRecoveredM α (computeMomentsM β d p hp α A_sp B_sp).ret R).ret
  let f : Fin p → Option (LiftedBox β d × ℕ) := fun r ↦
    let xr := st.X r
    let zr := st.Z r
    if 0 < xr then
      if xr * zr = ∑ j : Fin d, (st.Y j r) ^ 2 then
        if ∀ j : Fin d, st.Y j r % xr = 0 then
          if hbox : ∀ j : Fin d, st.Y j r / xr < 2 * β - 1 then
            let u : LiftedBox β d := fun j ↦ ⟨st.Y j r / xr, hbox j⟩
            if linearHash α (liftedBoxVal u) = finToZMod r then
              some (u, xr)
            else none
          else none
        else none
      else none
    else none
  have hpair : ∀ (r : Fin p) (kv : LiftedBox β d × ℕ), f r = some kv →
      kv.2 = D kv.1 ∧ 0 < kv.2 ∧ kv.1 ∉ R.map Prod.fst ∧ h kv.1 = finToZMod r := by
    intro r kv hfr
    dsimp only [f] at hfr
    split_ifs at hfr with hpos heq hdiv hbox hhash
    have hkv : kv = (fun j ↦ ⟨st.Y j r / st.X r, hbox j⟩, st.X r) := (Option.some.inj hfr).symm
    subst hkv
    have hsing : ((liftedSupp (residualVec D R)).filter fun u ↦ h u = finToZMod r).card = 1 := by
      rw [singleton_test]
      refine ⟨?_, ?_⟩
      · rw [← hst.1 r]; omega
      · rw [← hst.1 r, ← hst.2.2 r]
        have hY_eq : ∀ j : Fin d, bucketY (residualVec D R) h j (finToZMod r) = st.Y j r :=
          fun j ↦ (hst.2.1 j r).symm
        simp_rw [hY_eq]
        exact heq
    obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hsing
    obtain ⟨hres_eq, hres_pos, hu₀_h, hcoords⟩ := singleton_test_recovery hu₀
    have hu₀_mem : u₀ ∈ liftedSupp (residualVec D R) :=
      (Finset.mem_filter.mp (by rw [hu₀]; simp)).1
    have hu₀_notR : u₀ ∉ R.map Prod.fst := (mem_liftedSupp_residualVec_iff.mp hu₀_mem).2
    have hu_eq : (fun j : Fin d ↦ (⟨st.Y j r / st.X r, hbox j⟩ : Fin (2 * β - 1))) = u₀ := by
      funext j
      apply Fin.ext
      have hc := (hcoords j).2.1
      rw [← hst.1 r, ← hst.2.1 j r] at hc
      exact hc
    rw [hu_eq]
    have hDu₀ : residualVec D R u₀ = D u₀ := by simp [residualVec, hu₀_notR]
    have hXeq : st.X r = D u₀ := by rw [hst.1 r, ← hres_eq, hDu₀]
    exact ⟨hXeq, hpos, hu₀_notR, hu₀_h⟩
  have hN_prop : ∀ kv ∈ (List.finRange p).filterMap f,
      kv.2 = D kv.1 ∧ 0 < kv.2 ∧ kv.1 ∉ R.map Prod.fst := by
    intro kv hkv
    obtain ⟨r, _, hfr⟩ := List.mem_filterMap.mp hkv
    have ⟨h1, h2, h3, _⟩ := hpair r kv hfr
    exact ⟨h1, h2, h3⟩
  have hN_nodup : (((List.finRange p).filterMap f).map Prod.fst).Nodup := by
    have hgen : ∀ (L : List (Fin p)), L.Nodup → ((L.filterMap f).map Prod.fst).Nodup := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons r rest ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.filterMap_cons]
        cases hfr : f r with
        | none => exact ih hnd.2
        | some kv =>
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2⟩
          intro hmem
          obtain ⟨kv', hkv', hEq⟩ := List.mem_map.mp hmem
          obtain ⟨r', hr', hfr'⟩ := List.mem_filterMap.mp hkv'
          have h1 := (hpair r kv hfr).2.2.2
          have h2 := (hpair r' kv' hfr').2.2.2
          rw [hEq] at h2
          have hrr' : r = r' := finToZMod_injective (h1.symm.trans h2)
          exact hnd.1 (hrr' ▸ hr')
    exact hgen (List.finRange p) (List.nodup_finRange p)
  refine ⟨hN_prop, hN_nodup, ?_⟩
  refine ⟨fun kv hkv ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hkv with h1 | h2
    · have ⟨a, b, _⟩ := hN_prop kv h1; exact ⟨a, b⟩
    · exact hR.1 kv h2
  · rw [List.map_append, List.nodup_append]
    refine ⟨hN_nodup, hR.2, fun u hu1 v hu2 hEq ↦ ?_⟩
    subst hEq
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hu1
    exact (hN_prop kv hkv).2.2 hu2

/-- Isolation recovery: if an unrecovered term `u₀ ∈ supp(D - R)` has no colliding partner
in `supp(D - R)` under `linearHash α`, then `(u₀, D u₀)` is returned by `recoveryPassM`. -/
theorem recoveryPassM_recovers_isolated {β d n p : ℕ} (hp : 0 < p) [NeZero p]
    (hβ : 0 < β) (hn : n ≤ β ^ d) {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B) (α : Fin d → ZMod p)
    {R : RecoveredList β d} (hR : ValidRecovered (liftedConv β d A B) R)
    {u₀ : LiftedBox β d} (hu₀ : u₀ ∈ liftedSupp (residualVec (liftedConv β d A B) R))
    (hiso : ∀ v ∈ liftedSupp (residualVec (liftedConv β d A B) R),
      linearHash α (liftedBoxVal v) = linearHash α (liftedBoxVal u₀) → v = u₀) :
    (u₀, liftedConv β d A B u₀) ∈ (recoveryPassM β d p hp α A_sp B_sp R).ret := by
  set D := liftedConv β d A B
  set h := fun u : LiftedBox β d ↦ linearHash α (liftedBoxVal u)
  have hcm := computeMomentsM_ret (β := β) hp hβ hn hA hB α
  have hst := subtractRecoveredM_ret hR α hcm.1 hcm.2.1 hcm.2.2
  unfold recoveryPassM
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  set st := (subtractRecoveredM α (computeMomentsM β d p hp α A_sp B_sp).ret R).ret
  let r : Fin p := zmodToFin (h u₀)
  have huniq : (liftedSupp (residualVec D R)).filter (fun u ↦ h u = finToZMod r) = {u₀} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_singleton, r, finToZMod_zmodToFin]
    exact ⟨fun ⟨hu, hhu⟩ ↦ hiso u hu hhu, fun heq ↦ by subst heq; exact ⟨hu₀, rfl⟩⟩
  have hsing := (singleton_test (residualVec D R) h (finToZMod r)).mp (by rw [huniq]; simp)
  obtain ⟨hres_eq, hres_pos, hu₀_h, hcoords⟩ := singleton_test_recovery huniq
  have hu₀_notR : u₀ ∉ R.map Prod.fst := (mem_liftedSupp_residualVec_iff.mp hu₀).2
  have hDu₀ : residualVec D R u₀ = D u₀ := by simp [residualVec, hu₀_notR]
  have hXr : st.X r = D u₀ := by rw [hst.1 r, ← hres_eq, hDu₀]
  have hpos : 0 < st.X r := by rw [hXr, ← hDu₀]; exact hres_pos
  have heq : st.X r * st.Z r = ∑ j : Fin d, (st.Y j r) ^ 2 := by
    rw [hst.1 r, hst.2.2 r]
    simp_rw [hst.2.1 _ r]
    exact hsing.2
  have hdiv : ∀ j : Fin d, st.Y j r % st.X r = 0 := fun j ↦ by
    rw [hst.1 r, hst.2.1 j r]; exact (hcoords j).2.2
  have hquot : ∀ j : Fin d, st.Y j r / st.X r = (u₀ j).val := fun j ↦ by
    rw [hst.1 r, hst.2.1 j r]; exact (hcoords j).2.1
  have hbox : ∀ j : Fin d, st.Y j r / st.X r < 2 * β - 1 := fun j ↦ by
    rw [hquot j]; exact (u₀ j).isLt
  have hu_eq : (fun j : Fin d ↦ (⟨st.Y j r / st.X r, hbox j⟩ : Fin (2 * β - 1))) = u₀ := by
    funext j; exact Fin.ext (hquot j)
  rw [List.mem_filterMap]
  refine ⟨r, List.mem_finRange r, ?_⟩
  have hh : linearHash α (liftedBoxVal u₀) = finToZMod r := hu₀_h
  simp only [hpos, ↓reduceIte, heq, hdiv, hbox, implies_true, ↓reduceDIte, hu_eq, hh]
  rw [hXr]

/-- **Lemma `lem:mass_certificate` (Completeness certification, Vaughn `main.tex:432-449`)**:
For a valid recovered list `R` of `D = liftedConv β d A B` (with `n ≤ β ^ d`), `R` contains
every point of `supp(D)` iff `∑_{(u, w) ∈ R} w = ‖A‖₁ * ‖B‖₁`. -/
theorem mass_certificate_iff {β d n : ℕ} (hβ : 0 < β) (hn : n ≤ β ^ d)
    (A B : Fin n → ℕ) {R : RecoveredList β d} (hR : ValidRecovered (liftedConv β d A B) R) :
    (∀ u ∈ liftedSupp (liftedConv β d A B), u ∈ R.map Prod.fst) ↔
      (R.map Prod.snd).sum = l1Norm A * l1Norm B := by
  set D := liftedConv β d A B
  rw [← liftedL1Norm_liftedConv hβ hn A B]
  have hsumR : (R.map Prod.snd).sum = ∑ u ∈ (R.map Prod.fst).toFinset, D u := by
    clear hβ hn
    induction R with
    | nil => simp
    | cons kv rest ih =>
      have hnd := List.nodup_cons.mp hR.2
      have hrest : ValidRecovered D rest :=
        ⟨fun q hq ↦ hR.1 q (List.mem_cons_of_mem _ hq), hnd.2⟩
      have hkv := hR.1 kv List.mem_cons_self
      rw [List.map_cons, List.sum_cons, List.map_cons, List.toFinset_cons,
        Finset.sum_insert (by simpa using hnd.1), hkv.1, ih hrest]
  have hsub : (R.map Prod.fst).toFinset ⊆ liftedSupp D := by
    intro u hu
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    have ⟨heq, hpos⟩ := hR.1 kv hkv
    rw [mem_liftedSupp_iff, ← heq]
    omega
  rw [hsumR]
  have hL1 : liftedL1Norm D = ∑ u ∈ liftedSupp D, D u := by
    rw [liftedL1Norm_eq_sum]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hu; simpa [mem_liftedSupp_iff] using hu
  rw [hL1]
  have hsplit := Finset.sum_sdiff hsub (f := D)
  constructor
  · intro hall
    have hEq : (R.map Prod.fst).toFinset = liftedSupp D := by
      apply Finset.Subset.antisymm hsub
      intro u hu
      exact List.mem_toFinset.mpr (hall u hu)
    rw [hEq]
  · intro heq u hu
    have hsdiff0 : ∑ v ∈ liftedSupp D \ (R.map Prod.fst).toFinset, D v = 0 := by omega
    by_contra hnot
    have hmem : u ∈ liftedSupp D \ (R.map Prod.fst).toFinset :=
      Finset.mem_sdiff.mpr ⟨hu, by simpa using hnot⟩
    have hDu0 : D u = 0 := (Finset.sum_eq_zero_iff.mp hsdiff0) u hmem
    exact (mem_liftedSupp_iff.mp hu) hDu0

end Papers.arxiv_2608_16123
