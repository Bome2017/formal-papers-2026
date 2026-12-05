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

public import Papers.arxiv_2608_16123.BfnHash

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hashed Bucket Moments, Sparse Record Helpers, and Variance Scan

Bucket moment identities ($X_r, Y_r, Z_r$), sparse hashing/folding/combining/scanning routines
in `TimeM ℕ`, and the good-hash probability bound for Algorithm 3 (`alg:convolution_trial`) in
Section 6 of `arXiv:2608.16123`.

## Main definitions

- `hashBucketWeight`, `hashX`, `hashY`, `hashZ`: bucket weights and zeroth/first/second moments.
- `hashSparseM`, `foldModM`, `combine2M`, `combine3M`, `zipSortedAux`, `varianceScanM`: sparse
  record construction, modular folding, linear-time sorted lookup, and singleton variance scan.
- `IsGoodBfnHash`: non-collision property on shifted output hashes (`main.tex:818-821`).

## Main results

- `sum_hashBucketWeight_eq_conv`, `hashX_eq_sum_bucketWeight`, `hashY_eq_sum_bucketWeight`,
  `hashZ_eq_sum_bucketWeight`: exact partition and moment identities (`main.tex:729-736`).
- `varianceScanM_eval_le`, `varianceScanM_represents_of_good`: soundness and completeness of
  the scalar variance test recovery.
- `bfnHash_bad_prob_le`: failure probability $\le 1/100$ for `IsGoodBfnHash` (`main.tex:826-831`).

## References

- Trevor Vaughn, *A Simple Las Vegas Algorithm for Sparse Nonnegative Convolution*,
  `arXiv:2608.16123` (2026), Section 6.
-/

public section

namespace Papers.arxiv_2608_16123

open Cslib.Algorithms.Lean
open scoped ENNReal

/-! ### Bucket weights and moment identities (`main.tex:729-736`) -/

/-- Bucket weight $W^{(r)}_z = \sum_{x+y=z,\, h(x)+h(y)=r} A_x B_y$ (`main.tex:730-731`). -/
def hashBucketWeight {n m : ℕ} (h : ℕ → ZMod m) (A B : Fin n → ℕ)
    (r : Fin m) (z : Fin (2 * n - 1)) : ℕ :=
  ∑ x : Fin n, ∑ y : Fin n,
    if x.val + y.val = z.val ∧ h x.val + h y.val = finToZMod r then A x * B y else 0

/-- The buckets `r : Fin m` partition `conv A B z` for every output coordinate `z`. -/
theorem sum_hashBucketWeight_eq_conv {n m : ℕ} [NeZero m] (h : ℕ → ZMod m)
    (A B : Fin n → ℕ) (z : Fin (2 * n - 1)) :
    ∑ r : Fin m, hashBucketWeight h A B r z = conv A B z := by
  unfold hashBucketWeight
  rw [conv_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  let r₀ : Fin m := zmodToFin (h x.val + h y.val)
  rw [Finset.sum_eq_single r₀]
  · have hr₀ : finToZMod r₀ = h x.val + h y.val := finToZMod_zmodToFin _
    simp [hr₀]
  · intro r _ hne
    have hne' : h x.val + h y.val ≠ finToZMod r := by
      intro heq; exact hne (by rw [← zmodToFin_finToZMod r, ← heq])
    simp [hne']
  · intro habs; exact absurd (Finset.mem_univ r₀) habs

/-- Cyclic convolution of hashed vectors equals the double sum over pairs with `h(x) + h(y) = r`.
-/
theorem cyclicConvNat_hashVec {n m : ℕ} [NeZero m] (h : ℕ → ZMod m) (P Q : Fin n → ℕ)
    (r : Fin m) :
    cyclicConvNat (hashVec h P) (hashVec h Q) r =
      ∑ x : Fin n, ∑ y : Fin n,
        if h x.val + h y.val = finToZMod r then P x * Q y else 0 := by
  rw [cyclicConvNat_eq_sum]
  simp_rw [hashVec_apply]
  calc ∑ r₁ : Fin m, ∑ r₂ : Fin m,
        (if r₁ + r₂ = r then
          (∑ x : Fin n, if h x.val = finToZMod r₁ then P x else 0) *
          (∑ y : Fin n, if h y.val = finToZMod r₂ then Q y else 0)
        else 0)
      = ∑ r₁ : Fin m, ∑ r₂ : Fin m, ∑ x : Fin n, ∑ y : Fin n,
          if r₁ + r₂ = r ∧ h x.val = finToZMod r₁ ∧ h y.val = finToZMod r₂ then P x * Q y
          else 0 := by
        refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
        by_cases hr : r₁ + r₂ = r
        · simp only [hr, true_and, ↓reduceIte]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> simp_all
        · simp [hr]
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ r₁ : Fin m, ∑ r₂ : Fin m,
          if r₁ + r₂ = r ∧ h x.val = finToZMod r₁ ∧ h y.val = finToZMod r₂ then P x * Q y
          else 0 := by
        trans ∑ x : Fin n, ∑ r₁ : Fin m, ∑ r₂ : Fin m, ∑ y : Fin n,
            if r₁ + r₂ = r ∧ h x.val = finToZMod r₁ ∧ h y.val = finToZMod r₂ then P x * Q y
            else 0
        · trans ∑ r₁ : Fin m, ∑ x : Fin n, ∑ r₂ : Fin m, ∑ y : Fin n,
              if r₁ + r₂ = r ∧ h x.val = finToZMod r₁ ∧ h y.val = finToZMod r₂ then P x * Q y
              else 0
          · refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          trans ∑ r₁ : Fin m, ∑ y : Fin n, ∑ r₂ : Fin m,
              if r₁ + r₂ = r ∧ h x.val = finToZMod r₁ ∧ h y.val = finToZMod r₂ then P x * Q y
              else 0
          · refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n,
          if h x.val + h y.val = finToZMod r then P x * Q y else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        let r₁₀ : Fin m := zmodToFin (h x.val)
        let r₂₀ : Fin m := zmodToFin (h y.val)
        rw [Finset.sum_eq_single r₁₀]
        · rw [Finset.sum_eq_single r₂₀]
          · have h1 : finToZMod r₁₀ = h x.val := finToZMod_zmodToFin _
            have h2 : finToZMod r₂₀ = h y.val := finToZMod_zmodToFin _
            have hiff : r₁₀ + r₂₀ = r ↔ h x.val + h y.val = finToZMod r := by
              constructor
              · intro heq; rw [← heq, finToZMod_add, h1, h2]
              · intro heq
                apply finToZMod_injective
                rw [finToZMod_add, h1, h2, heq]
            simp only [h1, h2, and_true]
            by_cases hc : h x.val + h y.val = finToZMod r
            · have hr12 : r₁₀ + r₂₀ = r := hiff.mpr hc
              simp [hc, hr12]
            · have hr12 : r₁₀ + r₂₀ ≠ r := fun h' ↦ hc (hiff.mp h')
              simp [hc, hr12]
          · intro r₂ _ hne
            have hne' : h y.val ≠ finToZMod r₂ := by
              intro heq; exact hne (by rw [← zmodToFin_finToZMod r₂, ← heq])
            simp [hne']
          · intro habs; exact absurd (Finset.mem_univ r₂₀) habs
        · intro r₁ _ hne
          refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
          have hne' : h x.val ≠ finToZMod r₁ := by
            intro heq; exact hne (by rw [← zmodToFin_finToZMod r₁, ← heq])
          simp [hne']
        · intro habs; exact absurd (Finset.mem_univ r₁₀) habs

private theorem sum_conv_index_eq {n : ℕ} (f : Fin n → Fin n → ℕ) :
    ∑ z : Fin (2 * n - 1), ∑ x : Fin n, ∑ y : Fin n,
      (if x.val + y.val = z.val then f x y else 0) =
      ∑ x : Fin n, ∑ y : Fin n, f x y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  let z₀ : Fin (2 * n - 1) := ⟨x.val + y.val, by omega⟩
  rw [Finset.sum_eq_single z₀]
  · simp [z₀]
  · intro z _ hne
    have hval : x.val + y.val ≠ z.val := fun h ↦ hne (Fin.ext h.symm)
    simp [hval]
  · intro habs; exact absurd (Finset.mem_univ z₀) habs

/-- Zeroth bucket moment vector `X = hA ⋆_m hB`. -/
def hashX {n m : ℕ} (h : ℕ → ZMod m) (A B : Fin n → ℕ) : Fin m → ℕ :=
  cyclicConvNat (hashVec h A) (hashVec h B)

/-- First bucket moment vector `Y = (h ∂A) ⋆_m (h B) + (h A) ⋆_m (h ∂B)`. -/
def hashY {n m : ℕ} (h : ℕ → ZMod m) (A B : Fin n → ℕ) (r : Fin m) : ℕ :=
  cyclicConvNat (hashVec h (derivVec A)) (hashVec h B) r +
    cyclicConvNat (hashVec h A) (hashVec h (derivVec B)) r

/-- Second bucket moment vector
`Z = (h ∂²A) ⋆_m (h B) + 2((h ∂A) ⋆_m (h ∂B)) + (h A) ⋆_m (h ∂²B)`. -/
def hashZ {n m : ℕ} (h : ℕ → ZMod m) (A B : Fin n → ℕ) (r : Fin m) : ℕ :=
  cyclicConvNat (hashVec h (deriv2Vec A)) (hashVec h B) r +
    2 * cyclicConvNat (hashVec h (derivVec A)) (hashVec h (derivVec B)) r +
    cyclicConvNat (hashVec h A) (hashVec h (deriv2Vec B)) r

/-- Pointwise evaluation of `hashX`. -/
theorem hashX_apply {n m : ℕ} (h : ℕ → ZMod m) (A B : Fin n → ℕ) (r : Fin m) :
    hashX h A B r = cyclicConvNat (hashVec h A) (hashVec h B) r := by
  rfl

/-- Pointwise evaluation of `hashY`. -/
theorem hashY_apply {n m : ℕ} (h : ℕ → ZMod m) (A B : Fin n → ℕ) (r : Fin m) :
    hashY h A B r =
      cyclicConvNat (hashVec h (derivVec A)) (hashVec h B) r +
        cyclicConvNat (hashVec h A) (hashVec h (derivVec B)) r := by
  rfl

/-- Pointwise evaluation of `hashZ`. -/
theorem hashZ_apply {n m : ℕ} (h : ℕ → ZMod m) (A B : Fin n → ℕ) (r : Fin m) :
    hashZ h A B r =
      cyclicConvNat (hashVec h (deriv2Vec A)) (hashVec h B) r +
        2 * cyclicConvNat (hashVec h (derivVec A)) (hashVec h (derivVec B)) r +
        cyclicConvNat (hashVec h A) (hashVec h (deriv2Vec B)) r := by
  rfl

/-- Moment identity $X_r = \sum_z W^{(r)}_z$ (`main.tex:733`). -/
theorem hashX_eq_sum_bucketWeight {n m : ℕ} [NeZero m] (h : ℕ → ZMod m)
    (A B : Fin n → ℕ) (r : Fin m) :
    hashX h A B r = ∑ z : Fin (2 * n - 1), hashBucketWeight h A B r z := by
  rw [hashX, cyclicConvNat_hashVec,
    ← sum_conv_index_eq (fun x y ↦ if h x.val + h y.val = finToZMod r then A x * B y else 0)]
  unfold hashBucketWeight
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp_all

/-- Moment identity $Y_r = \sum_z z W^{(r)}_z$ (`main.tex:734`). -/
theorem hashY_eq_sum_bucketWeight {n m : ℕ} [NeZero m] (h : ℕ → ZMod m)
    (A B : Fin n → ℕ) (r : Fin m) :
    hashY h A B r = ∑ z : Fin (2 * n - 1), z.val * hashBucketWeight h A B r z := by
  rw [hashY, cyclicConvNat_hashVec, cyclicConvNat_hashVec, ← Finset.sum_add_distrib]
  have h1 : ∑ x : Fin n,
      ((∑ y : Fin n, if h x.val + h y.val = finToZMod r then derivVec A x * B y else 0) +
       (∑ y : Fin n, if h x.val + h y.val = finToZMod r then A x * derivVec B y else 0)) =
      ∑ x : Fin n, ∑ y : Fin n,
        if h x.val + h y.val = finToZMod r then (x.val + y.val) * (A x * B y) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hc : h x.val + h y.val = finToZMod r
    · simp only [hc, ↓reduceIte, derivVec_apply]; ring
    · simp [hc]
  rw [h1, ← sum_conv_index_eq
    (fun x y ↦ if h x.val + h y.val = finToZMod r then (x.val + y.val) * (A x * B y) else 0)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hashBucketWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with h1 h2 h3 <;> simp_all

/-- Moment identity $Z_r = \sum_z z^2 W^{(r)}_z$ (`main.tex:735`). -/
theorem hashZ_eq_sum_bucketWeight {n m : ℕ} [NeZero m] (h : ℕ → ZMod m)
    (A B : Fin n → ℕ) (r : Fin m) :
    hashZ h A B r = ∑ z : Fin (2 * n - 1), z.val ^ 2 * hashBucketWeight h A B r z := by
  rw [hashZ, cyclicConvNat_hashVec, cyclicConvNat_hashVec, cyclicConvNat_hashVec,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h1 : ∑ x : Fin n,
      (((∑ y : Fin n, if h x.val + h y.val = finToZMod r then deriv2Vec A x * B y else 0) +
        2 * (∑ y : Fin n, if h x.val + h y.val =
          finToZMod r then derivVec A x * derivVec B y else 0)) +
       (∑ y : Fin n, if h x.val + h y.val = finToZMod r then A x * deriv2Vec B y else 0)) =
      ∑ x : Fin n, ∑ y : Fin n,
        if h x.val + h y.val = finToZMod r then (x.val + y.val) ^ 2 * (A x * B y) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hc : h x.val + h y.val = finToZMod r
    · simp only [hc, ↓reduceIte, derivVec_apply, deriv2Vec_apply]; ring
    · simp [hc]
  rw [h1, ← sum_conv_index_eq
    (fun x y ↦ if h x.val + h y.val = finToZMod r then (x.val + y.val) ^ 2 * (A x * B y) else 0)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hashBucketWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with h1 h2 h3 <;> simp_all

/-! ### Sparse record operations in `TimeM ℕ` -/

private theorem sparseEval_map_linear {n : ℕ} (L : SparseVec) (hL : ∀ p ∈ L, p.1 < n)
    (f c : ℕ → ℕ) (q : ℕ) :
    sparseEval (L.map fun p ↦ (f p.1, c p.1 * p.2)) q =
      ∑ x : Fin n, if f x.val = q then c x.val * sparseEval L x.val else 0 := by
  induction L with
  | nil => simp [sparseEval_nil]
  | cons p rest ih =>
    have hp : p.1 < n := hL p List.mem_cons_self
    have hrest : ∀ r ∈ rest, r.1 < n := fun r hr ↦ hL r (List.mem_cons_of_mem _ hr)
    rw [List.map_cons, sparseEval_cons, ih hrest]
    have hsplit : ∀ x : Fin n,
        (if f x.val = q then c x.val * sparseEval (p :: rest) x.val else 0) =
          (if f x.val = q then (if p.1 = x.val then c x.val * p.2 else 0) else 0) +
          (if f x.val = q then c x.val * sparseEval rest x.val else 0) := by
      intro x
      rw [sparseEval_cons, mul_add]
      split_ifs <;> simp_all
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    symm
    rw [Finset.sum_eq_single ⟨p.1, hp⟩]
    · simp
    · intro x _ hne
      have : p.1 ≠ x.val := fun heq ↦ hne (Fin.ext heq.symm)
      simp [this]
    · intro habs; exact absurd (Finset.mem_univ _) habs

private def hashSparseMapAux (N m : ℕ) (s : Fin (bfnMod N m)) (pow : ℕ) [NeZero m] :
    SparseVec → TimeM ℕ (List (ℕ × ℕ))
  | [] => pure []
  | (x, v) :: rest => do
    let h ← bfnHashM N m s x
    TimeM.tick 2
    let tail ← hashSparseMapAux N m s pow rest
    pure (((zmodToFin h).val, x ^ pow * v) :: tail)

private theorem hashSparseMapAux_ret (N m : ℕ) (s : Fin (bfnMod N m)) (pow : ℕ) [NeZero m]
    (L : SparseVec) :
    (hashSparseMapAux N m s pow L).ret =
      L.map fun p ↦ ((zmodToFin (bfnHash N m s p.1)).val, p.1 ^ pow * p.2) := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, v⟩
    unfold hashSparseMapAux
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.map_cons, ih, bfnHashM_ret]

private theorem hashSparseMapAux_time (N m : ℕ) (s : Fin (bfnMod N m)) (pow : ℕ) [NeZero m]
    (L : SparseVec) :
    (hashSparseMapAux N m s pow L).time = 6 * L.length := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, v⟩
    unfold hashSparseMapAux
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons, ih,
      bfnHashM_time]
    omega

/-- Construct the sparse representation of `h(∂^pow V)` via `bfnHashM` and `coalesceSortedM`. -/
def hashSparseM (N m : ℕ) (s : Fin (bfnMod N m)) (pow : ℕ) [NeZero m] (V_sp : SparseVec) :
    TimeM ℕ SparseVec := do
  let mapped ← hashSparseMapAux N m s pow V_sp
  coalesceSortedM mapped

/-- `hashSparseM` faithfully represents `hashVec (bfnHash N m s)` of the `pow`-th derivative. -/
theorem hashSparseM_represents {n N m : ℕ} {s : Fin (bfnMod N m)} {pow : ℕ} [NeZero m]
    {V_sp : SparseVec} {V : Fin n → ℕ} (hV : Represents V_sp V) :
    Represents (hashSparseM N m s pow V_sp).ret
      (hashVec (bfnHash N m s) (fun x : Fin n ↦ x.val ^ pow * V x)) := by
  unfold hashSparseM
  simp only [TimeM.ret_bind, hashSparseMapAux_ret]
  apply coalesceSortedM_represents
  · intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact (zmodToFin _).isLt
  · intro r
    rw [sparseEval_map_linear (f := fun k ↦ (zmodToFin (bfnHash N m s k)).val)
      (c := fun k ↦ k ^ pow) V_sp (fun p hp ↦ (hV.valid.bounds hp).1), hashVec_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hiff : (zmodToFin (bfnHash N m s x.val)).val = r.val ↔
        bfnHash N m s x.val = finToZMod r := by
      constructor
      · intro hval
        have hfin : zmodToFin (bfnHash N m s x.val) = r := Fin.ext hval
        rw [← hfin, finToZMod_zmodToFin]
      · intro heq
        rw [heq, zmodToFin_finToZMod]
    rw [hV.eval x]
    by_cases hc : bfnHash N m s x.val = finToZMod r
    · simp [hc]
    · have hc' : (zmodToFin (bfnHash N m s x.val)).val ≠ r.val := fun h' ↦ hc (hiff.mp h')
      simp [hc, hc']

/-- Length bound for `hashSparseM`: at most `V_sp.length`. -/
theorem hashSparseM_length_le (N m : ℕ) (s : Fin (bfnMod N m)) (pow : ℕ) [NeZero m]
    (V_sp : SparseVec) :
    (hashSparseM N m s pow V_sp).ret.length ≤ V_sp.length := by
  unfold hashSparseM
  simp only [TimeM.ret_bind, hashSparseMapAux_ret]
  exact (coalesceSortedM_length_le _).trans (by simp)

/-- Time bound for `hashSparseM`. -/
theorem hashSparseM_time_le (N m : ℕ) (s : Fin (bfnMod N m)) (pow : ℕ) [NeZero m]
    (V_sp : SparseVec) :
    (hashSparseM N m s pow V_sp).time ≤
      V_sp.length * Nat.clog 2 V_sp.length + 8 * V_sp.length + 1 := by
  unfold hashSparseM
  simp only [TimeM.time_bind, hashSparseMapAux_time, hashSparseMapAux_ret]
  have hc := coalesceSortedM_time_le
    (V_sp.map fun p ↦ ((zmodToFin (bfnHash N m s p.1)).val, p.1 ^ pow * p.2))
  simp only [List.length_map] at hc
  omega

/-- Fold an ordinary length-`(2m - 1)` sparse convolution modulo `m` into a cyclic length-`m`
sparse vector (`main.tex:763-770`). -/
def foldModM (m : ℕ) (F_sp : SparseVec) : TimeM ℕ SparseVec := do
  TimeM.tick F_sp.length
  coalesceSortedM (F_sp.map fun p ↦ (p.1 % m, p.2))

/-- `foldModM` produces a strictly increasing key list. -/
theorem foldModM_pairwise_lt (m : ℕ) (F_sp : SparseVec) :
    ((foldModM m F_sp).ret.map Prod.fst).Pairwise (· < ·) := by
  unfold foldModM
  simp only [TimeM.ret_bind]
  exact coalesceSortedM_pairwise_lt _

/-- `foldModM` never increases the record count. -/
theorem foldModM_length_le (m : ℕ) (F_sp : SparseVec) :
    (foldModM m F_sp).ret.length ≤ F_sp.length := by
  unfold foldModM
  simp only [TimeM.ret_bind]
  exact (coalesceSortedM_length_le _).trans (by simp)

/-- Time bound for `foldModM`. -/
theorem foldModM_time_le (m : ℕ) (F_sp : SparseVec) :
    (foldModM m F_sp).time ≤ F_sp.length * Nat.clog 2 F_sp.length + 3 * F_sp.length + 1 := by
  unfold foldModM
  simp only [TimeM.time_bind, TimeM.time_tick]
  have hc := coalesceSortedM_time_le (F_sp.map fun p ↦ (p.1 % m, p.2))
  simp only [List.length_map] at hc
  omega

/-- If `F_sp` represents `conv P Q` on `Fin (2 * m - 1)`, then `foldModM m F_sp` represents
`cyclicConvNat P Q` on `Fin m`. -/
theorem foldModM_represents {m : ℕ} [NeZero m] {F_sp : SparseVec} {P Q : Fin m → ℕ}
    (hF : Represents F_sp (conv P Q)) :
    Represents (foldModM m F_sp).ret (cyclicConvNat P Q) := by
  have hm : 0 < m := NeZero.pos m
  unfold foldModM
  simp only [TimeM.ret_bind]
  apply coalesceSortedM_represents
  · intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact Nat.mod_lt _ hm
  · intro r
    have hmap : (F_sp.map fun p ↦ (p.1 % m, p.2)) =
        (F_sp.map fun p ↦ (p.1 % m, 1 * p.2)) := by
      refine List.map_congr_left fun p _ ↦ by simp
    rw [hmap, sparseEval_map_linear (f := fun k ↦ k % m) (c := fun _ ↦ 1) F_sp
      (fun p hp ↦ (hF.valid.bounds hp).1)]
    simp only [one_mul]
    rw [cyclicConvNat_eq_fold_conv]
    have hvals : ∀ q : Fin (2 * m - 1),
        (if q.val % m = r.val then sparseEval F_sp q.val else 0) =
          if q.val = r.val ∨ q.val = r.val + m then conv P Q q else 0 := by
      intro q
      rw [hF.eval q]
      have hiff : q.val % m = r.val ↔ q.val = r.val ∨ q.val = r.val + m := by
        constructor
        · intro hmod
          by_cases hlt : q.val < m
          · left; rw [← hmod, Nat.mod_eq_of_lt hlt]
          · right
            have hlt2 : q.val - m < m := by omega
            have hmod' : q.val % m = q.val - m := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
            omega
        · rintro (heq | heq)
          · rw [heq, Nat.mod_eq_of_lt r.isLt]
          · rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      by_cases hc : q.val % m = r.val
      · have hc' := hiff.mp hc; simp [hc, hc']
      · have hc' : ¬ (q.val = r.val ∨ q.val = r.val + m) := fun h' ↦ hc (hiff.mpr h')
        simp [hc, hc']
    simp_rw [hvals]
    let q₀ : Fin (2 * m - 1) := ⟨r.val, by omega⟩
    by_cases hrm : r.val + m < 2 * m - 1
    · simp only [hrm, ↓reduceDIte]
      let q₁ : Fin (2 * m - 1) := ⟨r.val + m, hrm⟩
      have hne01 : q₀ ≠ q₁ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [q₀, q₁] at this; omega
      rw [Finset.sum_eq_add q₀ q₁ hne01]
      · simp [q₀, q₁]
      · intro q _ hq
        have h1 : q.val ≠ r.val := fun h ↦ hq.1 (Fin.ext h)
        have h2 : q.val ≠ r.val + m := fun h ↦ hq.2 (Fin.ext h)
        simp [h1, h2]
      · intro habs; exact absurd (Finset.mem_univ q₀) habs
      · intro habs; exact absurd (Finset.mem_univ q₁) habs
    · simp only [hrm, ↓reduceDIte, add_zero]
      rw [Finset.sum_eq_single q₀]
      · simp [q₀]
      · intro q _ hq0
        have h1 : q.val ≠ r.val := fun h ↦ hq0 (Fin.ext h)
        have h2 : q.val ≠ r.val + m := by omega
        simp [h1, h2]
      · intro habs; exact absurd (Finset.mem_univ q₀) habs

/-- Sparse sum of two sparse vectors via `coalesceSortedM`. -/
def combine2M (L₁ L₂ : SparseVec) : TimeM ℕ SparseVec := do
  TimeM.tick (L₁.length + L₂.length)
  coalesceSortedM (L₁ ++ L₂)

/-- Sparse linear combination `L₁ + 2 * L₂ + L₃` via `coalesceSortedM`. -/
def combine3M (L₁ L₂ L₃ : SparseVec) : TimeM ℕ SparseVec := do
  TimeM.tick (L₁.length + L₂.length + L₃.length)
  coalesceSortedM (L₁ ++ (L₂.map fun p ↦ (p.1, 2 * p.2)) ++ L₃)

/-- `combine2M` represents the pointwise sum `V₁ + V₂` with strictly sorted keys. -/
theorem combine2M_spec {m : ℕ} {L₁ L₂ : SparseVec} {V₁ V₂ : Fin m → ℕ}
    (h₁ : Represents L₁ V₁) (h₂ : Represents L₂ V₂) :
    Represents (combine2M L₁ L₂).ret (fun r ↦ V₁ r + V₂ r) ∧
      ((combine2M L₁ L₂).ret.map Prod.fst).Pairwise (· < ·) := by
  unfold combine2M
  simp only [TimeM.ret_bind]
  refine ⟨coalesceSortedM_represents (fun p hp ↦ ?_) (fun r ↦ ?_), coalesceSortedM_pairwise_lt _⟩
  · rcases List.mem_append.mp hp with h | h
    · exact (h₁.valid.bounds h).1
    · exact (h₂.valid.bounds h).1
  · rw [sparseEval_append, h₁.eval r, h₂.eval r]

/-- `combine3M` represents `V₁ + 2 * V₂ + V₃` with strictly sorted keys. -/
theorem combine3M_spec {m : ℕ} {L₁ L₂ L₃ : SparseVec} {V₁ V₂ V₃ : Fin m → ℕ}
    (h₁ : Represents L₁ V₁) (h₂ : Represents L₂ V₂) (h₃ : Represents L₃ V₃) :
    Represents (combine3M L₁ L₂ L₃).ret (fun r ↦ V₁ r + 2 * V₂ r + V₃ r) ∧
      ((combine3M L₁ L₂ L₃).ret.map Prod.fst).Pairwise (· < ·) := by
  unfold combine3M
  simp only [TimeM.ret_bind]
  refine ⟨coalesceSortedM_represents (fun p hp ↦ ?_) (fun r ↦ ?_), coalesceSortedM_pairwise_lt _⟩
  · rcases List.mem_append.mp hp with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact (h₁.valid.bounds h1).1
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
        exact (h₂.valid.bounds hq).1
    · exact (h₃.valid.bounds h3).1
  · rw [sparseEval_append, sparseEval_append, h₁.eval r, h₃.eval r]
    have h2eval : sparseEval (L₂.map fun p ↦ (p.1, 2 * p.2)) r.val = 2 * V₂ r := by
      rw [sparseEval_map_linear (f := fun k ↦ k) (c := fun _ ↦ 2) L₂
        (fun p hp ↦ (h₂.valid.bounds hp).1)]
      rw [Finset.sum_eq_single r]
      · simp [h₂.eval r]
      · intro x _ hne
        have : x.val ≠ r.val := fun h ↦ hne (Fin.ext h)
        simp [this]
      · intro habs; exact absurd (Finset.mem_univ r) habs
    rw [h2eval]

/-- Linear-time two-pointer lookup of `ys` values at every key of `xs` (assuming strictly
increasing keys in both lists). -/
def zipSortedAux {α : Type} : List (ℕ × α) → SparseVec → TimeM ℕ (List (ℕ × α × ℕ))
  | [], _ => pure []
  | (k, a) :: xs, [] => do
    TimeM.tick 1
    let rest ← zipSortedAux xs []
    pure ((k, a, 0) :: rest)
  | (k, a) :: xs, (k', v) :: ys =>
    if k < k' then do
      TimeM.tick 1
      let rest ← zipSortedAux xs ((k', v) :: ys)
      pure ((k, a, 0) :: rest)
    else if k' < k then do
      TimeM.tick 1
      zipSortedAux ((k, a) :: xs) ys
    else do
      TimeM.tick 1
      let rest ← zipSortedAux xs ys
      pure ((k, a, v) :: rest)
termination_by xs ys => xs.length + ys.length

/-- Time bound of `zipSortedAux`: at most `xs.length + ys.length` operations. -/
theorem zipSortedAux_time_le {α : Type} (xs : List (ℕ × α)) (ys : SparseVec) :
    (zipSortedAux xs ys).time ≤ xs.length + ys.length := by
  fun_induction zipSortedAux xs ys with
  | case1 ys => simp [TimeM.time_pure]
  | case2 k a xs ih =>
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons,
      List.length_nil] at ih ⊢
    omega
  | case3 k a xs k' v ys hlt ih =>
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons] at ih ⊢
    omega
  | case4 k a xs k' v ys hnotlt hgt ih =>
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons] at ih ⊢
    omega
  | case5 k a xs k' v ys hnotlt hnotgt ih =>
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons] at ih ⊢
    omega

private theorem sparseEval_eq_zero_of_lt_all {ys : SparseVec} {k : ℕ}
    (hlt : ∀ q ∈ ys, k < q.1) : sparseEval ys k = 0 := by
  apply sparseEval_eq_zero_of_not_mem
  intro hmem
  obtain ⟨q, hq, hqk⟩ := List.mem_map.mp hmem
  have := hlt q hq
  omega

/-- Exact specification of `zipSortedAux` on strictly sorted key lists. -/
theorem zipSortedAux_ret {α : Type} (xs : List (ℕ × α)) (ys : SparseVec)
    (hxs : (xs.map Prod.fst).Pairwise (· < ·))
    (hys : (ys.map Prod.fst).Pairwise (· < ·)) :
    (zipSortedAux xs ys).ret = xs.map fun p ↦ (p.1, p.2, sparseEval ys p.1) := by
  fun_induction zipSortedAux xs ys with
  | case1 ys => simp [TimeM.ret_pure]
  | case2 k a xs ih =>
    rw [List.map_cons, List.pairwise_cons] at hxs
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.map_cons, sparseEval_nil]
    rw [ih hxs.2 hys]
    simp only [sparseEval_nil]
  | case3 k a xs k' v ys hlt ih =>
    rw [List.map_cons, List.pairwise_cons] at hxs hys
    have hzero : sparseEval ((k', v) :: ys) k = 0 := by
      apply sparseEval_eq_zero_of_lt_all
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hlt
      · exact lt_trans hlt (hys.1 q.1 (List.mem_map.mpr ⟨q, hq', rfl⟩))
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.map_cons, hzero]
    rw [ih hxs.2 (List.pairwise_cons.mpr hys)]
  | case4 k a xs k' v ys hnotlt hgt ih =>
    rw [List.map_cons, List.pairwise_cons] at hxs hys
    simp only [TimeM.ret_bind]
    rw [ih (List.pairwise_cons.mpr hxs) hys.2]
    refine List.map_congr_left fun p hp ↦ ?_
    have hpk : k' < p.1 := by
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hgt
      · exact lt_trans hgt (hxs.1 p.1 (List.mem_map.mpr ⟨p, hp', rfl⟩))
    have hne : k' ≠ p.1 := ne_of_lt hpk
    simp [sparseEval_cons, hne]
  | case5 k a xs k' v ys hnotlt hnotgt ih =>
    have heq : k = k' := by omega
    rw [List.map_cons, List.pairwise_cons] at hxs hys
    have hzero_ys : sparseEval ys k = 0 := by
      apply sparseEval_eq_zero_of_lt_all
      intro q hq
      have := hys.1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
      omega
    have heval_k : sparseEval ((k', v) :: ys) k = v := by
      rw [sparseEval_cons, heq]; simp [hzero_ys, ← heq]
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.map_cons, heval_k]
    rw [ih hxs.2 hys.2]
    congr 1
    refine List.map_congr_left fun p hp ↦ ?_
    have hpk : k' < p.1 := by
      have := hxs.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      omega
    have hne : k' ≠ p.1 := ne_of_lt hpk
    simp [sparseEval_cons, hne]

/-- Scan sorted sparse moment lists `X_sp, Y_sp, Z_sp` in linear time, apply the scalar
singleton variance test (`main.tex:774-782`), and aggregate recovered `(z, X_r)` entries via
`coalesceSortedM`. -/
def varianceScanM (n : ℕ) (X_sp Y_sp Z_sp : SparseVec) : TimeM ℕ SparseVec := do
  let xy ← zipSortedAux X_sp Y_sp
  let xyz ← zipSortedAux xy Z_sp
  TimeM.tick (2 * xyz.length)
  let emitted : List (ℕ × ℕ) :=
    xyz.filterMap fun (_, (xVal, yVal), zVal) ↦
      if yVal * yVal = xVal * zVal ∧ yVal % xVal = 0 ∧ yVal / xVal < 2 * n - 1 then
        some (yVal / xVal, xVal)
      else none
  coalesceSortedM emitted

/-- Time bound for `varianceScanM`. -/
theorem varianceScanM_time_le (n : ℕ) (X_sp Y_sp Z_sp : SparseVec)
    (hX : (X_sp.map Prod.fst).Pairwise (· < ·))
    (hY : (Y_sp.map Prod.fst).Pairwise (· < ·))
    (hZ : (Z_sp.map Prod.fst).Pairwise (· < ·)) :
    (varianceScanM n X_sp Y_sp Z_sp).time ≤
      X_sp.length * Nat.clog 2 X_sp.length + 6 * X_sp.length + Y_sp.length + Z_sp.length + 1 := by
  unfold varianceScanM
  simp only [TimeM.time_bind, TimeM.time_tick]
  have h1 := zipSortedAux_time_le X_sp Y_sp
  have hxy_ret := zipSortedAux_ret X_sp Y_sp hX hY
  have hxy_len : (zipSortedAux X_sp Y_sp).ret.length = X_sp.length := by
    rw [hxy_ret, List.length_map]
  have hxy_pw : ((zipSortedAux X_sp Y_sp).ret.map Prod.fst).Pairwise (· < ·) := by
    rw [hxy_ret, List.map_map]; exact hX
  have h2 := zipSortedAux_time_le (zipSortedAux X_sp Y_sp).ret Z_sp
  have hxyz_ret := zipSortedAux_ret (zipSortedAux X_sp Y_sp).ret Z_sp hxy_pw hZ
  have hxyz_len : (zipSortedAux (zipSortedAux X_sp Y_sp).ret Z_sp).ret.length = X_sp.length := by
    rw [hxyz_ret, List.length_map, hxy_len]
  set emitted := (zipSortedAux (zipSortedAux X_sp Y_sp).ret Z_sp).ret.filterMap
    fun (_, (xVal, yVal), zVal) ↦
      if yVal * yVal = xVal * zVal ∧ yVal % xVal = 0 ∧ yVal / xVal < 2 * n - 1 then
        some (yVal / xVal, xVal)
      else none
  have hem_len : emitted.length ≤ X_sp.length := by
    calc emitted.length ≤ (zipSortedAux (zipSortedAux X_sp Y_sp).ret Z_sp).ret.length :=
          List.length_filterMap_le _ _
      _ = X_sp.length := hxyz_len
  have h3 := coalesceSortedM_time_le emitted
  have hclog : emitted.length * Nat.clog 2 emitted.length ≤
      X_sp.length * Nat.clog 2 X_sp.length :=
    Nat.mul_le_mul hem_len (Nat.clog_mono_right 2 hem_len)
  omega

/-- Output of `varianceScanM` is always `ValidSparse (2 * n - 1)`. -/
theorem varianceScanM_valid (n : ℕ) (X_sp Y_sp Z_sp : SparseVec) :
    ValidSparse (2 * n - 1) (varianceScanM n X_sp Y_sp Z_sp).ret := by
  unfold varianceScanM
  simp only [TimeM.ret_bind]
  refine (validSparse_iff _ _).mpr ⟨fun p hp ↦ ?_, coalesceSortedM_nodup _⟩
  obtain ⟨q, hq, hqk⟩ := coalesceSortedM_key_mem _ p hp
  have hpos := coalesceSortedM_pos _ p hp
  simp only [List.mem_filterMap] at hq
  obtain ⟨⟨r, ⟨xVal, yVal⟩, zVal⟩, _, hsome⟩ := hq
  split_ifs at hsome with hc
  simp only [Option.some.injEq] at hsome
  rw [← hqk, ← hsome]
  exact ⟨hc.2.2, hpos⟩

private theorem sparseEval_filterMap_of_nodup {m : ℕ} (X_sp : SparseVec)
    (hX_lt : ∀ p ∈ X_sp, p.1 < m) (hX_nd : (X_sp.map Prod.fst).Nodup)
    (f : ℕ → ℕ → Option (ℕ × ℕ)) (z : ℕ) :
    sparseEval (X_sp.filterMap fun p ↦ f p.1 p.2) z =
      ∑ r : Fin m, match (if r.val ∈ X_sp.map Prod.fst then
          f r.val (sparseEval X_sp r.val) else none) with
        | some (k, w) => if k = z then w else 0
        | none => 0 := by
  induction X_sp with
  | nil => simp [sparseEval_nil]
  | cons p rest ih =>
    rcases p with ⟨r₀, v₀⟩
    have hr₀ : r₀ < m := hX_lt (r₀, v₀) List.mem_cons_self
    have hrest_lt : ∀ q ∈ rest, q.1 < m := fun q hq ↦ hX_lt q (List.mem_cons_of_mem _ hq)
    have hX_nd_orig := hX_nd
    rw [List.map_cons, List.nodup_cons] at hX_nd
    rw [List.filterMap_cons]
    have hsplit_sum :
        (∑ r : Fin m, match (if r.val ∈ ((r₀, v₀) :: rest).map Prod.fst then
            f r.val (sparseEval ((r₀, v₀) :: rest) r.val) else none) with
          | some (k, w) => if k = z then w else 0
          | none => 0) =
        (match f r₀ v₀ with | some (k, w) => if k = z then w else 0 | none => 0) +
        (∑ r : Fin m, match (if r.val ∈ rest.map Prod.fst then
            f r.val (sparseEval rest r.val) else none) with
          | some (k, w) => if k = z then w else 0
          | none => 0) := by
      let r₀fin : Fin m := ⟨r₀, hr₀⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀fin)]
      have hterm0 :
          (match (if r₀fin.val ∈ ((r₀, v₀) :: rest).map Prod.fst then
              f r₀fin.val (sparseEval ((r₀, v₀) :: rest) r₀fin.val) else none) with
            | some (k, w) => if k = z then w else 0
            | none => 0) =
          (match f r₀ v₀ with | some (k, w) => if k = z then w else 0 | none => 0) := by
        have hex : r₀ ∈ ((r₀, v₀) :: rest).map Prod.fst := by simp
        have heval : sparseEval ((r₀, v₀) :: rest) r₀ = v₀ :=
          sparseEval_of_mem_nodup hX_nd_orig List.mem_cons_self
        dsimp only [r₀fin]
        simp only [hex, ↓reduceIte, heval]
      rw [hterm0]
      congr 1
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀fin)]
      have hzero_r0 :
          (match (if r₀fin.val ∈ rest.map Prod.fst then
              f r₀fin.val (sparseEval rest r₀fin.val) else none) with
            | some (k, w) => if k = z then w else 0
            | none => 0) = 0 := by
        dsimp only [r₀fin]
        simp [hX_nd.1]
      rw [hzero_r0, zero_add]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hne : r.val ≠ r₀ := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
      have heval_eq : sparseEval ((r₀, v₀) :: rest) r.val = sparseEval rest r.val := by
        rw [sparseEval_cons]; simp [hne.symm]
      by_cases hex : r.val ∈ rest.map Prod.fst
      · simp [hex, heval_eq]
      · simp [hex, hne]
    rw [hsplit_sum, ← ih hrest_lt hX_nd.2]
    cases hf : f r₀ v₀ with
    | none => simp
    | some kw =>
      rcases kw with ⟨k, w⟩
      simp [sparseEval_cons]

/-- Coordinatewise soundness of `varianceScanM`: every coordinate of the returned sparse vector is
at most `conv A B z` (`main.tex:801-806`). -/
theorem varianceScanM_eval_le {n m : ℕ} [NeZero m] {h : ℕ → ZMod m} {A B : Fin n → ℕ}
    {X_sp Y_sp Z_sp : SparseVec}
    (hX : Represents X_sp (hashX h A B))
    (hY : Represents Y_sp (hashY h A B))
    (hZ : Represents Z_sp (hashZ h A B))
    (hX_pw : (X_sp.map Prod.fst).Pairwise (· < ·))
    (hY_pw : (Y_sp.map Prod.fst).Pairwise (· < ·))
    (hZ_pw : (Z_sp.map Prod.fst).Pairwise (· < ·))
    (z : Fin (2 * n - 1)) :
    sparseEval (varianceScanM n X_sp Y_sp Z_sp).ret z.val ≤ conv A B z := by
  unfold varianceScanM
  simp only [TimeM.ret_bind, coalesceSortedM_sparseEval]
  have hxy_ret := zipSortedAux_ret X_sp Y_sp hX_pw hY_pw
  have hxy_pw : ((zipSortedAux X_sp Y_sp).ret.map Prod.fst).Pairwise (· < ·) := by
    rw [hxy_ret, List.map_map]; exact hX_pw
  have hxyz_ret := zipSortedAux_ret (zipSortedAux X_sp Y_sp).ret Z_sp hxy_pw hZ_pw
  rw [hxyz_ret, hxy_ret, List.map_map, List.filterMap_map]
  set f : ℕ → ℕ → Option (ℕ × ℕ) := fun r xVal ↦
    let yVal := sparseEval Y_sp r
    let zVal := sparseEval Z_sp r
    if yVal * yVal = xVal * zVal ∧ yVal % xVal = 0 ∧ yVal / xVal < 2 * n - 1 then
      some (yVal / xVal, xVal)
    else none
  have hfm : (List.filterMap ((fun x : ℕ × (ℕ × ℕ) × ℕ ↦
      if x.2.1.2 * x.2.1.2 = x.2.1.1 * x.2.2 ∧ x.2.1.2 % x.2.1.1 = 0 ∧
        x.2.1.2 / x.2.1.1 < 2 * n - 1 then some (x.2.1.2 / x.2.1.1, x.2.1.1) else none) ∘
      ((fun p : ℕ × ℕ × ℕ ↦ (p.1, p.2, sparseEval Z_sp p.1)) ∘
        fun p : ℕ × ℕ ↦ (p.1, p.2, sparseEval Y_sp p.1))) X_sp) =
      X_sp.filterMap fun p ↦ f p.1 p.2 := by
    refine List.filterMap_congr fun p _ ↦ rfl
  rw [hfm, sparseEval_filterMap_of_nodup X_sp (fun p hp ↦ (hX.valid.bounds hp).1) hX.valid.nodup
    f z.val]
  rw [← sum_hashBucketWeight_eq_conv h A B z]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  by_cases hex : r.val ∈ X_sp.map Prod.fst
  · simp only [hex, ↓reduceIte, f]
    obtain ⟨⟨k, v⟩, hv, hk⟩ := List.mem_map.mp hex
    dsimp only at hk; subst hk
    have hpos : 0 < v := (hX.valid.bounds hv).2
    have hx_eq : sparseEval X_sp r.val = hashX h A B r := hX.eval r
    have hy_eq : sparseEval Y_sp r.val = hashY h A B r := hY.eval r
    have hz_eq : sparseEval Z_sp r.val = hashZ h A B r := hZ.eval r
    have hX_pos : 0 < hashX h A B r := by
      rw [← hx_eq, sparseEval_of_mem_nodup hX.valid.nodup hv]; exact hpos
    rw [hx_eq, hy_eq, hz_eq]
    split_ifs with hc
    · dsimp only
      split_ifs with hkz
      · set W := hashBucketWeight h A B r
        have hX_sum := hashX_eq_sum_bucketWeight h A B r
        have hY_sum := hashY_eq_sum_bucketWeight h A B r
        have hZ_sum := hashZ_eq_sum_bucketWeight h A B r
        have hsing : (supp W).card = 1 := by
          rw [singleton_test_scalar W]
          refine ⟨?_, ?_⟩
          · rw [← hX_sum]; omega
          · rw [← hX_sum, ← hY_sum, ← hZ_sum]; linarith [hc.1]
        obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hsing
        have hrec := singleton_test_scalar_recovery hz₀
        rw [← hX_sum, ← hY_sum] at hrec
        have hz_eq_z0 : z₀ = z := Fin.ext (by rw [← hrec.2.2.2.1, hkz])
        rw [← hz_eq_z0, ← hrec.1]
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  · simp [hex]

/-- A hash function `h` with offset set `Φ` is *good* for `A, B` (`main.tex:818-821`) when
`h(z) + φ ≠ h(z') + φ'` for all distinct `z, z' ∈ supp (conv A B)` and `φ, φ' ∈ Φ`. -/
def IsGoodBfnHash {n m : ℕ} (A B : Fin n → ℕ) (h : ℕ → ZMod m) (Φ : Finset (ZMod m)) : Prop :=
  ∀ z₁ ∈ supp (conv A B), ∀ z₂ ∈ supp (conv A B), z₁ ≠ z₂ →
    ∀ φ₁ ∈ Φ, ∀ φ₂ ∈ Φ, h z₁.val + φ₁ ≠ h z₂.val + φ₂

/-- When `h` is almost-additive with offset set `Φ` and `IsGoodBfnHash A B h Φ` holds,
`varianceScanM` recovers `conv A B` completely (`main.tex:832-835`). -/
theorem varianceScanM_represents_of_good {n m : ℕ} [NeZero m] {h : ℕ → ZMod m}
    {Φ : Finset (ZMod m)} {A B : Fin n → ℕ} {X_sp Y_sp Z_sp : SparseVec}
    (hadd : ∀ x y : ℕ, x < n → y < n → ∃ φ ∈ Φ, h x + h y = h (x + y) + φ)
    (hgood : IsGoodBfnHash A B h Φ)
    (hX : Represents X_sp (hashX h A B))
    (hY : Represents Y_sp (hashY h A B))
    (hZ : Represents Z_sp (hashZ h A B))
    (hX_pw : (X_sp.map Prod.fst).Pairwise (· < ·))
    (hY_pw : (Y_sp.map Prod.fst).Pairwise (· < ·))
    (hZ_pw : (Z_sp.map Prod.fst).Pairwise (· < ·)) :
    Represents (varianceScanM n X_sp Y_sp Z_sp).ret (conv A B) := by
  refine (represents_iff _ _).mpr ⟨varianceScanM_valid n X_sp Y_sp Z_sp, fun z ↦ ?_⟩
  unfold varianceScanM
  simp only [TimeM.ret_bind, coalesceSortedM_sparseEval]
  have hxy_ret := zipSortedAux_ret X_sp Y_sp hX_pw hY_pw
  have hxy_pw : ((zipSortedAux X_sp Y_sp).ret.map Prod.fst).Pairwise (· < ·) := by
    rw [hxy_ret, List.map_map]; exact hX_pw
  have hxyz_ret := zipSortedAux_ret (zipSortedAux X_sp Y_sp).ret Z_sp hxy_pw hZ_pw
  rw [hxyz_ret, hxy_ret, List.map_map, List.filterMap_map]
  set f : ℕ → ℕ → Option (ℕ × ℕ) := fun r xVal ↦
    let yVal := sparseEval Y_sp r
    let zVal := sparseEval Z_sp r
    if yVal * yVal = xVal * zVal ∧ yVal % xVal = 0 ∧ yVal / xVal < 2 * n - 1 then
      some (yVal / xVal, xVal)
    else none
  have hfm : (List.filterMap ((fun x : ℕ × (ℕ × ℕ) × ℕ ↦
      if x.2.1.2 * x.2.1.2 = x.2.1.1 * x.2.2 ∧ x.2.1.2 % x.2.1.1 = 0 ∧
        x.2.1.2 / x.2.1.1 < 2 * n - 1 then some (x.2.1.2 / x.2.1.1, x.2.1.1) else none) ∘
      ((fun p : ℕ × ℕ × ℕ ↦ (p.1, p.2, sparseEval Z_sp p.1)) ∘
        fun p : ℕ × ℕ ↦ (p.1, p.2, sparseEval Y_sp p.1))) X_sp) =
      X_sp.filterMap fun p ↦ f p.1 p.2 := by
    refine List.filterMap_congr fun p _ ↦ rfl
  rw [hfm, sparseEval_filterMap_of_nodup X_sp (fun p hp ↦ (hX.valid.bounds hp).1) hX.valid.nodup
    f z.val]
  rw [← sum_hashBucketWeight_eq_conv h A B z]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  set W := hashBucketWeight h A B r
  have hX_sum := hashX_eq_sum_bucketWeight h A B r
  have hY_sum := hashY_eq_sum_bucketWeight h A B r
  have hZ_sum := hashZ_eq_sum_bucketWeight h A B r
  -- Under IsGoodBfnHash, supp W has at most 1 element
  have hcard_le1 : ∀ z₁ ∈ supp W, ∀ z₂ ∈ supp W, z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂
    by_contra hne
    have hp1 : 0 < W z₁ := mem_supp_iff_pos.mp hz₁
    have hp2 : 0 < W z₂ := mem_supp_iff_pos.mp hz₂
    unfold W hashBucketWeight at hp1 hp2
    obtain ⟨x₁, -, h1⟩ := Finset.sum_pos_iff.mp hp1
    obtain ⟨y₁, -, h1'⟩ := Finset.sum_pos_iff.mp h1
    obtain ⟨x₂, -, h2⟩ := Finset.sum_pos_iff.mp hp2
    obtain ⟨y₂, -, h2'⟩ := Finset.sum_pos_iff.mp h2
    split_ifs at h1' with hc1
    · split_ifs at h2' with hc2
      · have hx1 : x₁ ∈ supp A := mem_supp_iff_pos.mpr (Nat.pos_of_mul_pos_right h1')
        have hy1 : y₁ ∈ supp B := mem_supp_iff_pos.mpr (Nat.pos_of_mul_pos_left h1')
        have hx2 : x₂ ∈ supp A := mem_supp_iff_pos.mpr (Nat.pos_of_mul_pos_right h2')
        have hy2 : y₂ ∈ supp B := mem_supp_iff_pos.mpr (Nat.pos_of_mul_pos_left h2')
        have hz1C : z₁ ∈ supp (conv A B) := mem_supp_conv_iff.mpr ⟨x₁, hx1, y₁, hy1, hc1.1⟩
        have hz2C : z₂ ∈ supp (conv A B) := mem_supp_conv_iff.mpr ⟨x₂, hx2, y₂, hy2, hc2.1⟩
        obtain ⟨φ₁, hφ₁, heq1⟩ := hadd x₁.val y₁.val x₁.isLt y₁.isLt
        obtain ⟨φ₂, hφ₂, heq2⟩ := hadd x₂.val y₂.val x₂.isLt y₂.isLt
        rw [hc1.1] at heq1
        rw [hc2.1] at heq2
        have hcol : h z₁.val + φ₁ = h z₂.val + φ₂ := by rw [← heq1, ← heq2, hc1.2, hc2.2]
        exact hgood z₁ hz1C z₂ hz2C hne φ₁ hφ₁ φ₂ hφ₂ hcol
      · omega
    · omega
  by_cases hex : r.val ∈ X_sp.map Prod.fst
  · simp only [hex, ↓reduceIte, f]
    obtain ⟨⟨k, v⟩, hv, hk⟩ := List.mem_map.mp hex
    dsimp only at hk; subst hk
    have hpos : 0 < v := (hX.valid.bounds hv).2
    have hx_eq : sparseEval X_sp r.val = hashX h A B r := hX.eval r
    have hy_eq : sparseEval Y_sp r.val = hashY h A B r := hY.eval r
    have hz_eq : sparseEval Z_sp r.val = hashZ h A B r := hZ.eval r
    have hX_pos : 0 < hashX h A B r := by
      rw [← hx_eq, sparseEval_of_mem_nodup hX.valid.nodup hv]; exact hpos
    rw [hx_eq, hy_eq, hz_eq]
    have hne_supp : (supp W).Nonempty := by
      rw [hX_sum] at hX_pos
      obtain ⟨z₀, -, hz₀⟩ := Finset.sum_pos_iff.mp hX_pos
      exact ⟨z₀, mem_supp_iff_pos.mpr hz₀⟩
    obtain ⟨z₀, hz₀_mem⟩ := hne_supp
    have huniq : supp W = {z₀} := by
      ext z'
      simp only [Finset.mem_singleton]
      exact ⟨fun hz' ↦ hcard_le1 z' hz' z₀ hz₀_mem, fun h' ↦ h' ▸ hz₀_mem⟩
    have hsing := (singleton_test_scalar W).mp (by rw [huniq]; simp)
    have hrec := singleton_test_scalar_recovery huniq
    rw [← hX_sum, ← hY_sum, ← hZ_sum] at hsing
    rw [← hX_sum, ← hY_sum] at hrec
    have hc : hashY h A B r * hashY h A B r = hashX h A B r * hashZ h A B r ∧
        hashY h A B r % hashX h A B r = 0 ∧ hashY h A B r / hashX h A B r < 2 * n - 1 := by
      refine ⟨by linarith [hsing.2], hrec.2.2.2.2, by rw [hrec.2.2.2.1]; exact z₀.isLt⟩
    simp only [hc, and_self, ↓reduceIte]
    rw [hrec.2.2.2.1]
    by_cases hzz0 : z₀.val = z.val
    · have : z₀ = z := Fin.ext hzz0
      simp [hzz0, ← this, hrec.1]
    · have hne : z ≠ z₀ := fun h' ↦ hzz0 (congrArg Fin.val h').symm
      have hz_zero : W z = 0 := by
        by_contra hnz
        have : z ∈ supp W := mem_supp_iff.mpr hnz
        rw [huniq, Finset.mem_singleton] at this
        exact hne this
      simp [hzz0, hz_zero]
  · simp only [hex, ↓reduceIte]
    have hx0 : hashX h A B r = 0 := by
      rw [← hX.eval r]
      exact sparseEval_eq_zero_of_not_mem hex
    rw [hX_sum] at hx0
    have hWz0 : W z = 0 := Finset.sum_eq_zero_iff.mp hx0 z (Finset.mem_univ z)
    exact hWz0.symm

/-! ### Good-hash probability bound (`main.tex:818-831`) -/

/-- When `m = 1600 * (a * b) ^ 2` with `a = |supp A| ≥ 1`, `b = |supp B| ≥ 1`, a uniform BFN hash
from `Fin (bfnMod (2 * n) m)` fails `IsGoodBfnHash` with probability at most `1 / 100`. -/
theorem bfnHash_bad_prob_le {n m : ℕ} [NeZero m] {A B : Fin n → ℕ}
    (hA : A ≠ 0) (hB : B ≠ 0)
    (hm : m = 1600 * ((supp A).card * (supp B).card) ^ 2) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin (bfnMod (2 * n) m))).toOuterMeasure
      {s | ¬ IsGoodBfnHash A B (bfnHash (2 * n) m s) (bfnPhi m)} ≤ (1 : ℝ≥0∞) / 100 := by
  set C := supp (conv A B)
  set Φ := bfnPhi m
  let badPair (z₁ z₂ : Fin (2 * n - 1)) (φ₁ φ₂ : ZMod m) : Set (Fin (bfnMod (2 * n) m)) :=
    {s | bfnHash (2 * n) m s z₁.val - bfnHash (2 * n) m s z₂.val = φ₂ - φ₁}
  have hsub : {s : Fin (bfnMod (2 * n) m) |
      ¬ IsGoodBfnHash A B (bfnHash (2 * n) m s) Φ} ⊆
      ⋃ z₁ ∈ C, ⋃ z₂ ∈ C.erase z₁, ⋃ φ₁ ∈ Φ, ⋃ φ₂ ∈ Φ, badPair z₁ z₂ φ₁ φ₂ := by
    intro s hs
    unfold IsGoodBfnHash at hs
    push Not at hs
    obtain ⟨z₁, hz₁, z₂, hz₂, hne12, φ₁, hφ₁, φ₂, hφ₂, heq⟩ := hs
    refine Set.mem_iUnion₂.mpr ⟨z₁, hz₁, Set.mem_iUnion₂.mpr ⟨z₂, Finset.mem_erase.mpr ⟨hne12.symm,
      hz₂⟩,
      Set.mem_iUnion₂.mpr ⟨φ₁, hφ₁, Set.mem_iUnion₂.mpr ⟨φ₂, hφ₂, ?_⟩⟩⟩⟩
    change bfnHash (2 * n) m s z₁.val - bfnHash (2 * n) m s z₂.val = φ₂ - φ₁
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using heq)
  set μ := Cslib.Probability.PMF.uniformOfFintype (Fin (bfnMod (2 * n) m))
  have hbound : μ.toOuterMeasure
      {s | ¬ IsGoodBfnHash A B (bfnHash (2 * n) m s) Φ} ≤
      ∑ z₁ ∈ C, ∑ z₂ ∈ C.erase z₁, ∑ φ₁ ∈ Φ, ∑ φ₂ ∈ Φ, (4 : ℝ≥0∞) / (m : ℝ≥0∞) := by
    calc μ.toOuterMeasure {s | ¬ IsGoodBfnHash A B (bfnHash (2 * n) m s) Φ}
        ≤ μ.toOuterMeasure (⋃ z₁ ∈ C, ⋃ z₂ ∈ C.erase z₁, ⋃ φ₁ ∈ Φ, ⋃ φ₂ ∈ Φ,
            badPair z₁ z₂ φ₁ φ₂) := μ.toOuterMeasure.mono hsub
      _ ≤ ∑ z₁ ∈ C, μ.toOuterMeasure (⋃ z₂ ∈ C.erase z₁, ⋃ φ₁ ∈ Φ, ⋃ φ₂ ∈ Φ,
            badPair z₁ z₂ φ₁ φ₂) := MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ z₁ ∈ C, ∑ z₂ ∈ C.erase z₁, μ.toOuterMeasure (⋃ φ₁ ∈ Φ, ⋃ φ₂ ∈ Φ,
            badPair z₁ z₂ φ₁ φ₂) :=
          Finset.sum_le_sum fun _ _ ↦ MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ z₁ ∈ C, ∑ z₂ ∈ C.erase z₁, ∑ φ₁ ∈ Φ, μ.toOuterMeasure (⋃ φ₂ ∈ Φ,
            badPair z₁ z₂ φ₁ φ₂) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
            MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ z₁ ∈ C, ∑ z₂ ∈ C.erase z₁, ∑ φ₁ ∈ Φ, ∑ φ₂ ∈ Φ,
            μ.toOuterMeasure (badPair z₁ z₂ φ₁ φ₂) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
            MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ z₁ ∈ C, ∑ z₂ ∈ C.erase z₁, ∑ φ₁ ∈ Φ, ∑ φ₂ ∈ Φ, (4 : ℝ≥0∞) / (m : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun z₁ _ ↦ Finset.sum_le_sum fun z₂ hz₂ ↦
            Finset.sum_le_sum fun φ₁ _ ↦ Finset.sum_le_sum fun φ₂ _ ↦ ?_
          have hne_val : z₁.val ≠ z₂.val := fun h ↦
            (Finset.mem_erase.mp hz₂).1 (Fin.ext h.symm)
          exact bfnHash_diff_prob_le (by omega : z₁.val < 2 * n) (by omega : z₂.val < 2 * n)
            hne_val (φ₂ - φ₁)
  have hsum_le :
      (∑ z₁ ∈ C, ∑ z₂ ∈ C.erase z₁, ∑ φ₁ ∈ Φ, ∑ φ₂ ∈ Φ, (4 : ℝ≥0∞) / (m : ℝ≥0∞)) ≤
        (1 : ℝ≥0∞) / 100 := by
    have hΦ : Φ.card ≤ 2 := card_bfnPhi_le m
    have ht_le : C.card ≤ (supp A).card * (supp B).card := (input_support_bounds hA hB).2.1
    have hcard_mul : C.card * C.card * Φ.card * Φ.card * 4 * 100 ≤ m := by
      have h1 : C.card * C.card ≤ ((supp A).card * (supp B).card) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul ht_le ht_le
      have h2 : Φ.card * Φ.card ≤ 4 := by nlinarith
      calc C.card * C.card * Φ.card * Φ.card * 4 * 100
          = (C.card * C.card) * (Φ.card * Φ.card) * 400 := by ring
        _ ≤ ((supp A).card * (supp B).card) ^ 2 * 4 * 400 := by
            gcongr
        _ = 1600 * ((supp A).card * (supp B).card) ^ 2 := by ring
        _ = m := hm.symm
    have hsum_eval :
        (∑ z₁ ∈ C, ∑ _z₂ ∈ C.erase z₁, ∑ _φ₁ ∈ Φ, ∑ _φ₂ ∈ Φ, (4 : ℝ≥0∞) / (m : ℝ≥0∞)) ≤
          ((C.card * C.card * Φ.card * Φ.card * 4 : ℕ) : ℝ≥0∞) / (m : ℝ≥0∞) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc ∑ z₁ ∈ C, ((C.erase z₁).card : ℝ≥0∞) *
              ((Φ.card : ℝ≥0∞) * ((Φ.card : ℝ≥0∞) * ((4 : ℝ≥0∞) / (m : ℝ≥0∞))))
          ≤ ∑ _z₁ ∈ C, (C.card : ℝ≥0∞) *
              ((Φ.card : ℝ≥0∞) * ((Φ.card : ℝ≥0∞) * ((4 : ℝ≥0∞) / (m : ℝ≥0∞)))) := by
            refine Finset.sum_le_sum fun z₁ _ ↦ ?_
            gcongr
            exact Finset.erase_subset _ _
        _ = (C.card : ℝ≥0∞) * ((C.card : ℝ≥0∞) *
              ((Φ.card : ℝ≥0∞) * ((Φ.card : ℝ≥0∞) * ((4 : ℝ≥0∞) / (m : ℝ≥0∞))))) := by
            simp
        _ = ((C.card * C.card * Φ.card * Φ.card * 4 : ℕ) : ℝ≥0∞) / (m : ℝ≥0∞) := by
            push_cast; simp only [div_eq_mul_inv]; ring
    refine hsum_eval.trans ?_
    have hm_ne0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hm_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
    rw [ENNReal.div_le_iff hm_ne0 hm_top,
      show (1 : ℝ≥0∞) / 100 * (m : ℝ≥0∞) = (m : ℝ≥0∞) / 100 by
        rw [div_eq_mul_inv, one_mul, mul_comm, div_eq_mul_inv],
      ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have hcast : ((C.card * C.card * Φ.card * Φ.card * 4 * 100 : ℕ) : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
      exact_mod_cast hcard_mul
    calc ((C.card * C.card * Φ.card * Φ.card * 4 : ℕ) : ℝ≥0∞) * 100
        = ((C.card * C.card * Φ.card * Φ.card * 4 * 100 : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ (m : ℝ≥0∞) := hcast
  exact hbound.trans hsum_le


/-- Length bound for `combine2M`: at most `L₁.length + L₂.length`. -/
theorem combine2M_length_le (L₁ L₂ : SparseVec) :
    (combine2M L₁ L₂).ret.length ≤ L₁.length + L₂.length := by
  unfold combine2M; simp only [TimeM.ret_bind]
  exact (coalesceSortedM_length_le _).trans (by simp)

/-- Keys of `combine2M` are strictly increasing. -/
theorem combine2M_pairwise_lt (L₁ L₂ : SparseVec) :
    ((combine2M L₁ L₂).ret.map Prod.fst).Pairwise (· < ·) := by
  unfold combine2M; simp only [TimeM.ret_bind]
  exact coalesceSortedM_pairwise_lt _

/-- Time bound for `combine2M`. -/
theorem combine2M_time_le (L₁ L₂ : SparseVec) :
    (combine2M L₁ L₂).time ≤
      (L₁.length + L₂.length) * Nat.clog 2 (L₁.length + L₂.length) +
        3 * (L₁.length + L₂.length) + 1 := by
  unfold combine2M; simp only [TimeM.time_bind, TimeM.time_tick]
  have hc := coalesceSortedM_time_le (L₁ ++ L₂)
  simp only [List.length_append] at hc
  omega

/-- Length bound for `combine3M`: at most `L₁.length + L₂.length + L₃.length`. -/
theorem combine3M_length_le (L₁ L₂ L₃ : SparseVec) :
    (combine3M L₁ L₂ L₃).ret.length ≤ L₁.length + L₂.length + L₃.length := by
  unfold combine3M; simp only [TimeM.ret_bind]
  exact (coalesceSortedM_length_le _).trans (by simp [add_assoc])

/-- Keys of `combine3M` are strictly increasing. -/
theorem combine3M_pairwise_lt (L₁ L₂ L₃ : SparseVec) :
    ((combine3M L₁ L₂ L₃).ret.map Prod.fst).Pairwise (· < ·) := by
  unfold combine3M; simp only [TimeM.ret_bind]
  exact coalesceSortedM_pairwise_lt _

/-- Time bound for `combine3M`. -/
theorem combine3M_time_le (L₁ L₂ L₃ : SparseVec) :
    (combine3M L₁ L₂ L₃).time ≤
      (L₁.length + L₂.length + L₃.length) * Nat.clog 2 (L₁.length + L₂.length + L₃.length) +
        3 * (L₁.length + L₂.length + L₃.length) + 1 := by
  unfold combine3M; simp only [TimeM.time_bind, TimeM.time_tick]
  have hc := coalesceSortedM_time_le (L₁ ++ (L₂.map fun p ↦ (p.1, 2 * p.2)) ++ L₃)
  simp only [List.length_append, List.length_map] at hc
  omega

/-- Length bound for `varianceScanM`: at most `X_sp.length`. -/
theorem varianceScanM_length_le (n : ℕ) (X_sp Y_sp Z_sp : SparseVec)
    (hX : (X_sp.map Prod.fst).Pairwise (· < ·))
    (hY : (Y_sp.map Prod.fst).Pairwise (· < ·))
    (hZ : (Z_sp.map Prod.fst).Pairwise (· < ·)) :
    (varianceScanM n X_sp Y_sp Z_sp).ret.length ≤ X_sp.length := by
  unfold varianceScanM; simp only [TimeM.ret_bind]
  have hxy_ret := zipSortedAux_ret X_sp Y_sp hX hY
  have hxy_pw : ((zipSortedAux X_sp Y_sp).ret.map Prod.fst).Pairwise (· < ·) := by
    rw [hxy_ret, List.map_map]; exact hX
  have hxyz_ret := zipSortedAux_ret (zipSortedAux X_sp Y_sp).ret Z_sp hxy_pw hZ
  calc (coalesceSortedM _).ret.length ≤ _ := coalesceSortedM_length_le _
    _ ≤ (zipSortedAux _ _).ret.length := List.length_filterMap_le _ _
    _ = X_sp.length := by rw [hxyz_ret, List.length_map, hxy_ret, List.length_map]

end Papers.arxiv_2608_16123
