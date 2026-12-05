module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isamu Isozaki, Madison Bratina, Edward Kim,
   "Billion-Scale Nearest-Neighbor Search under Fully Homomorphic Encryption on a Single GPU,
   Balancing Leakage and Cost", arXiv:2608.21131, https://arxiv.org/abs/2608.21131. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ciphertext Storage and Window-Packed BSGS Diagonal Projection (`arXiv:2608.21131`)

Formalizes the ciphertext storage calculation (§2, `main.tex:131-150`) and the Halevi–Shoup
diagonal matrix–vector projection, plaintext pre-rotation, non-overlapping window packing, single
final fold correctness, counterexamples to per-giant-step folding, and optimal baby-step analysis
(§3.1, `main.tex:220-223`, `main.tex:259-276`) from Isozaki, Bratina, and Kim (`arXiv:2608.21131`).

## Main definitions

* `bytesPerVector`: per-vector ciphertext storage footprint from RNS limb count `L`, reduced
  rank `R`, and ring dimension `n`.
* `cyclicRot`, `cyclicRotNeg`: forward and backward cyclic slot rotations on `Fin n → α`.
* `diagonalMatVec`: Halevi–Shoup diagonal matrix–vector product.
* `prerotDiag`, `bsgsMatVec`: baby-step/giant-step diagonal matrix–vector product with plaintext
  pre-rotated diagonals.
* `windowMask`, `packWindows`, `finalFold`, `foldBroadcast`, `packedBSGSProj`: non-overlapping
  `c`-chunk window-packed BSGS projection with plaintext `0/1` masks and a single final fold.
* `accumFoldAfterGiantStep`, `foldWindowZeroBeforeGiantRot`: two per-giant-step folding variants.
* `packedBSGSRotationCost`, `optimalBabyStep`: rotation-cost model and unique continuous minimizer.

## Main results

* `bytesPerVector_eq`: `bytesPerVector R L n = 80 * L * R`, independent of ring dimension `n`.
* `diagonalMatVec_eq_mulVec`: exactness of the diagonal method on arbitrary semirings.
* `bsgsMatVec_eq_mulVec`: exactness of plaintext-prerotated BSGS for any `0 < B`, `R ≤ B * G`.
* `finalFold_cyclicRot_packWindows`: window-mixing permutation invariance under a single fold.
* `packedBSGSProj_eq_transpose_mulVec`: exact correctness of window-packed BSGS with a single
  final fold.
* `accumFoldAfterGiantStep_packIdx`, `accumFoldAfterGiantStep_ne_transpose_mulVec`,
  `foldWindowZeroBeforeGiantRot_ne_transpose_mulVec`: provable failure of folding at each giant
  step.
* `packedBSGSRotationCost_ge_min`, `packedBSGSRotationCost_eq_min_iff`,
  `optimalBabyStep_lt_textbook`: the packed BSGS baby-step optimum sits strictly below the
  single-chunk textbook optimum whenever `c > 1`.
-/

public section

namespace Papers.arxiv_2608_21131

section StorageFormula

/-- Serialized size (in bytes) of one CKKS ciphertext with `L` RNS limbs, ring dimension `n`,
`8` bytes per coefficient, two ring polynomials, and `2.5` serialization overhead
(`main.tex:131-133`). -/
noncomputable def ciphertextBytes (L n : ℝ) : ℝ :=
  2 * L * n * 8 * (5 / 2)

/-- Number of CKKS slots packed in one ciphertext of ring dimension `n` (`main.tex:133`). -/
noncomputable def slotsPerCiphertext (n : ℝ) : ℝ :=
  n / 2

/-- Amortized serialized ciphertext storage per database vector stored as `R` diagonals across a
block of `n / 2` vectors (`main.tex:134-138`). -/
noncomputable def bytesPerVector (R L n : ℝ) : ℝ :=
  R * ciphertextBytes L n / slotsPerCiphertext n

/-- Per-vector storage simplifies to `80 * L * R` bytes, independent of ring dimension `n ≠ 0`
(`main.tex:136-139`). -/
theorem bytesPerVector_eq (R L n : ℝ) (hn : n ≠ 0) :
    bytesPerVector R L n = 80 * L * R := by
  unfold bytesPerVector ciphertextBytes slotsPerCiphertext
  field_simp [hn]
  ring

/-- At degenerate ring dimension `n = 0`, Mathlib's totalized division yields `0` (demonstrating
why `n ≠ 0` is required in `bytesPerVector_eq`). -/
@[simp]
theorem bytesPerVector_zero_ringDim (R L : ℝ) :
    bytesPerVector R L 0 = 0 := by
  simp [bytesPerVector, ciphertextBytes, slotsPerCiphertext]

/-- Per-vector ciphertext storage is invariant under changing the nonzero ring dimension
(`main.tex:138-139`). -/
theorem bytesPerVector_indep_ringDim (R L n₁ n₂ : ℝ) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) :
    bytesPerVector R L n₁ = bytesPerVector R L n₂ := by
  rw [bytesPerVector_eq R L n₁ hn₁, bytesPerVector_eq R L n₂ hn₂]

/-- At ranked-path depth `L = 5` and rank `R = 128`, storage is `51,200` bytes (`≈ 51` KB) per
vector (`main.tex:139-141`). -/
theorem bytesPerVector_ranked_128 (n : ℝ) (hn : n ≠ 0) :
    bytesPerVector 128 5 n = 51200 := by
  rw [bytesPerVector_eq 128 5 n hn]
  norm_num

/-- At ranked-path depth `L = 5` and rank `R = 256`, storage is `102,400` bytes (`≈ 102` KB) per
vector (`main.tex:141`). -/
theorem bytesPerVector_ranked_256 (n : ℝ) (hn : n ≠ 0) :
    bytesPerVector 256 5 n = 102400 := by
  rw [bytesPerVector_eq 256 5 n hn]
  norm_num

/-- Ratio between the membership path (`L = 12`) and the ranked path (`L = 5`) per-vector storage
is exactly `12 / 5 = 2.4`, independent of nonzero rank `R` and ring dimensions (`main.tex:148-150`).
-/
theorem bytesPerVector_membership_vs_ranked_ratio (R n₁ n₂ : ℝ)
    (hR : R ≠ 0) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) :
    bytesPerVector R 12 n₁ / bytesPerVector R 5 n₂ = 12 / 5 := by
  rw [bytesPerVector_eq R 12 n₁ hn₁, bytesPerVector_eq R 5 n₂ hn₂]
  field_simp [hR]

end StorageFormula

section CyclicRotation

/-- Forward cyclic left rotation of a length-`n` slot vector by `s` slots:
`(cyclicRot s v) i = v ((i + s) mod n)`. -/
def cyclicRot {α : Type*} {n : ℕ} (s : ℕ) (v : Fin n → α) : Fin n → α :=
  fun i ↦ v ⟨(i.val + s) % n, Nat.mod_lt _ i.pos⟩

/-- Backward cyclic right rotation of a length-`n` slot vector by `s` slots, used for plaintext
pre-rotation by `-s mod n`. -/
def cyclicRotNeg {α : Type*} {n : ℕ} (s : ℕ) (v : Fin n → α) : Fin n → α :=
  cyclicRot (n - s % n) v

/-- Evaluating `cyclicRot` at an index `i : Fin n`. -/
theorem cyclicRot_apply {α : Type*} {n : ℕ} (s : ℕ) (v : Fin n → α) (i : Fin n) :
    cyclicRot s v i = v ⟨(i.val + s) % n, Nat.mod_lt _ i.pos⟩ := by
  rfl

/-- Rotation by `0` is the identity. -/
@[simp]
theorem cyclicRot_zero {α : Type*} {n : ℕ} (v : Fin n → α) :
    cyclicRot 0 v = v := by
  funext i
  simp [cyclicRot, Nat.mod_eq_of_lt i.isLt]

/-- Composing cyclic rotations adds shift amounts. -/
theorem cyclicRot_add {α : Type*} {n : ℕ} (s₁ s₂ : ℕ) (v : Fin n → α) :
    cyclicRot s₁ (cyclicRot s₂ v) = cyclicRot (s₁ + s₂) v := by
  funext i
  simp only [cyclicRot_apply]
  congr 1
  ext
  simp [Nat.add_assoc, Nat.mod_add_mod]

/-- Cyclic rotation depends only on the shift modulo `n`. -/
theorem cyclicRot_mod {α : Type*} {n : ℕ} (s : ℕ) (v : Fin n → α) :
    cyclicRot (s % n) v = cyclicRot s v := by
  funext i
  simp only [cyclicRot_apply]
  congr 1
  ext
  simp [Nat.add_mod]

/-- Cyclic rotation preserves the zero vector. -/
@[simp]
theorem cyclicRot_zero_vec {α : Type*} [Zero α] {n : ℕ} (s : ℕ) :
    cyclicRot s (0 : Fin n → α) = 0 := by
  rfl

/-- Cyclic rotation distributes over vector addition. -/
theorem cyclicRot_add_vec {α : Type*} [Add α] {n : ℕ} (s : ℕ) (u v : Fin n → α) :
    cyclicRot s (u + v) = cyclicRot s u + cyclicRot s v := by
  rfl

/-- Cyclic rotation distributes over slot-wise multiplication. -/
theorem cyclicRot_mul_vec {α : Type*} [Mul α] {n : ℕ} (s : ℕ) (u v : Fin n → α) :
    cyclicRot s (u * v) = cyclicRot s u * cyclicRot s v := by
  rfl

/-- Cyclic rotation distributes over finite sums of vectors. -/
theorem cyclicRot_sum {α ι : Type*} [AddCommMonoid α] {n : ℕ} (s : ℕ)
    (t : Finset ι) (f : ι → Fin n → α) :
    cyclicRot s (∑ j ∈ t, f j) = ∑ j ∈ t, cyclicRot s (f j) := by
  funext i
  simp [cyclicRot]

/-- Cyclic rotation commutes with scalar multiplication. -/
theorem cyclicRot_smul {M α : Type*} [SMul M α] {n : ℕ} (s : ℕ) (a : M) (v : Fin n → α) :
    cyclicRot s (a • v) = a • cyclicRot s v := by
  rfl

/-- Forward rotation cancels backward pre-rotation of the same shift `s`. -/
@[simp]
theorem cyclicRot_cyclicRotNeg {α : Type*} {n : ℕ} (s : ℕ) (v : Fin n → α) :
    cyclicRot s (cyclicRotNeg s v) = v := by
  funext i
  simp only [cyclicRotNeg, cyclicRot_apply]
  congr 1
  ext
  have hlt : s % n < n := Nat.mod_lt s i.pos
  have hdiv : n * (s / n) + s % n = s := Nat.div_add_mod s n
  calc
    ((i.val + s) % n + (n - s % n)) % n
        = (i.val + s + (n - s % n)) % n := Nat.mod_add_mod _ _ _
    _ = (i.val + n * (s / n + 1)) % n := by
          congr 1
          rw [Nat.mul_add, Nat.mul_one]
          omega
    _ = i.val % n := Nat.add_mul_mod_self_left i.val n (s / n + 1)
    _ = i.val := Nat.mod_eq_of_lt i.isLt

/-- Backward pre-rotation cancels forward rotation of the same shift `s`. -/
@[simp]
theorem cyclicRotNeg_cyclicRot {α : Type*} {n : ℕ} (s : ℕ) (v : Fin n → α) :
    cyclicRotNeg s (cyclicRot s v) = v := by
  rw [cyclicRotNeg, cyclicRot_add, Nat.add_comm, ← cyclicRot_add]
  exact cyclicRot_cyclicRotNeg s v

private lemma mod_shift_bijective {n : ℕ} (s : ℕ) :
    Function.Bijective (fun t : Fin n ↦ (⟨(t.val + s) % n, Nat.mod_lt _ t.pos⟩ : Fin n)) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun u ↦ ⟨(u.val + (n - s % n)) % n, Nat.mod_lt _ u.pos⟩, ?_, ?_⟩
  · intro t
    ext
    have hlt : s % n < n := Nat.mod_lt s t.pos
    have hdiv : n * (s / n) + s % n = s := Nat.div_add_mod s n
    calc
      ((t.val + s) % n + (n - s % n)) % n
          = (t.val + s + (n - s % n)) % n := Nat.mod_add_mod _ _ _
      _ = (t.val + n * (s / n + 1)) % n := by
            congr 1
            rw [Nat.mul_add, Nat.mul_one]
            omega
      _ = t.val % n := Nat.add_mul_mod_self_left t.val n (s / n + 1)
      _ = t.val := Nat.mod_eq_of_lt t.isLt
  · intro u
    ext
    have hlt : s % n < n := Nat.mod_lt s u.pos
    have hdiv : n * (s / n) + s % n = s := Nat.div_add_mod s n
    calc
      ((u.val + (n - s % n)) % n + s) % n
          = (u.val + (n - s % n) + s) % n := Nat.mod_add_mod _ _ _
      _ = (u.val + n * (s / n + 1)) % n := by
            congr 1
            rw [Nat.mul_add, Nat.mul_one]
            omega
      _ = u.val % n := Nat.add_mul_mod_self_left u.val n (s / n + 1)
      _ = u.val := Nat.mod_eq_of_lt u.isLt

end CyclicRotation

section DiagonalAndBSGS

/-- The `t`-th cyclic diagonal of a square matrix `A : Matrix (Fin R) (Fin R) α`
(`main.tex:220-223`). -/
def matrixDiag {α : Type*} {R : ℕ} (A : Matrix (Fin R) (Fin R) α) (t : Fin R) : Fin R → α :=
  fun r ↦ A r ⟨(r.val + t.val) % R, Nat.mod_lt _ r.pos⟩

/-- Halevi–Shoup diagonal matrix–vector product (`main.tex:220-223`). -/
def diagonalMatVec {α : Type*} [Semiring α] {R : ℕ}
    (A : Matrix (Fin R) (Fin R) α) (v : Fin R → α) : Fin R → α :=
  ∑ t : Fin R, matrixDiag A t * cyclicRot t.val v

/-- Exactness of the Halevi–Shoup diagonal matrix–vector product (`main.tex:220-223`). -/
theorem diagonalMatVec_eq_mulVec {α : Type*} [Semiring α] {R : ℕ}
    (A : Matrix (Fin R) (Fin R) α) (v : Fin R → α) :
    diagonalMatVec A v = A.mulVec v := by
  funext r
  simp only [diagonalMatVec, Finset.sum_apply, Pi.mul_apply, matrixDiag, cyclicRot_apply,
    Matrix.mulVec, dotProduct]
  have hbij : Function.Bijective
      (fun t : Fin R ↦ (⟨(r.val + t.val) % R, Nat.mod_lt _ r.pos⟩ : Fin R)) := by
    have h := mod_shift_bijective (n := R) r.val
    convert h using 1
    funext t
    ext
    simp [Nat.add_comm]
  exact Fintype.sum_bijective
    (fun t : Fin R ↦ (⟨(r.val + t.val) % R, Nat.mod_lt _ r.pos⟩ : Fin R))
    hbij _ _ (fun _ ↦ rfl)

/-- Plaintext-prerotated BSGS diagonal for giant step `g` and baby step `b`, shifted in plaintext
by `-g * B mod R` at enrollment so no database rotation keys are needed at query time
(`main.tex:271-276`). Out-of-range indices `g * B + b ≥ R` are zero-padded so arbitrary baby steps
(including non-divisors of `R`) are supported. -/
def prerotDiag {α : Type*} [Zero α] {R B G : ℕ}
    (A : Matrix (Fin R) (Fin R) α) (g : Fin G) (b : Fin B) : Fin R → α :=
  if h : g.val * B + b.val < R then
    cyclicRotNeg (g.val * B) (matrixDiag A ⟨g.val * B + b.val, h⟩)
  else
    0

/-- Inner baby-step sum for giant step `g` using plaintext-prerotated diagonals
(`main.tex:264-276`). -/
def bsgsGiantInner {α : Type*} [Semiring α] {R B G : ℕ}
    (A : Matrix (Fin R) (Fin R) α) (v : Fin R → α) (g : Fin G) : Fin R → α :=
  ∑ b : Fin B, prerotDiag A g b * cyclicRot b.val v

/-- Full baby-step/giant-step matrix–vector product with plaintext-prerotated diagonals
(`main.tex:264-276`). -/
def bsgsMatVec {α : Type*} [Semiring α] {R B G : ℕ}
    (A : Matrix (Fin R) (Fin R) α) (v : Fin R → α) : Fin R → α :=
  ∑ g : Fin G, cyclicRot (g.val * B) (bsgsGiantInner (B := B) (G := G) A v g)

/-- Exactness of baby-step/giant-step diagonal matrix–vector multiplication with plaintext
pre-rotation for any positive baby step `B` and giant step `G` covering `R ≤ B * G`
(`main.tex:264-276`). -/
theorem bsgsMatVec_eq_mulVec {α : Type*} [Semiring α] {R B G : ℕ}
    (hB : 0 < B) (hRG : R ≤ B * G)
    (A : Matrix (Fin R) (Fin R) α) (v : Fin R → α) :
    bsgsMatVec (B := B) (G := G) A v = A.mulVec v := by
  rw [← diagonalMatVec_eq_mulVec]
  have hstep : bsgsMatVec (B := B) (G := G) A v =
      ∑ p ∈ (Finset.univ : Finset (Fin G × Fin B)).filter (fun p ↦ p.1.val * B + p.2.val < R),
        if h : p.1.val * B + p.2.val < R then
          matrixDiag A ⟨p.1.val * B + p.2.val, h⟩ * cyclicRot (p.1.val * B + p.2.val) v
        else
          0 := by
    rw [bsgsMatVec]
    have hsum :
        (∑ g : Fin G, cyclicRot (g.val * B) (bsgsGiantInner (B := B) (G := G) A v g)) =
          ∑ p : Fin G × Fin B,
            if h : p.1.val * B + p.2.val < R then
              matrixDiag A ⟨p.1.val * B + p.2.val, h⟩ * cyclicRot (p.1.val * B + p.2.val) v
            else
              0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [bsgsGiantInner, cyclicRot_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [cyclicRot_mul_vec, cyclicRot_add]
      by_cases h : g.val * B + b.val < R
      · simp only [prerotDiag, h, ↓reduceDIte, cyclicRot_cyclicRotNeg]
      · simp only [prerotDiag, h, ↓reduceDIte, cyclicRot_zero_vec, zero_mul]
    rw [hsum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : p.1.val * B + p.2.val < R
    · simp only [h, ↓reduceIte, ↓reduceDIte]
    · simp only [h, ↓reduceIte, ↓reduceDIte]
  rw [hstep, diagonalMatVec]
  symm
  refine Finset.sum_bij
    (fun (t : Fin R) _ ↦
      (⟨t.val / B, by
        have ht : t.val < G * B := by nlinarith [t.isLt]
        exact (Nat.div_lt_iff_lt_mul hB).2 ht⟩,
       ⟨t.val % B, Nat.mod_lt _ hB⟩))
    ?_ ?_ ?_ ?_
  · intro t _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdiv : t.val / B * B + t.val % B = t.val := by
      have := Nat.div_add_mod t.val B
      linarith
    rw [hdiv]
    exact t.isLt
  · intro t₁ _ t₂ _ heq
    have h1 : t₁.val / B = t₂.val / B := congrArg (fun p : Fin G × Fin B ↦ p.1.val) heq
    have h2 : t₁.val % B = t₂.val % B := congrArg (fun p : Fin G × Fin B ↦ p.2.val) heq
    ext
    have hd1 := Nat.div_add_mod t₁.val B
    have hd2 := Nat.div_add_mod t₂.val B
    rw [h1, h2] at hd1
    linarith
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine ⟨⟨p.1.val * B + p.2.val, hp.2⟩, Finset.mem_univ _, ?_⟩
    ext
    · simpa [Nat.mul_comm] using (Nat.mul_add_div hB p.1.val p.2.val).trans
        (by rw [Nat.div_eq_of_lt p.2.isLt, Nat.add_zero])
    · simpa [Nat.mul_comm] using (Nat.mul_add_mod B p.1.val p.2.val).trans
        (Nat.mod_eq_of_lt p.2.isLt)
  · intro t _
    have hdiv : t.val / B * B + t.val % B = t.val := by
      have := Nat.div_add_mod t.val B
      linarith
    have hlt : t.val / B * B + t.val % B < R := by rw [hdiv]; exact t.isLt
    simp only [hlt, ↓reduceDIte]
    congr 1
    · congr 1
      ext
      exact hdiv.symm
    · rw [hdiv]

end DiagonalAndBSGS

section WindowPacking

/-- Packed slot index for chunk window `k : Fin c` and within-window offset `r : Fin R`. -/
def packIdx {c R : ℕ} (k : Fin c) (r : Fin R) : Fin (c * R) :=
  ⟨k.val * R + r.val, by
    have hk : k.val + 1 ≤ c := k.isLt
    calc
      k.val * R + r.val < k.val * R + R := Nat.add_lt_add_left r.isLt _
      _ = (k.val + 1) * R := by ring
      _ ≤ c * R := Nat.mul_le_mul_right R hk⟩

/-- The `k`-th `R × R` transpose block of `W : Matrix (Fin (c * R)) (Fin R) α`
(`main.tex:220-223`, `main.tex:259-264`). -/
def chunkMatrix {α : Type*} {c R : ℕ} (W : Matrix (Fin (c * R)) (Fin R) α) (k : Fin c) :
    Matrix (Fin R) (Fin R) α :=
  fun r u ↦ W (packIdx k u) r

/-- The `k`-th length-`R` chunk of a `c * R`-dimensional query vector `q`. -/
def chunkVec {α : Type*} {c R : ℕ} (q : Fin (c * R) → α) (k : Fin c) : Fin R → α :=
  fun u ↦ q (packIdx k u)

/-- Decomposing `Wᵀ q` as the sum of the `c` chunk matrix–vector products. -/
theorem transpose_mulVec_eq_sum_chunks {α : Type*} [Semiring α] {c R : ℕ}
    (W : Matrix (Fin (c * R)) (Fin R) α) (q : Fin (c * R) → α) :
    W.transpose.mulVec q = ∑ k : Fin c, (chunkMatrix W k).mulVec (chunkVec q k) := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, chunkMatrix,
    chunkVec]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_bijective (fun p : Fin c × Fin R ↦ packIdx p.1 p.2) ?_ _ _ (fun _ ↦ rfl)
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun s ↦
      (⟨s.val / R, (Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left s.pos)).2 s.isLt⟩,
       ⟨s.val % R, Nat.mod_lt _ (Nat.pos_of_mul_pos_left s.pos)⟩),
     ?_, ?_⟩
  · intro ⟨k, u⟩
    ext
    · have hR : 0 < R := u.pos
      have h1 : (k.val * R + u.val) / R = k.val + u.val / R := by
        simpa [Nat.mul_comm] using Nat.mul_add_div hR k.val u.val
      simp only [packIdx, h1, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
    · have h1 : (k.val * R + u.val) % R = u.val % R := by
        simp [Nat.mul_comm]
      simp only [packIdx, h1, Nat.mod_eq_of_lt u.isLt]
  · intro s
    ext
    have hdiv := Nat.div_add_mod s.val R
    simp only [packIdx]
    linarith

/-- Plaintext `0/1` mask selecting window `k : Fin c` inside a `c * R`-slot ciphertext
(`main.tex:261-264`). -/
def windowMask {α : Type*} [Zero α] [One α] (c R : ℕ) (k : Fin c) : Fin (c * R) → α :=
  fun s ↦ if s.val / R = k.val then 1 else 0

/-- Replicating a length-`R` vector periodically across all `c` windows of a `c * R`-slot
ciphertext. -/
def replicateWindow {α : Type*} {c R : ℕ} (u : Fin R → α) : Fin (c * R) → α :=
  fun s ↦ u ⟨s.val % R, Nat.mod_lt _ (Nat.pos_of_mul_pos_left s.pos)⟩

/-- Packing `c` length-`R` window vectors into non-overlapping contiguous windows of a single
`c * R`-slot ciphertext (`main.tex:259-264`). -/
def packWindows {α : Type*} {c R : ℕ} (u : Fin c → Fin R → α) : Fin (c * R) → α :=
  fun s ↦
    u ⟨s.val / R, (Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left s.pos)).2 s.isLt⟩
      ⟨s.val % R, Nat.mod_lt _ (Nat.pos_of_mul_pos_left s.pos)⟩

/-- Combining `c` chunks via plaintext `0/1` window masks yields the exact non-overlapping window
packing (`main.tex:261-264`). -/
theorem packWindows_eq_sum_mask {α : Type*} [Semiring α] {c R : ℕ}
    (u : Fin c → Fin R → α) :
    packWindows u = ∑ k : Fin c, windowMask c R k * replicateWindow (u k) := by
  funext s
  have hR : 0 < R := Nat.pos_of_mul_pos_left s.pos
  have hk : s.val / R < c := (Nat.div_lt_iff_lt_mul hR).2 s.isLt
  simp only [packWindows, Finset.sum_apply, Pi.mul_apply, windowMask, replicateWindow]
  rw [Finset.sum_eq_single ⟨s.val / R, hk⟩]
  · simp
  · intro k _ hne
    have hval : s.val / R ≠ k.val := fun heq ↦ hne (Fin.ext heq.symm)
    simp [hval]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

/-- Evaluating `packWindows` at slot `packIdx k r` recovers `u k r`. -/
@[simp]
theorem packWindows_packIdx {α : Type*} {c R : ℕ}
    (u : Fin c → Fin R → α) (k : Fin c) (r : Fin R) :
    packWindows u (packIdx k r) = u k r := by
  have hR : 0 < R := r.pos
  have hdiv : (k.val * R + r.val) / R = k.val := by
    have h1 : (k.val * R + r.val) / R = k.val + r.val / R := by
      simpa [Nat.mul_comm] using Nat.mul_add_div hR k.val r.val
    rw [h1, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hmod : (k.val * R + r.val) % R = r.val := by
    have h1 : (k.val * R + r.val) % R = r.val % R := by
      simp [Nat.mul_comm]
    rw [h1, Nat.mod_eq_of_lt r.isLt]
  simp only [packWindows, packIdx]
  congr 1 <;> ext <;> assumption

/-- Slot-wise multiplication of two window-packed ciphertexts acts independently on each window. -/
theorem packWindows_mul {α : Type*} [Mul α] {c R : ℕ}
    (u v : Fin c → Fin R → α) :
    packWindows u * packWindows v = packWindows (fun k ↦ u k * v k) := by
  rfl

/-- Finite sums of window-packed ciphertexts act independently on each window. -/
theorem packWindows_sum {α ι : Type*} [AddCommMonoid α] {c R : ℕ}
    (t : Finset ι) (f : ι → Fin c → Fin R → α) :
    ∑ j ∈ t, packWindows (f j) = packWindows (fun k ↦ ∑ j ∈ t, f j k) := by
  funext s
  simp [packWindows]

/-- Masking a packed vector with `windowMask c R k` zeroes all slots outside window `k`
(`main.tex:262-264`). -/
theorem windowMask_mul_eq_zero_of_ne {α : Type*} [MulZeroOneClass α] {c R : ℕ}
    (k j : Fin c) (hkj : j ≠ k) (r : Fin R) (v : Fin (c * R) → α) :
    (windowMask (α := α) c R k * v) (packIdx j r) = 0 := by
  have hR : 0 < R := r.pos
  have hdiv : (j.val * R + r.val) / R = j.val := by
    have h1 : (j.val * R + r.val) / R = j.val + r.val / R := by
      simpa [Nat.mul_comm] using Nat.mul_add_div hR j.val r.val
    rw [h1, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hne : j.val ≠ k.val := fun h ↦ hkj (Fin.ext h)
  simp [windowMask, packIdx, hdiv, hne]

/-- Single final fold summing all `c` windows into a single length-`R` result vector
(`main.tex:265-267`). -/
def finalFold {α : Type*} [AddCommMonoid α] {c R : ℕ} (v : Fin (c * R) → α) : Fin R → α :=
  fun r ↦ ∑ k : Fin c, v (packIdx k r)

/-- Final fold distributes over vector addition. -/
theorem finalFold_add {α : Type*} [AddCommMonoid α] {c R : ℕ} (u v : Fin (c * R) → α) :
    finalFold (u + v) = finalFold u + finalFold v := by
  funext r
  simp [finalFold, Finset.sum_add_distrib]

/-- Final fold distributes over finite sums. -/
theorem finalFold_sum {α ι : Type*} [AddCommMonoid α] {c R : ℕ}
    (t : Finset ι) (f : ι → Fin (c * R) → α) :
    finalFold (∑ j ∈ t, f j) = ∑ j ∈ t, finalFold (f j) := by
  funext r
  simp only [finalFold, Finset.sum_apply]
  exact Finset.sum_comm

/-- Final fold of a window-packed vector sums its `c` windows. -/
theorem finalFold_packWindows {α : Type*} [AddCommMonoid α] {c R : ℕ}
    (u : Fin c → Fin R → α) :
    finalFold (packWindows u) = ∑ k : Fin c, u k := by
  funext r
  simp [finalFold]

/-- Full-ciphertext rotate-and-add fold (`∑ j < c, cyclicRot (j * R) v`), the CKKS realization of
folding `c` windows of width `R`. -/
def foldBroadcast {α : Type*} [AddCommMonoid α] {c R : ℕ} (v : Fin (c * R) → α) :
    Fin (c * R) → α :=
  ∑ j : Fin c, cyclicRot (j.val * R) v

private lemma packIdx_add_mul_mod {c R : ℕ} (k : Fin c) (r : Fin R) (s : ℕ) :
    (k.val * R + r.val + s) % (c * R) =
      ((k.val + (r.val + s) / R) % c) * R + (r.val + s) % R := by
  have hR : 0 < R := r.pos
  have hc : 0 < c := k.pos
  set q₀ := (r.val + s) / R
  set r' := (r.val + s) % R
  have hr' : r' < R := Nat.mod_lt _ hR
  have hdiv1 : R * q₀ + r' = r.val + s := Nat.div_add_mod (r.val + s) R
  set m := (k.val + q₀) / c
  set k' := (k.val + q₀) % c
  have hk' : k' < c := Nat.mod_lt _ hc
  have hdiv2 : c * m + k' = k.val + q₀ := Nat.div_add_mod (k.val + q₀) c
  have hlt : k' * R + r' < c * R := by
    have hk'1 : k' + 1 ≤ c := hk'
    calc
      k' * R + r' < k' * R + R := Nat.add_lt_add_left hr' _
      _ = (k' + 1) * R := by ring
      _ ≤ c * R := Nat.mul_le_mul_right R hk'1
  have heq : k.val * R + r.val + s = (k' * R + r') + (c * R) * m := by
    calc
      k.val * R + r.val + s = k.val * R + (R * q₀ + r') := by omega
      _ = (k.val + q₀) * R + r' := by ring
      _ = (c * m + k') * R + r' := by rw [hdiv2]
      _ = (k' * R + r') + (c * R) * m := by ring
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Every window `k` of `foldBroadcast v` equals `finalFold v`. -/
theorem foldBroadcast_packIdx {α : Type*} [AddCommMonoid α] {c R : ℕ}
    (v : Fin (c * R) → α) (k : Fin c) (r : Fin R) :
    foldBroadcast v (packIdx k r) = finalFold v r := by
  simp only [foldBroadcast, finalFold, Finset.sum_apply, cyclicRot_apply]
  have hstep : ∀ j : Fin c,
      v ⟨((packIdx k r).val + j.val * R) % (c * R), Nat.mod_lt _ (packIdx k r).pos⟩ =
        v (packIdx ⟨(k.val + j.val) % c, Nat.mod_lt _ k.pos⟩ r) := by
    intro j
    congr 1
    ext
    have hR : 0 < R := r.pos
    have h1 := packIdx_add_mul_mod k r (j.val * R)
    have hdiv : (r.val + j.val * R) / R = j.val := by
      have ha : (j.val * R + r.val) / R = j.val + r.val / R := by
        simpa [Nat.mul_comm] using Nat.mul_add_div hR j.val r.val
      rw [Nat.add_comm, ha, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    have hmod : (r.val + j.val * R) % R = r.val := by
      have ha : (j.val * R + r.val) % R = r.val % R := by
        simp [Nat.mul_comm]
      rw [Nat.add_comm, ha, Nat.mod_eq_of_lt r.isLt]
    simp only [packIdx, h1, hdiv, hmod]
  calc
    (∑ j : Fin c, v ⟨((packIdx k r).val + j.val * R) % (c * R), Nat.mod_lt _ (packIdx k r).pos⟩)
        = ∑ j : Fin c, v (packIdx ⟨(k.val + j.val) % c, Nat.mod_lt _ k.pos⟩ r) :=
          Finset.sum_congr rfl fun j _ ↦ hstep j
    _ = ∑ j : Fin c, v (packIdx j r) := by
          have hbij : Function.Bijective
              (fun j : Fin c ↦ (⟨(k.val + j.val) % c, Nat.mod_lt _ k.pos⟩ : Fin c)) := by
            have h := mod_shift_bijective (n := c) k.val
            convert h using 1
            funext j
            ext
            simp [Nat.add_comm]
          exact Fintype.sum_bijective _ hbij _ _ (fun _ ↦ rfl)

/-- Applying `foldBroadcast` twice multiplies the folded vector by `c` (it is NOT idempotent for
`c ≥ 2`). -/
theorem foldBroadcast_foldBroadcast {α : Type*} [AddCommMonoid α] {c R : ℕ}
    (v : Fin (c * R) → α) :
    foldBroadcast (foldBroadcast v) = c • foldBroadcast v := by
  funext s
  have hR : 0 < R := Nat.pos_of_mul_pos_left s.pos
  have hk : s.val / R < c := (Nat.div_lt_iff_lt_mul hR).2 s.isLt
  have hs : s = packIdx ⟨s.val / R, hk⟩ ⟨s.val % R, Nat.mod_lt _ hR⟩ := by
    ext
    simp only [packIdx]
    have := Nat.div_add_mod s.val R
    linarith
  rw [hs, foldBroadcast_packIdx, Pi.smul_apply, foldBroadcast_packIdx]
  simp only [finalFold, foldBroadcast_packIdx, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- `foldBroadcast` is additive. -/
theorem foldBroadcast_add {α : Type*} [AddCommMonoid α] {c R : ℕ} (u v : Fin (c * R) → α) :
    foldBroadcast (u + v) = foldBroadcast u + foldBroadcast v := by
  simp only [foldBroadcast, cyclicRot_add_vec, Finset.sum_add_distrib]

/-- **Window-mixing permutation lemma** (`main.tex:264-267`): applying a full-ciphertext cyclic
rotation `cyclicRot s` to a `c`-window packed vector mixes adjacent windows across window
boundaries via a fixed cyclic permutation of `Fin c` depending only on `(r, s)`, so a single
`finalFold` recovers the exact sum of within-window rotated chunks. -/
theorem finalFold_cyclicRot_packWindows {α : Type*} [AddCommMonoid α] {c R : ℕ}
    (s : ℕ) (u : Fin c → Fin R → α) :
    finalFold (cyclicRot s (packWindows u)) = ∑ k : Fin c, cyclicRot s (u k) := by
  funext r
  simp only [finalFold, Finset.sum_apply, cyclicRot_apply]
  have hstep : ∀ k : Fin c,
      packWindows u ⟨((packIdx k r).val + s) % (c * R), Nat.mod_lt _ (packIdx k r).pos⟩ =
        u ⟨(k.val + (r.val + s) / R) % c, Nat.mod_lt _ k.pos⟩
          ⟨(r.val + s) % R, Nat.mod_lt _ r.pos⟩ := by
    intro k
    have hidx : (⟨((packIdx k r).val + s) % (c * R), Nat.mod_lt _ (packIdx k r).pos⟩ :
        Fin (c * R)) =
        packIdx ⟨(k.val + (r.val + s) / R) % c, Nat.mod_lt _ k.pos⟩
          ⟨(r.val + s) % R, Nat.mod_lt _ r.pos⟩ := by
      ext
      exact packIdx_add_mul_mod k r s
    rw [hidx, packWindows_packIdx]
  calc
    (∑ k : Fin c,
        packWindows u ⟨((packIdx k r).val + s) % (c * R), Nat.mod_lt _ (packIdx k r).pos⟩)
        = ∑ k : Fin c,
            u ⟨(k.val + (r.val + s) / R) % c, Nat.mod_lt _ k.pos⟩
              ⟨(r.val + s) % R, Nat.mod_lt _ r.pos⟩ :=
          Finset.sum_congr rfl fun k _ ↦ hstep k
    _ = ∑ k : Fin c, u k ⟨(r.val + s) % R, Nat.mod_lt _ r.pos⟩ :=
          Fintype.sum_bijective
            (fun k : Fin c ↦ (⟨(k.val + (r.val + s) / R) % c, Nat.mod_lt _ k.pos⟩ : Fin c))
            (mod_shift_bijective ((r.val + s) / R)) _ _ (fun _ ↦ rfl)

end WindowPacking

section PackedBSGSProjection

/-- Packed pre-rotated diagonal ciphertext holding all `c` chunks of `W` in non-overlapping
windows for giant step `g` and baby step `b` (`main.tex:259-264`, `main.tex:271-276`). -/
def packedPrerotDiag {α : Type*} [Zero α] {c R B G : ℕ}
    (W : Matrix (Fin (c * R)) (Fin R) α) (g : Fin G) (b : Fin B) : Fin (c * R) → α :=
  packWindows (fun k ↦ prerotDiag (chunkMatrix W k) g b)

/-- Combined baby-rotated query ciphertext assembled from per-chunk baby rotations via plaintext
`0/1` window masks (`main.tex:261-264`, `main.tex:268-270`). -/
def packedBabyQuery {α : Type*} [Semiring α] {c R B : ℕ}
    (q : Fin (c * R) → α) (b : Fin B) : Fin (c * R) → α :=
  ∑ k : Fin c, windowMask c R k * replicateWindow (cyclicRot b.val (chunkVec q k))

/-- Giant-step inner accumulation on the combined `c`-window ciphertext (`main.tex:259-267`). -/
def packedGiantInner {α : Type*} [Semiring α] {c R B G : ℕ}
    (W : Matrix (Fin (c * R)) (Fin R) α) (q : Fin (c * R) → α) (g : Fin G) : Fin (c * R) → α :=
  ∑ b : Fin B, packedPrerotDiag W g b * packedBabyQuery q b

/-- Full-ciphertext BSGS accumulation where each shared giant rotation acts on the already-combined
ciphertext (`main.tex:264-267`). -/
def packedBSGSAccum {α : Type*} [Semiring α] {c R B G : ℕ}
    (W : Matrix (Fin (c * R)) (Fin R) α) (q : Fin (c * R) → α) : Fin (c * R) → α :=
  ∑ g : Fin G, cyclicRot (g.val * B) (packedGiantInner (B := B) (G := G) W q g)

/-- Window-packed BSGS projection with plaintext `0/1` chunk masking, shared full-ciphertext giant
rotations, and a single final fold (`main.tex:259-276`). -/
def packedBSGSProj {α : Type*} [Semiring α] {c R B G : ℕ}
    (W : Matrix (Fin (c * R)) (Fin R) α) (q : Fin (c * R) → α) : Fin R → α :=
  finalFold (packedBSGSAccum (B := B) (G := G) W q)

/-- Each giant-step inner accumulator packs the `c` per-chunk baby-step inner sums into their
respective windows with zero cross-window leakage. -/
theorem packedGiantInner_eq_packWindows {α : Type*} [Semiring α] {c R B G : ℕ}
    (W : Matrix (Fin (c * R)) (Fin R) α) (q : Fin (c * R) → α) (g : Fin G) :
    packedGiantInner (B := B) (G := G) W q g =
      packWindows (fun k ↦ bsgsGiantInner (B := B) (G := G) (chunkMatrix W k) (chunkVec q k) g) :=
  by
  simp only [packedGiantInner, packedPrerotDiag, packedBabyQuery, ← packWindows_eq_sum_mask,
    packWindows_mul, packWindows_sum, bsgsGiantInner]

/-- **Main packing correctness theorem** (§3.1, `main.tex:83`, `main.tex:259-276`):
Window-packed BSGS projection with plaintext `0/1` masks, plaintext-prerotated diagonals, shared
full-ciphertext giant rotations (which mix adjacent windows), and a **single final fold** recovers
`Wᵀ q` identically for every `0 < B`, `R ≤ B * G`, and arbitrary semiring `α`. -/
theorem packedBSGSProj_eq_transpose_mulVec {α : Type*} [Semiring α] {c R B G : ℕ}
    (hB : 0 < B) (hRG : R ≤ B * G)
    (W : Matrix (Fin (c * R)) (Fin R) α) (q : Fin (c * R) → α) :
    packedBSGSProj (B := B) (G := G) W q = W.transpose.mulVec q := by
  rw [packedBSGSProj, packedBSGSAccum, finalFold_sum, transpose_mulVec_eq_sum_chunks]
  calc
    (∑ g : Fin G, finalFold (cyclicRot (g.val * B) (packedGiantInner (B := B) (G := G) W q g)))
        = ∑ g : Fin G, ∑ k : Fin c,
            cyclicRot (g.val * B)
              (bsgsGiantInner (B := B) (G := G) (chunkMatrix W k) (chunkVec q k) g) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [packedGiantInner_eq_packWindows, finalFold_cyclicRot_packWindows]
    _ = ∑ k : Fin c, bsgsMatVec (B := B) (G := G) (chunkMatrix W k) (chunkVec q k) := by
          rw [Finset.sum_comm]
          rfl
    _ = ∑ k : Fin c, (chunkMatrix W k).mulVec (chunkVec q k) := by
          refine Finset.sum_congr rfl fun k _ ↦ bsgsMatVec_eq_mulVec hB hRG _ _

/-- Non-degenerate witness that the shared giant rotation genuinely mixes data across adjacent
windows (`c = 2`, `R = 2`, `B = 1`, `G = 2`): chunk 0 is zero, yet window 0 of `packedBSGSAccum`
receives a nonzero entry from chunk 1, while `packedBSGSProj` still equals `Wᵀ q`. -/
theorem windowMixing_occurs :
    ∃ (W : Matrix (Fin (2 * 2)) (Fin 2) ℝ) (q : Fin (2 * 2) → ℝ),
      chunkMatrix W 0 = 0 ∧
      packedBSGSAccum (B := 1) (G := 2) W q (packIdx 0 1) ≠ 0 ∧
      packedBSGSProj (B := 1) (G := 2) W q = W.transpose.mulVec q := by
  let W : Matrix (Fin (2 * 2)) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.val = 2 ∧ j.val = 1 then 1 else 0
  let q : Fin (2 * 2) → ℝ := fun i ↦ if i.val = 2 then 1 else 0
  refine ⟨W, q, ?_, ?_, packedBSGSProj_eq_transpose_mulVec (by omega) (by omega) W q⟩
  · ext r u
    fin_cases r <;> fin_cases u <;> simp [chunkMatrix, packIdx, W]
  · have hval : packedBSGSAccum (B := 1) (G := 2) W q (packIdx 0 1) = 1 := by
      simp [packedBSGSAccum, packedGiantInner, packedPrerotDiag, packedBabyQuery, packWindows,
        windowMask, replicateWindow, prerotDiag, matrixDiag, chunkMatrix, chunkVec, cyclicRot,
        cyclicRotNeg, packIdx, W, q, Fin.sum_univ_two]
    rw [hval]
    norm_num

end PackedBSGSProjection

section PerGiantStepFoldFailure

/-- Recursive helper folding the running packed accumulator via `foldBroadcast` after each giant
step `0, ..., m - 1` (`main.tex:267`). -/
def accumFoldAfterGiantStepAux {α : Type*} [Semiring α] {c R B G : ℕ}
    (W : Matrix (Fin (c * R)) (Fin R) α) (q : Fin (c * R) → α) :
    (m : ℕ) → m ≤ G → Fin (c * R) → α
  | 0, _ => 0
  | m + 1, hm =>
      foldBroadcast (accumFoldAfterGiantStepAux (B := B) W q m (Nat.le_of_succ_le hm) +
        cyclicRot (m * B) (packedGiantInner (B := B) (G := G) W q ⟨m, hm⟩))

/-- Naive variant that folds the running accumulator after every giant step instead of once at the
end (`main.tex:267`). -/
def accumFoldAfterGiantStep {α : Type*} [Semiring α] {c R B G : ℕ}
    (W : Matrix (Fin (c * R)) (Fin R) α) (q : Fin (c * R) → α) : Fin (c * R) → α :=
  accumFoldAfterGiantStepAux (B := B) (G := G) W q G le_rfl

private lemma accumFoldAfterGiantStepAux_packIdx {α : Type*} [Semiring α] {c R B G : ℕ}
    (W : Matrix (Fin (c * R)) (Fin R) α) (q : Fin (c * R) → α) :
    ∀ (m : ℕ) (hm : m ≤ G) (k : Fin c) (r : Fin R),
      accumFoldAfterGiantStepAux (B := B) (G := G) W q m hm (packIdx k r) =
        ∑ g : Fin m,
          c ^ (m - 1 - g.val) •
            finalFold (cyclicRot (g.val * B)
              (packedGiantInner (B := B) (G := G) W q ⟨g.val, lt_of_lt_of_le g.isLt hm⟩)) r
  | 0, _, _, _ => by
      simp [accumFoldAfterGiantStepAux]
  | m + 1, hm, k, r => by
      rw [accumFoldAfterGiantStepAux, foldBroadcast_packIdx, finalFold_add, Pi.add_apply]
      have hih : finalFold (accumFoldAfterGiantStepAux (B := B) (G := G) W q m
          (Nat.le_of_succ_le hm)) r =
          c • ∑ g : Fin m,
            c ^ (m - 1 - g.val) •
              finalFold (cyclicRot (g.val * B)
                (packedGiantInner (B := B) (G := G) W q
                  ⟨g.val, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le hm)⟩)) r := by
        simp only [finalFold, accumFoldAfterGiantStepAux_packIdx W q m (Nat.le_of_succ_le hm) _ r,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [hih, Fin.sum_univ_castSucc, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [smul_smul]
        congr 1
        have hpow : c * c ^ (m - 1 - g.val) = c ^ (m - g.val) := by
          have hg : g.val < m := g.isLt
          have hexp : m - g.val = (m - 1 - g.val) + 1 := by omega
          rw [hexp, pow_succ']
        simpa [Fin.val_castSucc] using hpow
      · simp

/-- Exact overcounting formula for folding the running accumulator after each giant step:
earlier giant step `g` gets multiplied by `c ^ (G - 1 - g)` (`main.tex:267`). -/
theorem accumFoldAfterGiantStep_packIdx {α : Type*} [Semiring α] {c R B G : ℕ}
    (W : Matrix (Fin (c * R)) (Fin R) α) (q : Fin (c * R) → α) (k : Fin c) (r : Fin R) :
    accumFoldAfterGiantStep (B := B) (G := G) W q (packIdx k r) =
      ∑ g : Fin G,
        c ^ (G - 1 - g.val) •
          finalFold (cyclicRot (g.val * B) (packedGiantInner (B := B) (G := G) W q g)) r :=
  accumFoldAfterGiantStepAux_packIdx W q G le_rfl k r

/-- **Provable failure of per-giant-step accumulator folding** (`main.tex:267`):
for `c = 2`, `R = 2`, `B = 1`, `G = 2`, folding the accumulator after each giant step disagrees
with `Wᵀ q` (overcounting giant step `g = 0` by `c = 2`). -/
theorem accumFoldAfterGiantStep_ne_transpose_mulVec :
    ∃ (W : Matrix (Fin (2 * 2)) (Fin 2) ℝ) (q : Fin (2 * 2) → ℝ),
      (fun r ↦ accumFoldAfterGiantStep (B := 1) (G := 2) W q (packIdx 0 r)) ≠
        W.transpose.mulVec q := by
  let W : Matrix (Fin (2 * 2)) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0
  let q : Fin (2 * 2) → ℝ := fun i ↦ if i.val = 0 then 1 else 0
  refine ⟨W, q, fun heq ↦ ?_⟩
  have h0 := congrFun heq 0
  have hlhs : accumFoldAfterGiantStep (B := 1) (G := 2) W q (packIdx 0 0) = 2 := by
    rw [accumFoldAfterGiantStep_packIdx]
    simp [finalFold, packedGiantInner, packedPrerotDiag, packedBabyQuery, packWindows,
      windowMask, replicateWindow, prerotDiag, matrixDiag, chunkMatrix, chunkVec, cyclicRot,
      cyclicRotNeg, packIdx, W, q, Fin.sum_univ_two]
  have hrhs : W.transpose.mulVec q 0 = 1 := by
    simp [Matrix.mulVec, dotProduct, W, q]
  linarith

/-- Alternative bad variant that folds each giant step into window `0` (masking out windows
`1, ..., c - 1`) before applying the full-ciphertext giant rotation `cyclicRot (g * B)`, then
reads window `0`. -/
def foldWindowZeroBeforeGiantRot {α : Type*} [Semiring α] {c R B G : ℕ}
    (hc : 0 < c) (W : Matrix (Fin (c * R)) (Fin R) α) (q : Fin (c * R) → α) : Fin R → α :=
  fun r ↦
    (∑ g : Fin G,
      cyclicRot (g.val * B)
        (windowMask c R ⟨0, hc⟩ * foldBroadcast (packedGiantInner (B := B) (G := G) W q g)))
      (packIdx ⟨0, hc⟩ r)

/-- **Provable failure of fold-to-window-0 before giant rotation** (`main.tex:267`):
for `c = 2`, `R = 2`, `B = 1`, `G = 2`, masking to window `0` before the full-ciphertext giant
rotation drops wrap-around slots (reading `0` from window `1`) and disagrees with `Wᵀ q`. -/
theorem foldWindowZeroBeforeGiantRot_ne_transpose_mulVec :
    ∃ (W : Matrix (Fin (2 * 2)) (Fin 2) ℝ) (q : Fin (2 * 2) → ℝ),
      foldWindowZeroBeforeGiantRot (B := 1) (G := 2) (by omega) W q ≠ W.transpose.mulVec q := by
  let W : Matrix (Fin (2 * 2)) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 1 then 1 else 0
  let q : Fin (2 * 2) → ℝ := fun i ↦ if i.val = 0 then 1 else 0
  refine ⟨W, q, fun heq ↦ ?_⟩
  have h1 := congrFun heq 1
  have hlhs : foldWindowZeroBeforeGiantRot (B := 1) (G := 2) (by omega) W q 1 = 0 := by
    simp [foldWindowZeroBeforeGiantRot, foldBroadcast, packedGiantInner, packedPrerotDiag,
      packedBabyQuery, packWindows, windowMask, replicateWindow, prerotDiag, chunkVec, cyclicRot,
      cyclicRotNeg, packIdx, W, q, Fin.sum_univ_two]
  have hrhs : W.transpose.mulVec q 1 = 1 := by
    simp [Matrix.mulVec, dotProduct, W, q]
  linarith

end PerGiantStepFoldFailure

section OptimalBabyStep

/-- Continuous BSGS rotation-cost model under `c`-chunk window packing: `c` baby steps recur per
chunk (weight `wb`) while giant steps are shared across chunks (weight `wg`) (`main.tex:267-271`).
-/
noncomputable def packedBSGSRotationCost (c R wb wg B : ℝ) : ℝ :=
  wb * c * B + wg * (R / B)

/-- Unique continuous minimizer `√(wg * R / (wb * c))` of `packedBSGSRotationCost`
(`main.tex:267-271`). -/
noncomputable def optimalBabyStep (c R wb wg : ℝ) : ℝ :=
  Real.sqrt (wg * R / (wb * c))

/-- AM-GM lower bound on packed BSGS rotation cost (`main.tex:267-271`). -/
theorem packedBSGSRotationCost_ge_min {c R wb wg B : ℝ}
    (hc : 0 < c) (hR : 0 < R) (hwb : 0 < wb) (hwg : 0 < wg) (hB : 0 < B) :
    2 * Real.sqrt (wb * wg * c * R) ≤ packedBSGSRotationCost c R wb wg B := by
  unfold packedBSGSRotationCost
  have h1 : 0 ≤ wb * c * B := by positivity
  have h2 : 0 ≤ wg * (R / B) := by positivity
  have hsq : 0 ≤ (Real.sqrt (wb * c * B) - Real.sqrt (wg * (R / B))) ^ 2 := sq_nonneg _
  have hprod : Real.sqrt (wb * c * B) * Real.sqrt (wg * (R / B)) =
      Real.sqrt (wb * wg * c * R) := by
    rw [← Real.sqrt_mul h1]
    congr 1
    field_simp [hB.ne']
  have hexp :
      (Real.sqrt (wb * c * B) - Real.sqrt (wg * (R / B))) ^ 2 =
        wb * c * B + wg * (R / B) - 2 * Real.sqrt (wb * wg * c * R) := by
    calc
      (Real.sqrt (wb * c * B) - Real.sqrt (wg * (R / B))) ^ 2
          = (Real.sqrt (wb * c * B)) ^ 2 + (Real.sqrt (wg * (R / B))) ^ 2 -
              2 * (Real.sqrt (wb * c * B) * Real.sqrt (wg * (R / B))) := by ring
      _ = wb * c * B + wg * (R / B) - 2 * Real.sqrt (wb * wg * c * R) := by
            rw [Real.sq_sqrt h1, Real.sq_sqrt h2, hprod]
  linarith

/-- The AM-GM lower bound is achieved at `B = optimalBabyStep c R wb wg`. -/
theorem packedBSGSRotationCost_at_optimal {c R wb wg : ℝ}
    (hc : 0 < c) (hR : 0 < R) (hwb : 0 < wb) (hwg : 0 < wg) :
    packedBSGSRotationCost c R wb wg (optimalBabyStep c R wb wg) =
      2 * Real.sqrt (wb * wg * c * R) := by
  unfold packedBSGSRotationCost optimalBabyStep
  have hwc : 0 ≤ wb * c := by positivity
  have hwR : 0 ≤ wg * R := by positivity
  have hleft : wb * c * Real.sqrt (wg * R / (wb * c)) = Real.sqrt (wb * wg * c * R) := by
    calc
      wb * c * Real.sqrt (wg * R / (wb * c))
          = Real.sqrt ((wb * c) ^ 2) * Real.sqrt (wg * R / (wb * c)) := by
            rw [Real.sqrt_sq hwc]
      _ = Real.sqrt ((wb * c) ^ 2 * (wg * R / (wb * c))) := by
            rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = Real.sqrt (wb * wg * c * R) := by
            congr 1
            field_simp [hwb.ne', hc.ne']
  have hright : wg * (R / Real.sqrt (wg * R / (wb * c))) = Real.sqrt (wb * wg * c * R) := by
    calc
      wg * (R / Real.sqrt (wg * R / (wb * c)))
          = Real.sqrt ((wg * R) ^ 2) / Real.sqrt (wg * R / (wb * c)) := by
            rw [← mul_div_assoc, Real.sqrt_sq hwR]
      _ = Real.sqrt ((wg * R) ^ 2 / (wg * R / (wb * c))) := by
            rw [← Real.sqrt_div (sq_nonneg _)]
      _ = Real.sqrt (wb * wg * c * R) := by
            congr 1
            field_simp [hwb.ne', hc.ne', hwg.ne', hR.ne']
  linarith

/-- Uniqueness of the optimal baby step: `packedBSGSRotationCost` attains its minimum iff
`B = optimalBabyStep c R wb wg`. -/
theorem packedBSGSRotationCost_eq_min_iff {c R wb wg B : ℝ}
    (hc : 0 < c) (hR : 0 < R) (hwb : 0 < wb) (hwg : 0 < wg) (hB : 0 < B) :
    packedBSGSRotationCost c R wb wg B = 2 * Real.sqrt (wb * wg * c * R) ↔
      B = optimalBabyStep c R wb wg := by
  constructor
  · intro heq
    have h1 : 0 ≤ wb * c * B := by positivity
    have h2 : 0 ≤ wg * (R / B) := by positivity
    have hprod : Real.sqrt (wb * c * B) * Real.sqrt (wg * (R / B)) =
        Real.sqrt (wb * wg * c * R) := by
      rw [← Real.sqrt_mul h1]
      congr 1
      field_simp [hB.ne']
    have hsq0 : (Real.sqrt (wb * c * B) - Real.sqrt (wg * (R / B))) ^ 2 = 0 := by
      unfold packedBSGSRotationCost at heq
      calc
        (Real.sqrt (wb * c * B) - Real.sqrt (wg * (R / B))) ^ 2
            = (Real.sqrt (wb * c * B)) ^ 2 + (Real.sqrt (wg * (R / B))) ^ 2 -
                2 * (Real.sqrt (wb * c * B) * Real.sqrt (wg * (R / B))) := by ring
        _ = wb * c * B + wg * (R / B) - 2 * Real.sqrt (wb * wg * c * R) := by
              rw [Real.sq_sqrt h1, Real.sq_sqrt h2, hprod]
        _ = 0 := by linarith
    have hsub : Real.sqrt (wb * c * B) = Real.sqrt (wg * (R / B)) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have heq_inner : wb * c * B = wg * (R / B) := by
      have := congrArg (· ^ 2) hsub
      rwa [Real.sq_sqrt h1, Real.sq_sqrt h2] at this
    have hBsq : B ^ 2 = wg * R / (wb * c) := by
      field_simp [hwb.ne', hc.ne', hB.ne'] at heq_inner ⊢
      linarith
    unfold optimalBabyStep
    rw [← hBsq, Real.sqrt_sq hB.le]
  · intro hBeq
    rw [hBeq]
    exact packedBSGSRotationCost_at_optimal hc hR hwb hwg

/-- **Sub-`√R` baby-step shift** (`main.tex:267-271`, Fig. 2): whenever `c > 1` chunks are packed
into one ciphertext so baby rotations recur per chunk while giant rotations are shared, the
optimal baby step sits strictly below the single-chunk textbook optimum. -/
theorem optimalBabyStep_lt_textbook {c R wb wg : ℝ}
    (hc : 1 < c) (hR : 0 < R) (hwb : 0 < wb) (hwg : 0 < wg) :
    optimalBabyStep c R wb wg < optimalBabyStep 1 R wb wg := by
  unfold optimalBabyStep
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hnum : 0 < wg * R := by positivity
  have hden1 : 0 < wb * 1 := by positivity
  have hden2 : wb * 1 < wb * c := by nlinarith
  exact div_lt_div_of_pos_left hnum hden1 hden2

/-- In the single-chunk unweighted model (`c = 1`, `wb = wg = 1`), the optimal baby step equals
the textbook `√R`. -/
theorem optimalBabyStep_one_unweighted (R : ℝ) :
    optimalBabyStep 1 R 1 1 = Real.sqrt R := by
  simp [optimalBabyStep]

/-- In the unweighted rotation-count model (`wb = wg = 1`), the packed baby-step optimum sits
strictly below the textbook `√R` whenever `c > 1` (`main.tex:267-271`). -/
theorem optimalBabyStep_unweighted_lt_sqrt {c R : ℝ} (hc : 1 < c) (hR : 0 < R) :
    optimalBabyStep c R 1 1 < Real.sqrt R := by
  have h := optimalBabyStep_lt_textbook hc hR zero_lt_one zero_lt_one
  rwa [optimalBabyStep_one_unweighted] at h

/-- Packing `c` chunks of width `R` into one ciphertext reduces projection diagonal storage from
`c * R` to `R` ciphertexts, a factor of `c` (`main.tex:260-261`). -/
theorem projection_storage_reduction_factor (c R : ℕ) (hR : R ≠ 0) :
    ((c * R : ℕ) : ℝ) / (R : ℝ) = (c : ℝ) := by
  have hR' : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR
  push_cast
  field_simp [hR']

end OptimalBabyStep

end Papers.arxiv_2608_21131
