module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sura Khalid Salsal, Eman Shaker Mahmood,
   Farah Tawfiq Abdul Hussien, Maryam Mahdi Alhusseini, Azhar Naji Alyahya, Nikolai Safiullin,
   "A High-Performance Fractal Encryption Framework and Modern Innovations for Secure Image
   Transmission", arXiv:2601.20374v1, https://arxiv.org/abs/2601.20374v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20374.ArnoldCatMap
public import Papers.arxiv_2601_20374.Fourier2D

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Block-Based Fractal Encryption Framework, Spatial Collapse, and Decryption Analysis

This module formalizes Section 4.1(d) (Pixel Shuffling), Section 4.2 Equations (5)–(8)
(Block-Based Fourier–Arnold Encryption), and Section 4.3 Equations (9)–(12) (Decryption Process)
of `arXiv:2601.20374`.

## Main definitions

* `Papers.arxiv_2601_20374.pixelShuffle` / `pixelUnshuffle` / `pixelUnshuffleLiteral`: pixel
  permutation (Equations (4) and (8)), its exact inverse, and the literal Equation (9) formula.
* `Papers.arxiv_2601_20374.blockIndexEquiv`, `splitBlocks`, `combineBlocks`: bijective
  partitioning of an `(r * b) × (c * b)` image into `r × c` non-overlapping `b × b` blocks
  (Equations (5) and (12)).
* `Papers.arxiv_2601_20374.blockEncrypt` / `blockEncryptPush`: single-block encryption
  `IDFT ∘ ArnoldCatMap^iters ∘ DFT` under pullback and pushforward conventions (Equations (5)–(7)).
* `Papers.arxiv_2601_20374.blockDecrypt`, `blockDecryptProse`, `blockDecryptLiteral`:
  canonical conjugate decryption (`IDFT ∘ T⁻¹ ∘ DFT`), Section 4.3 prose decryption
  (`DFT ∘ T⁻¹ ∘ IDFT`), and literal Equations (10)–(12) (`T⁻¹ ∘ IDFT`).
* `Papers.arxiv_2601_20374.fractalEncrypt`, `fractalDecrypt`, `effectivePerm`: full image
  encryption/decryption pipeline and its exact effective spatial coordinate permutation.

## Main results

* `blockEncrypt_eq_spatial_perm` / `blockEncryptPush_eq_spatial_perm`: **Exact Spatial-Domain
  Collapse**, proving `IDFT ∘ T_A^k ∘ DFT` equals exact spatial coordinate permutation by `A⁻ᵏ`
  (or `A^k` under pushforward).
* `fractalEncrypt_eq_comp_effectivePerm`: the entire encryption pipeline (Equations (5)–(8))
  collapses to a pure coordinate permutation `I ↦ I ∘ effectivePerm`.
* `fractalDecrypt_fractalEncrypt` / `fractalDecryptProse_fractalEncrypt`: exact lossless
  decryption under both canonical conjugate decryption and Section 4.3's prose transform order,
  together with `blockDecryptProse_fails_for_nonlinear_perm` isolating linearity of the Arnold Cat
  Map as the exact reason the prose order works.
* `pixelUnshuffleLiteral_counterexample` and `blockDecryptLiteral_counterexample`: concrete
  counterexamples documenting the index-direction and missing-transform discrepancies in literal
  Equations (9) and (10)–(12).
* `fractalEncrypt_isReal`, `fractalEncrypt_sum_eq`, `fractalEncrypt_norm_sq_eq`: real-value
  closure, mean/sum invariance, and `ℓ²` energy conservation.
-/

public section

namespace Papers.arxiv_2601_20374

open Finset Matrix

section PixelShuffling

/-- Pixel shuffling by a permutation `P`: `I_shuffled(i) = I(P(i))`
(Section 4.1(d) and Section 4.2(g), Equation (8)). -/
def pixelShuffle {ι α : Type*} (P : Equiv.Perm ι) (I : ι → α) : ι → α :=
  fun i ↦ I (P i)

/-- Exact inverse pixel shuffling: `I_unshuffled(i) = I_encrypted(P⁻¹(i))`, equivalently
`I_unshuffled(P(i)) = I_encrypted(i)` (sharp repair of Equation (9)). -/
def pixelUnshuffle {ι α : Type*} (P : Equiv.Perm ι) (I : ι → α) : ι → α :=
  fun i ↦ I (P.symm i)

/-- Pointwise evaluation of `pixelShuffle`. -/
@[simp]
theorem pixelShuffle_apply {ι α : Type*} (P : Equiv.Perm ι) (I : ι → α) (i : ι) :
    pixelShuffle P I i = I (P i) := by
  rfl

/-- Pointwise evaluation of `pixelUnshuffle`. -/
@[simp]
theorem pixelUnshuffle_apply {ι α : Type*} (P : Equiv.Perm ι) (I : ι → α) (i : ι) :
    pixelUnshuffle P I i = I (P.symm i) := by
  rfl

/-- Exact left-inversion of pixel shuffling. -/
@[simp]
theorem pixelUnshuffle_pixelShuffle {ι α : Type*} (P : Equiv.Perm ι) (I : ι → α) :
    pixelUnshuffle P (pixelShuffle P I) = I := by
  ext i
  simp [pixelUnshuffle, pixelShuffle]

/-- Exact right-inversion of pixel shuffling. -/
@[simp]
theorem pixelShuffle_pixelUnshuffle {ι α : Type*} (P : Equiv.Perm ι) (I : ι → α) :
    pixelShuffle P (pixelUnshuffle P I) = I := by
  ext i
  simp [pixelUnshuffle, pixelShuffle]

/-- Literal Equation (9) (Section 4.3(a)): `I_unshuffled(P⁻¹(i)) = I_encrypted(i)`, which forces
`I_unshuffled(j) = I_encrypted(P(j))`. -/
def pixelUnshuffleLiteral {ι α : Type*} (P : Equiv.Perm ι) (I : ι → α) : ι → α :=
  fun j ↦ I (P j)

/-- Verification that `pixelUnshuffleLiteral` satisfies the literal identity of Equation (9):
`I_unshuffled(P⁻¹(i)) = I_encrypted(i)`. -/
theorem pixelUnshuffleLiteral_spec {ι α : Type*} (P : Equiv.Perm ι) (I : ι → α) (i : ι) :
    pixelUnshuffleLiteral P I (P.symm i) = I i := by
  simp [pixelUnshuffleLiteral]

/-- Composing literal Equation (9) after Equation (8) applies `P` twice (`I ∘ P²`) rather than
inverting `P`. -/
theorem pixelUnshuffleLiteral_pixelShuffle {ι α : Type*} (P : Equiv.Perm ι) (I : ι → α) (i : ι) :
    pixelUnshuffleLiteral P (pixelShuffle P I) i = I (P (P i)) := by
  rfl

/-- Literal Equation (9) recovers `I` from `pixelShuffle P I` if and only if `I` is `P²`-invariant.
-/
theorem pixelUnshuffleLiteral_eq_self_iff {ι α : Type*} (P : Equiv.Perm ι) (I : ι → α) :
    pixelUnshuffleLiteral P (pixelShuffle P I) = I ↔ ∀ i, I (P (P i)) = I i :=
  ⟨fun h i ↦ congr_fun h i, fun h ↦ funext h⟩

/-- Concrete counterexample on a `2 × 2` real-valued image showing that literal Equation (9)
(Section 4.3(a)) fails to invert Equation (8) whenever the pixel permutation `P` is not an
involution (here, a 3-cycle on `(ZMod 2)²`). -/
theorem pixelUnshuffleLiteral_counterexample :
    ∃ (P : Equiv.Perm (ZMod 2 × ZMod 2)) (I : ZMod 2 × ZMod 2 → ℂ),
      (∀ p, (I p).im = 0) ∧ pixelUnshuffleLiteral P (pixelShuffle P I) ≠ I := by
  let P : Equiv.Perm (ZMod 2 × ZMod 2) :=
    Equiv.swap ((0 : ZMod 2), (0 : ZMod 2)) ((0 : ZMod 2), (1 : ZMod 2)) *
      Equiv.swap ((0 : ZMod 2), (1 : ZMod 2)) ((1 : ZMod 2), (0 : ZMod 2))
  let I : ZMod 2 × ZMod 2 → ℂ := fun p ↦ if p = (0, 0) then 0 else if p = (1, 0) then 1 else 2
  refine ⟨P, I, fun p ↦ by simp only [I]; split_ifs <;> simp, fun h ↦ ?_⟩
  have h00 := congr_fun h (0, 0)
  have hval : P (P (0, 0)) = (1, 0) := by decide
  rw [pixelUnshuffleLiteral_pixelShuffle, hval] at h00
  have hne : ((1 : ZMod 2), (0 : ZMod 2)) ≠ ((0 : ZMod 2), (0 : ZMod 2)) := by decide
  simp only [I, ↓reduceIte, hne] at h00
  norm_num at h00

end PixelShuffling

section BlockPartition

/-- Partitioning a 1D index set `ZMod (k * b)` into `k` contiguous blocks of size `b`. -/
def axisBlockEquiv (k b : ℕ) [NeZero k] [NeZero b] : ZMod (k * b) ≃ Fin k × ZMod b where
  toFun x :=
    (⟨x.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (ZMod.val_lt x) (mul_comm k b))⟩,
      ((x.val % b : ℕ) : ZMod b))
  invFun p := (((p.1.val * b + p.2.val : ℕ)) : ZMod (k * b))
  left_inv x := by
    dsimp only
    have hlt : x.val % b < b := Nat.mod_lt x.val (NeZero.pos b)
    rw [ZMod.val_cast_of_lt hlt, Nat.div_add_mod']
    exact ZMod.natCast_zmod_val x
  right_inv p := by
    rcases p with ⟨q, r⟩
    have hb : 0 < b := NeZero.pos b
    have hr : r.val < b := ZMod.val_lt r
    have hbound : q.val * b + r.val < k * b := by
      have hq : q.val + 1 ≤ k := q.isLt
      calc
        q.val * b + r.val < q.val * b + b := Nat.add_lt_add_left hr _
        _ = (q.val + 1) * b := by ring
        _ ≤ k * b := Nat.mul_le_mul_right b hq
    dsimp only
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      rw [ZMod.val_cast_of_lt hbound, mul_comm q.val b, Nat.mul_add_div hb,
        Nat.div_eq_of_lt hr, add_zero]
    · dsimp only
      rw [ZMod.val_cast_of_lt hbound, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr,
        ZMod.natCast_zmod_val]

/-- Bijective decomposition of an `(r * b) × (c * b)` image grid into `r × c` non-overlapping
`b × b` blocks (Section 4.2(a) and Equation (12)). -/
def blockIndexEquiv (r c b : ℕ) [NeZero r] [NeZero c] [NeZero b] :
    (ZMod (r * b) × ZMod (c * b)) ≃ (Fin r × Fin c) × (ZMod b × ZMod b) :=
  (Equiv.prodCongr (axisBlockEquiv r b) (axisBlockEquiv c b)).trans
    (Equiv.prodProdProdComm (Fin r) (ZMod b) (Fin c) (ZMod b))

/-- Split an `(r * b) × (c * b)` image into `r × c` non-overlapping `b × b` blocks
(Section 4.2(a)). -/
def splitBlocks {α : Type*} (r c b : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (I : ZMod (r * b) × ZMod (c * b) → α) :
    (Fin r × Fin c) → (ZMod b × ZMod b → α) :=
  fun blk loc ↦ I ((blockIndexEquiv r c b).symm (blk, loc))

/-- Recombine `r × c` blocks of size `b × b` into an `(r * b) × (c * b)` image
(Section 4.3(j), Equation (12)). -/
def combineBlocks {α : Type*} (r c b : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (B : (Fin r × Fin c) → (ZMod b × ZMod b → α)) :
    ZMod (r * b) × ZMod (c * b) → α :=
  fun p ↦ B (blockIndexEquiv r c b p).1 (blockIndexEquiv r c b p).2

/-- Recombining split blocks recovers the original image identically. -/
@[simp]
theorem combineBlocks_splitBlocks {α : Type*} (r c b : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (I : ZMod (r * b) × ZMod (c * b) → α) :
    combineBlocks r c b (splitBlocks r c b I) = I := by
  ext p
  simp [combineBlocks, splitBlocks]

/-- Splitting recombined blocks recovers the block array identically. -/
@[simp]
theorem splitBlocks_combineBlocks {α : Type*} (r c b : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (B : (Fin r × Fin c) → (ZMod b × ZMod b → α)) :
    splitBlocks r c b (combineBlocks r c b B) = B := by
  ext blk loc
  simp [combineBlocks, splitBlocks]

end BlockPartition

section BlockLevelCipher

/-- Agreement between `arnoldCatMap b` and `matApply (arnoldMatrixZMod b)`. -/
theorem arnoldCatMap_eq_matApply (b : ℕ) (p : ZMod b × ZMod b) :
    arnoldCatMap b p = matApply (arnoldMatrixZMod b) p := by
  ext <;>
    simp only [arnoldCatMap_apply, matApply_fst, matApply_snd,
      arnoldMatrixZMod_00, arnoldMatrixZMod_01, arnoldMatrixZMod_10, arnoldMatrixZMod_11] <;>
    ring

/-- Agreement between `(arnoldCatMap b).symm` and `matApply (arnoldInvMatrixZMod b)`. -/
theorem arnoldCatMap_symm_eq_matApply (b : ℕ) (p : ZMod b × ZMod b) :
    (arnoldCatMap b).symm p = matApply (arnoldInvMatrixZMod b) p := by
  ext <;>
    simp only [arnoldCatMap_symm_apply, matApply_fst, matApply_snd,
      arnoldInvMatrixZMod_00, arnoldInvMatrixZMod_01, arnoldInvMatrixZMod_10,
      arnoldInvMatrixZMod_11] <;>
    ring

/-- Agreement between `(arnoldCatMap b) ^ k` and `matApply ((arnoldMatrixZMod b) ^ k)`. -/
theorem arnoldCatMap_pow_eq_matApply (b k : ℕ) (p : ZMod b × ZMod b) :
    ((arnoldCatMap b) ^ k) p = matApply ((arnoldMatrixZMod b) ^ k) p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, arnoldCatMap_eq_matApply, pow_succ', matApply_mul]

/-- Agreement between `((arnoldCatMap b).symm) ^ k` and `matApply ((arnoldInvMatrixZMod b) ^ k)`. -/
theorem arnoldCatMap_symm_pow_eq_matApply (b k : ℕ) (p : ZMod b × ZMod b) :
    (((arnoldCatMap b).symm) ^ k) p = matApply ((arnoldInvMatrixZMod b) ^ k) p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, arnoldCatMap_symm_eq_matApply, pow_succ',
      matApply_mul]

/-- Single-block Fourier–Arnold encryption (Equations (5)–(7), pullback frequency scrambling):
`B_encrypted = IDFT(DFT(B) ∘ ArnoldCatMap^iters)`. -/
noncomputable def blockEncrypt (b iters : ℕ) [NeZero b] (B : ZMod b × ZMod b → ℂ) :
    ZMod b × ZMod b → ℂ :=
  idft2D (fun u ↦ dft2D B (((arnoldCatMap b) ^ iters) u))

/-- Single-block Fourier–Arnold encryption under the pushforward frequency-scrambling convention:
`B_encrypted = IDFT(DFT(B) ∘ ArnoldCatMap^{-iters})`. -/
noncomputable def blockEncryptPush (b iters : ℕ) [NeZero b] (B : ZMod b × ZMod b → ℂ) :
    ZMod b × ZMod b → ℂ :=
  idft2D (fun u ↦ dft2D B ((((arnoldCatMap b).symm) ^ iters) u))

/-- **Exact Spatial-Domain Collapse Theorem (Pullback Convention)**:
because the Arnold Cat Map is a symmetric unimodular linear automorphism on `(ZMod b)²`,
conjugating `iters` iterations by the 2D DFT collapses identically to the spatial permutation
`B ↦ B ∘ ArnoldCatMap^{-iters}`. -/
theorem blockEncrypt_eq_spatial_perm (b iters : ℕ) [NeZero b] (B : ZMod b × ZMod b → ℂ)
    (p : ZMod b × ZMod b) :
    blockEncrypt b iters B p = B ((((arnoldCatMap b).symm) ^ iters) p) := by
  unfold blockEncrypt
  have hfreq : (fun u ↦ dft2D B (((arnoldCatMap b) ^ iters) u)) =
      fun u ↦ dft2D B (matApply ((arnoldMatrixZMod b) ^ iters) u) := by
    ext u
    rw [arnoldCatMap_pow_eq_matApply]
  rw [hfreq,
    idft2D_comp_dft2D_matApply_symm
      ((arnoldMatrixZMod b) ^ iters) ((arnoldInvMatrixZMod b) ^ iters)
      (arnoldInvMatrixZMod_pow_mul b iters) (arnoldMatrixZMod_pow_mul_inv b iters)
      (arnoldInvMatrixZMod_pow_transpose b iters),
    ← arnoldCatMap_symm_pow_eq_matApply]

/-- **Exact Spatial-Domain Collapse Theorem (Pushforward Convention)**:
under pushforward frequency scrambling, `IDFT ∘ T_A^{-k} ∘ DFT` collapses identically to the
spatial forward Arnold Cat Map `B ↦ B ∘ ArnoldCatMap^iters`. -/
theorem blockEncryptPush_eq_spatial_perm (b iters : ℕ) [NeZero b] (B : ZMod b × ZMod b → ℂ)
    (p : ZMod b × ZMod b) :
    blockEncryptPush b iters B p = B (((arnoldCatMap b) ^ iters) p) := by
  unfold blockEncryptPush
  have hfreq : (fun u ↦ dft2D B ((((arnoldCatMap b).symm) ^ iters) u)) =
      fun u ↦ dft2D B (matApply ((arnoldInvMatrixZMod b) ^ iters) u) := by
    ext u
    rw [arnoldCatMap_symm_pow_eq_matApply]
  rw [hfreq,
    idft2D_comp_dft2D_matApply_symm
      ((arnoldInvMatrixZMod b) ^ iters) ((arnoldMatrixZMod b) ^ iters)
      (arnoldMatrixZMod_pow_mul_inv b iters) (arnoldInvMatrixZMod_pow_mul b iters)
      (arnoldMatrixZMod_pow_transpose b iters),
    ← arnoldCatMap_pow_eq_matApply]

/-- Canonical conjugate block decryption: `IDFT(DFT(C) ∘ ArnoldCatMap^{-iters})`. -/
noncomputable def blockDecrypt (b iters : ℕ) [NeZero b] (C : ZMod b × ZMod b → ℂ) :
    ZMod b × ZMod b → ℂ :=
  idft2D (fun u ↦ dft2D C ((((arnoldCatMap b).symm) ^ iters) u))

/-- Section 4.3 prose block decryption:
`DFT(IDFT(C) ∘ ArnoldCatMap^{-iters})` ("IFFT → inverse Arnold Cat Map → reverse IFFT"). -/
noncomputable def blockDecryptProse (b iters : ℕ) [NeZero b] (C : ZMod b × ZMod b → ℂ) :
    ZMod b × ZMod b → ℂ :=
  dft2D (fun u ↦ idft2D C ((((arnoldCatMap b).symm) ^ iters) u))

/-- Literal Equations (10)–(12) block decryption (Section 4.3(h)–(j)), which omits the final
transform back to the spatial domain: `IDFT(C) ∘ ArnoldCatMap^{-iters}`. -/
noncomputable def blockDecryptLiteral (b iters : ℕ) [NeZero b] (C : ZMod b × ZMod b → ℂ) :
    ZMod b × ZMod b → ℂ :=
  fun u ↦ idft2D C ((((arnoldCatMap b).symm) ^ iters) u)

private lemma arnoldCatMap_pow_mul_symm_pow (b iters : ℕ) :
    (arnoldCatMap b) ^ iters * ((arnoldCatMap b).symm) ^ iters = 1 := by
  change (arnoldCatMap b) ^ iters * ((arnoldCatMap b)⁻¹) ^ iters = 1
  rw [inv_pow, mul_inv_cancel]

private lemma arnoldCatMap_symm_pow_mul_pow (b iters : ℕ) :
    ((arnoldCatMap b).symm) ^ iters * (arnoldCatMap b) ^ iters = 1 := by
  change ((arnoldCatMap b)⁻¹) ^ iters * (arnoldCatMap b) ^ iters = 1
  rw [inv_pow, inv_mul_cancel]

/-- Exact left-inversion of `blockEncrypt` by canonical `blockDecrypt`. -/
@[simp]
theorem blockDecrypt_blockEncrypt (b iters : ℕ) [NeZero b] (B : ZMod b × ZMod b → ℂ) :
    blockDecrypt b iters (blockEncrypt b iters B) = B := by
  unfold blockDecrypt blockEncrypt
  rw [dft2D_idft2D]
  have hid : (fun u ↦ dft2D B (((arnoldCatMap b) ^ iters) ((((arnoldCatMap b).symm) ^ iters) u))) =
      dft2D B := by
    ext u
    change dft2D B (((arnoldCatMap b) ^ iters * ((arnoldCatMap b).symm) ^ iters) u) = dft2D B u
    rw [arnoldCatMap_pow_mul_symm_pow]
    rfl
  rw [hid, idft2D_dft2D]

/-- Exact right-inversion of `blockDecrypt` by `blockEncrypt`. -/
@[simp]
theorem blockEncrypt_blockDecrypt (b iters : ℕ) [NeZero b] (C : ZMod b × ZMod b → ℂ) :
    blockEncrypt b iters (blockDecrypt b iters C) = C := by
  unfold blockEncrypt blockDecrypt
  rw [dft2D_idft2D]
  have hid : (fun u ↦ dft2D C ((((arnoldCatMap b).symm) ^ iters) (((arnoldCatMap b) ^ iters) u))) =
      dft2D C := by
    ext u
    change dft2D C ((((arnoldCatMap b).symm) ^ iters * (arnoldCatMap b) ^ iters) u) = dft2D C u
    rw [arnoldCatMap_symm_pow_mul_pow]
    rfl
  rw [hid, idft2D_dft2D]

/-- **Linearity Miracle of Section 4.3 Prose Decryption**:
because every iterate of the inverse Arnold Cat Map commutes with point reflection `u ↦ -u`,
Section 4.3's prose order `DFT ∘ T⁻¹ ∘ IDFT` agrees identically with canonical conjugate
decryption `IDFT ∘ T⁻¹ ∘ DFT`. -/
theorem blockDecryptProse_eq_blockDecrypt (b iters : ℕ) [NeZero b] (C : ZMod b × ZMod b → ℂ) :
    blockDecryptProse b iters C = blockDecrypt b iters C := by
  ext p
  unfold blockDecryptProse blockDecrypt
  have h1 : (fun u ↦ idft2D C ((((arnoldCatMap b).symm) ^ iters) u)) =
      ((b * b : ℂ))⁻¹ • (fun u ↦ dft2D C ((((arnoldCatMap b).symm) ^ iters) (-u))) := by
    ext u
    simp only [Pi.smul_apply, smul_eq_mul, idft2D_eq_inv_mul_dft2D_neg,
      arnoldCatMap_symm_pow_neg]
  rw [h1, map_smul, Pi.smul_apply, smul_eq_mul,
    dft2D_comp_neg (fun u ↦ dft2D C ((((arnoldCatMap b).symm) ^ iters) u)) p,
    idft2D_eq_inv_mul_dft2D_neg]

/-- Section 4.3 prose decryption (`DFT ∘ ArnoldCatMap^{-iters} ∘ IDFT`) exactly recovers `B`. -/
theorem blockDecryptProse_blockEncrypt (b iters : ℕ) [NeZero b] (B : ZMod b × ZMod b → ℂ) :
    blockDecryptProse b iters (blockEncrypt b iters B) = B := by
  rw [blockDecryptProse_eq_blockDecrypt, blockDecrypt_blockEncrypt]

/-- **Sharpness of Prose Decryption**: for a general nonlinear frequency bijection `T` that does
not commute with point reflection `u ↦ -u`, the Section 4.3 prose order `DFT ∘ T⁻¹ ∘ IDFT` fails
to invert `IDFT ∘ T ∘ DFT`, isolating linearity of the Arnold Cat Map as essential. -/
theorem blockDecryptProse_fails_for_nonlinear_perm :
    ∃ (T : Equiv.Perm (ZMod 3 × ZMod 3)) (B : ZMod 3 × ZMod 3 → ℂ),
      (∀ p, (B p).im = 0) ∧
      dft2D (fun u ↦ idft2D (idft2D (fun w ↦ dft2D B (T w))) (T.symm u)) ≠ B := by
  let T : Equiv.Perm (ZMod 3 × ZMod 3) :=
    Equiv.swap ((0 : ZMod 3), (0 : ZMod 3)) ((1 : ZMod 3), (0 : ZMod 3))
  let B : ZMod 3 × ZMod 3 → ℂ := fun p ↦ if p.2 = 0 then 4 else 1
  refine ⟨T, B, fun p ↦ by simp only [B]; split_ifs <;> simp, fun h ↦ ?_⟩
  have hidft := congr_arg (idft2D (N := 3) (M := 3)) h
  rw [idft2D_dft2D] at hidft
  have h00 := congr_fun hidft (0, 0)
  rw [idft2D_idft2D, idft2D_eq_inv_mul_dft2D_neg] at h00
  have hT : T (-(T.symm ((0 : ZMod 3), (0 : ZMod 3)))) = ((2 : ZMod 3), (0 : ZMod 3)) := by
    decide
  rw [hT, Prod.neg_mk, neg_zero] at h00
  have hdft0 : dft2D B ((0 : ZMod 3), (0 : ZMod 3)) = 18 := by
    rw [dft2D_apply_zero, Fintype.sum_prod_type]
    have hinner : ∀ x : ZMod 3, (∑ y : ZMod 3, B (x, y)) = 6 := fun x ↦ by
      rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
      have h01 : (0 : ZMod 3) ≠ 1 := by decide
      have h02 : (0 : ZMod 3) ≠ 2 := by decide
      have h12 : (1 : ZMod 3) ≠ 2 := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12,
        or_self, not_false_eq_true, Finset.sum_singleton, B, ↓reduceIte, h01.symm, h02.symm]
      norm_num
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    norm_num
  have hdft2 : dft2D B ((2 : ZMod 3), (0 : ZMod 3)) = 0 := by
    rw [dft2D_apply]
    have hsep : ∀ x : ZMod 3,
        (∑ y : ZMod 3, B (x, y) * (fourierChar (-(x * 2)) * fourierChar (-(y * 0)))) =
          fourierChar (-(x * 2)) * ∑ y : ZMod 3, B (0, y) := fun x ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [B, mul_zero, neg_zero, fourierChar_zero, mul_one]
      ring
    simp_rw [hsep, ← Finset.sum_mul]
    have hsumx : (∑ x : ZMod 3, fourierChar (-(x * 2))) = 0 := by
      have heq : (∑ x : ZMod 3, fourierChar (-(x * 2))) =
          ∑ x : ZMod 3, fourierChar (((-2 : ZMod 3)) * x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1
        ring
      rw [heq, sum_fourierChar_mul]
      have hne : (-2 : ZMod 3) ≠ 0 := by decide
      simp [hne]
    rw [hsumx, zero_mul]
  rw [hdft2, hdft0] at h00
  norm_num at h00

/-- Literal Equations (10)–(12) (`blockDecryptLiteral`) applied to `blockEncrypt` produces
`idft2D B` (in the frequency domain) rather than `B`. -/
theorem blockDecryptLiteral_blockEncrypt (b iters : ℕ) [NeZero b] (B : ZMod b × ZMod b → ℂ) :
    blockDecryptLiteral b iters (blockEncrypt b iters B) = idft2D B := by
  ext u
  unfold blockDecryptLiteral blockEncrypt
  rw [idft2D_idft2D, arnoldCatMap_pow_neg]
  have hcancel :
      ((arnoldCatMap b) ^ iters) ((((arnoldCatMap b).symm) ^ iters) u) = u := by
    change (((arnoldCatMap b) ^ iters * ((arnoldCatMap b).symm) ^ iters) u) = u
    rw [arnoldCatMap_pow_mul_symm_pow]
    rfl
  rw [hcancel, idft2D_eq_inv_mul_dft2D_neg]

/-- Concrete counterexample on a non-constant real `2 × 2` block showing that literal Equations
(10)–(12) (Section 4.3(h)–(j), omitting the final inverse transform) fail to recover `B`. -/
theorem blockDecryptLiteral_counterexample :
    ∃ B : ZMod 2 × ZMod 2 → ℂ,
      (∀ p, (B p).im = 0) ∧ blockDecryptLiteral 2 1 (blockEncrypt 2 1 B) ≠ B := by
  let B : ZMod 2 × ZMod 2 → ℂ := fun p ↦ if p = (0, 0) then 4 else 0
  refine ⟨B, fun p ↦ by simp only [B]; split_ifs <;> simp, fun h ↦ ?_⟩
  rw [blockDecryptLiteral_blockEncrypt] at h
  have h00 := congr_fun h (0, 0)
  rw [idft2D_apply] at h00
  have hsum :
      (∑ u : ZMod 2, ∑ v : ZMod 2, B (u, v) * (fourierChar (u * 0) * fourierChar (v * 0))) = 4 := by
    have hprod :
        (∑ u : ZMod 2, ∑ v : ZMod 2, B (u, v) * (fourierChar (u * 0) * fourierChar (v * 0))) =
          ∑ p : ZMod 2 × ZMod 2, B p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by simp
    rw [hprod]
    simp [B]
  rw [hsum] at h00
  norm_num [B] at h00

/-- Block DC/mean conservation: single-block encryption preserves the sum of pixel intensities. -/
theorem blockEncrypt_sum_eq (b iters : ℕ) [NeZero b] (B : ZMod b × ZMod b → ℂ) :
    ∑ p : ZMod b × ZMod b, blockEncrypt b iters B p = ∑ p : ZMod b × ZMod b, B p := by
  unfold blockEncrypt
  rw [sum_idft2D, arnoldCatMap_pow_zero, dft2D_apply_zero]

/-- Block energy conservation (Parseval): single-block encryption preserves `ℓ²` norm squared. -/
theorem blockEncrypt_norm_sq_eq (b iters : ℕ) [NeZero b] (B : ZMod b × ZMod b → ℂ) :
    ∑ p : ZMod b × ZMod b, ‖blockEncrypt b iters B p‖ ^ 2 =
      ∑ p : ZMod b × ZMod b, ‖B p‖ ^ 2 := by
  simp_rw [blockEncrypt_eq_spatial_perm]
  exact Fintype.sum_equiv (((arnoldCatMap b).symm) ^ iters) _ _ fun _ ↦ rfl

end BlockLevelCipher

section FullPipeline

/-- Full image fractal encryption pipeline (Section 4.2, Equations (5)–(8)):
split into `b × b` blocks, apply `blockEncrypt b iters` to each block, recombine, and shuffle
pixels with `P`. -/
noncomputable def fractalEncrypt (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (I : ZMod (r * b) × ZMod (c * b) → ℂ) :
    ZMod (r * b) × ZMod (c * b) → ℂ :=
  pixelShuffle P
    (combineBlocks r c b fun blk ↦ blockEncrypt b iters (splitBlocks r c b I blk))

/-- Full image fractal encryption pipeline under the pushforward frequency-scrambling convention. -/
noncomputable def fractalEncryptPush (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (I : ZMod (r * b) × ZMod (c * b) → ℂ) :
    ZMod (r * b) × ZMod (c * b) → ℂ :=
  pixelShuffle P
    (combineBlocks r c b fun blk ↦ blockEncryptPush b iters (splitBlocks r c b I blk))

/-- Full image fractal decryption pipeline (canonical conjugate decryption + exact inverse pixel
shuffling). -/
noncomputable def fractalDecrypt (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (C : ZMod (r * b) × ZMod (c * b) → ℂ) :
    ZMod (r * b) × ZMod (c * b) → ℂ :=
  combineBlocks r c b fun blk ↦ blockDecrypt b iters (splitBlocks r c b (pixelUnshuffle P C) blk)

/-- Full image fractal decryption pipeline using Section 4.3's prose transform order
(`DFT ∘ ArnoldCatMap^{-iters} ∘ IDFT`) with exact inverse pixel shuffling. -/
noncomputable def fractalDecryptProse (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (C : ZMod (r * b) × ZMod (c * b) → ℂ) :
    ZMod (r * b) × ZMod (c * b) → ℂ :=
  combineBlocks r c b fun blk ↦
    blockDecryptProse b iters (splitBlocks r c b (pixelUnshuffle P C) blk)

/-- Effective spatial coordinate permutation induced by the entire fractal encryption pipeline
`fractalEncrypt` (combining block-local spatial Arnold Cat Map and global pixel shuffle `P`). -/
def effectivePerm (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b))) :
    Equiv.Perm (ZMod (r * b) × ZMod (c * b)) :=
  P.trans
    ((blockIndexEquiv r c b).trans
      ((Equiv.prodCongr (Equiv.refl (Fin r × Fin c)) (((arnoldCatMap b).symm) ^ iters)).trans
        (blockIndexEquiv r c b).symm))

/-- Effective spatial coordinate permutation induced by `fractalEncryptPush`. -/
def effectivePermPush (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b))) :
    Equiv.Perm (ZMod (r * b) × ZMod (c * b)) :=
  P.trans
    ((blockIndexEquiv r c b).trans
      ((Equiv.prodCongr (Equiv.refl (Fin r × Fin c)) ((arnoldCatMap b) ^ iters)).trans
        (blockIndexEquiv r c b).symm))

/-- **Main Spatial-Permutation Collapse Theorem**:
the entire fractal encryption algorithm (Equations (5)–(8)) reduces identically to precomposition
with the coordinate permutation `effectivePerm r c b iters P`. -/
theorem fractalEncrypt_eq_comp_effectivePerm (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (I : ZMod (r * b) × ZMod (c * b) → ℂ) (p : ZMod (r * b) × ZMod (c * b)) :
    fractalEncrypt r c b iters P I p = I (effectivePerm r c b iters P p) := by
  unfold fractalEncrypt pixelShuffle combineBlocks splitBlocks effectivePerm
  dsimp only
  rw [blockEncrypt_eq_spatial_perm]
  rfl

/-- **Main Spatial-Permutation Collapse Theorem (Pushforward Convention)**:
under pushforward frequency scrambling, `fractalEncryptPush` also reduces identically to a pure
coordinate permutation. -/
theorem fractalEncryptPush_eq_comp_effectivePermPush (r c b iters : ℕ)
    [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (I : ZMod (r * b) × ZMod (c * b) → ℂ) (p : ZMod (r * b) × ZMod (c * b)) :
    fractalEncryptPush r c b iters P I p = I (effectivePermPush r c b iters P p) := by
  unfold fractalEncryptPush pixelShuffle combineBlocks splitBlocks effectivePermPush
  dsimp only
  rw [blockEncryptPush_eq_spatial_perm]
  rfl

/-- Exact lossless decryption of `fractalEncrypt` by `fractalDecrypt`. -/
@[simp]
theorem fractalDecrypt_fractalEncrypt (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (I : ZMod (r * b) × ZMod (c * b) → ℂ) :
    fractalDecrypt r c b iters P (fractalEncrypt r c b iters P I) = I := by
  unfold fractalDecrypt fractalEncrypt
  rw [pixelUnshuffle_pixelShuffle, splitBlocks_combineBlocks]
  simp_rw [blockDecrypt_blockEncrypt]
  exact combineBlocks_splitBlocks r c b I

/-- Exact right-inversion of `fractalDecrypt` by `fractalEncrypt`. -/
@[simp]
theorem fractalEncrypt_fractalDecrypt (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (C : ZMod (r * b) × ZMod (c * b) → ℂ) :
    fractalEncrypt r c b iters P (fractalDecrypt r c b iters P C) = C := by
  unfold fractalEncrypt fractalDecrypt
  rw [splitBlocks_combineBlocks]
  simp_rw [blockEncrypt_blockDecrypt]
  rw [combineBlocks_splitBlocks, pixelShuffle_pixelUnshuffle]

/-- Exact lossless decryption of `fractalEncrypt` using Section 4.3's prose transform order. -/
theorem fractalDecryptProse_fractalEncrypt (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (I : ZMod (r * b) × ZMod (c * b) → ℂ) :
    fractalDecryptProse r c b iters P (fractalEncrypt r c b iters P I) = I := by
  unfold fractalDecryptProse
  simp_rw [blockDecryptProse_eq_blockDecrypt]
  exact fractalDecrypt_fractalEncrypt r c b iters P I

/-- Real-valued images remain strictly real-valued under `fractalEncrypt`. -/
theorem fractalEncrypt_isReal (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    {I : ZMod (r * b) × ZMod (c * b) → ℂ} (hI : ∀ p, (I p).im = 0)
    (p : ZMod (r * b) × ZMod (c * b)) :
    (fractalEncrypt r c b iters P I p).im = 0 := by
  rw [fractalEncrypt_eq_comp_effectivePerm]
  exact hI _

/-- `fractalEncrypt` commutes with real-to-complex embedding `Complex.ofReal`. -/
theorem fractalEncrypt_ofReal (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (I : ZMod (r * b) × ZMod (c * b) → ℝ) (p : ZMod (r * b) × ZMod (c * b)) :
    fractalEncrypt r c b iters P (fun q ↦ (I q : ℂ)) p =
      ((I (effectivePerm r c b iters P p) : ℝ) : ℂ) :=
  fractalEncrypt_eq_comp_effectivePerm r c b iters P (fun q ↦ (I q : ℂ)) p

/-- Global pixel-sum invariance under `fractalEncrypt`. -/
theorem fractalEncrypt_sum_eq (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (I : ZMod (r * b) × ZMod (c * b) → ℂ) :
    ∑ p : ZMod (r * b) × ZMod (c * b), fractalEncrypt r c b iters P I p =
      ∑ p : ZMod (r * b) × ZMod (c * b), I p := by
  simp_rw [fractalEncrypt_eq_comp_effectivePerm]
  exact Fintype.sum_equiv (effectivePerm r c b iters P) _ _ fun _ ↦ rfl

/-- Global `ℓ²` energy conservation under `fractalEncrypt`. -/
theorem fractalEncrypt_norm_sq_eq (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (I : ZMod (r * b) × ZMod (c * b) → ℂ) :
    ∑ p : ZMod (r * b) × ZMod (c * b), ‖fractalEncrypt r c b iters P I p‖ ^ 2 =
      ∑ p : ZMod (r * b) × ZMod (c * b), ‖I p‖ ^ 2 := by
  simp_rw [fractalEncrypt_eq_comp_effectivePerm]
  exact Fintype.sum_equiv (effectivePerm r c b iters P) _ _ fun _ ↦ rfl

/-- Additivity of `fractalEncrypt` (`ℂ`-linearity). -/
theorem fractalEncrypt_add (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (I₁ I₂ : ZMod (r * b) × ZMod (c * b) → ℂ) :
    fractalEncrypt r c b iters P (I₁ + I₂) =
      fractalEncrypt r c b iters P I₁ + fractalEncrypt r c b iters P I₂ := by
  ext p
  simp only [Pi.add_apply, fractalEncrypt_eq_comp_effectivePerm]

/-- Scalar homogeneity of `fractalEncrypt` (`ℂ`-linearity). -/
theorem fractalEncrypt_smul (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b))) (a : ℂ)
    (I : ZMod (r * b) × ZMod (c * b) → ℂ) :
    fractalEncrypt r c b iters P (a • I) = a • fractalEncrypt r c b iters P I := by
  ext p
  simp only [Pi.smul_apply, fractalEncrypt_eq_comp_effectivePerm]

end FullPipeline

end Papers.arxiv_2601_20374
