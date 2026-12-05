module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Xiao-Yun Wang, Zhigang Zhu,
   Xiaofeng Zhang, Li Zhang, "Image Encryption via Data-Identified Discrete Chaotic Maps",
   arXiv:2605.21118, https://arxiv.org/abs/2605.21118. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2605_21118.ChaoticMaps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chaotic Image Encryption, Decryption, and Formalization Notes (`arXiv:2605.21118`)

Formalizes the complete data-driven chaotic image encryption and decryption pipeline from
Section 4 (Eqs. 9–17), Section 5.1 (key space and one-time-pad variant), and Section 5.7
(map structure as an implicit key) of Wenyuan Li, Xiao-Yun Wang, Zhigang Zhu, Xiaofeng Zhang,
and Li Zhang, *Image Encryption via Data-Identified Discrete Chaotic Maps* (`arXiv:2605.21118`).

## Main definitions

- `Papers.arxiv_2605_21118.GrayImage`: an `M × N` 8-bit grayscale image
  `Matrix (Fin M) (Fin N) (ZMod 256)`.
- `Papers.arxiv_2605_21118.ChaoticMapSystem`: discrete chaotic map with state transition and
  two scalar coordinate observables (`stdHenonSystem`, `stdLoziSystem`, `logistic3DSystem`).
- `Papers.arxiv_2605_21118.quantizeNat` and `Papers.arxiv_2605_21118.quantizeByte`:
  chaotic sequence quantization `q_k = ⌊mod(|ξ_k|, 1) * 256⌋` (Eq. 12, `main.tex:288`).
- `Papers.arxiv_2605_21118.sortPerm`, `Papers.arxiv_2605_21118.scrambleImage`, and
  `Papers.arxiv_2605_21118.descrambleImage`: sorting-based row/column scrambling (Eq. 11)
  and exact inverse descrambling (Eq. 17).
- `Papers.arxiv_2605_21118.forwardDiffuse`, `Papers.arxiv_2605_21118.backwardDiffuse`,
  `Papers.arxiv_2605_21118.forwardDediffuse`, `Papers.arxiv_2605_21118.backwardDediffuse`,
  and `Papers.arxiv_2605_21118.multiRoundDiffuse`: two-round and general `2r`-round
  (including 4-round) modulo-256 additive diffusion (Eqs. 13–14) and repaired de-diffusion.
- `Papers.arxiv_2605_21118.literalBackwardDediffuse` and
  `Papers.arxiv_2605_21118.literalForwardDediffuse`: literal printed Eqs. (15)–(16)
  (`main.tex:314, 319`) for formal discrepancy verification.
- `Papers.arxiv_2605_21118.chaoticEncScheme`,
  `Papers.arxiv_2605_21118.implicitKeyEncScheme`, and
  `Papers.arxiv_2605_21118.otpDiffuseEncScheme`: instantiations of
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.

## Main results

- `Papers.arxiv_2605_21118.quantizeNat_lt_256` and
  `Papers.arxiv_2605_21118.quantizeByte_surjective`: quantization maps `ℝ` onto `{0, ..., 255}`
  without wrap-around.
- `Papers.arxiv_2605_21118.literalBackwardDediffuse_error_penultimate`,
  `Papers.arxiv_2605_21118.literalForwardDediffuse_error_second`, and concrete counterexamples
  showing that the literal printed recurrences in Eqs. (15)–(16) (`main.tex:314, 319`) do not
  invert Eqs. (13)–(14).
- `Papers.arxiv_2605_21118.decryptMultiRound_encryptMultiRound` and
  `Papers.arxiv_2605_21118.encryptMultiRound_decryptMultiRound`: exact lossless decryption
  (`main.tex:330`) under the repaired de-diffusion equations for any chaotic map and any number
  of round pairs `r` (including 2-round and 4-round diffusion).
- `Papers.arxiv_2605_21118.twoRoundDiffuse_single_pixel_diff`,
  `Papers.arxiv_2605_21118.twoRoundDiffuse_full_avalanche_of_lt_256`, and
  `Papers.arxiv_2605_21118.twoRoundDiffuse_cancellation_at_256`: exact algebraic
  characterization of single-pixel propagation in two-round additive diffusion (`main.tex:286`).
- `Papers.arxiv_2605_21118.keySpace_approx_two_pow_100`,
  `Papers.arxiv_2605_21118.not_perfectlySecret_of_keySpace_lt`, and
  `Papers.arxiv_2605_21118.otpDiffuseEncScheme_perfectlySecret`: key-space comparison and
  perfect secrecy analysis (`main.tex:359-361`) via `Cslib.Crypto.Protocols.PerfectSecrecy`.
-/

public section

namespace Papers.arxiv_2605_21118

open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability

/-! ### Grayscale Images and Chaotic Map Systems -/

/-- An `M × N` 8-bit grayscale image whose pixels lie in `ZMod 256` (`main.tex:268, 307`). -/
abbrev GrayImage (M N : ℕ) := Matrix (Fin M) (Fin N) (ZMod 256)

/-- A discrete dynamical map on state space `α` equipped with two real coordinate observables
used to extract row, column, and diffusion chaotic sequences (`main.tex:249-274, 620-650`). -/
@[ext]
structure ChaoticMapSystem (α : Type*) where
  /-- One-step state transition function `F : α → α`. -/
  step : α → α
  /-- First scalar observable (`x`-component) used for row scrambling and diffusion. -/
  obsX : α → ℝ
  /-- Second scalar observable (`y`-component) used for column scrambling. -/
  obsY : α → ℝ

/-- The classical chaotic Hénon map system (`a = 1.4`, `b = 0.3`, Eq. 1 & Section 4.2). -/
noncomputable def stdHenonSystem : ChaoticMapSystem (ℝ × ℝ) where
  step := stdHenonMap
  obsX := Prod.fst
  obsY := Prod.snd

/-- Parameterized Hénon map system (`a, b : ℝ`), capturing noisy data-identified variants
(Table 2, Section 5.7). -/
noncomputable def henonSystem (a b : ℝ) : ChaoticMapSystem (ℝ × ℝ) where
  step := henonMap a b
  obsX := Prod.fst
  obsY := Prod.snd

/-- The standard chaotic 2D Lozi map system (`a = 1.7`, `b = 0.5`, Table 9). -/
noncomputable def stdLoziSystem : ChaoticMapSystem (ℝ × ℝ) where
  step := stdLoziMap
  obsX := Prod.fst
  obsY := Prod.snd

/-- The 3D coupled logistic map system (Table 9, `main.tex:634-640`). -/
noncomputable def logistic3DSystem : ChaoticMapSystem (ℝ × ℝ × ℝ) where
  step := logistic3DMap
  obsX := Prod.fst
  obsY := fun p ↦ p.2.1

/-! ### Quantization of Chaotic Sequences (Section 4.4, Eq. 12) -/

/-- Natural-number chaotic quantization `q_k = ⌊mod(|ξ|, 1) * 256⌋` (`main.tex:288`, Eq. 12). -/
noncomputable def quantizeNat (ξ : ℝ) : ℕ :=
  ⌊Int.fract |ξ| * 256⌋₊

/-- Byte-valued chaotic quantization into `ZMod 256` (`main.tex:288`, Eq. 12). -/
noncomputable def quantizeByte (ξ : ℝ) : ZMod 256 :=
  (quantizeNat ξ : ZMod 256)

/-- Quantized values always lie strictly below `256`, i.e., inside `[0, 255]` (`main.tex:291`). -/
theorem quantizeNat_lt_256 (ξ : ℝ) : quantizeNat ξ < 256 := by
  unfold quantizeNat
  have hlt : Int.fract |ξ| * 256 < (256 : ℕ) := by
    have h1 : Int.fract |ξ| < 1 := Int.fract_lt_one |ξ|
    push_cast
    linarith
  exact (Nat.floor_lt (mul_nonneg (Int.fract_nonneg |ξ|) (by norm_num))).2 hlt

/-- Casting `quantizeNat ξ` to `ZMod 256` loses no information (`(quantizeByte ξ).val =
quantizeNat ξ`). -/
theorem quantizeByte_val (ξ : ℝ) : (quantizeByte ξ).val = quantizeNat ξ := by
  unfold quantizeByte
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (quantizeNat_lt_256 ξ)]

/-- Quantization depends only on `|ξ|` and is therefore even. -/
theorem quantizeNat_neg (ξ : ℝ) : quantizeNat (-ξ) = quantizeNat ξ := by
  simp [quantizeNat, abs_neg]

/-- Every integer `k < 256` is attained by `quantizeNat` at `k / 256`. -/
theorem quantizeNat_div_256 {k : ℕ} (hk : k < 256) :
    quantizeNat ((k : ℝ) / 256) = k := by
  unfold quantizeNat
  have hnonneg : (0 : ℝ) ≤ (k : ℝ) / 256 := by positivity
  have hlt1 : (k : ℝ) / 256 < 1 := by
    have hk' : (k : ℝ) < 256 := by exact_mod_cast hk
    linarith
  rw [abs_of_nonneg hnonneg, Int.fract_eq_self.2 ⟨hnonneg, hlt1⟩]
  have hmul : (k : ℝ) / 256 * 256 = (k : ℝ) := by ring
  rw [hmul, Nat.floor_natCast]

/-- `quantizeByte` maps `ℝ` surjectively onto `ZMod 256`. -/
theorem quantizeByte_surjective : Function.Surjective quantizeByte := by
  intro b
  refine ⟨(b.val : ℝ) / 256, ?_⟩
  unfold quantizeByte
  rw [quantizeNat_div_256 (ZMod.val_lt b), ZMod.natCast_zmod_val]

/-! ### Row/Column Sorting Scrambling and Descrambling (Eqs. 11 & 17) -/

/-- Canonical ascending sorting permutation `row_idx` / `col_idx` of a real sequence
(`main.tex:278`). -/
noncomputable def sortPerm {n : ℕ} (v : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort v

/-- Applying `sortPerm v` sorts `v` into ascending order (`main.tex:278`). -/
theorem monotone_comp_sortPerm {n : ℕ} (v : Fin n → ℝ) :
    Monotone (v ∘ sortPerm v) :=
  Tuple.monotone_sort v

/-- Row-column independent scrambling `S(i, j) = I(row_idx(i), col_idx(j))`
(`main.tex:280`, Eq. 11). -/
def scrambleImage {M N : ℕ} {α : Type*} (rPerm : Equiv.Perm (Fin M))
    (cPerm : Equiv.Perm (Fin N)) (img : Matrix (Fin M) (Fin N) α) :
    Matrix (Fin M) (Fin N) α :=
  fun i j ↦ img (rPerm i) (cPerm j)

/-- Entrywise evaluation of `scrambleImage` (`main.tex:280`, Eq. 11). -/
theorem scrambleImage_apply {M N : ℕ} {α : Type*} (rPerm : Equiv.Perm (Fin M))
    (cPerm : Equiv.Perm (Fin N)) (img : Matrix (Fin M) (Fin N) α) (i : Fin M) (j : Fin N) :
    scrambleImage rPerm cPerm img i j = img (rPerm i) (cPerm j) := by rfl

/-- Inverse row-column descrambling recovering `I_dec` from `S` (`main.tex:324`, Eq. 17). -/
def descrambleImage {M N : ℕ} {α : Type*} (rPerm : Equiv.Perm (Fin M))
    (cPerm : Equiv.Perm (Fin N)) (img : Matrix (Fin M) (Fin N) α) :
    Matrix (Fin M) (Fin N) α :=
  fun i j ↦ img (rPerm.symm i) (cPerm.symm j)

/-- Exact defining relation of Eq. (17): `I_dec(row_idx(i), col_idx(j)) = S(i, j)`
(`main.tex:324`). -/
theorem descrambleImage_apply_perm {M N : ℕ} {α : Type*} (rPerm : Equiv.Perm (Fin M))
    (cPerm : Equiv.Perm (Fin N)) (S : Matrix (Fin M) (Fin N) α) (i : Fin M) (j : Fin N) :
    descrambleImage rPerm cPerm S (rPerm i) (cPerm j) = S i j := by
  simp [descrambleImage]

/-- Descrambling is the exact left inverse of scrambling. -/
theorem descrambleImage_scrambleImage {M N : ℕ} {α : Type*} (rPerm : Equiv.Perm (Fin M))
    (cPerm : Equiv.Perm (Fin N)) (img : Matrix (Fin M) (Fin N) α) :
    descrambleImage rPerm cPerm (scrambleImage rPerm cPerm img) = img := by
  ext i j
  simp [descrambleImage, scrambleImage]

/-- Descrambling is the exact right inverse of scrambling. -/
theorem scrambleImage_descrambleImage {M N : ℕ} {α : Type*} (rPerm : Equiv.Perm (Fin M))
    (cPerm : Equiv.Perm (Fin N)) (img : Matrix (Fin M) (Fin N) α) :
    scrambleImage rPerm cPerm (descrambleImage rPerm cPerm img) = img := by
  ext i j
  simp [descrambleImage, scrambleImage]

/-- Scrambling as an equivalence on `M × N` images. -/
def scrambleEquiv {M N : ℕ} {α : Type*} (rPerm : Equiv.Perm (Fin M))
    (cPerm : Equiv.Perm (Fin N)) :
    Matrix (Fin M) (Fin N) α ≃ Matrix (Fin M) (Fin N) α where
  toFun := scrambleImage rPerm cPerm
  invFun := descrambleImage rPerm cPerm
  left_inv := descrambleImage_scrambleImage rPerm cPerm
  right_inv := scrambleImage_descrambleImage rPerm cPerm

/-- Forward evaluation of `scrambleEquiv`. -/
@[simp]
theorem scrambleEquiv_apply {M N : ℕ} {α : Type*} (rPerm : Equiv.Perm (Fin M))
    (cPerm : Equiv.Perm (Fin N)) (img : Matrix (Fin M) (Fin N) α) :
    scrambleEquiv rPerm cPerm img = scrambleImage rPerm cPerm img := by rfl

/-- Inverse evaluation of `scrambleEquiv`. -/
@[simp]
theorem scrambleEquiv_symm_apply {M N : ℕ} {α : Type*} (rPerm : Equiv.Perm (Fin M))
    (cPerm : Equiv.Perm (Fin N)) (img : Matrix (Fin M) (Fin N) α) :
    (scrambleEquiv rPerm cPerm).symm img = descrambleImage rPerm cPerm img := by rfl

/-! ### Flattening and Unflattening (`main.tex:291, 307, 322`) -/

/-- Flatten an `M × N` image into a 1D vector of length `M * N` via `finProdFinEquiv`. -/
def flattenImage {M N : ℕ} {α : Type*} (img : Matrix (Fin M) (Fin N) α) :
    Fin (M * N) → α :=
  fun k ↦ img (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Reconstruct an `M × N` image from a 1D vector of length `M * N`. -/
def unflattenImage {M N : ℕ} {α : Type*} (v : Fin (M * N) → α) :
    Matrix (Fin M) (Fin N) α :=
  fun i j ↦ v (finProdFinEquiv (i, j))

/-- Unflattening inverts flattening. -/
@[simp]
theorem unflattenImage_flattenImage {M N : ℕ} {α : Type*} (img : Matrix (Fin M) (Fin N) α) :
    unflattenImage (flattenImage img) = img := by
  ext i j
  simp [unflattenImage, flattenImage]

/-- Flattening inverts unflattening. -/
@[simp]
theorem flattenImage_unflattenImage {M N : ℕ} {α : Type*} (v : Fin (M * N) → α) :
    flattenImage (unflattenImage v) = v := by
  funext k
  simp only [flattenImage, unflattenImage, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Equivalence between `M × N` matrices and flattened vectors of length `M * N`. -/
def flattenEquiv (M N : ℕ) (α : Type*) :
    Matrix (Fin M) (Fin N) α ≃ (Fin (M * N) → α) where
  toFun := flattenImage
  invFun := unflattenImage
  left_inv := unflattenImage_flattenImage
  right_inv := flattenImage_unflattenImage

/-! ### Modulo-256 Additive Diffusion and Repaired De-diffusion (Eqs. 13–16) -/

private def forwardDiffuseAux {P : ℕ} (p q : Fin P → ZMod 256) :
    (k : ℕ) → k < P → ZMod 256
  | 0, h => p ⟨0, h⟩ + q ⟨0, h⟩
  | k + 1, h =>
      p ⟨k + 1, h⟩ + q ⟨k + 1, h⟩ + forwardDiffuseAux p q k (Nat.lt_of_succ_lt h)

/-- Forward additive modulo-256 diffusion with initial vector `iv = 0` (`main.tex:295`, Eq. 13):
`t_1(0) = p(0) + q_1(0)` and `t_1(k+1) = p(k+1) + q_1(k+1) + t_1(k) (mod 256)`. -/
def forwardDiffuse {P : ℕ} (p q : Fin P → ZMod 256) (k : Fin P) : ZMod 256 :=
  forwardDiffuseAux p q k.val k.isLt

/-- Base case of Eq. (13) at the first pixel (`iv = 0`). -/
theorem forwardDiffuse_zero {P : ℕ} (p q : Fin P → ZMod 256) (h : 0 < P) :
    forwardDiffuse p q ⟨0, h⟩ = p ⟨0, h⟩ + q ⟨0, h⟩ := by rfl

/-- Step recurrence of Eq. (13): `t_1(k+1) = p(k+1) + q_1(k+1) + t_1(k)` (`main.tex:295`). -/
theorem forwardDiffuse_succ {P : ℕ} (p q : Fin P → ZMod 256) {k : ℕ} (h : k + 1 < P) :
    forwardDiffuse p q ⟨k + 1, h⟩ =
      p ⟨k + 1, h⟩ + q ⟨k + 1, h⟩ + forwardDiffuse p q ⟨k, Nat.lt_of_succ_lt h⟩ := by rfl

/-- Closed-form prefix-sum formula for forward diffusion Eq. (13). -/
theorem forwardDiffuse_eq_sum {P : ℕ} (p q : Fin P → ZMod 256) (k : Fin P) :
    forwardDiffuse p q k = ∑ j ∈ Finset.univ.filter (· ≤ k), (p j + q j) := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    rw [forwardDiffuse_zero]
    have hfilt : (Finset.univ.filter fun j : Fin P ↦ j ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton]
  | succ k ih =>
    rw [forwardDiffuse_succ, ih (Nat.lt_of_succ_lt hk)]
    have hfilt :
        (Finset.univ.filter fun j : Fin P ↦ j ≤ ⟨k + 1, hk⟩) =
          insert ⟨k + 1, hk⟩
            (Finset.univ.filter fun j : Fin P ↦ j ≤ ⟨k, Nat.lt_of_succ_lt hk⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff]
      omega
    have hnotmem :
        ⟨k + 1, hk⟩ ∉ (Finset.univ.filter fun j : Fin P ↦ j ≤ ⟨k, Nat.lt_of_succ_lt hk⟩) := by
      simp [Fin.le_def]
    rw [hfilt, Finset.sum_insert hnotmem]

/-- Backward additive modulo-256 diffusion with terminal boundary `t_2(P+1) = 0`
(`main.tex:302`, Eq. 14). -/
def backwardDiffuse {P : ℕ} (t q : Fin P → ZMod 256) (k : Fin P) : ZMod 256 :=
  forwardDiffuse (t ∘ Fin.rev) (q ∘ Fin.rev) (Fin.rev k)

/-- Terminal case of Eq. (14) at the last pixel (`t_2(P+1) = 0`). -/
theorem backwardDiffuse_last {P : ℕ} (t q : Fin P → ZMod 256) {k : Fin P}
    (hk : k.val + 1 = P) :
    backwardDiffuse t q k = t k + q k := by
  unfold backwardDiffuse
  have hrev0 : Fin.rev k = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ := by
    ext
    simp only [Fin.val_rev]
    omega
  rw [hrev0, forwardDiffuse_zero]
  have hrevrev : Fin.rev ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ = k := by
    rw [← hrev0, Fin.rev_rev]
  simp [hrevrev]

/-- Backward step recurrence of Eq. (14): `t_2(k) = t_1(k) + q_2(k) + t_2(k+1)`
(`main.tex:302`). -/
theorem backwardDiffuse_step {P : ℕ} (t q : Fin P → ZMod 256) {k : Fin P}
    (hk : k.val + 1 < P) :
    backwardDiffuse t q k = t k + q k + backwardDiffuse t q ⟨k.val + 1, hk⟩ := by
  unfold backwardDiffuse
  have hrev_succ :
      Fin.rev k = ⟨(Fin.rev ⟨k.val + 1, hk⟩).val + 1, by
        simp only [Fin.val_rev]; omega⟩ := by
    ext
    simp only [Fin.val_rev]
    omega
  rw [hrev_succ, forwardDiffuse_succ]
  have hrevrev :
      Fin.rev ⟨(Fin.rev ⟨k.val + 1, hk⟩).val + 1, by simp only [Fin.val_rev]; omega⟩ = k := by
    rw [← hrev_succ, Fin.rev_rev]
  have hfin_eq :
      (⟨(Fin.rev ⟨k.val + 1, hk⟩).val, Nat.lt_of_succ_lt (by simp only [Fin.val_rev]; omega)⟩ :
        Fin P) = Fin.rev ⟨k.val + 1, hk⟩ := by
    ext
    rfl
  dsimp only [Function.comp_apply]
  rw [hrevrev, hfin_eq]

/-- Closed-form suffix-sum formula for backward diffusion Eq. (14). -/
theorem backwardDiffuse_eq_sum {P : ℕ} (t q : Fin P → ZMod 256) (k : Fin P) :
    backwardDiffuse t q k = ∑ j ∈ Finset.univ.filter (k ≤ ·), (t j + q j) := by
  unfold backwardDiffuse
  rw [forwardDiffuse_eq_sum]
  refine Finset.sum_bij (fun j _ ↦ Fin.rev j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact Fin.le_rev_iff.1 hj
  · intro j₁ _ j₂ _ h
    exact Fin.rev_injective h
  · intro j hj
    refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [Fin.rev_rev] using Fin.rev_le_rev.2 hj
  · intro j _
    simp

/-- Repaired inverse of forward diffusion Eq. (13):
`p(i) = (t_1(i) - q_1(i) - t_1(i - 1)) mod 256` with `t_1(0) = 0`.
(Replaces `- p(i - 1)` in the literal printed Eq. 16 of `main.tex:319`.) -/
def forwardDediffuse {P : ℕ} (t q : Fin P → ZMod 256) (k : Fin P) : ZMod 256 :=
  if 0 < k.val then
    t k - q k - t ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
  else
    t k - q k

/-- Repaired inverse of backward diffusion Eq. (14):
`t_1(i) = (c(i) - q_2(i) - c(i + 1)) mod 256` with `c(P + 1) = 0`.
(Replaces `- t_1(i + 1)` in the literal printed Eq. 15 of `main.tex:314`.) -/
def backwardDediffuse {P : ℕ} (c q : Fin P → ZMod 256) (k : Fin P) : ZMod 256 :=
  if h : k.val + 1 < P then
    c k - q k - c ⟨k.val + 1, h⟩
  else
    c k - q k

/-- Repaired forward de-diffusion is the exact left inverse of forward diffusion Eq. (13). -/
theorem forwardDediffuse_forwardDiffuse {P : ℕ} (p q : Fin P → ZMod 256) :
    forwardDediffuse (forwardDiffuse p q) q = p := by
  funext k
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    simp only [forwardDediffuse, lt_self_iff_false, ↓reduceIte, forwardDiffuse_zero]
    ring
  | succ k =>
    simp only [forwardDediffuse, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel,
      forwardDiffuse_succ]
    ring

/-- Repaired forward de-diffusion is the exact right inverse of forward diffusion Eq. (13). -/
theorem forwardDiffuse_forwardDediffuse {P : ℕ} (t q : Fin P → ZMod 256) :
    forwardDiffuse (forwardDediffuse t q) q = t := by
  funext k
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    simp only [forwardDiffuse_zero, forwardDediffuse, lt_self_iff_false, ↓reduceIte]
    ring
  | succ k ih =>
    rw [forwardDiffuse_succ, ih (Nat.lt_of_succ_lt hk)]
    simp only [forwardDediffuse, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- Repaired backward de-diffusion is the exact left inverse of backward diffusion Eq. (14). -/
theorem backwardDediffuse_backwardDiffuse {P : ℕ} (t q : Fin P → ZMod 256) :
    backwardDediffuse (backwardDiffuse t q) q = t := by
  funext k
  by_cases hk : k.val + 1 < P
  · simp only [backwardDediffuse, hk, ↓reduceDIte]
    rw [backwardDiffuse_step t q hk]
    ring
  · have hlast : k.val + 1 = P := by omega
    simp only [backwardDediffuse, hk, ↓reduceDIte]
    rw [backwardDiffuse_last t q hlast]
    ring

/-- Repaired backward de-diffusion is the exact right inverse of backward diffusion Eq. (14). -/
theorem backwardDiffuse_backwardDediffuse {P : ℕ} (c q : Fin P → ZMod 256) :
    backwardDiffuse (backwardDediffuse c q) q = c := by
  funext k
  have haux : ∀ d (hk : d < P),
      backwardDiffuse (backwardDediffuse c q) q ⟨P - 1 - d, by omega⟩ =
        c ⟨P - 1 - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro hk
      have hlast : (⟨P - 1 - 0, by omega⟩ : Fin P).val + 1 = P := by simp; omega
      have hnotlt : ¬ ((⟨P - 1 - 0, by omega⟩ : Fin P).val + 1 < P) := by omega
      rw [backwardDiffuse_last _ _ hlast]
      simp only [backwardDediffuse, hnotlt, ↓reduceDIte]
      ring
    | succ d ih =>
      intro hk
      have hlt : (⟨P - 1 - (d + 1), by omega⟩ : Fin P).val + 1 < P := by simp; omega
      rw [backwardDiffuse_step _ _ hlt]
      have hnext : (⟨(⟨P - 1 - (d + 1), by omega⟩ : Fin P).val + 1, hlt⟩ : Fin P) =
          ⟨P - 1 - d, by omega⟩ := by
        ext
        simp only
        omega
      rw [hnext, ih (by omega)]
      simp only [backwardDediffuse, hlt, ↓reduceDIte, hnext]
      ring
  have hk_eq : (⟨P - 1 - (P - 1 - k.val), by omega⟩ : Fin P) = k := by
    ext
    simp only
    omega
  simpa [hk_eq] using haux (P - 1 - k.val) (by omega)

/-- Forward diffusion as an equivalence on `Fin P → ZMod 256`. -/
def forwardDiffuseEquiv {P : ℕ} (q : Fin P → ZMod 256) :
    (Fin P → ZMod 256) ≃ (Fin P → ZMod 256) where
  toFun p := forwardDiffuse p q
  invFun t := forwardDediffuse t q
  left_inv p := forwardDediffuse_forwardDiffuse p q
  right_inv t := forwardDiffuse_forwardDediffuse t q

/-- Backward diffusion as an equivalence on `Fin P → ZMod 256`. -/
def backwardDiffuseEquiv {P : ℕ} (q : Fin P → ZMod 256) :
    (Fin P → ZMod 256) ≃ (Fin P → ZMod 256) where
  toFun t := backwardDiffuse t q
  invFun c := backwardDediffuse c q
  left_inv t := backwardDediffuse_backwardDiffuse t q
  right_inv c := backwardDiffuse_backwardDediffuse c q

/-- Two-round (forward + backward) additive diffusion (`main.tex:293-305`, Eqs. 13–14). -/
def twoRoundDiffuse {P : ℕ} (p q₁ q₂ : Fin P → ZMod 256) : Fin P → ZMod 256 :=
  backwardDiffuse (forwardDiffuse p q₁) q₂

/-- Repaired two-round (backward + forward) de-diffusion inverting `twoRoundDiffuse`. -/
def twoRoundDediffuse {P : ℕ} (c q₁ q₂ : Fin P → ZMod 256) : Fin P → ZMod 256 :=
  forwardDediffuse (backwardDediffuse c q₂) q₁

/-- Exact left-inverse recovery for two-round diffusion. -/
theorem twoRoundDediffuse_twoRoundDiffuse {P : ℕ} (p q₁ q₂ : Fin P → ZMod 256) :
    twoRoundDediffuse (twoRoundDiffuse p q₁ q₂) q₁ q₂ = p := by
  simp [twoRoundDediffuse, twoRoundDiffuse, backwardDediffuse_backwardDiffuse,
    forwardDediffuse_forwardDiffuse]

/-- Exact right-inverse identity for two-round diffusion. -/
theorem twoRoundDiffuse_twoRoundDediffuse {P : ℕ} (c q₁ q₂ : Fin P → ZMod 256) :
    twoRoundDiffuse (twoRoundDediffuse c q₁ q₂) q₁ q₂ = c := by
  simp [twoRoundDediffuse, twoRoundDiffuse, forwardDiffuse_forwardDediffuse,
    backwardDiffuse_backwardDediffuse]

/-- General `2r`-round (repeated forward–backward) additive diffusion (`main.tex:307`;
`r = 1` gives two-round diffusion and `r = 2` gives the four-round diffusion used in the
paper's experiments). -/
def multiRoundDiffuse {P : ℕ} :
    (r : ℕ) → (Fin P → ZMod 256) →
      (Fin r → (Fin P → ZMod 256) × (Fin P → ZMod 256)) → (Fin P → ZMod 256)
  | 0, p, _ => p
  | r + 1, p, qs =>
      let prev := multiRoundDiffuse r p (fun j ↦ qs j.castSucc)
      twoRoundDiffuse prev (qs (Fin.last r)).1 (qs (Fin.last r)).2

/-- Repaired `2r`-round de-diffusion inverting `multiRoundDiffuse` in reverse round order. -/
def multiRoundDediffuse {P : ℕ} :
    (r : ℕ) → (Fin P → ZMod 256) →
      (Fin r → (Fin P → ZMod 256) × (Fin P → ZMod 256)) → (Fin P → ZMod 256)
  | 0, c, _ => c
  | r + 1, c, qs =>
      let prev := twoRoundDediffuse c (qs (Fin.last r)).1 (qs (Fin.last r)).2
      multiRoundDediffuse r prev (fun j ↦ qs j.castSucc)

/-- Exact left-inverse recovery for `2r`-round additive diffusion (all `r : ℕ`). -/
theorem multiRoundDediffuse_multiRoundDiffuse {P : ℕ} (r : ℕ)
    (p : Fin P → ZMod 256)
    (qs : Fin r → (Fin P → ZMod 256) × (Fin P → ZMod 256)) :
    multiRoundDediffuse r (multiRoundDiffuse r p qs) qs = p := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [multiRoundDediffuse, multiRoundDiffuse, twoRoundDediffuse_twoRoundDiffuse]
    exact ih _

/-- Exact right-inverse identity for `2r`-round additive diffusion (all `r : ℕ`). -/
theorem multiRoundDiffuse_multiRoundDediffuse {P : ℕ} (r : ℕ)
    (c : Fin P → ZMod 256)
    (qs : Fin r → (Fin P → ZMod 256) × (Fin P → ZMod 256)) :
    multiRoundDiffuse r (multiRoundDediffuse r c qs) qs = c := by
  induction r generalizing c with
  | zero => rfl
  | succ r ih =>
    simp only [multiRoundDiffuse, multiRoundDediffuse]
    rw [ih, twoRoundDiffuse_twoRoundDediffuse]

/-! ### Case-1 Formalization Notes: Counterexamples to Literal Printed Eqs. (15)–(16) -/

private def literalForwardDediffuseAux {P : ℕ} (t q : Fin P → ZMod 256) :
    (k : ℕ) → k < P → ZMod 256
  | 0, h => t ⟨0, h⟩ - q ⟨0, h⟩
  | k + 1, h =>
      t ⟨k + 1, h⟩ - q ⟨k + 1, h⟩ - literalForwardDediffuseAux t q k (Nat.lt_of_succ_lt h)

/-- Literal printed Eq. (16) (`main.tex:319`):
`p(i) = (t_1(i) - q_1(i) - p(i - 1)) mod 256` with `p(0) = 0`. -/
def literalForwardDediffuse {P : ℕ} (t q : Fin P → ZMod 256) (k : Fin P) : ZMod 256 :=
  literalForwardDediffuseAux t q k.val k.isLt

/-- Literal printed Eq. (15) (`main.tex:314`):
`t_1(i) = (c(i) - q_2(i) - t_1(i + 1)) mod 256` with `t_1(P + 1) = 0`. -/
def literalBackwardDediffuse {P : ℕ} (c q : Fin P → ZMod 256) (k : Fin P) : ZMod 256 :=
  literalForwardDediffuse (c ∘ Fin.rev) (q ∘ Fin.rev) (Fin.rev k)

/-- Exact discrepancy of literal printed Eq. (16) at index `1`: for every `P ≥ 2`, every
plaintext `p`, and every keystream `q₁`, literal Eq. (16) overshoots `p 1` by `q₁ 0`. -/
theorem literalForwardDediffuse_error_second {P : ℕ} (hP : 2 ≤ P)
    (p q₁ : Fin P → ZMod 256) :
    literalForwardDediffuse (forwardDiffuse p q₁) q₁ ⟨1, hP⟩ =
      p ⟨1, hP⟩ + q₁ ⟨0, Nat.lt_of_lt_of_le (by omega) hP⟩ := by
  change forwardDiffuse p q₁ ⟨1, hP⟩ - q₁ ⟨1, hP⟩ -
      (forwardDiffuse p q₁ ⟨0, Nat.lt_of_lt_of_le (by omega) hP⟩ -
        q₁ ⟨0, Nat.lt_of_lt_of_le (by omega) hP⟩) =
    p ⟨1, hP⟩ + q₁ ⟨0, Nat.lt_of_lt_of_le (by omega) hP⟩
  rw [forwardDiffuse_succ, forwardDiffuse_zero]
  ring

/-- Exact discrepancy of literal printed Eq. (15) at the penultimate index `P - 2`: for every
`P ≥ 2`, every vector `t₁`, and every keystream `q₂`, literal Eq. (15) overshoots `t₁ (P - 2)`
by `q₂ (P - 1)`. -/
theorem literalBackwardDediffuse_error_penultimate {P : ℕ} (hP : 2 ≤ P)
    (t₁ q₂ : Fin P → ZMod 256) :
    literalBackwardDediffuse (backwardDiffuse t₁ q₂) q₂ ⟨P - 2, by omega⟩ =
      t₁ ⟨P - 2, by omega⟩ + q₂ ⟨P - 1, by omega⟩ := by
  unfold literalBackwardDediffuse
  have hrev : Fin.rev (⟨P - 2, by omega⟩ : Fin P) = ⟨1, hP⟩ := by
    ext
    simp only [Fin.val_rev]
    omega
  rw [hrev]
  have hcomp : backwardDiffuse t₁ q₂ ∘ Fin.rev =
      forwardDiffuse (t₁ ∘ Fin.rev) (q₂ ∘ Fin.rev) := by
    funext k
    simp [backwardDiffuse, Fin.rev_rev]
  rw [hcomp, literalForwardDediffuse_error_second hP]
  have hrev1 : Fin.rev (⟨1, hP⟩ : Fin P) = ⟨P - 2, by omega⟩ := by
    ext
    simp only [Fin.val_rev]
  have hrev0 : Fin.rev (⟨0, Nat.lt_of_lt_of_le (by omega) hP⟩ : Fin P) = ⟨P - 1, by omega⟩ := by
    ext
    simp only [Fin.val_rev]
  simp [hrev1, hrev0]

/-- Concrete counterexample showing that literal Eq. (16) (`main.tex:319`) fails to invert
forward diffusion Eq. (13) even on a 2-pixel vector with nonzero keystream `q₁ = ![1, 0]`. -/
theorem literalForwardDediffuse_not_leftInverse :
    ∃ (p q₁ : Fin 2 → ZMod 256),
      literalForwardDediffuse (forwardDiffuse p q₁) q₁ ≠ p := by
  refine ⟨0, ![1, 0], ?_⟩
  intro h
  have h1 := congrFun h ⟨1, by decide⟩
  rw [literalForwardDediffuse_error_second (by decide : 2 ≤ 2)] at h1
  revert h1
  decide

/-- Concrete counterexample showing that literal Eq. (15) (`main.tex:314`) fails to invert
backward diffusion Eq. (14) even on a 2-pixel vector with nonzero keystream `q₂ = ![0, 1]`. -/
theorem literalBackwardDediffuse_not_leftInverse :
    ∃ (t₁ q₂ : Fin 2 → ZMod 256),
      literalBackwardDediffuse (backwardDiffuse t₁ q₂) q₂ ≠ t₁ := by
  refine ⟨0, ![0, 1], ?_⟩
  intro h
  have h0 := congrFun h ⟨0, by decide⟩
  have h0' : literalBackwardDediffuse (backwardDiffuse 0 ![0, 1]) ![0, 1] ⟨2 - 2, by decide⟩ =
      (0 : Fin 2 → ZMod 256) ⟨2 - 2, by decide⟩ := h0
  rw [literalBackwardDediffuse_error_penultimate (by decide : 2 ≤ 2)] at h0'
  revert h0'
  decide

/-- Concrete counterexample showing that literal Eqs. (15)–(16) fail to invert two-round
diffusion even with zero keystreams `q₁ = q₂ = 0` on a 3-pixel vector `p = ![1, 1, 0]`. -/
theorem literalTwoRoundDediffuse_fails_zero_keystream :
    let p : Fin 3 → ZMod 256 := ![1, 1, 0]
    let c := twoRoundDiffuse p 0 0
    literalForwardDediffuse (literalBackwardDediffuse c 0) 0 ≠ p := by
  intro p c h
  have h0 := congrFun h 0
  revert h0
  decide

/-! ### Exact Avalanche Analysis for Two-Round Additive Diffusion (`main.tex:286`) -/

/-- Exact closed-form single-pixel perturbation law for two-round additive diffusion:
changing pixel `k₀` by `δ` changes ciphertext pixel `i` by `(P - max i k₀) * δ (mod 256)`,
independently of the keystreams `q₁, q₂`. -/
theorem twoRoundDiffuse_single_pixel_diff {P : ℕ} (p q₁ q₂ : Fin P → ZMod 256)
    (k₀ : Fin P) (δ : ZMod 256) (i : Fin P) :
    twoRoundDiffuse (Function.update p k₀ (p k₀ + δ)) q₁ q₂ i -
      twoRoundDiffuse p q₁ q₂ i =
      ((P - max i.val k₀.val : ℕ) : ZMod 256) * δ := by
  have hfwd : ∀ j : Fin P,
      forwardDiffuse (Function.update p k₀ (p k₀ + δ)) q₁ j - forwardDiffuse p q₁ j =
        if k₀ ≤ j then δ else 0 := by
    intro j
    rw [forwardDiffuse_eq_sum, forwardDiffuse_eq_sum, ← Finset.sum_sub_distrib]
    have hterm :
        (∑ m ∈ Finset.univ.filter (· ≤ j),
            (Function.update p k₀ (p k₀ + δ) m + q₁ m - (p m + q₁ m))) =
          ∑ m ∈ Finset.univ.filter (· ≤ j), if m = k₀ then δ else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m = k₀
      · subst hm
        simp
      · simp [hm]
    rw [hterm, Finset.sum_ite_eq']
    simp
  unfold twoRoundDiffuse
  rw [backwardDiffuse_eq_sum, backwardDiffuse_eq_sum, ← Finset.sum_sub_distrib]
  have hsub :
      (∑ j ∈ Finset.univ.filter (i ≤ ·),
          (forwardDiffuse (Function.update p k₀ (p k₀ + δ)) q₁ j + q₂ j -
            (forwardDiffuse p q₁ j + q₂ j))) =
        ∑ j ∈ Finset.univ.filter (i ≤ ·), if k₀ ≤ j then δ else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hstep := hfwd j
    calc
      forwardDiffuse (Function.update p k₀ (p k₀ + δ)) q₁ j + q₂ j -
          (forwardDiffuse p q₁ j + q₂ j)
          = forwardDiffuse (Function.update p k₀ (p k₀ + δ)) q₁ j -
              forwardDiffuse p q₁ j := by ring
      _ = if k₀ ≤ j then δ else 0 := hstep
  rw [hsub, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have hset :
      (Finset.univ.filter (fun j : Fin P ↦ i ≤ j)).filter (fun j : Fin P ↦ k₀ ≤ j) =
        Finset.univ.filter (fun j : Fin P ↦ max i.val k₀.val ≤ j.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, max_le_iff]
  rw [hset]
  have hcard :
      (Finset.univ.filter (fun j : Fin P ↦ max i.val k₀.val ≤ j.val)).card =
        P - max i.val k₀.val := by
    have hbij :
        (Finset.univ.filter (fun j : Fin P ↦ max i.val k₀.val ≤ j.val)).card =
          (Finset.Ico (max i.val k₀.val) P).card := by
      refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Ico.2 ⟨hj, j.isLt⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro n hn
        rcases Finset.mem_Ico.1 hn with ⟨hlo, hhi⟩
        refine ⟨⟨n, hhi⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlo
    rw [hbij, Nat.card_Ico]
  exact hcard

/-- Full single-pixel avalanche for small images (`P < 256`): an LSB perturbation (`δ = ±1`,
or any unit `δ ∈ (ZMod 256)ˣ`) changes every pixel after two-round additive diffusion
(`main.tex:286`). -/
theorem twoRoundDiffuse_full_avalanche_of_lt_256 {P : ℕ} (hP : P < 256)
    (p q₁ q₂ : Fin P → ZMod 256) (k₀ i : Fin P) {δ : ZMod 256} (hδ : IsUnit δ) :
    twoRoundDiffuse (Function.update p k₀ (p k₀ + δ)) q₁ q₂ i ≠
      twoRoundDiffuse p q₁ q₂ i := by
  intro heq
  have hdiff := twoRoundDiffuse_single_pixel_diff p q₁ q₂ k₀ δ i
  rw [heq, sub_self] at hdiff
  have hpos : 0 < P - max i.val k₀.val := by
    have hi : i.val < P := i.isLt
    have hk : k₀.val < P := k₀.isLt
    omega
  have hlt : P - max i.val k₀.val < 256 := by omega
  have hne0 : ((P - max i.val k₀.val : ℕ) : ZMod 256) ≠ 0 := by
    intro h0
    have hdvd : 256 ∣ (P - max i.val k₀.val) := (ZMod.natCast_eq_zero_iff _ _).1 h0
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hlt)
  rcases hδ with ⟨u, rfl⟩
  have hmul : ((P - max i.val k₀.val : ℕ) : ZMod 256) * (u : ZMod 256) = 0 := hdiff.symm
  have hzero : ((P - max i.val k₀.val : ℕ) : ZMod 256) = 0 := by
    calc
      ((P - max i.val k₀.val : ℕ) : ZMod 256)
          = (((P - max i.val k₀.val : ℕ) : ZMod 256) * (u : ZMod 256)) *
              ((u⁻¹ : (ZMod 256)ˣ) : ZMod 256) := by
              rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 0 * ((u⁻¹ : (ZMod 256)ˣ) : ZMod 256) := by rw [hmul]
      _ = 0 := zero_mul _
  exact hne0 hzero

/-- Boundary counterexample at `P = 256`: flipping pixel `0` by `δ = 1` leaves ciphertext pixel
`0` unchanged after two-round additive diffusion because `256 ≡ 0 (mod 256)`. -/
theorem twoRoundDiffuse_cancellation_at_256 (p q₁ q₂ : Fin 256 → ZMod 256) :
    twoRoundDiffuse (Function.update p 0 (p 0 + 1)) q₁ q₂ 0 =
      twoRoundDiffuse p q₁ q₂ 0 := by
  have hdiff := twoRoundDiffuse_single_pixel_diff p q₁ q₂ 0 1 0
  have h256 : ((256 - max (0 : Fin 256).val (0 : Fin 256).val : ℕ) : ZMod 256) = 0 := by
    decide
  rw [h256, zero_mul] at hdiff
  exact sub_eq_zero.1 hdiff

/-! ### Complete End-to-End Encryption and Decryption Pipeline (Section 4) -/

/-- Quantized diffusion keystream for round segment `s` (0-indexed) derived from chaotic system
`sys` and initial key `key` starting after `M + N` iterates (`main.tex:274`). -/
noncomputable def roundKeystream {α : Type*} (sys : ChaoticMapSystem α) (key : α)
    (M N s : ℕ) : Fin (M * N) → ZMod 256 :=
  fun k ↦ quantizeByte (diffusionChaoticSeq sys.step sys.obsX key (M + N + s * (M * N)) (M * N) k)

/-- Full `2r`-round chaotic image encryption: row/column sorting scrambling (Eq. 11), flattening,
`r` forward–backward modulo-256 additive diffusion pairs (Eqs. 13–14), and matrix reconstruction
(`main.tex:246-307`). -/
noncomputable def encryptMultiRound {α : Type*} (sys : ChaoticMapSystem α) (key : α)
    (r : ℕ) {M N : ℕ} (img : GrayImage M N) : GrayImage M N :=
  let rPerm := sortPerm (rowChaoticSeq sys.step sys.obsX key M)
  let cPerm := sortPerm (colChaoticSeq sys.step sys.obsY key N)
  let scrambled := scrambleImage rPerm cPerm img
  let flat := flattenImage scrambled
  let qs : Fin r → (Fin (M * N) → ZMod 256) × (Fin (M * N) → ZMod 256) :=
    fun j ↦ (roundKeystream sys key M N (2 * j.val), roundKeystream sys key M N (2 * j.val + 1))
  unflattenImage (multiRoundDiffuse r flat qs)

/-- Repaired full `2r`-round chaotic image decryption: flattening, `r` reverse-order
de-diffusion pairs, unflattening, and inverse row/column descrambling (Eq. 17). -/
noncomputable def decryptMultiRound {α : Type*} (sys : ChaoticMapSystem α) (key : α)
    (r : ℕ) {M N : ℕ} (cipher : GrayImage M N) : GrayImage M N :=
  let rPerm := sortPerm (rowChaoticSeq sys.step sys.obsX key M)
  let cPerm := sortPerm (colChaoticSeq sys.step sys.obsY key N)
  let qs : Fin r → (Fin (M * N) → ZMod 256) × (Fin (M * N) → ZMod 256) :=
    fun j ↦ (roundKeystream sys key M N (2 * j.val), roundKeystream sys key M N (2 * j.val + 1))
  let unDiff := unflattenImage (multiRoundDediffuse r (flattenImage cipher) qs)
  descrambleImage rPerm cPerm unDiff

/-- Two-round (`r = 1`) encryption pipeline (Eqs. 11–14). -/
noncomputable def encryptTwoRound {α : Type*} (sys : ChaoticMapSystem α) (key : α)
    {M N : ℕ} (img : GrayImage M N) : GrayImage M N :=
  encryptMultiRound sys key 1 img

/-- Repaired two-round (`r = 1`) decryption pipeline. -/
noncomputable def decryptTwoRound {α : Type*} (sys : ChaoticMapSystem α) (key : α)
    {M N : ℕ} (cipher : GrayImage M N) : GrayImage M N :=
  decryptMultiRound sys key 1 cipher

/-- Four-round (`r = 2`, forward–backward–forward–backward) encryption pipeline actually
adopted in the paper's experiments (`main.tex:307`). -/
noncomputable def encryptFourRound {α : Type*} (sys : ChaoticMapSystem α) (key : α)
    {M N : ℕ} (img : GrayImage M N) : GrayImage M N :=
  encryptMultiRound sys key 2 img

/-- Repaired four-round (`r = 2`) decryption pipeline. -/
noncomputable def decryptFourRound {α : Type*} (sys : ChaoticMapSystem α) (key : α)
    {M N : ℕ} (cipher : GrayImage M N) : GrayImage M N :=
  decryptMultiRound sys key 2 cipher

/-- Lossless decryption theorem (`main.tex:330`): repaired `2r`-round decryption recovers every
plaintext image identically for any chaotic map system, key, dimensions `M, N`, and round-pair
count `r`. -/
theorem decryptMultiRound_encryptMultiRound {α : Type*} (sys : ChaoticMapSystem α) (key : α)
    (r : ℕ) {M N : ℕ} (img : GrayImage M N) :
    decryptMultiRound sys key r (encryptMultiRound sys key r img) = img := by
  simp only [decryptMultiRound, encryptMultiRound, flattenImage_unflattenImage,
    multiRoundDediffuse_multiRoundDiffuse, unflattenImage_flattenImage,
    descrambleImage_scrambleImage]

/-- Right-inverse theorem: encrypting a decrypted ciphertext recovers the ciphertext identically. -/
theorem encryptMultiRound_decryptMultiRound {α : Type*} (sys : ChaoticMapSystem α) (key : α)
    (r : ℕ) {M N : ℕ} (cipher : GrayImage M N) :
    encryptMultiRound sys key r (decryptMultiRound sys key r cipher) = cipher := by
  simp only [encryptMultiRound, decryptMultiRound, scrambleImage_descrambleImage,
    flattenImage_unflattenImage, multiRoundDiffuse_multiRoundDediffuse,
    unflattenImage_flattenImage]

/-- Lossless decryption for the two-round scheme (`r = 1`). -/
theorem decryptTwoRound_encryptTwoRound {α : Type*} (sys : ChaoticMapSystem α) (key : α)
    {M N : ℕ} (img : GrayImage M N) :
    decryptTwoRound sys key (encryptTwoRound sys key img) = img :=
  decryptMultiRound_encryptMultiRound sys key 1 img

/-- Lossless decryption for the four-round scheme (`r = 2`, `main.tex:307`). -/
theorem decryptFourRound_encryptFourRound {α : Type*} (sys : ChaoticMapSystem α) (key : α)
    {M N : ℕ} (img : GrayImage M N) :
    decryptFourRound sys key (encryptFourRound sys key img) = img :=
  decryptMultiRound_encryptMultiRound sys key 2 img

/-- The full `2r`-round chaotic cipher packaged as an equivalence on `GrayImage M N`. -/
noncomputable def chaoticCipherEquiv {α : Type*} (sys : ChaoticMapSystem α) (key : α)
    (r M N : ℕ) : GrayImage M N ≃ GrayImage M N where
  toFun := encryptMultiRound sys key r
  invFun := decryptMultiRound sys key r
  left_inv := decryptMultiRound_encryptMultiRound sys key r
  right_inv := encryptMultiRound_decryptMultiRound sys key r

/-! ### `Cslib` Encryption Scheme, Key Space, and One-Time-Pad Secrecy (Section 5.1) -/

/-- Fixed-map chaotic encryption packaged as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`
for any key distribution `gen : PMF α`. -/
noncomputable def chaoticEncScheme {α : Type} (sys : ChaoticMapSystem α) (gen : PMF α)
    (r M N : ℕ) : EncScheme (GrayImage M N) α (GrayImage M N) :=
  EncScheme.ofPure gen
    (fun key img ↦ encryptMultiRound sys key r img)
    (fun key cipher ↦ decryptMultiRound sys key r cipher)
    (fun key img ↦ decryptMultiRound_encryptMultiRound sys key r img)

/-- Implicit-key ("key + mapping", Section 4.1 & 5.7) encryption packaged as a
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` where both the chaotic map structure and
initial condition are drawn from `gen`. -/
noncomputable def implicitKeyEncScheme {α : Type}
    (gen : PMF (ChaoticMapSystem α × α)) (r M N : ℕ) :
    EncScheme (GrayImage M N) (ChaoticMapSystem α × α) (GrayImage M N) :=
  EncScheme.ofPure gen
    (fun k img ↦ encryptMultiRound k.1 k.2 r img)
    (fun k cipher ↦ decryptMultiRound k.1 k.2 r cipher)
    (fun k img ↦ decryptMultiRound_encryptMultiRound k.1 k.2 r img)

/-- Section 5.1 key-space comparison (`main.tex:361`): `(10^15)^2 = 10^30` satisfies
`2^99 < (10^15)^2 < 2^100`. -/
theorem keySpace_approx_two_pow_100 :
    2 ^ 99 < (10 ^ 15 : ℕ) ^ 2 ∧ (10 ^ 15 : ℕ) ^ 2 < 2 ^ 100 := by
  norm_num

/-- Cardinality of the space of `M × N` 8-bit grayscale images is `256 ^ (M * N)`. -/
theorem natCard_grayImage (M N : ℕ) :
    Nat.card (GrayImage M N) = 256 ^ (M * N) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (flattenEquiv M N (ZMod 256))]
  simp [ZMod.card]

/-- Information-theoretic key-space obstruction via Shannon's theorem
(`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_keySpace_ge`):
no finite-key encryption scheme on `M × N` grayscale images with fewer than `256 ^ (M * N)`
keys can be `PerfectlySecret`. -/
theorem not_perfectlySecret_of_keySpace_lt {K : Type} [Finite K] {M N : ℕ}
    (scheme : EncScheme (GrayImage M N) K (GrayImage M N))
    (hK : Nat.card K < 256 ^ (M * N)) :
    ¬ scheme.PerfectlySecret := by
  intro hsec
  have hge := scheme.perfectlySecret_keySpace_ge hsec
  rw [natCard_grayImage] at hge
  omega

private theorem backwardDiffuse_add_left {P : ℕ} (t q : Fin P → ZMod 256) :
    backwardDiffuse t q = fun k ↦ backwardDiffuse t 0 k + backwardDiffuse 0 q k := by
  funext k
  rw [backwardDiffuse_eq_sum, backwardDiffuse_eq_sum, backwardDiffuse_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.zero_apply]
  ring

private def keystreamShiftEquiv {M N : ℕ}
    (rPerm : Equiv.Perm (Fin M)) (cPerm : Equiv.Perm (Fin N))
    (img : GrayImage M N) (q₁ : Fin (M * N) → ZMod 256) :
    (Fin (M * N) → ZMod 256) ≃ GrayImage M N :=
  let t₁ := forwardDiffuse (flattenImage (scrambleImage rPerm cPerm img)) q₁
  let shift : (Fin (M * N) → ZMod 256) ≃ (Fin (M * N) → ZMod 256) :=
    { toFun := fun q₂ k ↦ backwardDiffuse t₁ 0 k + backwardDiffuse 0 q₂ k
      invFun := fun c ↦ backwardDediffuse (fun k ↦ c k - backwardDiffuse t₁ 0 k) 0
      left_inv := fun q₂ ↦ by
        dsimp only
        have hsub : (fun k ↦ backwardDiffuse t₁ 0 k + backwardDiffuse 0 q₂ k -
            backwardDiffuse t₁ 0 k) = backwardDiffuse 0 q₂ := by
          funext k
          ring
        rw [hsub]
        have hswap : backwardDiffuse 0 q₂ = backwardDiffuse q₂ 0 := by
          funext k
          simp [backwardDiffuse_eq_sum]
        rw [hswap, backwardDediffuse_backwardDiffuse]
      right_inv := fun c ↦ by
        dsimp only
        have hswap : ∀ v : Fin (M * N) → ZMod 256,
            backwardDiffuse 0 v = backwardDiffuse v 0 := fun v ↦ by
          funext k
          simp [backwardDiffuse_eq_sum]
        funext k
        rw [hswap, backwardDiffuse_backwardDediffuse]
        ring }
  shift.trans (flattenEquiv M N (ZMod 256)).symm

/-- One-time-pad variant of the scrambling + two-round additive diffusion cipher
(`main.tex:361`), drawing fresh independent uniform keystreams `(q₁, q₂)` from
`(Fin (M * N) → ZMod 256) × (Fin (M * N) → ZMod 256)`. -/
noncomputable def otpDiffuseEncScheme (M N : ℕ)
    (rPerm : Equiv.Perm (Fin M)) (cPerm : Equiv.Perm (Fin N)) :
    EncScheme (GrayImage M N)
      ((Fin (M * N) → ZMod 256) × (Fin (M * N) → ZMod 256))
      (GrayImage M N) :=
  EncScheme.ofPure
    (PMF.uniformOfFintype ((Fin (M * N) → ZMod 256) × (Fin (M * N) → ZMod 256)))
    (fun qs img ↦ unflattenImage (twoRoundDiffuse (flattenImage (scrambleImage rPerm cPerm img))
      qs.1 qs.2))
    (fun qs cipher ↦ descrambleImage rPerm cPerm
      (unflattenImage (twoRoundDediffuse (flattenImage cipher) qs.1 qs.2)))
    (fun qs img ↦ by
      simp only [flattenImage_unflattenImage, twoRoundDediffuse_twoRoundDiffuse,
        unflattenImage_flattenImage, descrambleImage_scrambleImage])

/-- When fresh uniform keystreams `(q₁, q₂)` are used (the one-time-pad variant of Section 5.1,
`main.tex:361`), the scrambling + two-round additive diffusion scheme achieves information-theoretic
perfect secrecy in `Cslib.Crypto.Protocols.PerfectSecrecy`. -/
theorem otpDiffuseEncScheme_perfectlySecret (M N : ℕ)
    (rPerm : Equiv.Perm (Fin M)) (cPerm : Equiv.Perm (Fin N)) :
    (otpDiffuseEncScheme M N rPerm cPerm).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  have hdist : ∀ img : GrayImage M N,
      (otpDiffuseEncScheme M N rPerm cPerm).ciphertextDist img =
        PMF.uniformOfFintype (GrayImage M N) := by
    intro img
    change (PMF.uniformOfFintype ((Fin (M * N) → ZMod 256) × (Fin (M * N) → ZMod 256))).bind
      (fun qs ↦ PMF.pure (unflattenImage
        (twoRoundDiffuse (flattenImage (scrambleImage rPerm cPerm img)) qs.1 qs.2))) =
      PMF.uniformOfFintype (GrayImage M N)
    rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
    have hinner : ∀ q₁ : Fin (M * N) → ZMod 256,
        ((PMF.uniformOfFintype (Fin (M * N) → ZMod 256)).map fun b ↦ (q₁, b)).bind
          (fun qs ↦ PMF.pure (unflattenImage
            (twoRoundDiffuse (flattenImage (scrambleImage rPerm cPerm img)) qs.1 qs.2))) =
          PMF.uniformOfFintype (GrayImage M N) := by
      intro q₁
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      have heq :
          (fun q₂ ↦ PMF.pure (unflattenImage
            (twoRoundDiffuse (flattenImage (scrambleImage rPerm cPerm img)) q₁ q₂))) =
          (fun q₂ ↦ PMF.pure (keystreamShiftEquiv rPerm cPerm img q₁ q₂)) := by
        funext q₂
        congr 1
        ext i j
        simp only [unflattenImage, twoRoundDiffuse, keystreamShiftEquiv, Equiv.trans_apply,
          flattenEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        rw [backwardDiffuse_add_left]
      rw [heq]
      change (PMF.uniformOfFintype (Fin (M * N) → ZMod 256)).map
          (keystreamShiftEquiv rPerm cPerm img q₁) = PMF.uniformOfFintype (GrayImage M N)
      exact PMF.uniformOfFintype_map_equiv (keystreamShiftEquiv rPerm cPerm img q₁)
    simp only [hinner]
    exact PMF.bind_const _ _
  intro m₁ m₂
  rw [hdist m₁, hdist m₂]

/-! ### Implicit-Key Map-Structure Sensitivity Witness (Section 5.7, `main.tex:606-619`) -/

/-- Non-degenerate witness for Section 5.7 (`main.tex:611-618`): fixing the paper's key
`(x₀, y₀) = (0.2, 0.3)` and perturbing the Hénon coefficient from `a = 1.4` to `a = 1.3999`
(`|1.4 - 1.3999| = 10⁻⁴`, `main.tex:613`) alters the chaotic orbit already at the first step. -/
theorem implicitKey_henon_perturbation_diverges :
    discreteOrbit (henonSystem (7 / 5) (3 / 10)).step (1 / 5, 3 / 10) 1 ≠
      discreteOrbit (henonSystem (13999 / 10000) (3 / 10)).step (1 / 5, 3 / 10) 1 := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [henonSystem, discreteOrbit_succ, discreteOrbit_zero, henonMap_fst] at h1
  norm_num at h1

/-- General implicit-key failure criterion: decrypting a ciphertext with an alternative map
`sys₂` (under the same key `key`) fails to recover `img` if and only if `sys₁` and `sys₂`
produce distinct ciphertexts on `img`. -/
theorem decryptMultiRound_wrong_map_ne_iff {α : Type*}
    (sys₁ sys₂ : ChaoticMapSystem α) (key : α) (r : ℕ) {M N : ℕ} (img : GrayImage M N) :
    decryptMultiRound sys₂ key r (encryptMultiRound sys₁ key r img) ≠ img ↔
      encryptMultiRound sys₁ key r img ≠ encryptMultiRound sys₂ key r img := by
  constructor
  · intro hne heq
    apply hne
    rw [heq, decryptMultiRound_encryptMultiRound]
  · intro hne heq
    apply hne
    have h2 := congrArg (encryptMultiRound sys₂ key r) heq
    rw [encryptMultiRound_decryptMultiRound] at h2
    exact h2

private theorem quantizeNat_eq_of_bounds {ξ : ℝ} {n k : ℕ}
    (hlo : (n : ℝ) + (k : ℝ) / 256 ≤ |ξ|)
    (hhi : |ξ| < (n : ℝ) + ((k + 1 : ℕ) : ℝ) / 256) (hk : k < 256) :
    quantizeNat ξ = k := by
  unfold quantizeNat
  have hfloor : ⌊|ξ|⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · have hk0 : (0 : ℝ) ≤ (k : ℝ) / 256 := by positivity
      push_cast
      linarith
    · have hk1 : ((k + 1 : ℕ) : ℝ) / 256 ≤ 1 := by
        have hle : (k + 1 : ℝ) ≤ 256 := by exact_mod_cast hk
        push_cast
        linarith
      push_cast
      linarith
  have hfract : Int.fract |ξ| = |ξ| - (n : ℝ) := by
    rw [Int.fract, hfloor]
    push_cast
    rfl
  rw [hfract]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / 256 := by positivity
  exact (Nat.floor_eq_iff (by linarith)).2 ⟨by linarith, by push_cast at hhi ⊢; linarith⟩

private theorem encryptTwoRound_last_pixel_2x2 {α : Type*} (sys : ChaoticMapSystem α) (key : α)
    (img : GrayImage 2 2) :
    encryptTwoRound sys key img 1 1 =
      (∑ i : Fin 2, ∑ j : Fin 2, img i j) +
        (∑ k : Fin 4, roundKeystream sys key 2 2 0 k) +
        roundKeystream sys key 2 2 1 3 := by
  simp only [encryptTwoRound, encryptMultiRound, multiRoundDiffuse, Fin.last, twoRoundDiffuse,
    unflattenImage]
  have hidx3 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = (3 : Fin (2 * 2)) := by decide
  rw [hidx3, backwardDiffuse_last _ _ (by decide : (3 : Fin (2 * 2)).val + 1 = 2 * 2),
    forwardDiffuse_eq_sum]
  have hall : (Finset.univ.filter fun j : Fin (2 * 2) ↦ j ≤ 3) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, iff_true]
    exact Nat.le_of_lt_succ j.isLt
  rw [hall, Finset.sum_add_distrib]
  have hflatSum :
      (∑ k : Fin (2 * 2),
          flattenImage
            (scrambleImage (sortPerm (rowChaoticSeq sys.step sys.obsX key 2))
              (sortPerm (colChaoticSeq sys.step sys.obsY key 2)) img) k) =
        ∑ i : Fin 2, ∑ j : Fin 2, img i j := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    rw [Fintype.sum_prod_type]
    simp only [flattenImage, Equiv.symm_apply_apply, scrambleImage_apply]
    let rPerm := sortPerm (rowChaoticSeq sys.step sys.obsX key 2)
    let cPerm := sortPerm (colChaoticSeq sys.step sys.obsY key 2)
    calc
      (∑ i : Fin 2, ∑ j : Fin 2, img (rPerm i) (cPerm j))
          = ∑ i : Fin 2, ∑ j : Fin 2, img (rPerm i) j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              exact Equiv.sum_comp cPerm (fun j ↦ img (rPerm i) j)
      _ = ∑ i : Fin 2, ∑ j : Fin 2, img i j :=
            Equiv.sum_comp rPerm (fun i ↦ ∑ j : Fin 2, img i j)
  rw [hflatSum]

/-- Concrete non-degenerate `2 × 2` implicit-key witness (Section 5.7): under the same initial
key `(0, 0)`, encrypting any `2 × 2` image with `henonSystem 0 (1 / 2)` and attempting
decryption with `henonSystem 0 (1 / 4)` fails to recover the plaintext
(`56 ≠ 157 (mod 256)` at pixel `(1, 1)`). -/
theorem implicitKey_wrong_map_2x2_decryption_fails (img : GrayImage 2 2) :
    decryptTwoRound (henonSystem 0 (1 / 4)) (0, 0)
        (encryptTwoRound (henonSystem 0 (1 / 2)) (0, 0) img) ≠ img := by
  unfold decryptTwoRound encryptTwoRound
  rw [decryptMultiRound_wrong_map_ne_iff]
  intro heq
  have h11 : encryptTwoRound (henonSystem 0 (1 / 2)) (0, 0) img 1 1 =
      encryptTwoRound (henonSystem 0 (1 / 4)) (0, 0) img 1 1 :=
    congrFun (congrFun heq 1) 1
  rw [encryptTwoRound_last_pixel_2x2, encryptTwoRound_last_pixel_2x2] at h11
  have hA :
      (∑ k : Fin 4, roundKeystream (henonSystem 0 (1 / 2)) (0, 0) 2 2 0 k) +
        roundKeystream (henonSystem 0 (1 / 2)) (0, 0) 2 2 1 3 = (56 : ZMod 256) := by
    have h5 : (discreteOrbit (henonMap 0 (1 / 2)) (0, 0) 5).1 = 7 / 4 := by
      simp only [discreteOrbit_succ, discreteOrbit_zero, henonMap_fst, henonMap_snd]
      norm_num
    have h6 : (discreteOrbit (henonMap 0 (1 / 2)) (0, 0) 6).1 = 7 / 4 := by
      simp only [discreteOrbit_succ, discreteOrbit_zero, henonMap_fst, henonMap_snd]
      norm_num
    have h7 : (discreteOrbit (henonMap 0 (1 / 2)) (0, 0) 7).1 = 15 / 8 := by
      simp only [discreteOrbit_succ, discreteOrbit_zero, henonMap_fst, henonMap_snd]
      norm_num
    have h8 : (discreteOrbit (henonMap 0 (1 / 2)) (0, 0) 8).1 = 15 / 8 := by
      simp only [discreteOrbit_succ, discreteOrbit_zero, henonMap_fst, henonMap_snd]
      norm_num
    have h12 : (discreteOrbit (henonMap 0 (1 / 2)) (0, 0) 12).1 = 63 / 32 := by
      simp only [discreteOrbit_succ, discreteOrbit_zero, henonMap_fst, henonMap_snd]
      norm_num
    have hq5 : quantizeNat (7 / 4 : ℝ) = 192 :=
      quantizeNat_eq_of_bounds (n := 1) (k := 192) (by norm_num) (by norm_num) (by decide)
    have hq7 : quantizeNat (15 / 8 : ℝ) = 224 :=
      quantizeNat_eq_of_bounds (n := 1) (k := 224) (by norm_num) (by norm_num) (by decide)
    have hq12 : quantizeNat (63 / 32 : ℝ) = 248 :=
      quantizeNat_eq_of_bounds (n := 1) (k := 248) (by norm_num) (by norm_num) (by decide)
    rw [Fin.sum_univ_four]
    simp only [roundKeystream, diffusionChaoticSeq_apply, quantizeByte, henonSystem]
    change (quantizeNat (discreteOrbit (henonMap 0 (1 / 2)) (0, 0) 5).1 : ZMod 256) +
        (quantizeNat (discreteOrbit (henonMap 0 (1 / 2)) (0, 0) 6).1 : ZMod 256) +
        (quantizeNat (discreteOrbit (henonMap 0 (1 / 2)) (0, 0) 7).1 : ZMod 256) +
        (quantizeNat (discreteOrbit (henonMap 0 (1 / 2)) (0, 0) 8).1 : ZMod 256) +
        (quantizeNat (discreteOrbit (henonMap 0 (1 / 2)) (0, 0) 12).1 : ZMod 256) = 56
    rw [h5, h6, h7, h8, h12, hq5, hq7, hq12]
    decide
  have hB :
      (∑ k : Fin 4, roundKeystream (henonSystem 0 (1 / 4)) (0, 0) 2 2 0 k) +
        roundKeystream (henonSystem 0 (1 / 4)) (0, 0) 2 2 1 3 = (157 : ZMod 256) := by
    have h5 : (discreteOrbit (henonMap 0 (1 / 4)) (0, 0) 5).1 = 21 / 16 := by
      simp only [discreteOrbit_succ, discreteOrbit_zero, henonMap_fst, henonMap_snd]
      norm_num
    have h6 : (discreteOrbit (henonMap 0 (1 / 4)) (0, 0) 6).1 = 21 / 16 := by
      simp only [discreteOrbit_succ, discreteOrbit_zero, henonMap_fst, henonMap_snd]
      norm_num
    have h7 : (discreteOrbit (henonMap 0 (1 / 4)) (0, 0) 7).1 = 85 / 64 := by
      simp only [discreteOrbit_succ, discreteOrbit_zero, henonMap_fst, henonMap_snd]
      norm_num
    have h8 : (discreteOrbit (henonMap 0 (1 / 4)) (0, 0) 8).1 = 85 / 64 := by
      simp only [discreteOrbit_succ, discreteOrbit_zero, henonMap_fst, henonMap_snd]
      norm_num
    have h12 : (discreteOrbit (henonMap 0 (1 / 4)) (0, 0) 12).1 = 1365 / 1024 := by
      simp only [discreteOrbit_succ, discreteOrbit_zero, henonMap_fst, henonMap_snd]
      norm_num
    have hq5 : quantizeNat (21 / 16 : ℝ) = 80 :=
      quantizeNat_eq_of_bounds (n := 1) (k := 80) (by norm_num) (by norm_num) (by decide)
    have hq7 : quantizeNat (85 / 64 : ℝ) = 84 :=
      quantizeNat_eq_of_bounds (n := 1) (k := 84) (by norm_num) (by norm_num) (by decide)
    have hq12 : quantizeNat (1365 / 1024 : ℝ) = 85 :=
      quantizeNat_eq_of_bounds (n := 1) (k := 85) (by norm_num) (by norm_num) (by decide)
    rw [Fin.sum_univ_four]
    simp only [roundKeystream, diffusionChaoticSeq_apply, quantizeByte, henonSystem]
    change (quantizeNat (discreteOrbit (henonMap 0 (1 / 4)) (0, 0) 5).1 : ZMod 256) +
        (quantizeNat (discreteOrbit (henonMap 0 (1 / 4)) (0, 0) 6).1 : ZMod 256) +
        (quantizeNat (discreteOrbit (henonMap 0 (1 / 4)) (0, 0) 7).1 : ZMod 256) +
        (quantizeNat (discreteOrbit (henonMap 0 (1 / 4)) (0, 0) 8).1 : ZMod 256) +
        (quantizeNat (discreteOrbit (henonMap 0 (1 / 4)) (0, 0) 12).1 : ZMod 256) = 157
    rw [h5, h6, h7, h8, h12, hq5, hq7, hq12]
    decide
  rw [add_assoc, hA, add_assoc, hB] at h11
  have hconst : (56 : ZMod 256) = 157 := add_left_cancel h11
  revert hconst
  decide

end Papers.arxiv_2605_21118
