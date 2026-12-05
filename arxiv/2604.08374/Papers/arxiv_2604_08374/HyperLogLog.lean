module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Hodge, Melissa Barrientos Trinanes,
   "City-Scale Visibility Graph Analysis via GPU-Accelerated HyperBall", arXiv:2604.08374,
   https://arxiv.org/abs/2604.08374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# HyperLogLog Sketches, 4-Bit Register Packing, Chunked Union, and Estimators

This module formalizes HyperLogLog (HLL) sketches with `m = 2 ^ p` registers, the register-wise
maximum union semilattice, SplitMix64 singleton insertion, chunked GPU decode-union equivalence,
4-bit nibble packing (`two 4-bit registers per byte`), and the Flajolet harmonic-mean and
small-range linear-counting cardinality estimators from Sections 2.3, 3.3, and 3.4 of Hodge and
Barrientos Trinanes, *City-Scale Visibility Graph Analysis via GPU-Accelerated HyperBall*
(`arXiv:2604.08374`, `main.tex:204-215, 373-396, 491-533`).

## Main definitions

- `Papers.arxiv_2604_08374.HllSketch`: `m = 2 ^ p`-register HyperLogLog sketch equipped with
  pointwise `SemilatticeSup` and `OrderBot` instances.
- `Papers.arxiv_2604_08374.splitMix64`: 64-bit SplitMix64 finalizer hash (`main.tex:377-379`).
- `Papers.arxiv_2604_08374.singletonSketch` and `Papers.arxiv_2604_08374.setSketch`: HLL
  sketches of singletons and finite sets.
- `Papers.arxiv_2604_08374.foldUnion` and `Papers.arxiv_2604_08374.chunkedUnion`: sequential
  and chunked (shared-memory GPU) union reductions (`main.tex:499-505`).
- `Papers.arxiv_2604_08374.packNibble`, `Papers.arxiv_2604_08374.unpackNibble`, and
  `Papers.arxiv_2604_08374.nibbleEquiv`: 4-bit register packing bijection (`main.tex:380-381`).
- `Papers.arxiv_2604_08374.hllHarmonicSum`, `Papers.arxiv_2604_08374.hllRawEstimate`,
  `Papers.arxiv_2604_08374.hllZeroRegisters`, `Papers.arxiv_2604_08374.hllLinearCounting`, and
  `Papers.arxiv_2604_08374.hllEstimate`: HyperLogLog cardinality estimators.

## Main results

- `Papers.arxiv_2604_08374.HllSketch.finset_sup_reg`: register-wise characterization of finite
  suprema of HLL sketches.
- `Papers.arxiv_2604_08374.chunkedUnion_eq_foldUnion` and
  `Papers.arxiv_2604_08374.foldUnion_map_eq_sup`: chunked GPU decode-union computes the exact
  same sketch as sequential CPU union and setwise `Finset.sup`.
- `Papers.arxiv_2604_08374.unpackNibble_packedNibbleMax` and
  `Papers.arxiv_2604_08374.doubleBufferBytes_eq`: 4-bit packed register max commutes with
  packing/unpacking and double-buffered VRAM layout requires `N * 2 ^ p` bytes (`main.tex:531`).
- `Papers.arxiv_2604_08374.hllRawEstimate_mono` and
  `Papers.arxiv_2604_08374.hllLinearCounting_mono`: monotonicity of both the raw harmonic-mean
  estimator and the small-range linear-counting estimator in the register order.
-/

public section

namespace Papers.arxiv_2604_08374

/-! ### HyperLogLog Sketch Carrier and Register-Wise Max Semilattice -/

/-- A HyperLogLog (HLL) register sketch at precision `p : ℕ`, storing `m = 2 ^ p` non-negative
integer registers (`main.tex:207-209, 374-376`). -/
@[ext] structure HllSketch (p : ℕ) where
  /-- Per-bucket maximum leading-zero rank register array of length `2 ^ p`. -/
  reg : Fin (2 ^ p) → ℕ

namespace HllSketch

/-- Pointwise partial order on HLL sketches: `a ≤ b` iff every register of `a` is at most the
corresponding register of `b`. -/
instance instPartialOrder (p : ℕ) : PartialOrder (HllSketch p) where
  le a b := ∀ j : Fin (2 ^ p), a.reg j ≤ b.reg j
  le_refl _ _ := le_rfl
  le_trans _ _ _ hab hbc j := (hab j).trans (hbc j)
  le_antisymm _ _ hab hba := HllSketch.ext (funext fun j ↦ le_antisymm (hab j) (hba j))

/-- Pointwise register-wise maximum union semilattice on HLL sketches (`main.tex:213-215, 388`). -/
instance instSemilatticeSup (p : ℕ) : SemilatticeSup (HllSketch p) where
  sup a b := ⟨fun j ↦ max (a.reg j) (b.reg j)⟩
  le_sup_left a b j := le_max_left (a.reg j) (b.reg j)
  le_sup_right a b j := le_max_right (a.reg j) (b.reg j)
  sup_le _ _ _ hac hbc j := max_le (hac j) (hbc j)

/-- Zero-initialized HLL sketch (`⊥`, all `2 ^ p` registers set to `0`, `main.tex:442-443`). -/
instance instOrderBot (p : ℕ) : OrderBot (HllSketch p) where
  bot := ⟨fun _ ↦ 0⟩
  bot_le _ _ := Nat.zero_le _

/-- Characterization of the register order on `HllSketch`. -/
theorem le_iff {p : ℕ} {a b : HllSketch p} :
    a ≤ b ↔ ∀ j : Fin (2 ^ p), a.reg j ≤ b.reg j := by
  rfl

/-- Register evaluation of the zero-initialized sketch `⊥`. -/
@[simp] theorem bot_reg (p : ℕ) (j : Fin (2 ^ p)) : (⊥ : HllSketch p).reg j = 0 := by
  rfl

/-- Register evaluation of the register-wise union `a ⊔ b`. -/
@[simp] theorem sup_reg {p : ℕ} (a b : HllSketch p) (j : Fin (2 ^ p)) :
    (a ⊔ b).reg j = max (a.reg j) (b.reg j) := by
  rfl

/-- Register-wise evaluation of a finite supremum `Finset.sup` of HLL sketches. -/
theorem finset_sup_reg {ι : Type*} {p : ℕ} (S : Finset ι) (f : ι → HllSketch p)
    (j : Fin (2 ^ p)) :
    (S.sup f).reg j = S.sup fun x ↦ (f x).reg j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, bot_reg, Nat.bot_eq_zero]
  | insert a s ha ih =>
    simp only [Finset.sup_insert, sup_reg, ih]

end HllSketch

/-! ### SplitMix64 Finalizer and Singleton/Set Sketch Construction -/

/-- The 64-bit SplitMix64 finalizer hash used identically on CPU (Rust) and GPU (CUDA) to map
vertex identifiers into uniform 64-bit hashes (`main.tex:377-379, 445, 496-497`). -/
def splitMix64 (x : BitVec 64) : BitVec 64 :=
  let x₁ := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9#64
  let x₂ := (x₁ ^^^ (x₁ >>> 27)) * 0x94d049bb133111eb#64
  x₂ ^^^ (x₂ >>> 31)

/-- Counts leading zeros in the `w`-bit unsigned binary representation of `x`. -/
def countLeadingZerosAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w + 1, x => if 2 ^ w ≤ x then 0 else 1 + countLeadingZerosAux w x

/-- `countLeadingZerosAux w x` is bounded above by the bit-width `w`. -/
theorem countLeadingZerosAux_le (w x : ℕ) : countLeadingZerosAux w x ≤ w := by
  induction w with
  | zero => exact le_rfl
  | succ w ih =>
    unfold countLeadingZerosAux
    split_ifs
    · exact Nat.zero_le _
    · omega

/-- HLL register bucket index extracted from the low `p` bits of a 64-bit hash. -/
def hllBucket (p : ℕ) (h : BitVec 64) : Fin (2 ^ p) :=
  ⟨h.toNat % 2 ^ p, Nat.mod_lt _ (Nat.two_pow_pos p)⟩

/-- HLL leading-zero rank `ρ(w) = 1 + clz(w)` extracted from the remaining `64 - p` bits of a
64-bit hash (`main.tex:208-209`). -/
def hllRank (p : ℕ) (h : BitVec 64) : ℕ :=
  1 + countLeadingZerosAux (64 - p) (h.toNat / 2 ^ p)

/-- Every HLL leading-zero rank is at least `1`. -/
theorem one_le_hllRank (p : ℕ) (h : BitVec 64) : 1 ≤ hllRank p h := by
  unfold hllRank
  omega

/-- Singleton HLL sketch obtained by inserting vertex `v` under hash function `hash`
(`main.tex:377-379, 444-446`). -/
def singletonSketch {V : Type*} (p : ℕ) (hash : V → BitVec 64) (v : V) : HllSketch p where
  reg j := if j = hllBucket p (hash v) then hllRank p (hash v) else 0

/-- Inserting `v` sets its bucket register to `hllRank p (hash v) ≥ 1`. -/
theorem singletonSketch_reg_bucket {V : Type*} (p : ℕ) (hash : V → BitVec 64) (v : V) :
    (singletonSketch p hash v).reg (hllBucket p (hash v)) = hllRank p (hash v) := by
  simp only [singletonSketch, ↓reduceIte]

/-- All non-target buckets of a singleton sketch remain `0`. -/
theorem singletonSketch_reg_of_ne {V : Type*} (p : ℕ) (hash : V → BitVec 64) (v : V)
    {j : Fin (2 ^ p)} (hj : j ≠ hllBucket p (hash v)) :
    (singletonSketch p hash v).reg j = 0 := by
  simp only [singletonSketch, hj, ↓reduceIte]

/-- HLL sketch of a finite vertex set `S : Finset V` obtained by register-wise union of singleton
sketches `init`. -/
def setSketch {V : Type*} {p : ℕ} (init : V → HllSketch p) (S : Finset V) : HllSketch p :=
  S.sup init

/-- The sketch of the empty set is the zero sketch `⊥`. -/
@[simp] theorem setSketch_empty {V : Type*} {p : ℕ} (init : V → HllSketch p) :
    setSketch init ∅ = ⊥ := by
  simp only [setSketch, Finset.sup_empty]

/-- The sketch of a singleton `{v}` equals `init v`. -/
@[simp] theorem setSketch_singleton {V : Type*} {p : ℕ} (init : V → HllSketch p) (v : V) :
    setSketch init {v} = init v := by
  simp only [setSketch, Finset.sup_singleton]

/-- Union of sets corresponds to register-wise max-union of their HLL sketches (`main.tex:213`). -/
theorem setSketch_union {V : Type*} [DecidableEq V] {p : ℕ} (init : V → HllSketch p)
    (S T : Finset V) :
    setSketch init (S ∪ T) = setSketch init S ⊔ setSketch init T := by
  simp only [setSketch, Finset.sup_union]

/-- Monotonicity of `setSketch` with respect to subset inclusion. -/
theorem setSketch_mono {V : Type*} {p : ℕ} (init : V → HllSketch p) {S T : Finset V}
    (h : S ⊆ T) :
    setSketch init S ≤ setSketch init T :=
  Finset.sup_mono h

/-! ### Chunked GPU Decode-Union Equivalence -/

/-- Sequential register-wise max-union reduction over a list of neighbour sketches. -/
def foldUnion {p : ℕ} (init : HllSketch p) (xs : List (HllSketch p)) : HllSketch p :=
  xs.foldl (· ⊔ ·) init

/-- Chunked register-wise max-union reduction modelling `hll_decode_union_kernel`, which decodes
neighbours into fixed-size shared-memory chunks (e.g. `4096` entries) and synchronizes between
chunks (`main.tex:499-505`). -/
def chunkedUnion {p : ℕ} (init : HllSketch p) (chunks : List (List (HllSketch p))) :
    HllSketch p :=
  chunks.foldl (fun acc ch ↦ acc ⊔ ch.foldl (· ⊔ ·) ⊥) init

private lemma foldl_sup_eq_sup_foldl {p : ℕ} (a b : HllSketch p) (xs : List (HllSketch p)) :
    xs.foldl (· ⊔ ·) (a ⊔ b) = a ⊔ xs.foldl (· ⊔ ·) b := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, sup_assoc]
    exact ih a (b ⊔ x)

/-- Sequential union distributes over list concatenation. -/
theorem foldUnion_append {p : ℕ} (init : HllSketch p) (xs ys : List (HllSketch p)) :
    foldUnion init (xs ++ ys) = foldUnion init xs ⊔ foldUnion ⊥ ys := by
  simp only [foldUnion, List.foldl_append]
  have h := foldl_sup_eq_sup_foldl (xs.foldl (· ⊔ ·) init) ⊥ ys
  simpa only [sup_bot_eq] using h

/-- Chunked GPU decode-union equivalence (`main.tex:499-505`): partitioning a decoded neighbour
list into arbitrary shared-memory chunks produces the exact same HLL sketch as sequential
propagation. -/
theorem chunkedUnion_eq_foldUnion {p : ℕ} (init : HllSketch p)
    (chunks : List (List (HllSketch p))) :
    chunkedUnion init chunks = foldUnion init chunks.flatten := by
  induction chunks generalizing init with
  | nil => rfl
  | cons ch rest ih =>
    simp only [chunkedUnion, List.foldl_cons, List.flatten_cons]
    change chunkedUnion (init ⊔ foldUnion ⊥ ch) rest = foldUnion init (ch ++ rest.flatten)
    rw [ih, foldUnion_append]
    have hch : foldUnion init ch = init ⊔ foldUnion ⊥ ch := by
      simpa only [foldUnion, sup_bot_eq] using foldl_sup_eq_sup_foldl init ⊥ ch
    rw [hch]
    simpa only [foldUnion, sup_bot_eq] using
      foldl_sup_eq_sup_foldl (init ⊔ foldUnion ⊥ ch) ⊥ rest.flatten

/-- Folding register-wise max-union over a list `L.map f` equals `init ⊔ L.toFinset.sup f`,
confirming complete order- and duplicate-independence across CPU and GPU implementations. -/
theorem foldUnion_map_eq_sup {α : Type*} [DecidableEq α] {p : ℕ} (init : HllSketch p)
    (f : α → HllSketch p) (L : List α) :
    foldUnion init (L.map f) = init ⊔ L.toFinset.sup f := by
  induction L generalizing init with
  | nil => simp only [foldUnion, List.map_nil, List.foldl_nil, List.toFinset_nil,
      Finset.sup_empty, sup_bot_eq]
  | cons a as ih =>
    simp only [foldUnion, List.map_cons, List.foldl_cons, List.toFinset_cons, Finset.sup_insert]
    rw [← foldUnion, ih (init ⊔ f a), sup_assoc]

/-! ### 4-Bit Packed Nibble Layout -/

/-- Packs two 4-bit HLL registers `(lo, hi) : Fin 16 × Fin 16` into a single byte (`UInt8`),
matching the 4-bit packed layout (`two 4-bit registers per byte`, `main.tex:380-381, 519`). -/
def packNibble (lo hi : Fin 16) : UInt8 :=
  UInt8.ofNat (lo.val + 16 * hi.val)

/-- Unpacks a packed byte into its low and high 4-bit registers. -/
def unpackNibble (b : UInt8) : Fin 16 × Fin 16 :=
  (⟨b.toNat % 16, by omega⟩, ⟨b.toNat / 16, by have := b.toNat_lt; omega⟩)

/-- Unpacking a packed pair of 4-bit registers recovers the original pair verbatim. -/
@[simp] theorem unpackNibble_packNibble (lo hi : Fin 16) :
    unpackNibble (packNibble lo hi) = (lo, hi) := by
  have hlt : lo.val + 16 * hi.val < 256 := by omega
  have hto : (packNibble lo hi).toNat = lo.val + 16 * hi.val := by
    rw [packNibble, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  refine Prod.ext ?_ ?_
  · ext; simp only [unpackNibble, hto]; omega
  · ext; simp only [unpackNibble, hto]; omega

/-- Packing the unpacked halves of any byte recovers the original byte verbatim. -/
@[simp] theorem packNibble_unpackNibble (b : UInt8) :
    packNibble (unpackNibble b).1 (unpackNibble b).2 = b := by
  have hsum : b.toNat % 16 + 16 * (b.toNat / 16) = b.toNat := by omega
  simp only [packNibble, unpackNibble, hsum, UInt8.ofNat_toNat]

/-- Bijection between pairs of 4-bit registers and bytes (`(Fin 16 × Fin 16) ≃ UInt8`). -/
def nibbleEquiv : (Fin 16 × Fin 16) ≃ UInt8 where
  toFun p := packNibble p.1 p.2
  invFun := unpackNibble
  left_inv p := unpackNibble_packNibble p.1 p.2
  right_inv := packNibble_unpackNibble

/-- Element-wise maximum on packed 4-bit register bytes. -/
def packedNibbleMax (b₁ b₂ : UInt8) : UInt8 :=
  let p₁ := unpackNibble b₁
  let p₂ := unpackNibble b₂
  packNibble (max p₁.1 p₂.1) (max p₁.2 p₂.2)

/-- Packed byte-level maximum commutes with nibble unpacking. -/
theorem unpackNibble_packedNibbleMax (b₁ b₂ : UInt8) :
    unpackNibble (packedNibbleMax b₁ b₂) =
      (max (unpackNibble b₁).1 (unpackNibble b₂).1,
        max (unpackNibble b₁).2 (unpackNibble b₂).2) := by
  simp only [packedNibbleMax, unpackNibble_packNibble]

/-- Exact VRAM footprint of double-buffered 4-bit packed HLL registers (`main.tex:380, 531`):
for `p ≥ 1`, two buffers of `N * (2 ^ p / 2)` bytes occupy exactly `N * 2 ^ p` bytes. -/
theorem doubleBufferBytes_eq (N : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    2 * (N * (2 ^ p / 2)) = N * 2 ^ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  rw [hpow, Nat.mul_div_cancel_left _ (by omega)]
  ring

/-! ### HyperLogLog Cardinality Estimators -/

/-- Harmonic-mean denominator `Z = ∑_{j=0}^{m-1} 2^{-R[j]}` of an HLL sketch (`main.tex:210`). -/
noncomputable def hllHarmonicSum {p : ℕ} (s : HllSketch p) : ℝ :=
  ∑ j : Fin (2 ^ p), (2 : ℝ) ^ (-(s.reg j : ℤ))

/-- Raw Flajolet HLL cardinality estimator `E = α_m · m² / Z` (`main.tex:210, 393-395`). -/
noncomputable def hllRawEstimate {p : ℕ} (α : ℝ) (s : HllSketch p) : ℝ :=
  α * ((2 ^ p : ℕ) : ℝ) ^ 2 / hllHarmonicSum s

/-- Count `V₀` of zero registers in an HLL sketch (used by small-range linear counting). -/
def hllZeroRegisters {p : ℕ} (s : HllSketch p) : ℕ :=
  (Finset.univ.filter fun j : Fin (2 ^ p) ↦ s.reg j = 0).card

/-- Small-range linear-counting estimator `m · ln(m / V₀)` (`main.tex:394-395, 510-511`). -/
noncomputable def hllLinearCounting {p : ℕ} (s : HllSketch p) : ℝ :=
  ((2 ^ p : ℕ) : ℝ) * Real.log (((2 ^ p : ℕ) : ℝ) / (hllZeroRegisters s : ℝ))

/-- Combined Flajolet HLL estimator with small-range linear counting below `2.5 * m`
(`main.tex:393-395`). -/
noncomputable def hllEstimate {p : ℕ} (α : ℝ) (s : HllSketch p) : ℝ :=
  if hllRawEstimate α s ≤ (5 / 2 : ℝ) * ((2 ^ p : ℕ) : ℝ) ∧ 0 < hllZeroRegisters s then
    hllLinearCounting s
  else
    hllRawEstimate α s

/-- The harmonic-mean denominator is strictly positive for every HLL sketch. -/
theorem hllHarmonicSum_pos {p : ℕ} (s : HllSketch p) : 0 < hllHarmonicSum s := by
  have hne : (Finset.univ : Finset (Fin (2 ^ p))).Nonempty := by
    refine ⟨⟨0, Nat.two_pow_pos p⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun j _ ↦ zpow_pos (by norm_num : (0 : ℝ) < 2) _) hne

/-- Each register contributes at most `1` to `hllHarmonicSum`, so `hllHarmonicSum s ≤ 2 ^ p`. -/
theorem hllHarmonicSum_le {p : ℕ} (s : HllSketch p) :
    hllHarmonicSum s ≤ ((2 ^ p : ℕ) : ℝ) := by
  calc
    hllHarmonicSum s ≤ ∑ _j : Fin (2 ^ p), (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hneg : -(s.reg j : ℤ) ≤ 0 := by omega
      exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) hneg
    _ = ((2 ^ p : ℕ) : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- On the zero-initialized sketch `⊥`, `hllHarmonicSum ⊥ = 2 ^ p`. -/
@[simp] theorem hllHarmonicSum_bot (p : ℕ) :
    hllHarmonicSum (⊥ : HllSketch p) = ((2 ^ p : ℕ) : ℝ) := by
  simp only [hllHarmonicSum, HllSketch.bot_reg, Nat.cast_zero, neg_zero, zpow_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- `hllHarmonicSum` is antitone with respect to the pointwise register order. -/
theorem hllHarmonicSum_anti {p : ℕ} {s₁ s₂ : HllSketch p} (h : s₁ ≤ s₂) :
    hllHarmonicSum s₂ ≤ hllHarmonicSum s₁ := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj : -(s₂.reg j : ℤ) ≤ -(s₁.reg j : ℤ) := by
    have := h j
    omega
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj

/-- The raw HLL cardinality estimator is strictly positive whenever `α > 0`. -/
theorem hllRawEstimate_pos {p : ℕ} {α : ℝ} (hα : 0 < α) (s : HllSketch p) :
    0 < hllRawEstimate α s := by
  unfold hllRawEstimate
  have hm : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos p
  exact div_pos (mul_pos hα (sq_pos_of_pos hm)) (hllHarmonicSum_pos s)

/-- On the zero sketch `⊥`, `hllRawEstimate α ⊥ = α * 2 ^ p`. -/
@[simp] theorem hllRawEstimate_bot (p : ℕ) (α : ℝ) :
    hllRawEstimate α (⊥ : HllSketch p) = α * ((2 ^ p : ℕ) : ℝ) := by
  unfold hllRawEstimate
  rw [hllHarmonicSum_bot]
  have hm : ((2 ^ p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos p).ne'
  field_simp

/-- The raw Flajolet HLL cardinality estimator is monotone in the register order (`α ≥ 0`). -/
theorem hllRawEstimate_mono {p : ℕ} {α : ℝ} (hα : 0 ≤ α) {s₁ s₂ : HllSketch p} (h : s₁ ≤ s₂) :
    hllRawEstimate α s₁ ≤ hllRawEstimate α s₂ := by
  unfold hllRawEstimate
  have hnum : 0 ≤ α * ((2 ^ p : ℕ) : ℝ) ^ 2 := by positivity
  exact div_le_div_of_nonneg_left hnum (hllHarmonicSum_pos s₂) (hllHarmonicSum_anti h)

/-- Number of zero registers is at most `2 ^ p`. -/
theorem hllZeroRegisters_le {p : ℕ} (s : HllSketch p) : hllZeroRegisters s ≤ 2 ^ p := by
  calc
    hllZeroRegisters s ≤ (Finset.univ : Finset (Fin (2 ^ p))).card := Finset.card_filter_le _ _
    _ = 2 ^ p := by rw [Finset.card_univ, Fintype.card_fin]

/-- On the zero sketch `⊥`, all `2 ^ p` registers are zero. -/
@[simp] theorem hllZeroRegisters_bot (p : ℕ) : hllZeroRegisters (⊥ : HllSketch p) = 2 ^ p := by
  simp only [hllZeroRegisters, HllSketch.bot_reg, Finset.filter_true, Finset.card_univ,
    Fintype.card_fin]

/-- Number of zero registers is antitone in the register order. -/
theorem hllZeroRegisters_anti {p : ℕ} {s₁ s₂ : HllSketch p} (h : s₁ ≤ s₂) :
    hllZeroRegisters s₂ ≤ hllZeroRegisters s₁ := by
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  have := h j
  omega

/-- Small-range linear counting returns `0` on the zero-initialized sketch `⊥`. -/
@[simp] theorem hllLinearCounting_bot (p : ℕ) : hllLinearCounting (⊥ : HllSketch p) = 0 := by
  unfold hllLinearCounting
  rw [hllZeroRegisters_bot]
  have hm : ((2 ^ p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos p).ne'
  rw [div_self hm, Real.log_one, mul_zero]

/-- Small-range linear counting is non-negative whenever at least one register is zero. -/
theorem hllLinearCounting_nonneg {p : ℕ} {s : HllSketch p} (hz : 0 < hllZeroRegisters s) :
    0 ≤ hllLinearCounting s := by
  unfold hllLinearCounting
  have hm : (0 : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := Nat.cast_nonneg _
  have hz' : (0 : ℝ) < (hllZeroRegisters s : ℝ) := by exact_mod_cast hz
  have hle : (hllZeroRegisters s : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by
    exact_mod_cast hllZeroRegisters_le s
  have h1 : (1 : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) / (hllZeroRegisters s : ℝ) :=
    (one_le_div hz').mpr hle
  exact mul_nonneg hm (Real.log_nonneg h1)

/-- Small-range linear counting is monotone in the register order whenever `s₂` retains at least
one zero register. -/
theorem hllLinearCounting_mono {p : ℕ} {s₁ s₂ : HllSketch p} (h : s₁ ≤ s₂)
    (hz₂ : 0 < hllZeroRegisters s₂) :
    hllLinearCounting s₁ ≤ hllLinearCounting s₂ := by
  unfold hllLinearCounting
  have hm : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos p
  have hz₂' : (0 : ℝ) < (hllZeroRegisters s₂ : ℝ) := by exact_mod_cast hz₂
  have hanti : (hllZeroRegisters s₂ : ℝ) ≤ (hllZeroRegisters s₁ : ℝ) := by
    exact_mod_cast hllZeroRegisters_anti h
  have hz₁' : (0 : ℝ) < (hllZeroRegisters s₁ : ℝ) := lt_of_lt_of_le hz₂' hanti
  have hdiv : ((2 ^ p : ℕ) : ℝ) / (hllZeroRegisters s₁ : ℝ) ≤
      ((2 ^ p : ℕ) : ℝ) / (hllZeroRegisters s₂ : ℝ) :=
    div_le_div_of_nonneg_left hm.le hz₂' hanti
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hm hz₁') hdiv) hm.le

end Papers.arxiv_2604_08374
