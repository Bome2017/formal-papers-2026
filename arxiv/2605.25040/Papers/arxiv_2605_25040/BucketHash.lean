module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy S. Shlyk, "CAFS: A Cache-Aware
   Frequency Sort for Low-Cardinality Integer Data on x86-64", arXiv:2605.25040v1,
   https://arxiv.org/abs/2605.25040v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative Hash, SIMD Cache-Line Bucket, and Poisson Overflow Model (arXiv:2605.25040, §4.2)

This module formalizes Section 4.2 (`\label{sec:bucket}`), Algorithm 1 (`\label{alg:bucket}`),
Equation (`\label{eq:hash}`), and the Poisson bucket-overflow model (`main.tex:253,369,431`) of
Vasiliy S. Shlyk, "CAFS: A Cache-Aware Frequency Sort for Low-Cardinality Integer Data on x86-64"
(`arXiv:2605.25040`).

## Main definitions

* `Papers.arxiv_2605_25040.invGoldenRatio`: 64-bit inverse golden-ratio multiplier
  `0x9E3779B97F4A7C15` (`\label{eq:hash}`).
* `Papers.arxiv_2605_25040.fastHash`: multiplicative hash
  $h(x) = \lfloor ((x \cdot \varphi^{-1}) \bmod 2^{64}) / 2^{64 - \log_2 M} \rfloor$.
* `Papers.arxiv_2605_25040.simdEqMask`: bitmask modeling AVX2 `_mm256_cmpeq_epi64` followed by
  `_mm256_movemask_pd`.
* `Papers.arxiv_2605_25040.tzcnt`: trailing-zero bit count modeling BMI1 `tzcnt` /
  `std::countr_zero`.
* `Papers.arxiv_2605_25040.Bucket`: cache-line-aligned fixed-capacity `(keys, counts)` bucket.
* `Papers.arxiv_2605_25040.Bucket.WellFormed`: contiguous-prefix, distinct-key, zero-empty-key
  bucket invariant ensuring soundness of Algorithm 1 for all 64-bit keys including `0`.
* `Papers.arxiv_2605_25040.Bucket.update`: exact line-by-line model of Algorithm 1
  (`\label{alg:bucket}`).
* `Papers.arxiv_2605_25040.poissonOverflowProb`: $P(X \ge 5)$ for $X \sim \mathrm{Poisson}(1/2)$.

## Main results

* `Papers.arxiv_2605_25040.fastHash_eq_div_mod`: bit-shift hash equals the arithmetic formula in
  `\label{eq:hash}`.
* `Papers.arxiv_2605_25040.mul_invGoldenRatio_bijective`: multiplication by `invGoldenRatio` is
  a bijection on `UInt64`.
* `Papers.arxiv_2605_25040.fastHash_preimage_card`: every bucket index $b < 2^k$ has exact
  preimage size $2^{64 - k}$.
* `Papers.arxiv_2605_25040.exists_five_colliding_keys`: formalization of the deterministic-hash
  collision limitation (`main.tex:783`).
* `Papers.arxiv_2605_25040.Bucket.update_spec`, `Bucket.update_wellFormed`,
  `Bucket.update_hit_of_freq_pos`, `Bucket.update_freq_eq_zero_of_full`: complete functional
  soundness and spill-disjointness of Algorithm 1.
* `Papers.arxiv_2605_25040.poissonOverflowProb_eq` and `poissonOverflowProb_bounds`: rigorous
  proof of $P(\mathrm{Poisson}(0.5) \ge 5) = 1 - e^{-1/2} \cdot \frac{211}{128} \in
  (1.7 \cdot 10^{-4}, 1.75 \cdot 10^{-4})$ (`main.tex:253`).
-/

public section

namespace Papers.arxiv_2605_25040

/-! ### Cache-line layout constants (`main.tex:209`) -/

/-- Bucket slot capacity for 64-bit keys (`uint64_t`, `main.tex:209`). -/
@[expose] def bucketCap64 : ℕ := 4

/-- Bucket slot capacity for 32-bit keys (`int32_t`, `main.tex:209`). -/
@[expose] def bucketCap32 : ℕ := 8

/-- x86-64 L1 cache-line size in bytes (`main.tex:209`). -/
@[expose] def cacheLineBytes : ℕ := 64

/-- `Bucket<uint64_t>` occupies one 64-byte cache line: four 8-byte keys (32 B), four 4-byte
counters (16 B), and 16 B padding (`main.tex:209`). -/
theorem bucket64_cacheLine_layout :
    bucketCap64 * 8 + bucketCap64 * 4 + 16 = cacheLineBytes := by
  decide

/-- `Bucket<int32_t>` occupies one 64-byte cache line: eight 4-byte keys (32 B) and eight 4-byte
counters (32 B) (`main.tex:209`). -/
theorem bucket32_cacheLine_layout :
    bucketCap32 * 4 + bucketCap32 * 4 = cacheLineBytes := by
  decide

/-! ### Multiplicative hash (`\label{eq:hash}`, `main.tex:254-258`) -/

/-- Inverse golden-ratio 64-bit multiplier $\varphi^{-1} = \texttt{0x9E3779B97F4A7C15}$
(`\label{eq:hash}`, `main.tex:255`). -/
@[expose] def invGoldenRatio : UInt64 := 0x9E3779B97F4A7C15

/-- Exact multiplicative inverse of `invGoldenRatio` modulo $2^{64}$. -/
@[expose] def invGoldenRatioInv : UInt64 := 0xF1DE83E19937733D

/-- `invGoldenRatio` is odd, hence invertible modulo $2^{64}$. -/
theorem invGoldenRatio_mul_inv : invGoldenRatio * invGoldenRatioInv = 1 := by
  decide

/-- Left inverse identity for `invGoldenRatio`. -/
theorem invGoldenRatioInv_mul : invGoldenRatioInv * invGoldenRatio = 1 := by
  decide

/-- Multiplicative hash mapping a 64-bit key to a bucket index in
$\{0, \dots, 2^{\mathrm{logM}} - 1\}$ via one 64-bit multiplication and one right shift
(`\label{eq:hash}`, `main.tex:255-258`). -/
def fastHash (logM : ℕ) (x : UInt64) : ℕ :=
  (x * invGoldenRatio).toNat >>> (64 - logM)

/-- Equivalence between the shift implementation of `fastHash` and the arithmetic formula
$\lfloor ((x \cdot \varphi^{-1}) \bmod 2^{64}) / 2^{64 - \log_2 M} \rfloor$ in `\label{eq:hash}`. -/
theorem fastHash_eq_div_mod (logM : ℕ) (x : UInt64) :
    fastHash logM x = ((x.toNat * invGoldenRatio.toNat) % 2 ^ 64) / 2 ^ (64 - logM) := by
  unfold fastHash
  rw [Nat.shiftRight_eq_div_pow, UInt64.toNat_mul]

/-- For `logM ≤ 64`, `fastHash logM x` always lands strictly below `M = 2 ^ logM`. -/
theorem fastHash_lt {logM : ℕ} (hlog : logM ≤ 64) (x : UInt64) :
    fastHash logM x < 2 ^ logM := by
  rw [fastHash_eq_div_mod]
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc
    (x.toNat * invGoldenRatio.toNat) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
    _ = 2 ^ logM * 2 ^ (64 - logM) := by rw [← pow_add, Nat.add_sub_of_le hlog]

/-- Explicit permutation equivalence `x ↦ x * invGoldenRatio` on `UInt64`. -/
def mulInvGoldenRatioEquiv : Equiv.Perm UInt64 where
  toFun x := x * invGoldenRatio
  invFun y := y * invGoldenRatioInv
  left_inv x := by
    change (x * invGoldenRatio) * invGoldenRatioInv = x
    rw [UInt64.mul_assoc, invGoldenRatio_mul_inv, UInt64.mul_one]
  right_inv y := by
    change (y * invGoldenRatioInv) * invGoldenRatio = y
    rw [UInt64.mul_assoc, invGoldenRatioInv_mul, UInt64.mul_one]

/-- Multiplication by `invGoldenRatio` is a bijection on 64-bit unsigned integers. -/
theorem mul_invGoldenRatio_bijective :
    Function.Bijective (fun x : UInt64 ↦ x * invGoldenRatio) :=
  mulInvGoldenRatioEquiv.bijective

private theorem uint64_ofNat_toNat_of_lt {n : ℕ} (hn : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat_of_lt' hn]

/-- Explicit bijection between `Fin (2 ^ (64 - logM))` and the preimage `{x // fastHash logM x = b}`
for every bucket index `b < 2 ^ logM`. -/
def fastHashPreimageEquiv {logM b : ℕ} (hlog : logM ≤ 64) (hb : b < 2 ^ logM) :
    Fin (2 ^ (64 - logM)) ≃ {x : UInt64 // fastHash logM x = b} where
  toFun r :=
    ⟨mulInvGoldenRatioEquiv.symm (UInt64.ofNat (b * 2 ^ (64 - logM) + r.val)), by
      have hlt : b * 2 ^ (64 - logM) + r.val < 2 ^ 64 := by
        have h1 : b * 2 ^ (64 - logM) + r.val < (b + 1) * 2 ^ (64 - logM) := by
          have := r.isLt
          nlinarith
        have h2 : (b + 1) * 2 ^ (64 - logM) ≤ 2 ^ logM * 2 ^ (64 - logM) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)
        have h3 : 2 ^ logM * 2 ^ (64 - logM) = 2 ^ 64 := by
          rw [← pow_add, Nat.add_sub_of_le hlog]
        omega
      unfold fastHash
      have hmul :
          mulInvGoldenRatioEquiv.symm (UInt64.ofNat (b * 2 ^ (64 - logM) + r.val)) *
              invGoldenRatio =
            UInt64.ofNat (b * 2 ^ (64 - logM) + r.val) :=
        mulInvGoldenRatioEquiv.apply_symm_apply _
      rw [hmul, Nat.shiftRight_eq_div_pow, uint64_ofNat_toNat_of_lt hlt,
        Nat.mul_comm b, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt r.isLt, Nat.add_zero]⟩
  invFun x :=
    ⟨(x.val * invGoldenRatio).toNat % 2 ^ (64 - logM), Nat.mod_lt _ (by positivity)⟩
  left_inv r := by
    apply Fin.ext
    have hlt : b * 2 ^ (64 - logM) + r.val < 2 ^ 64 := by
      have h1 : b * 2 ^ (64 - logM) + r.val < (b + 1) * 2 ^ (64 - logM) := by
        have := r.isLt
        nlinarith
      have h2 : (b + 1) * 2 ^ (64 - logM) ≤ 2 ^ logM * 2 ^ (64 - logM) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)
      have h3 : 2 ^ logM * 2 ^ (64 - logM) = 2 ^ 64 := by
        rw [← pow_add, Nat.add_sub_of_le hlog]
      omega
    have hmul :
        mulInvGoldenRatioEquiv.symm (UInt64.ofNat (b * 2 ^ (64 - logM) + r.val)) *
            invGoldenRatio =
          UInt64.ofNat (b * 2 ^ (64 - logM) + r.val) :=
      mulInvGoldenRatioEquiv.apply_symm_apply _
    change (mulInvGoldenRatioEquiv.symm (UInt64.ofNat (b * 2 ^ (64 - logM) + r.val)) *
      invGoldenRatio).toNat % 2 ^ (64 - logM) = r.val
    rw [hmul, uint64_ofNat_toNat_of_lt hlt, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt r.isLt]
  right_inv x := by
    apply Subtype.ext
    let y := x.val * invGoldenRatio
    have hy_div : y.toNat / 2 ^ (64 - logM) = b := by
      simpa [fastHash, Nat.shiftRight_eq_div_pow, y] using x.property
    have hdecomp : b * 2 ^ (64 - logM) + y.toNat % 2 ^ (64 - logM) = y.toNat := by
      have := Nat.div_add_mod y.toNat (2 ^ (64 - logM))
      rw [hy_div] at this
      linarith
    have hy_eq : UInt64.ofNat y.toNat = y := by
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (UInt64.ofNat y.toNat).toNat = y.toNat
      exact uint64_ofNat_toNat_of_lt y.toBitVec.isLt
    change mulInvGoldenRatioEquiv.symm
      (UInt64.ofNat (b * 2 ^ (64 - logM) + y.toNat % 2 ^ (64 - logM))) = x.val
    rw [hdecomp, hy_eq]
    exact mulInvGoldenRatioEquiv.symm_apply_apply x.val

/-- Exact bucket preimage cardinality: for any $0 \le \mathrm{logM} \le 64$ and any bucket index
$b < 2^{\mathrm{logM}}$, exactly $2^{64 - \mathrm{logM}}$ keys in `UInt64` hash to $b$
(perfect uniformity across all $2^{\mathrm{logM}}$ buckets). -/
theorem fastHash_preimage_card {logM b : ℕ} (hlog : logM ≤ 64) (hb : b < 2 ^ logM) :
    Nat.card {x : UInt64 // fastHash logM x = b} = 2 ^ (64 - logM) := by
  rw [← Nat.card_congr (fastHashPreimageEquiv hlog hb), Nat.card_fin]

/-- Adversarial collision construction (`main.tex:783`): because `fastHash` is deterministic, for
any table size $M = 2^{\mathrm{logM}}$ with $\mathrm{logM} \le 60$, there exist five distinct
64-bit keys all hashing to bucket `0` (forcing a bucket overflow on capacity-4 buckets). -/
theorem exists_five_colliding_keys {logM : ℕ} (hlog : logM ≤ 60) :
    ∃ s : Finset UInt64, s.card = 5 ∧ ∀ x ∈ s, fastHash logM x = 0 := by
  have h5 : 5 ≤ 2 ^ (64 - logM) := by
    calc
      5 ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (64 - logM) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let e := fastHashPreimageEquiv (logM := logM) (b := 0) (by omega) (by positivity)
  let g : Fin 5 → UInt64 := fun i => (e ⟨i.val, lt_of_lt_of_le i.isLt h5⟩).val
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hsub : e ⟨i.val, lt_of_lt_of_le i.isLt h5⟩ = e ⟨j.val, lt_of_lt_of_le j.isLt h5⟩ :=
      Subtype.ext hij
    have hfin := e.injective hsub
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (e ⟨i.val, lt_of_lt_of_le i.isLt h5⟩).property

/-! ### AVX2 SIMD equality bitmask and BMI1 `tzcnt` (`\label{alg:bucket}`) -/

/-- Bitmask modeling `_mm256_cmpeq_epi64` + `_mm256_movemask_pd`: bit `j` is set iff
`keys j = val` (`\label{alg:bucket}`, `main.tex:232-235`). -/
def simdEqMask {cap : ℕ} (keys : Fin cap → UInt64) (val : UInt64) : ℕ :=
  ∑ j : Fin cap, if keys j = val then 2 ^ j.val else 0

/-- Trailing-zero bit count modeling BMI1 `tzcnt` / `std::countr_zero`
(`\label{alg:bucket}`, `main.tex:237`). Returns `0` for `m = 0`. -/
def tzcnt : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 1 then 0 else 1 + tzcnt ((n + 1) / 2)

/-- Specification of `tzcnt`: for any nonzero mask `m`, bit `tzcnt m` is set and every strictly
lower bit is clear. -/
theorem tzcnt_spec {m : ℕ} (hm : m ≠ 0) :
    m.testBit (tzcnt m) = true ∧ ∀ j < tzcnt m, m.testBit j = false := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | n
    · exact absurd rfl hm
    · unfold tzcnt
      split_ifs with hodd
      · refine ⟨?_, fun j hj => by omega⟩
        simp [Nat.testBit_zero, hodd]
      · have hhalf_ne : (n + 1) / 2 ≠ 0 := by omega
        have hhalf_lt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (by omega) (by norm_num)
        obtain ⟨hset, hbelow⟩ := ih ((n + 1) / 2) hhalf_lt hhalf_ne
        constructor
        · rw [Nat.add_comm 1, Nat.testBit_succ]
          exact hset
        · intro j hj
          rcases j with _ | j'
          · simp [Nat.testBit_zero, hodd]
          · rw [Nat.testBit_succ]
            exact hbelow j' (by omega)

/-- Bit `j` of `simdEqMask keys val` is set if and only if `j < cap` and `keys ⟨j, _⟩ = val`. -/
theorem simdEqMask_testBit {cap : ℕ} (keys : Fin cap → UInt64) (val : UInt64) (j : ℕ) :
    (simdEqMask keys val).testBit j = true ↔ ∃ hj : j < cap, keys ⟨j, hj⟩ = val := by
  induction cap generalizing j with
  | zero =>
    simp [simdEqMask]
  | succ cap ih =>
    have hsplit : simdEqMask keys val =
        (if keys 0 = val then 1 else 0) +
          2 * simdEqMask (fun i : Fin cap ↦ keys i.succ) val := by
      unfold simdEqMask
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · simp [pow_succ, mul_comm]
      · simp
    rw [hsplit]
    rcases j with _ | j'
    · rw [Nat.testBit_zero]
      by_cases h0 : keys 0 = val
      · simp only [h0, ↓reduceIte]
        have hmod : (1 + 2 * simdEqMask (fun i : Fin cap ↦ keys i.succ) val) % 2 = 1 := by omega
        simp [hmod, h0]
      · simp only [h0, ↓reduceIte, zero_add]
        have hmod : (2 * simdEqMask (fun i : Fin cap ↦ keys i.succ) val) % 2 = 0 := by omega
        simp [hmod, h0]
    · rw [Nat.testBit_succ]
      have hdiv : ((if keys 0 = val then 1 else 0) +
          2 * simdEqMask (fun i : Fin cap ↦ keys i.succ) val) / 2 =
          simdEqMask (fun i : Fin cap ↦ keys i.succ) val := by
        split_ifs <;> omega
      rw [hdiv, ih]
      constructor
      · rintro ⟨hj, hk⟩
        exact ⟨Nat.succ_lt_succ hj, hk⟩
      · rintro ⟨hj, hk⟩
        exact ⟨Nat.lt_of_succ_lt_succ hj, hk⟩

/-- `simdEqMask keys val` is nonzero if and only if some lane holds `val`. -/
theorem simdEqMask_ne_zero_iff {cap : ℕ} (keys : Fin cap → UInt64) (val : UInt64) :
    simdEqMask keys val ≠ 0 ↔ ∃ j : Fin cap, keys j = val := by
  constructor
  · intro hne
    obtain ⟨hbit, _⟩ := tzcnt_spec hne
    obtain ⟨hj, hk⟩ := (simdEqMask_testBit keys val (tzcnt (simdEqMask keys val))).mp hbit
    exact ⟨⟨tzcnt (simdEqMask keys val), hj⟩, hk⟩
  · rintro ⟨j, hj⟩ hzero
    have hbit : (simdEqMask keys val).testBit j.val = true :=
      (simdEqMask_testBit keys val j.val).mpr ⟨j.isLt, hj⟩
    rw [hzero] at hbit
    simp at hbit

/-- When `simdEqMask keys val ≠ 0`, `tzcnt` returns the smallest lane index `j < cap` whose key
equals `val`. -/
theorem tzcnt_simdEqMask_spec {cap : ℕ} {keys : Fin cap → UInt64} {val : UInt64}
    (hne : simdEqMask keys val ≠ 0) :
    ∃ hj : tzcnt (simdEqMask keys val) < cap,
      keys ⟨tzcnt (simdEqMask keys val), hj⟩ = val ∧
      ∀ i : Fin cap, i.val < tzcnt (simdEqMask keys val) → keys i ≠ val := by
  obtain ⟨hbit, hbelow⟩ := tzcnt_spec hne
  obtain ⟨hj, hk⟩ := (simdEqMask_testBit keys val _).mp hbit
  refine ⟨hj, hk, fun i hi hki => ?_⟩
  have htrue : (simdEqMask keys val).testBit i.val = true :=
    (simdEqMask_testBit keys val i.val).mpr ⟨i.isLt, hki⟩
  have hfalse : (simdEqMask keys val).testBit i.val = false := hbelow i.val hi
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-! ### SIMD Bucket and Algorithm 1 (`\label{alg:bucket}`, `main.tex:227-251`) -/

/-- Cache-line-aligned fixed-capacity frequency bucket holding `cap` keys and `cap` frequency
counters (`\label{sec:bucket}`, `main.tex:209`). -/
@[ext]
structure Bucket (cap : ℕ) where
  /-- Key array stored in the bucket. -/
  keys : Fin cap → UInt64
  /-- Frequency counters; `counts j = 0` marks an empty slot. -/
  counts : Fin cap → ℕ

/-- Zero-initialized empty bucket. -/
def Bucket.empty (cap : ℕ) : Bucket cap where
  keys := fun _ => 0
  counts := fun _ => 0

/-- Total frequency of key `k` recorded across all lanes of bucket `b`. -/
def Bucket.freq {cap : ℕ} (b : Bucket cap) (k : UInt64) : ℕ :=
  ∑ j : Fin cap, if b.keys j = k then b.counts j else 0

/-- Total count stored in bucket `b`. -/
def Bucket.totalCount {cap : ℕ} (b : Bucket cap) : ℕ :=
  ∑ j : Fin cap, b.counts j

/-- Prefix-occupancy, distinct-occupied-keys, and zero-empty-key invariant on a bucket.
This pure `Prop` invariant makes Algorithm 1 sound for all 64-bit keys, including `val = 0`,
without masking `simdEqMask` against empty lanes. -/
structure Bucket.WellFormed {cap : ℕ} (b : Bucket cap) : Prop where
  /-- Occupied slots form a contiguous prefix starting at lane `0`. -/
  prefix_closed : ∀ i j : Fin cap, i.val ≤ j.val → b.counts j ≠ 0 → b.counts i ≠ 0
  /-- Empty slots hold key `0` (zero-initialized). -/
  zero_key_of_empty : ∀ j : Fin cap, b.counts j = 0 → b.keys j = 0
  /-- Occupied slots hold pairwise distinct keys. -/
  inj_occupied : ∀ i j : Fin cap, b.counts i ≠ 0 → b.counts j ≠ 0 →
    b.keys i = b.keys j → i = j

/-- Cold-path linear scan for the first empty slot (`counts[j] = 0`, Algorithm 1 lines 11–16). -/
def Bucket.findEmpty {cap : ℕ} (b : Bucket cap) : Option (Fin cap) :=
  (List.finRange cap).find? fun j => b.counts j == 0

/-- Algorithm 1 (`\label{alg:bucket}`, `main.tex:227-251`): branchless SIMD hit via
`simdEqMask` + `tzcnt`, cold-path empty-slot claim, or spill return `false`. -/
def Bucket.update {cap : ℕ} (b : Bucket cap) (val : UInt64) (inc : ℕ) : Bucket cap × Bool :=
  let m := simdEqMask b.keys val
  if hne : m ≠ 0 then
    let j : Fin cap := ⟨tzcnt m, (tzcnt_simdEqMask_spec hne).1⟩
    ({ keys := b.keys, counts := Function.update b.counts j (b.counts j + inc) }, true)
  else
    match b.findEmpty with
    | some j =>
      ({ keys := Function.update b.keys j val,
         counts := Function.update b.counts j inc }, true)
    | none => (b, false)

/-- Non-empty `(key, count)` pairs extracted from a bucket during reconstruction
(Algorithm 4 line 7, `main.tex:392`). -/
def Bucket.pairs {cap : ℕ} (b : Bucket cap) : List (UInt64 × ℕ) :=
  (List.finRange cap).filterMap fun j =>
    if b.counts j = 0 then none else some (b.keys j, b.counts j)

/-- Frequency of key `k` accumulated in a list of `(key, count)` pairs. -/
def pairFreq (ps : List (UInt64 × ℕ)) (k : UInt64) : ℕ :=
  (ps.map fun p => if p.1 = k then p.2 else 0).sum

/-- `pairFreq` of the empty list is zero. -/
@[simp]
theorem pairFreq_nil (k : UInt64) : pairFreq [] k = 0 := by
  simp [pairFreq]

/-- `pairFreq` on a cons pair list. -/
@[simp]
theorem pairFreq_cons (p : UInt64 × ℕ) (ps : List (UInt64 × ℕ)) (k : UInt64) :
    pairFreq (p :: ps) k = (if p.1 = k then p.2 else 0) + pairFreq ps k := by
  simp [pairFreq]

/-- `pairFreq` is additive over list concatenation. -/
@[simp]
theorem pairFreq_append (ps qs : List (UInt64 × ℕ)) (k : UInt64) :
    pairFreq (ps ++ qs) k = pairFreq ps k + pairFreq qs k := by
  simp [pairFreq]

/-- `pairFreq` distributes over `List.flatMap`. -/
theorem pairFreq_flatMap {α : Type*} (l : List α) (f : α → List (UInt64 × ℕ)) (k : UInt64) :
    pairFreq (l.flatMap f) k = (l.map fun x => pairFreq (f x) k).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

/-- If `(k, c)` occurs in `ps` with `0 < c`, then `0 < pairFreq ps k`. -/
theorem pairFreq_pos_of_mem {ps : List (UInt64 × ℕ)} {p : UInt64 × ℕ}
    (hp : p ∈ ps) (hpos : 0 < p.2) : 0 < pairFreq ps p.1 := by
  unfold pairFreq
  have hmem : (if p.1 = p.1 then p.2 else 0) ∈ ps.map (fun q => if q.1 = p.1 then q.2 else 0) :=
    List.mem_map.mpr ⟨p, hp, rfl⟩
  have hle := List.le_sum_of_mem hmem
  simp only [↓reduceIte] at hle
  omega

/-- If no pair in `ps` has key `k`, then `pairFreq ps k = 0`. -/
theorem pairFreq_eq_zero_of_not_mem {ps : List (UInt64 × ℕ)} {k : UInt64}
    (h : ∀ p ∈ ps, p.1 ≠ k) : pairFreq ps k = 0 := by
  unfold pairFreq
  rw [List.sum_eq_zero_iff]
  intro v hv
  rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
  simp [h p hp]

/-- `pairFreq` is invariant under list permutations. -/
theorem pairFreq_of_perm {ps qs : List (UInt64 × ℕ)} (h : ps.Perm qs) (k : UInt64) :
    pairFreq ps k = pairFreq qs k :=
  (h.map _).sum_eq

/-- Every lane count of the empty bucket is zero. -/
@[simp]
theorem Bucket.empty_counts (cap : ℕ) (j : Fin cap) : (Bucket.empty cap).counts j = 0 := by
  simp [Bucket.empty]

/-- Every lane key of the empty bucket is zero. -/
@[simp]
theorem Bucket.empty_keys (cap : ℕ) (j : Fin cap) : (Bucket.empty cap).keys j = 0 := by
  simp [Bucket.empty]

/-- The empty bucket has zero frequency for every key. -/
@[simp]
theorem Bucket.empty_freq (cap : ℕ) (k : UInt64) : (Bucket.empty cap).freq k = 0 := by
  by_cases h : (0 : UInt64) = k <;> simp [Bucket.empty, Bucket.freq, h]

/-- The empty bucket has zero total count. -/
@[simp]
theorem Bucket.empty_totalCount (cap : ℕ) : (Bucket.empty cap).totalCount = 0 := by
  simp [Bucket.empty, Bucket.totalCount]

/-- The zero-initialized empty bucket satisfies `Bucket.WellFormed`. -/
theorem Bucket.empty_wellFormed (cap : ℕ) : (Bucket.empty cap).WellFormed :=
  ⟨fun _ _ _ h => absurd rfl h, fun _ _ => rfl, fun _ _ hi => absurd rfl hi⟩

private theorem Bucket.findEmpty_some {cap : ℕ} {b : Bucket cap} {j : Fin cap}
    (h : b.findEmpty = some j) :
    b.counts j = 0 ∧ ∀ i : Fin cap, i.val < j.val → b.counts i ≠ 0 := by
  unfold Bucket.findEmpty at h
  rw [List.find?_eq_some_iff_getElem] at h
  rcases h with ⟨hpred, idx, hidx_lt, hget, hprev⟩
  have hcnt : b.counts j = 0 := by simpa using hpred
  refine ⟨hcnt, fun i hi => ?_⟩
  have hj_val : j.val = idx := by
    have : (List.finRange cap)[idx]'hidx_lt = ⟨idx, by simpa using hidx_lt⟩ := by simp
    rw [← hget, this]
  have hi_lt_idx : i.val < idx := by omega
  have hnot := hprev i.val hi_lt_idx
  have hi_get : (List.finRange cap)[i.val]'(lt_trans hi_lt_idx hidx_lt) = i := by
    simp
  rw [hi_get] at hnot
  simpa using hnot

private theorem Bucket.findEmpty_none {cap : ℕ} {b : Bucket cap} (h : b.findEmpty = none) :
    ∀ j : Fin cap, 0 < b.counts j := by
  unfold Bucket.findEmpty at h
  rw [List.find?_eq_none] at h
  intro j
  have hne := h j (List.mem_finRange j)
  have : b.counts j ≠ 0 := by simpa using hne
  omega

/-- In a well-formed bucket, `b.freq k > 0` iff `k` occupies a non-empty lane. -/
theorem Bucket.freq_pos_iff {cap : ℕ} {b : Bucket cap} (k : UInt64) :
    0 < b.freq k ↔ ∃ j : Fin cap, b.counts j ≠ 0 ∧ b.keys j = k := by
  unfold Bucket.freq
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : (∑ j : Fin cap, if b.keys j = k then b.counts j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hk : b.keys j = k
      · simp only [hk, ↓reduceIte]
        by_contra hc
        exact hnone j hc hk
      · simp [hk]
    omega
  · rintro ⟨j, hc, hk⟩
    have hle : (if b.keys j = k then b.counts j else 0) ≤
        ∑ i : Fin cap, if b.keys i = k then b.counts i else 0 :=
      Finset.single_le_sum (f := fun i : Fin cap => if b.keys i = k then b.counts i else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [hk, ↓reduceIte] at hle
    omega

/-- In a well-formed bucket, if lane `j` is non-empty, `b.freq (b.keys j) = b.counts j`. -/
theorem Bucket.freq_eq_count_of_ne_zero {cap : ℕ} {b : Bucket cap} (hwf : b.WellFormed)
    {j : Fin cap} (hj : b.counts j ≠ 0) :
    b.freq (b.keys j) = b.counts j := by
  unfold Bucket.freq
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    by_cases hk : b.keys i = b.keys j
    · simp only [hk, ↓reduceIte]
      by_contra hi
      exact hij (hwf.inj_occupied i j hi hj hk)
    · simp [hk]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- Soundness of Algorithm 1 (`\label{alg:bucket}`): for any well-formed bucket, any key
`val : UInt64` (including `val = 0`), and any positive increment `inc > 0`:
1. the updated bucket remains `WellFormed`;
2. on `true`, `freq` increases by `inc` at `val` and is unchanged elsewhere, and `totalCount`
   increases by `inc`;
3. on `false`, the bucket is unchanged, full, and does not contain `val`. -/
theorem Bucket.update_spec {cap : ℕ} {b : Bucket cap} (hwf : b.WellFormed)
    (val : UInt64) {inc : ℕ} (hinc : 0 < inc) :
    let res := b.update val inc
    res.1.WellFormed ∧
    (res.2 = true →
      (∀ k : UInt64, res.1.freq k = b.freq k + if k = val then inc else 0) ∧
      res.1.totalCount = b.totalCount + inc) ∧
    (res.2 = false →
      res.1 = b ∧ b.freq val = 0 ∧ ∀ j : Fin cap, 0 < b.counts j) := by
  unfold Bucket.update
  dsimp only
  by_cases hm : simdEqMask b.keys val ≠ 0
  · rw [dite_eq_left_of_eq_true (eq_true hm)]
    dsimp only
    obtain ⟨hj_lt, hj_key, hj_min⟩ := tzcnt_simdEqMask_spec hm
    let j : Fin cap := ⟨tzcnt (simdEqMask b.keys val), hj_lt⟩
    have hlt_occ : ∀ i : Fin cap, i.val < j.val → b.counts i ≠ 0 := by
      intro i hi hci
      by_cases hcj : b.counts j = 0
      · have hval0 : val = 0 := hj_key.symm.trans (hwf.zero_key_of_empty j hcj)
        have hki : b.keys i = val := (hwf.zero_key_of_empty i hci).trans hval0.symm
        exact hj_min i hi hki
      · exact absurd hci (hwf.prefix_closed i j (Nat.le_of_lt hi) hcj)
    have hwf' : ({ keys := b.keys, counts := Function.update b.counts j (b.counts j + inc) } :
        Bucket cap).WellFormed := by
      refine ⟨?_, ?_, ?_⟩
      · intro i₁ i₂ hle h2
        by_cases h1j : i₁ = j
        · subst h1j; simp only [Function.update_self]; omega
        · simp only [Function.update_of_ne h1j]
          by_cases h2j : i₂ = j
          · subst h2j
            have hlt : i₁.val < j.val := lt_of_le_of_ne hle (fun h => h1j (Fin.ext h))
            exact hlt_occ i₁ hlt
          · simp only [Function.update_of_ne h2j] at h2
            exact hwf.prefix_closed i₁ i₂ hle h2
      · intro i hi
        by_cases hij : i = j
        · subst hij; simp only [Function.update_self] at hi; omega
        · simp only [Function.update_of_ne hij] at hi
          exact hwf.zero_key_of_empty i hi
      · intro i₁ i₂ h1 h2 hkeq
        by_cases h1j : i₁ = j <;> by_cases h2j : i₂ = j
        · exact h1j.trans h2j.symm
        · subst h1j
          simp only [Function.update_of_ne h2j] at h2
          by_cases hlt : i₂.val < j.val
          · exact absurd (hkeq.symm.trans hj_key) (hj_min i₂ hlt)
          · have hle : j.val ≤ i₂.val := by omega
            have hcj : b.counts j ≠ 0 := hwf.prefix_closed j i₂ hle h2
            exact hwf.inj_occupied j i₂ hcj h2 hkeq
        · subst h2j
          simp only [Function.update_of_ne h1j] at h1
          by_cases hlt : i₁.val < j.val
          · exact absurd (hkeq.trans hj_key) (hj_min i₁ hlt)
          · have hle : j.val ≤ i₁.val := by omega
            have hcj : b.counts j ≠ 0 := hwf.prefix_closed j i₁ hle h1
            exact hwf.inj_occupied i₁ j h1 hcj hkeq
        · simp only [Function.update_of_ne h1j] at h1
          simp only [Function.update_of_ne h2j] at h2
          exact hwf.inj_occupied i₁ i₂ h1 h2 hkeq
    refine ⟨hwf', fun _ => ⟨?_, ?_⟩, fun h => by cases h⟩
    · intro k
      unfold Bucket.freq
      have hterm : ∀ i : Fin cap,
          (if b.keys i = k then Function.update b.counts j (b.counts j + inc) i else 0) =
          (if b.keys i = k then b.counts i else 0) +
            (if i = j then (if b.keys j = k then inc else 0) else 0) := by
        intro i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, ite_true]
          split_ifs <;> omega
        · simp only [Function.update_of_ne hij, hij, ite_false, add_zero]
      change (∑ i : Fin cap,
        if b.keys i = k then Function.update b.counts j (b.counts j + inc) i else 0) = _
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hjk : b.keys j = val := hj_key
      rw [hjk]
      by_cases hkv : k = val
      · subst hkv; simp
      · have hvk : val ≠ k := Ne.symm hkv
        simp [hkv, hvk]
    · unfold Bucket.totalCount
      have hterm : ∀ i : Fin cap,
          Function.update b.counts j (b.counts j + inc) i =
          b.counts i + (if i = j then inc else 0) := by
        intro i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      change (∑ i : Fin cap, Function.update b.counts j (b.counts j + inc) i) = _
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [dite_eq_right_of_eq_false (eq_false hm)]
    have hno_key : ∀ i : Fin cap, b.keys i ≠ val := by
      intro i hi
      exact hm ((simdEqMask_ne_zero_iff b.keys val).mpr ⟨i, hi⟩)
    cases hfind : b.findEmpty with
    | none =>
      dsimp only
      have hfull : ∀ j : Fin cap, 0 < b.counts j := Bucket.findEmpty_none hfind
      refine ⟨hwf, (fun h => by cases h), fun _ => ⟨rfl, ?_, hfull⟩⟩
      unfold Bucket.freq
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hno_key j]
    | some j =>
      dsimp only
      obtain ⟨hj_zero, hj_prev⟩ := Bucket.findEmpty_some hfind
      have hwf' : (Bucket.mk (Function.update b.keys j val)
          (Function.update b.counts j inc)).WellFormed := by
        refine ⟨?_, ?_, ?_⟩
        · intro i₁ i₂ hle h2
          by_cases h1j : i₁ = j
          · subst h1j; simp only [Function.update_self]; omega
          · simp only [Function.update_of_ne h1j]
            by_cases h2j : i₂ = j
            · subst h2j
              exact hj_prev i₁ (lt_of_le_of_ne hle (fun h => h1j (Fin.ext h)))
            · simp only [Function.update_of_ne h2j] at h2
              exact hwf.prefix_closed i₁ i₂ hle h2
        · intro i hi
          by_cases hij : i = j
          · subst hij; simp only [Function.update_self] at hi; omega
          · simp only [Function.update_of_ne hij] at hi ⊢
            exact hwf.zero_key_of_empty i hi
        · intro i₁ i₂ h1 h2 hkeq
          by_cases h1j : i₁ = j <;> by_cases h2j : i₂ = j
          · exact h1j.trans h2j.symm
          · subst h1j
            simp only [Function.update_self, Function.update_of_ne h2j] at hkeq
            exact absurd hkeq.symm (hno_key i₂)
          · subst h2j
            simp only [Function.update_self, Function.update_of_ne h1j] at hkeq
            exact absurd hkeq (hno_key i₁)
          · simp only [Function.update_of_ne h1j] at h1 hkeq
            simp only [Function.update_of_ne h2j] at h2 hkeq
            exact hwf.inj_occupied i₁ i₂ h1 h2 hkeq
      refine ⟨hwf', fun _ => ⟨?_, ?_⟩, fun h => by cases h⟩
      · intro k
        unfold Bucket.freq
        have hterm : ∀ i : Fin cap,
            (if Function.update b.keys j val i = k then Function.update b.counts j inc i else 0) =
            (if b.keys i = k then b.counts i else 0) +
              (if i = j then (if k = val then inc else 0) else 0) := by
          intro i
          by_cases hij : i = j
          · subst hij
            simp only [Function.update_self, hj_zero, ite_self, zero_add, ite_true]
            by_cases hkv : k = val
            · subst hkv; simp
            · have hvk : val ≠ k := Ne.symm hkv
              simp [hkv, hvk]
          · simp only [Function.update_of_ne hij, hij, ite_false, add_zero]
        change (∑ i : Fin cap,
          if Function.update b.keys j val i = k then Function.update b.counts j inc i else 0) = _
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · unfold Bucket.totalCount
        have hterm : ∀ i : Fin cap,
            Function.update b.counts j inc i = b.counts i + (if i = j then inc else 0) := by
          intro i
          by_cases hij : i = j
          · subst hij; simp [hj_zero]
          · simp [hij]
        change (∑ i : Fin cap, Function.update b.counts j inc i) = _
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Corollary: `Bucket.update` preserves `Bucket.WellFormed` for positive increments. -/
theorem Bucket.update_wellFormed {cap : ℕ} {b : Bucket cap} (hwf : b.WellFormed)
    (val : UInt64) {inc : ℕ} (hinc : 0 < inc) :
    (b.update val inc).1.WellFormed :=
  (Bucket.update_spec hwf val hinc).1

/-- Spill-disjointness (direction 1): if `val` already has positive frequency in a well-formed
bucket `b`, `b.update val inc` ALWAYS hits (returns `true`) and never spills. -/
theorem Bucket.update_hit_of_freq_pos {cap : ℕ} {b : Bucket cap} (hwf : b.WellFormed)
    {val : UInt64} (hpos : 0 < b.freq val) {inc : ℕ} (hinc : 0 < inc) :
    (b.update val inc).2 = true := by
  have hspec := (Bucket.update_spec hwf val hinc).2.2
  cases h : (b.update val inc).2
  · have h0 := (hspec h).2.1
    omega
  · rfl

/-- Spill-disjointness (direction 2): once a well-formed bucket is full (every lane has positive
count), `b.update val inc` NEVER adds a new key — if `b.freq k = 0` before, then
`(b.update val inc).1.freq k = 0` after. -/
theorem Bucket.update_freq_eq_zero_of_full {cap : ℕ} {b : Bucket cap} (hwf : b.WellFormed)
    (hfull : ∀ j : Fin cap, 0 < b.counts j) (val : UInt64) {inc : ℕ} (hinc : 0 < inc)
    {k : UInt64} (hk : b.freq k = 0) :
    (b.update val inc).1.freq k = 0 := by
  have hspec := Bucket.update_spec hwf val hinc
  cases hres : (b.update val inc).2
  · rw [(hspec.2.2 hres).1, hk]
  · have hfreq := (hspec.2.1 hres).1 k
    by_cases hkv : k = val
    · subst hkv
      have hne : simdEqMask b.keys k ≠ 0 := by
        by_contra hm
        have hm' : ¬ simdEqMask b.keys k ≠ 0 := not_not.mpr hm
        unfold Bucket.update at hres
        dsimp only at hres
        rw [dite_eq_right_of_eq_false (eq_false hm')] at hres
        have hnone : b.findEmpty = none := by
          unfold Bucket.findEmpty
          rw [List.find?_eq_none]
          intro j _
          have := hfull j
          simp [Nat.ne_of_gt this]
        rw [hnone] at hres
        cases hres
      obtain ⟨j, hj⟩ := (simdEqMask_ne_zero_iff b.keys k).mp hne
      have hpos : 0 < b.freq k := (Bucket.freq_pos_iff k).mpr ⟨j, Nat.ne_of_gt (hfull j), hj⟩
      omega
    · rw [hfreq, hk]
      simp [hkv]

/-- Once a bucket is full, it remains full after any positive update. -/
theorem Bucket.update_full_of_full {cap : ℕ} {b : Bucket cap}
    (hfull : ∀ j : Fin cap, 0 < b.counts j) (val : UInt64) (inc : ℕ) :
    ∀ j : Fin cap, 0 < (b.update val inc).1.counts j := by
  unfold Bucket.update
  dsimp only
  by_cases hm : simdEqMask b.keys val ≠ 0
  · rw [dite_eq_left_of_eq_true (eq_true hm)]
    dsimp only
    intro j
    by_cases hij : j = ⟨tzcnt (simdEqMask b.keys val), (tzcnt_simdEqMask_spec hm).1⟩
    · subst hij; simp only [Function.update_self]
      have := hfull ⟨tzcnt (simdEqMask b.keys val), (tzcnt_simdEqMask_spec hm).1⟩; omega
    · simp only [Function.update_of_ne hij]; exact hfull j
  · rw [dite_eq_right_of_eq_false (eq_false hm)]
    have hnone : b.findEmpty = none := by
      unfold Bucket.findEmpty
      rw [List.find?_eq_none]
      intro j _
      simp [Nat.ne_of_gt (hfull j)]
    rw [hnone]
    exact hfull

/-- Every pair extracted by `Bucket.pairs` comes from an occupied lane and has positive count. -/
theorem Bucket.mem_pairs_iff {cap : ℕ} (b : Bucket cap) (p : UInt64 × ℕ) :
    p ∈ b.pairs ↔ ∃ j : Fin cap, b.counts j ≠ 0 ∧ b.keys j = p.1 ∧ b.counts j = p.2 := by
  unfold Bucket.pairs
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hc : b.counts j = 0
    · simp [hc] at hj
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hj
      exact ⟨j, hc, congrArg Prod.fst hj, congrArg Prod.snd hj⟩
  · rintro ⟨j, hc, hk, hcnt⟩
    refine ⟨j, ?_⟩
    simp only [hc, ↓reduceIte]
    exact congrArg some (Prod.ext hk hcnt)

/-- For a well-formed bucket, `b.pairs` has pairwise distinct keys. -/
theorem Bucket.pairs_nodup_keys {cap : ℕ} {b : Bucket cap} (hwf : b.WellFormed) :
    (b.pairs.map Prod.fst).Nodup := by
  unfold Bucket.pairs
  have hnodup : (List.finRange cap).Nodup := List.nodup_finRange cap
  have hsub : ((List.finRange cap).filterMap fun j =>
      if b.counts j = 0 then none else some (b.keys j, b.counts j)).map Prod.fst =
      (List.finRange cap).filterMap fun j =>
        if b.counts j = 0 then none else some (b.keys j) := by
    rw [List.map_filterMap]
    congr 1
    funext j
    split_ifs <;> rfl
  rw [hsub]
  refine List.Nodup.filterMap (fun j₁ j₂ k h1 h2 => ?_) hnodup
  by_cases hc1 : b.counts j₁ = 0
  · simp [hc1] at h1
  · by_cases hc2 : b.counts j₂ = 0
    · simp [hc2] at h2
    · simp only [hc1, ↓reduceIte] at h1
      simp only [hc2, ↓reduceIte] at h2
      exact hwf.inj_occupied j₁ j₂ hc1 hc2 ((Option.some.inj h1).trans (Option.some.inj h2).symm)

/-- Extracting non-empty pairs from a bucket preserves every key's frequency. -/
theorem Bucket.pairFreq_pairs {cap : ℕ} (b : Bucket cap) (k : UInt64) :
    pairFreq b.pairs k = b.freq k := by
  unfold pairFreq Bucket.pairs Bucket.freq
  have hsum : (∑ j : Fin cap, if b.keys j = k then b.counts j else 0) =
      ((List.finRange cap).map fun j => if b.keys j = k then b.counts j else 0).sum := by
    rw [← Fin.sum_univ_def]
  rw [hsum]
  induction (List.finRange cap) with
  | nil => simp
  | cons j js ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    by_cases hc : b.counts j = 0
    · simp [hc, ih]
    · by_cases hk : b.keys j = k
      · simp [hc, hk, ih]
      · simp [hc, hk, ih]

/-- `Bucket.pairs` has length at most `cap`. -/
theorem Bucket.pairs_length_le {cap : ℕ} (b : Bucket cap) : b.pairs.length ≤ cap := by
  unfold Bucket.pairs
  calc
    ((List.finRange cap).filterMap _).length ≤ (List.finRange cap).length :=
      List.length_filterMap_le _ _
    _ = cap := List.length_finRange

/-! ### Poisson bucket-overflow model (`main.tex:253, 369, 431`) -/

/-- Poisson overflow probability $P(X \ge 5)$ for a capacity-4 bucket with mean fill
$\lambda = 0.5$ (`main.tex:253`), defined via Mathlib's `ProbabilityTheory.poissonMeasure`. -/
noncomputable def poissonOverflowProb : ℝ :=
  (ProbabilityTheory.poissonMeasure (1 / 2 : NNReal)).real {n : ℕ | 5 ≤ n}

/-- Poisson full-bucket probability $P(X \ge 4)$ for a capacity-4 bucket at slot load factor $1/8$
($\lambda = 4 \cdot 1/8 = 0.5$, `main.tex:369`). -/
noncomputable def poissonFullBucketProb : ℝ :=
  (ProbabilityTheory.poissonMeasure (1 / 2 : NNReal)).real {n : ℕ | 4 ≤ n}

private theorem poisson_tail_eq (r : NNReal) (k : ℕ) :
    (ProbabilityTheory.poissonMeasure r).real {n : ℕ | k ≤ n} =
      1 - ∑ j ∈ Finset.range k, Real.exp (-(r : ℝ)) * (r : ℝ) ^ j / (j.factorial : ℝ) := by
  have hcompl : ({n : ℕ | k ≤ n} : Set ℕ) = (↑(Finset.range k) : Set ℕ)ᶜ := by
    ext n
    simp
  rw [hcompl, MeasureTheory.probReal_compl_eq_one_sub (MeasurableSet.of_discrete)]
  congr 1
  have hbi : (↑(Finset.range k) : Set ℕ) = ⋃ j ∈ Finset.range k, ({j} : Set ℕ) := by
    ext x
    simp
  rw [MeasureTheory.measureReal_def, hbi, MeasureTheory.measure_biUnion_finset
    (fun i _ j _ hij => Set.disjoint_singleton.mpr hij) (fun _ _ => MeasurableSet.singleton _)]
  have hfin : ∀ j ∈ Finset.range k,
      ProbabilityTheory.poissonMeasure r {j} ≠ ⊤ := fun j _ =>
    MeasureTheory.measure_ne_top _ _
  rw [ENNReal.toReal_sum hfin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← MeasureTheory.measureReal_def, ProbabilityTheory.poissonMeasure_real_singleton]

/-- Exact closed form of the Poisson overflow probability for capacity 4 and mean fill $0.5$:
$P(\mathrm{Poisson}(1/2) \ge 5) = 1 - e^{-1/2} \cdot \frac{211}{128}$. -/
theorem poissonOverflowProb_eq :
    poissonOverflowProb = 1 - Real.exp (-(1 / 2 : ℝ)) * (211 / 128 : ℝ) := by
  unfold poissonOverflowProb
  rw [poisson_tail_eq]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, Nat.factorial]
  ring

/-- Exact closed form of the Poisson full-bucket probability $P(\mathrm{Poisson}(1/2) \ge 4) =
1 - e^{-1/2} \cdot \frac{79}{48}$. -/
theorem poissonFullBucketProb_eq :
    poissonFullBucketProb = 1 - Real.exp (-(1 / 2 : ℝ)) * (79 / 48 : ℝ) := by
  unfold poissonFullBucketProb
  rw [poisson_tail_eq]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, Nat.factorial]
  ring

private theorem exp_half_bounds :
    (1.648721 : ℝ) < Real.exp (1 / 2 : ℝ) ∧ Real.exp (1 / 2 : ℝ) < (1.648722 : ℝ) := by
  have hlo : ∑ m ∈ Finset.range 9, (1 / 2 : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (1 / 2 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 9
  have hhi : Real.exp (1 / 2 : ℝ) ≤
      (∑ m ∈ Finset.range 9, (1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) +
        (1 / 2 : ℝ) ^ 9 * (9 + 1) / ((Nat.factorial 9 : ℝ) * 9) :=
    Real.exp_bound' (by norm_num) (by norm_num) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 9, (1 / 2 : ℝ) ^ m / (m.factorial : ℝ) =
      1 + 1 / 2 + (1 / 2) ^ 2 / 2 + (1 / 2) ^ 3 / 6 + (1 / 2) ^ 4 / 24 +
        (1 / 2) ^ 5 / 120 + (1 / 2) ^ 6 / 720 + (1 / 2) ^ 7 / 5040 +
        (1 / 2) ^ 8 / 40320 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hfac9 : (Nat.factorial 9 : ℝ) = 362880 := by
    simp [Nat.factorial]
  rw [hsum] at hlo hhi
  rw [hfac9] at hhi
  constructor <;> linarith

/-- Rigorous verification of the Poisson overflow estimate at `main.tex:253`:
$1.7 \cdot 10^{-4} < P(\mathrm{Poisson}(0.5) \ge 5) < 1.75 \cdot 10^{-4}$
(specifically $\approx 1.721 \cdot 10^{-4}$). -/
theorem poissonOverflowProb_bounds :
    (1.7e-4 : ℝ) < poissonOverflowProb ∧ poissonOverflowProb < (1.75e-4 : ℝ) := by
  rw [poissonOverflowProb_eq, Real.exp_neg]
  obtain ⟨hlo, hhi⟩ := exp_half_bounds
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hinv_lo : (1.648722 : ℝ)⁻¹ < (Real.exp (1 / 2 : ℝ))⁻¹ :=
    inv_strictAnti₀ hexp_pos hhi
  have hinv_hi : (Real.exp (1 / 2 : ℝ))⁻¹ < (1.648721 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) hlo
  constructor <;> linarith

/-- Rigorous verification of the Poisson full-bucket probability at load factor $1/8$
(`main.tex:369`): $0.0017 < P(\mathrm{Poisson}(0.5) \ge 4) < 0.0018$ (order of $0.1\%$). -/
theorem poissonFullBucketProb_bounds :
    (0.0017 : ℝ) < poissonFullBucketProb ∧ poissonFullBucketProb < (0.0018 : ℝ) := by
  rw [poissonFullBucketProb_eq, Real.exp_neg]
  obtain ⟨hlo, hhi⟩ := exp_half_bounds
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hinv_lo : (1.648722 : ℝ)⁻¹ < (Real.exp (1 / 2 : ℝ))⁻¹ :=
    inv_strictAnti₀ hexp_pos hhi
  have hinv_hi : (Real.exp (1 / 2 : ℝ))⁻¹ < (1.648721 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) hlo
  constructor <;> linarith

end Papers.arxiv_2605_25040
