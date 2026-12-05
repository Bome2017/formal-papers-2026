module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Sóstai, "A Linear-Size
   Block-Partition Fibonacci Encoding for Gödel Numbering", arXiv:2603.25307 (v1),
   https://arxiv.org/abs/2603.25307v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2603_25307.Correctness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Code-Length Complexity and Asymptotic Optimality

Formalization of Section 5.1 (`thm:linear`) and Section 5.2 (`thm:optimal`) of
`arXiv:2603.25307v1`: the linear `Θ(m)` worst-case decimal digit count of the block-partition
encoding, the information-theoretic lower bound for injective encodings, asymptotic optimality,
and the constant-factor overhead ratio `((k + 1) * log₁₀ φ) / log₁₀ k ≈ 2.3` at `k = 10`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_25307.stringsOfLength`, `Papers.arxiv_2603_25307.worstCaseDigits`:
  the finite set of length-`m` strings over `Fin k` and the worst-case base-10 digit count `L(m)`.
- `Papers.arxiv_2603_25307.encode_fib_bounds`,
  `Papers.arxiv_2603_25307.decimalDigits_encode_bounds`,
  `Papers.arxiv_2603_25307.worstCaseDigits_bounds`,
  `Papers.arxiv_2603_25307.worstCaseDigits_isTheta`: linear code length `L(m) = Θ(m)`.
- `Papers.arxiv_2603_25307.info_theoretic_lower_bound`,
  `Papers.arxiv_2603_25307.optimal_code_length`,
  `Papers.arxiv_2603_25307.overheadRatio`,
  `Papers.arxiv_2603_25307.tendsto_worstCaseDigits_div_info_lower`,
  `Papers.arxiv_2603_25307.overheadRatio_ten_approx`: information-theoretic lower bound,
  asymptotic optimality, and the `k = 10` constant-factor ratio `≈ 2.3`.

## Source correspondence

- `main.tex` (`arXiv:2603.25307v1`):
  - Section 5.1, `thm:linear` (`stringsOfLength`, `worstCaseDigits`, `encode_fib_bounds`,
    `decimalDigits_encode_bounds`, `worstCaseDigits_bounds`, `worstCaseDigits_isTheta`)
  - Section 5.2, `thm:optimal` (`info_theoretic_lower_bound`, `optimal_code_length`,
    `overheadRatio`, `tendsto_worstCaseDigits_div_info_lower`, `overheadRatio_ten_approx`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_25307

/-! ### Section 5.1: Worst-Case Code Length (`thm:linear`) -/

/-- The finite set of all length-`m` strings over the `k`-symbol alphabet `Fin k`. -/
def stringsOfLength (k m : ℕ) : Finset (List (Fin k)) :=
  (Finset.univ : Finset (Fin m → Fin k)).image List.ofFn

/-- Definitional equation for `stringsOfLength`. -/
theorem stringsOfLength_def (k m : ℕ) :
    stringsOfLength k m = (Finset.univ : Finset (Fin m → Fin k)).image List.ofFn := by
  rfl

/-- Membership in `stringsOfLength k m` characterizes lists of length `m` over `Fin k`. -/
@[simp]
theorem mem_stringsOfLength_iff {k m : ℕ} {s : List (Fin k)} :
    s ∈ stringsOfLength k m ↔ s.length = m := by
  rw [stringsOfLength_def, Finset.mem_image]
  constructor
  · rintro ⟨f, _, rfl⟩
    exact List.length_ofFn
  · intro hlen
    refine ⟨fun i ↦ s[i.val]'(by omega), Finset.mem_univ _, ?_⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro i _ _
      simp

/-- The cardinality of `stringsOfLength k m` is `k ^ m`. -/
theorem card_stringsOfLength (k m : ℕ) : (stringsOfLength k m).card = k ^ m := by
  rw [stringsOfLength_def, Finset.card_image_of_injective _ List.ofFn_injective]
  simp

/-- For `k ≥ 1`, `stringsOfLength k m` is nonempty. -/
theorem stringsOfLength_nonempty {k m : ℕ} (hk : 1 ≤ k) :
    (stringsOfLength k m).Nonempty := by
  refine ⟨List.replicate m ⟨0, hk⟩, ?_⟩
  rw [mem_stringsOfLength_iff, List.length_replicate]

/-- The worst-case decimal digit count `L(m) = max {digits(⌜s⌝) : s ∈ Σ^m}`. -/
def worstCaseDigits (k m : ℕ) : ℕ :=
  (stringsOfLength k m).sup (fun s ↦ decimalDigits (encode s))

/-- Definitional equation for `worstCaseDigits`. -/
theorem worstCaseDigits_def (k m : ℕ) :
    worstCaseDigits k m = (stringsOfLength k m).sup (fun s ↦ decimalDigits (encode s)) := by
  rfl

/-- Every length-`m` string has digit count at most `worstCaseDigits k m`. -/
theorem decimalDigits_encode_le_worstCaseDigits {k m : ℕ} {s : List (Fin k)}
    (hs : s.length = m) :
    decimalDigits (encode s) ≤ worstCaseDigits k m :=
  Finset.le_sup (f := fun t ↦ decimalDigits (encode t)) (mem_stringsOfLength_iff.mpr hs)

/-- For `k ≥ 1`, the maximum `worstCaseDigits k m` is attained by some length-`m` string. -/
theorem exists_mem_worstCaseDigits {k m : ℕ} (hk : 1 ≤ k) :
    ∃ s : List (Fin k), s.length = m ∧ worstCaseDigits k m = decimalDigits (encode s) := by
  obtain ⟨s, hs, hsup⟩ :=
    Finset.exists_mem_eq_sup (stringsOfLength k m) (stringsOfLength_nonempty hk)
      (fun t ↦ decimalDigits (encode t))
  exact ⟨s, mem_stringsOfLength_iff.mp hs, hsup⟩

private theorem blockIndex_le_mul_blockSize {k m i : ℕ} (hi : i < m) (c : Fin k) :
    blockIndex k i c ≤ m * blockSize k := by
  rw [blockIndex_def, blockSize_def]
  have hc : c.val ≤ k - 1 := Nat.le_sub_one_of_lt c.isLt
  have hk : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le c.val) c.isLt
  have hi_le : i ≤ m - 1 := Nat.le_sub_one_of_lt hi
  have hm : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hmul : i * (k + 1) ≤ (m - 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) hi_le
  have h1 : m * (k + 1) = (m - 1) * (k + 1) + (k + 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    ring
  omega

/-- Every Fibonacci index selected by a length-`m` string is at most `m * blockSize k`. -/
theorem mem_encodedIndices_le {k m e : ℕ} {s : List (Fin k)} (hs : s.length = m)
    (he : e ∈ encodedIndices s) :
    e ≤ m * blockSize k := by
  rcases mem_encodedIndices_iff.mp he with ⟨i, rfl⟩
  exact blockIndex_le_mul_blockSize (hs ▸ i.isLt) (s.get i)

/-- Every length-`m` (`m ≥ 1`) code lies between `F_{2 + (m - 1)β}` and `F_{mβ + 1}`
(`thm:linear`). -/
theorem encode_fib_bounds {k m : ℕ} (hm : 1 ≤ m) {s : List (Fin k)} (hs : s.length = m) :
    Nat.fib (2 + (m - 1) * blockSize k) ≤ encode s ∧
      encode s < Nat.fib (m * blockSize k + 1) := by
  constructor
  · have hlast : m - 1 < s.length := by omega
    let idx : Fin s.length := ⟨m - 1, hlast⟩
    have hidx_ge : 2 + (m - 1) * blockSize k ≤ blockIndex k idx.val (s.get idx) := by
      rw [blockIndex_def, blockSize_def]
      dsimp only [idx]
      omega
    have hterm :
        Nat.fib (blockIndex k idx.val (s.get idx)) ≤
          ∑ i : Fin s.length, Nat.fib (blockIndex k i.val (s.get i)) :=
      Finset.single_le_sum (f := fun i : Fin s.length ↦ Nat.fib (blockIndex k i.val (s.get i)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ idx)
    rw [encode_def]
    exact le_trans (Nat.fib_mono hidx_ge) hterm
  · rw [encode_eq_sum_encodedIndices]
    exact sum_fib_lt_fib_succ_of_isZeckendorfSupport (encodedIndices_isZeckendorfSupport s)
      (fun e he ↦ mem_encodedIndices_le hs he)

/-- Lower bound `F_{mβ} ≤ ⌜s_max⌝` achieved by repeating the maximal symbol `k - 1`. -/
theorem fib_mul_blockSize_le_encode_replicate {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Nat.fib (m * blockSize k) ≤ encode (List.replicate m (⟨k - 1, by omega⟩ : Fin k)) := by
  let sym : Fin k := ⟨k - 1, by omega⟩
  let s : List (Fin k) := List.replicate m sym
  have hlen : s.length = m := List.length_replicate
  have hlast : m - 1 < s.length := by omega
  let idx : Fin s.length := ⟨m - 1, hlast⟩
  have hidx_eq : blockIndex k idx.val (s.get idx) = m * blockSize k := by
    rw [blockIndex_def, blockSize_def]
    have hget : (s.get idx).val = k - 1 := by
      simp [s, sym]
    dsimp only [idx]
    rw [hget]
    have h1 : m * (k + 1) = (m - 1) * (k + 1) + (k + 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      ring
    omega
  have hterm :
      Nat.fib (blockIndex k idx.val (s.get idx)) ≤
        ∑ i : Fin s.length, Nat.fib (blockIndex k i.val (s.get i)) :=
    Finset.single_le_sum (f := fun i : Fin s.length ↦ Nat.fib (blockIndex k i.val (s.get i)))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ idx)
  rw [encode_def, ← hidx_eq]
  exact hterm

/-- Uniform two-sided decimal-digit bounds for every length-`m` (`m ≥ 1`) string (`thm:linear`). -/
theorem decimalDigits_encode_bounds {k m : ℕ} (hm : 1 ≤ m) {s : List (Fin k)}
    (hs : s.length = m) :
    ((m - 1) * blockSize k : ℝ) * Real.logb 10 Real.goldenRatio <
        (decimalDigits (encode s) : ℝ) ∧
      (decimalDigits (encode s) : ℝ) ≤
        (m * blockSize k : ℝ) * Real.logb 10 Real.goldenRatio + 1 := by
  have ⟨hlo, hhi⟩ := encode_fib_bounds hm hs
  have ha : 2 ≤ 2 + (m - 1) * blockSize k := by omega
  have hb := decimalDigits_bounds_of_fib_le_lt ha hlo hhi
  have h1 : ((2 + (m - 1) * blockSize k - 2 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) * blockSize k := by
    simp [Nat.cast_mul]
  have h2 : ((m * blockSize k + 1 - 1 : ℕ) : ℝ) = (m : ℝ) * blockSize k := by
    simp [Nat.cast_mul]
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  rw [h1, h2, hm_cast] at hb
  exact hb

/-- Tight two-sided decimal-digit bounds for the worst-case digit count `worstCaseDigits k m`. -/
theorem worstCaseDigits_bounds {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ((m * blockSize k - 2 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio <
        (worstCaseDigits k m : ℝ) ∧
      (worstCaseDigits k m : ℝ) ≤
        (m * blockSize k : ℝ) * Real.logb 10 Real.goldenRatio + 1 := by
  constructor
  · let sym : Fin k := ⟨k - 1, by omega⟩
    let s : List (Fin k) := List.replicate m sym
    have hlen : s.length = m := List.length_replicate
    have hfib_lo : Nat.fib (m * blockSize k) ≤ encode s :=
      fib_mul_blockSize_le_encode_replicate hk hm
    have hfib_hi : encode s < Nat.fib (m * blockSize k + 1) := (encode_fib_bounds hm hlen).2
    have hm_beta : 2 ≤ m * blockSize k := by
      have hb : 2 ≤ blockSize k := by rw [blockSize_def]; omega
      nlinarith
    have h1 := (decimalDigits_bounds_of_fib_le_lt hm_beta hfib_lo hfib_hi).1
    have h2 : (decimalDigits (encode s) : ℝ) ≤ (worstCaseDigits k m : ℝ) := by
      exact_mod_cast decimalDigits_encode_le_worstCaseDigits hlen
    exact lt_of_lt_of_le h1 h2
  · obtain ⟨s, hs, hsup⟩ := exists_mem_worstCaseDigits (m := m) hk
    rw [hsup]
    exact (decimalDigits_encode_bounds hm hs).2

private theorem logb_ten_goldenRatio_pos : 0 < Real.logb 10 Real.goldenRatio :=
  Real.logb_pos (by norm_num) Real.one_lt_goldenRatio

/-- Linear code length (`thm:linear`): for `k ≥ 2`, the worst-case decimal digit count
`worstCaseDigits k m` satisfies `L(m) = Θ(m)`. -/
theorem worstCaseDigits_isTheta {k : ℕ} (hk : 2 ≤ k) :
    (fun m : ℕ ↦ (worstCaseDigits k m : ℝ)) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hlog_pos : 0 < Real.logb 10 Real.goldenRatio := logb_ten_goldenRatio_pos
  have hbeta_pos : (0 : ℝ) < (blockSize k : ℝ) := by
    exact_mod_cast blockSize_pos k
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(blockSize k : ℝ) * Real.logb 10 Real.goldenRatio + 1, ?_⟩
    refine Filter.eventually_atTop.mpr ⟨1, ?_⟩
    intro m hm
    have hhi := (worstCaseDigits_bounds hk1 hm).2
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    nlinarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2 / ((blockSize k : ℝ) * Real.logb 10 Real.goldenRatio), ?_⟩
    refine Filter.eventually_atTop.mpr ⟨2, ?_⟩
    intro m hm
    have hm1 : 1 ≤ m := by omega
    have hlo := (worstCaseDigits_bounds hk1 hm1).1
    have hbeta : 2 ≤ blockSize k := by rw [blockSize_def]; omega
    have hnat : m * blockSize k ≤ 2 * (m * blockSize k - 2) := by
      have : 4 ≤ m * blockSize k := by nlinarith
      omega
    have hcast :
        (m : ℝ) * (blockSize k : ℝ) ≤ 2 * ((m * blockSize k - 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hden_pos : 0 < (blockSize k : ℝ) * Real.logb 10 Real.goldenRatio := by positivity
    have hlow :
        (m : ℝ) * ((blockSize k : ℝ) * Real.logb 10 Real.goldenRatio) <
          2 * (worstCaseDigits k m : ℝ) := by
      have hmul :
          (m : ℝ) * ((blockSize k : ℝ) * Real.logb 10 Real.goldenRatio) ≤
            2 * (((m * blockSize k - 2 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio) := by
        calc
          (m : ℝ) * ((blockSize k : ℝ) * Real.logb 10 Real.goldenRatio)
              = ((m : ℝ) * (blockSize k : ℝ)) * Real.logb 10 Real.goldenRatio := by ring
          _ ≤ (2 * ((m * blockSize k - 2 : ℕ) : ℝ)) * Real.logb 10 Real.goldenRatio :=
            mul_le_mul_of_nonneg_right hcast (le_of_lt hlog_pos)
          _ = 2 * (((m * blockSize k - 2 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio) := by ring
      linarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc
      (m : ℝ) =
          ((m : ℝ) * ((blockSize k : ℝ) * Real.logb 10 Real.goldenRatio)) /
            ((blockSize k : ℝ) * Real.logb 10 Real.goldenRatio) := by
        field_simp [ne_of_gt hden_pos]
      _ ≤ (2 * (worstCaseDigits k m : ℝ)) /
            ((blockSize k : ℝ) * Real.logb 10 Real.goldenRatio) :=
        div_le_div_of_nonneg_right (le_of_lt hlow) (le_of_lt hden_pos)
      _ = 2 / ((blockSize k : ℝ) * Real.logb 10 Real.goldenRatio) * (worstCaseDigits k m : ℝ) := by
        ring

/-! ### Section 5.2: Information-Theoretic Lower Bound and Optimality (`thm:optimal`) -/

/-- For `k ≥ 2`, `decimalDigits (k ^ m - 1) ≥ m * log₁₀ k`. -/
theorem logb_mul_le_decimalDigits_pow_sub_one {k m : ℕ} (hk : 2 ≤ k) :
    (m : ℝ) * Real.logb 10 (k : ℝ) ≤ (decimalDigits (k ^ m - 1) : ℝ) := by
  have hpow_pos : 1 ≤ k ^ m := Nat.one_le_pow m k (by omega)
  have hlt : k ^ m - 1 < 10 ^ decimalDigits (k ^ m - 1) := decimalDigits_le_iff.mp le_rfl
  have hle_nat : k ^ m ≤ 10 ^ decimalDigits (k ^ m - 1) := by omega
  have hle_real : (k : ℝ) ^ m ≤ (10 : ℝ) ^ decimalDigits (k ^ m - 1) := by
    exact_mod_cast hle_nat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (by omega : 0 < k)
  have h10 : (1 : ℝ) < 10 := by norm_num
  calc
    (m : ℝ) * Real.logb 10 (k : ℝ) = Real.logb 10 ((k : ℝ) ^ m) := by rw [Real.logb_pow]
    _ ≤ Real.logb 10 ((10 : ℝ) ^ decimalDigits (k ^ m - 1)) :=
      Real.logb_le_logb_of_le h10 (pow_pos hk_pos m) hle_real
    _ = (decimalDigits (k ^ m - 1) : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one h10, mul_one]

/-- Pigeonhole counting bound: for `k ≥ 1`, any injective encoding of length-`m` strings over
`Fin k` must assign some string a code at least `k ^ m - 1` (`thm:optimal`). -/
theorem exists_ge_pow_sub_one_of_injOn {k m : ℕ} (hk : 1 ≤ k)
    {f : List (Fin k) → ℕ} (hf : Set.InjOn f (stringsOfLength k m)) :
    ∃ s : List (Fin k), s.length = m ∧ k ^ m - 1 ≤ f s := by
  by_contra h
  push Not at h
  have hsub :
      (stringsOfLength k m).image f ⊆ Finset.range (k ^ m - 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
    rw [Finset.mem_range]
    exact h s (mem_stringsOfLength_iff.mp hs)
  have hcard :
      (stringsOfLength k m).card ≤ (Finset.range (k ^ m - 1)).card := by
    rw [← Finset.card_image_of_injOn hf]
    exact Finset.card_le_card hsub
  rw [card_stringsOfLength, Finset.card_range] at hcard
  have hpow : 1 ≤ k ^ m := Nat.one_le_pow m k hk
  omega

/-- Information-theoretic digit lower bound (`thm:optimal`): every injective encoding of
length-`m` strings over `Fin k` (`k ≥ 2`) requires at least `m * log₁₀ k` digits in the worst
case. -/
theorem info_theoretic_lower_bound {k m : ℕ} (hk : 2 ≤ k)
    {f : List (Fin k) → ℕ} (hf : Set.InjOn f (stringsOfLength k m)) :
    ∃ s : List (Fin k), s.length = m ∧
      (m : ℝ) * Real.logb 10 (k : ℝ) ≤ (decimalDigits (f s) : ℝ) := by
  rcases exists_ge_pow_sub_one_of_injOn (by omega : 1 ≤ k) hf with ⟨s, hs, hle⟩
  refine ⟨s, hs, ?_⟩
  have hdig : (decimalDigits (k ^ m - 1) : ℝ) ≤ (decimalDigits (f s) : ℝ) := by
    exact_mod_cast decimalDigits_mono hle
  exact le_trans (logb_mul_le_decimalDigits_pow_sub_one hk) hdig

/-- Worst-case digit lower bound for any injective encoding of length-`m` strings. -/
theorem info_theoretic_worstCase_lower_bound {k m : ℕ} (hk : 2 ≤ k)
    {f : List (Fin k) → ℕ} (hf : Set.InjOn f (stringsOfLength k m)) :
    (m : ℝ) * Real.logb 10 (k : ℝ) ≤
      (↑((stringsOfLength k m).sup (fun s ↦ decimalDigits (f s))) : ℝ) := by
  rcases info_theoretic_lower_bound hk hf with ⟨s, hs, hbound⟩
  have hle :
      (decimalDigits (f s) : ℝ) ≤
        (↑((stringsOfLength k m).sup (fun t ↦ decimalDigits (f t))) : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun t ↦ decimalDigits (f t))
      (mem_stringsOfLength_iff.mpr hs)
  exact le_trans hbound hle

/-- The block-partition encoding satisfies `m * log₁₀ k ≤ worstCaseDigits k m`. -/
theorem info_lower_le_worstCaseDigits {k m : ℕ} (hk : 2 ≤ k) :
    (m : ℝ) * Real.logb 10 (k : ℝ) ≤ (worstCaseDigits k m : ℝ) := by
  rw [worstCaseDigits_def]
  exact info_theoretic_worstCase_lower_bound hk (fun _ _ _ _ h ↦ encode_injective k h)

/-- Asymptotic optimality (`thm:optimal`): for `k ≥ 2`, `worstCaseDigits k m` is `Θ(m)` and
matches the information-theoretic `Θ(m * log₁₀ k)` lower bound up to a constant factor. -/
theorem optimal_code_length {k : ℕ} (hk : 2 ≤ k) :
    (fun m : ℕ ↦ (worstCaseDigits k m : ℝ)) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)) ∧
      (fun m : ℕ ↦ (worstCaseDigits k m : ℝ)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) * Real.logb 10 (k : ℝ)) := by
  have htheta := worstCaseDigits_isTheta hk
  have hlogk_pos : 0 < Real.logb 10 (k : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < k))
  have hscale :
      (fun m : ℕ ↦ (m : ℝ)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) * Real.logb 10 (k : ℝ)) := by
    constructor
    · rw [Asymptotics.isBigO_iff]
      refine ⟨1 / Real.logb 10 (k : ℝ), Filter.eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩⟩
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hlogk_pos))]
      have hne : Real.logb 10 (k : ℝ) ≠ 0 := ne_of_gt hlogk_pos
      calc
        (m : ℝ) = (1 / Real.logb 10 (k : ℝ)) * ((m : ℝ) * Real.logb 10 (k : ℝ)) := by
          field_simp [hne]
        _ ≤ _ := le_rfl
    · rw [Asymptotics.isBigO_iff]
      refine ⟨Real.logb 10 (k : ℝ), Filter.eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩⟩
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hlogk_pos)),
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
      rw [mul_comm]
  exact ⟨htheta, htheta.trans hscale⟩

/-- Constant-factor overhead ratio `((k + 1) * log₁₀ φ) / log₁₀ k` of the block-partition
encoding relative to the information-theoretic lower bound (`thm:optimal`). -/
noncomputable def overheadRatio (k : ℕ) : ℝ :=
  ((k + 1 : ℝ) * Real.logb 10 Real.goldenRatio) / Real.logb 10 (k : ℝ)

/-- Definitional equation for `overheadRatio`. -/
theorem overheadRatio_def (k : ℕ) :
    overheadRatio k = ((k + 1 : ℝ) * Real.logb 10 Real.goldenRatio) / Real.logb 10 (k : ℝ) := by
  rfl

/-- For `k ≥ 2`, `overheadRatio k` is strictly positive. -/
theorem overheadRatio_pos {k : ℕ} (hk : 2 ≤ k) : 0 < overheadRatio k := by
  have h1 : 0 < Real.logb 10 Real.goldenRatio := logb_ten_goldenRatio_pos
  have h2 : 0 < Real.logb 10 (k : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < k))
  rw [overheadRatio_def]
  positivity

/-- Exact asymptotic ratio limit: `worstCaseDigits k m / (m * log₁₀ k) → overheadRatio k`. -/
theorem tendsto_worstCaseDigits_div_info_lower {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto (fun m : ℕ ↦ (worstCaseDigits k m : ℝ) / ((m : ℝ) * Real.logb 10 (k : ℝ)))
      Filter.atTop (nhds (overheadRatio k)) := by
  have hk1 : 1 ≤ k := by omega
  have hlogφ : 0 < Real.logb 10 Real.goldenRatio := logb_ten_goldenRatio_pos
  have hlogk : 0 < Real.logb 10 (k : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < k))
  have hlo_tend :
      Filter.Tendsto
        (fun m : ℕ ↦
          overheadRatio k - (2 * Real.logb 10 Real.goldenRatio / Real.logb 10 (k : ℝ)) / (m : ℝ))
        Filter.atTop (nhds (overheadRatio k)) := by
    have h0 :
        Filter.Tendsto
          (fun m : ℕ ↦ (2 * Real.logb 10 Real.goldenRatio / Real.logb 10 (k : ℝ)) / (m : ℝ))
          Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  have hhi_tend :
      Filter.Tendsto
        (fun m : ℕ ↦ overheadRatio k + (1 / Real.logb 10 (k : ℝ)) / (m : ℝ))
        Filter.atTop (nhds (overheadRatio k)) := by
    have h0 :
        Filter.Tendsto (fun m : ℕ ↦ (1 / Real.logb 10 (k : ℝ)) / (m : ℝ))
          Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := by omega
    have hbd := (worstCaseDigits_bounds hk1 hm1).1
    have hbeta : 2 ≤ m * blockSize k := by
      have : 2 ≤ blockSize k := by rw [blockSize_def]; omega
      nlinarith
    have hsub : ((m * blockSize k - 2 : ℕ) : ℝ) = (m : ℝ) * (k + 1 : ℝ) - 2 := by
      rw [Nat.cast_sub hbeta, Nat.cast_mul, blockSize_def, Nat.cast_add, Nat.cast_one]
      norm_num
    rw [hsub] at hbd
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hden_pos : 0 < (m : ℝ) * Real.logb 10 (k : ℝ) := by positivity
    rw [overheadRatio_def]
    calc
      ((k + 1 : ℝ) * Real.logb 10 Real.goldenRatio) / Real.logb 10 (k : ℝ) -
          (2 * Real.logb 10 Real.goldenRatio / Real.logb 10 (k : ℝ)) / (m : ℝ)
          = (((m : ℝ) * (k + 1 : ℝ) - 2) * Real.logb 10 Real.goldenRatio) /
              ((m : ℝ) * Real.logb 10 (k : ℝ)) := by
        field_simp [ne_of_gt hm_pos, ne_of_gt hlogk]
      _ ≤ (worstCaseDigits k m : ℝ) / ((m : ℝ) * Real.logb 10 (k : ℝ)) :=
        div_le_div_of_nonneg_right (le_of_lt hbd) (le_of_lt hden_pos)
  · refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hbd := (worstCaseDigits_bounds hk1 hm).2
    have hbeta_cast : (blockSize k : ℝ) = (k + 1 : ℝ) := by
      rw [blockSize_def, Nat.cast_add, Nat.cast_one]
    rw [hbeta_cast] at hbd
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hden_pos : 0 < (m : ℝ) * Real.logb 10 (k : ℝ) := by positivity
    rw [overheadRatio_def]
    calc
      (worstCaseDigits k m : ℝ) / ((m : ℝ) * Real.logb 10 (k : ℝ))
          ≤ ((m : ℝ) * (k + 1 : ℝ) * Real.logb 10 Real.goldenRatio + 1) /
              ((m : ℝ) * Real.logb 10 (k : ℝ)) :=
        div_le_div_of_nonneg_right hbd (le_of_lt hden_pos)
      _ = ((k + 1 : ℝ) * Real.logb 10 Real.goldenRatio) / Real.logb 10 (k : ℝ) +
            (1 / Real.logb 10 (k : ℝ)) / (m : ℝ) := by
        field_simp [ne_of_gt hm_pos, ne_of_gt hlogk]

/-- For `k = 10`, `overheadRatio 10 = 11 * log₁₀ φ`. -/
theorem overheadRatio_ten : overheadRatio 10 = 11 * Real.logb 10 Real.goldenRatio := by
  rw [overheadRatio_def]
  have h10 : Real.logb 10 ((10 : ℕ) : ℝ) = 1 := by
    simp
  rw [h10]
  norm_num

private theorem goldenRatio_pow_eleven :
    Real.goldenRatio ^ 11 = 89 * Real.goldenRatio + 55 := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h4 : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
    calc
      Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 := by ring
      _ = (Real.goldenRatio + 1) ^ 2 := by rw [hsq]
      _ = Real.goldenRatio ^ 2 + 2 * Real.goldenRatio + 1 := by ring
      _ = 3 * Real.goldenRatio + 2 := by rw [hsq]; ring
  have h8 : Real.goldenRatio ^ 8 = 21 * Real.goldenRatio + 13 := by
    calc
      Real.goldenRatio ^ 8 = (Real.goldenRatio ^ 4) ^ 2 := by ring
      _ = (3 * Real.goldenRatio + 2) ^ 2 := by rw [h4]
      _ = 9 * Real.goldenRatio ^ 2 + 12 * Real.goldenRatio + 4 := by ring
      _ = 21 * Real.goldenRatio + 13 := by rw [hsq]; ring
  calc
    Real.goldenRatio ^ 11 = Real.goldenRatio ^ 8 * Real.goldenRatio ^ 2 * Real.goldenRatio := by
      ring
    _ = (21 * Real.goldenRatio + 13) * (Real.goldenRatio + 1) * Real.goldenRatio := by
      rw [h8, hsq]
    _ = 21 * Real.goldenRatio ^ 2 * Real.goldenRatio + 34 * Real.goldenRatio ^ 2 +
          13 * Real.goldenRatio := by ring
    _ = 21 * (Real.goldenRatio + 1) * Real.goldenRatio + 34 * (Real.goldenRatio + 1) +
          13 * Real.goldenRatio := by rw [hsq]
    _ = 21 * Real.goldenRatio ^ 2 + 68 * Real.goldenRatio + 34 := by ring
    _ = 89 * Real.goldenRatio + 55 := by rw [hsq]; ring

/-- Numerical confirmation for `k = 10`: `2.29 < overheadRatio 10 < 2.30` (matching `≈ 2.3` in
`thm:optimal`). -/
theorem overheadRatio_ten_approx :
    (2.29 : ℝ) < overheadRatio 10 ∧ overheadRatio 10 < 2.30 := by
  rw [overheadRatio_ten]
  have hsqrt_lo : (2.236 : ℝ) < Real.sqrt 5 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_hi : Real.sqrt 5 < (2.2361 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hphi_lo : (1.618 : ℝ) < Real.goldenRatio := by
    change (1.618 : ℝ) < (1 + Real.sqrt 5) / 2
    linarith
  have hphi_hi : Real.goldenRatio < (1.61805 : ℝ) := by
    change (1 + Real.sqrt 5) / 2 < (1.61805 : ℝ)
    linarith
  have hpow_lo : (199 : ℝ) < Real.goldenRatio ^ 11 := by
    rw [goldenRatio_pow_eleven]
    linarith
  have hpow_hi : Real.goldenRatio ^ 11 < (1991 / 10 : ℝ) := by
    rw [goldenRatio_pow_eleven]
    linarith
  have h10 : (1 : ℝ) < 10 := by norm_num
  have h10self : Real.logb 10 10 = 1 := Real.logb_self_eq_one h10
  constructor
  · have hstep1 : ((8 : ℝ) * (10 : ℝ) ^ 22) < (199 : ℝ) ^ 10 := by norm_num
    have hstep2 : (10 : ℝ) ^ 9 < (8 : ℝ) ^ 10 := by norm_num
    have h100_lo : (10 : ℝ) ^ 229 < Real.goldenRatio ^ 1100 := by
      have h1 : (199 : ℝ) ^ 10 < (Real.goldenRatio ^ 11) ^ 10 :=
        pow_lt_pow_left₀ hpow_lo (by norm_num) (by norm_num)
      have h2 : ((8 : ℝ) * (10 : ℝ) ^ 22) ^ 10 < ((Real.goldenRatio ^ 11) ^ 10) ^ 10 :=
        pow_lt_pow_left₀ (lt_trans hstep1 h1) (by positivity) (by norm_num)
      have h3 : (10 : ℝ) ^ 229 < ((8 : ℝ) * (10 : ℝ) ^ 22) ^ 10 := by
        rw [mul_pow, ← pow_mul]
        have h229 : (10 : ℝ) ^ 229 = (10 : ℝ) ^ 9 * (10 : ℝ) ^ (22 * 10) := by
          rw [← pow_add]
        rw [h229]
        exact mul_lt_mul_of_pos_right hstep2 (by positivity)
      have h4 : ((Real.goldenRatio ^ 11) ^ 10) ^ 10 = Real.goldenRatio ^ 1100 := by
        rw [← pow_mul, ← pow_mul]
      rw [← h4]
      exact lt_trans h3 h2
    have hlog := Real.logb_lt_logb h10 (by positivity) h100_lo
    rw [Real.logb_pow, h10self, mul_one, Real.logb_pow] at hlog
    push_cast at hlog
    linarith
  · have h110_hi : Real.goldenRatio ^ 110 < (10 : ℝ) ^ 23 := by
      have h1 : (Real.goldenRatio ^ 11) ^ 10 < (1991 / 10 : ℝ) ^ 10 :=
        pow_lt_pow_left₀ hpow_hi (pow_nonneg (le_of_lt Real.goldenRatio_pos) _) (by norm_num)
      have h2 : (1991 / 10 : ℝ) ^ 10 < (10 : ℝ) ^ 23 := by norm_num
      have h3 : Real.goldenRatio ^ 110 = (Real.goldenRatio ^ 11) ^ 10 := by rw [← pow_mul]
      rw [h3]
      exact lt_trans h1 h2
    have hlog := Real.logb_lt_logb h10 (pow_pos Real.goldenRatio_pos _) h110_hi
    rw [Real.logb_pow, Real.logb_pow, h10self, mul_one] at hlog
    push_cast at hlog
    linarith

end Papers.arxiv_2603_25307

end
