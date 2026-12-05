module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dang'ana, "FractalSortCPU:
   Bandwidth-Efficient Compressed Radix Sort on CPU", arXiv:2605.10390,
   https://arxiv.org/abs/2605.10390. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BitString
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2605_10390.Defs

import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_10390.HistogramOps

/-!
# FractalSortCPU: Contention Decay, Counter Tapering, Space, and Bandwidth Efficiency

Formalizes the analytical bounds and performance definitions of Michael Dang'ana,
*FractalSortCPU: Bandwidth-Efficient Compressed Radix Sort on CPU* (`arXiv:2605.10390`),
Sections 3.2.1, 3.4.1, 3.7.1–3.7.2, and 4.3–4.5 (`main.tex:181, 191, 304-336, 439, 493, 520-531`).

## Main definitions

- `Papers.arxiv_2605_10390.expectedContention`: expected updates $n / 2^l$ per node at
  level $l$ (§3.2.1, `main.tex:181`).
- `Papers.arxiv_2605_10390.taperedWidth`: tapered counter bit-width
  $\lceil \log_2 n \rceil - l$ (§3.4.1 & §3.6.1, `main.tex:191, 281`).
- `Papers.arxiv_2605_10390.histogramStorageBound`: piecewise sparse histogram storage
  bound $\min(n, 2^p) \cdot w_c$ (§3.7.2, `main.tex:310-318`).
- `Papers.arxiv_2605_10390.parallelComplexity`: register-packed parallel update complexity
  $2 \min(\lceil p / n_L \rceil, 2 \lceil \log_2 n \rceil)$ (§3.7.1, `main.tex:306`).
- `Papers.arxiv_2605_10390.unitThroughput`, `Papers.arxiv_2605_10390.actualThroughput`,
  and `Papers.arxiv_2605_10390.bandwidthEfficiency`: throughput and bandwidth efficiency
  $b_{\mathrm{eff}} = T_{\mathrm{actual}} / B_{\mathrm{DRAM}}$ (§4.4–§4.5, `main.tex:493, 525`).

## Main results

- `uniformList_prefix_prob` and `expected_node_updates_eq_expectedContention`:
  under `Cslib.BitString.uniformList p`, every depth-`l` node is visited with probability
  $2^{-l}$, giving expected updates $n / 2^l$ across $n$ keys (§3.2.1, `main.tex:181`).
- `expectedContention_le_one`, `expectedContention_lt_one_of_gt`, and
  `expectedContention_power_of_two_eq_one`: sharp threshold at $l \ge \lceil \log_2 n \rceil$
  plus the power-of-two boundary witness $n / 2^{\lceil \log_2 n \rceil} = 1$.
- `taperedWidth_step`, `sum_taperedWidth_path`, and `sum_taperedWidth_full_tree`:
  1-bit-per-level tapering, average path width $(L + 1) / 2 \approx \frac{1}{2} \log_2 n$,
  and total full-tree tapered bit budget $< 2^{L + 1}$.
- `leafStorageBits_le_bound`, `nodeCount_build_le_two_pow`, `histogramMemory_logb_isLittleO`,
  and `histogramMemory_clog_isLittleO`: exact piecewise storage bound and sublinear $o(n)$
  asymptotic histogram growth for fixed precision $p$.
- `packedRegisterRatio_eq`, `parallelComplexity_eq`, `bandwidthEfficiency_time_invariant`,
  `bandwidthEfficiency_le_one`, `bandwidthEfficiency_multipass_le`, and
  `bandwidthEfficiency_strictAnti_traffic`: register-packing complexity identity and
  bandwidth-efficiency monotonicity.
-/

public section

namespace Papers.arxiv_2605_10390

open Cslib.BitString
open Filter
open scoped BigOperators

/-! ### Exponential Contention Decay (§3.2.1, `main.tex:181`) -/

/-- Expected number of key updates hitting a node at level `l` among `n` uniformly distributed
keys: `n / 2 ^ l` (§3.2.1, `main.tex:181`). -/
noncomputable def expectedContention (n l : ℕ) : ℝ :=
  (n : ℝ) / (2 ^ l : ℝ)

/-- At the root (`l = 0`), all `n` keys contend on a single counter (`main.tex:181`). -/
@[simp]
theorem expectedContention_zero (n : ℕ) : expectedContention n 0 = (n : ℝ) := by
  simp [expectedContention]

/-- Expected contention halves at each successive level of the histogram tree (§3.2.1). -/
theorem expectedContention_succ (n l : ℕ) :
    expectedContention n (l + 1) = expectedContention n l / 2 := by
  unfold expectedContention
  rw [pow_succ, div_div]

/-- Deterministic average updates per node across the `2 ^ l` nodes at level `l ≤ d ≤ p`
equals `n / 2 ^ l` for every input key batch `keys`. -/
theorem average_level_updates_eq_expectedContention {p d l : ℕ} (hl : l ≤ d) (hd : d ≤ p)
    (keys : List ℕ) :
    ((FractalTrie.build p d keys).levelSum l : ℝ) / (2 ^ l : ℝ) =
      expectedContention keys.length l := by
  rw [FractalTrie.levelSum_build hl hd keys, expectedContention]

/-- Under `Cslib.BitString.uniformList`, every fixed bit-string `π` of length `l` has
exact probability `1 / 2 ^ l`. -/
theorem uniformList_apply_of_length (π : List Bool) :
    uniformList π.length π = (1 : ENNReal) / (2 ^ π.length : ENNReal) := by
  induction π with
  | nil =>
    simp [uniformList_zero]
  | cons b rest ih =>
    rw [List.length_cons, uniformList_succ, PMF.bind_apply]
    rw [tsum_fintype]
    have hsum :
        ∑ x : Bool, Cslib.Probability.PMF.uniformOfFintype Bool x *
            ((uniformList rest.length).map (List.cons x)) (b :: rest) =
          Cslib.Probability.PMF.uniformOfFintype Bool b *
            ((uniformList rest.length).map (List.cons b)) (b :: rest) := by
      rw [Finset.sum_eq_single b]
      · intro x _ hne
        have hzero : ((uniformList rest.length).map (List.cons x)) (b :: rest) = 0 := by
          rw [PMF.map_apply]
          refine tsum_eq_zero_iff.mpr ?_
          intro w
          have hcons : b :: rest ≠ x :: w := by
            intro h
            exact hne (List.cons.inj h).1.symm
          simp [hcons]
        simp [hzero]
      · intro hmem
        exact absurd (Finset.mem_univ b) hmem
    rw [hsum]
    have hmap : ((uniformList rest.length).map (List.cons b)) (b :: rest) =
        uniformList rest.length rest := by
      rw [PMF.map_apply]
      rw [tsum_eq_single rest]
      · simp
      · intro w hw
        have hcons : b :: rest ≠ b :: w := fun h => hw (List.cons.inj h).2.symm
        simp [hcons]
    rw [hmap, ih]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    rw [pow_succ', ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one, mul_one,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]

/-- For `l ≤ p`, a uniform `p`-bit key (`Cslib.BitString.uniformList p`) visits any fixed
depth-`l` histogram node `π` with exact probability `1 / 2 ^ l`. -/
theorem uniformList_prefix_prob {p l : ℕ} (hl : l ≤ p) (π : List Bool) (hπ : π.length = l) :
    ((uniformList p).map (List.take l)) π = (1 : ENNReal) / (2 ^ l : ENNReal) := by
  rw [uniformList_take hl, ← hπ]
  exact uniformList_apply_of_length π

/-- Linearity of expectation over `n` uniform `p`-bit keys: the expected number of updates
touching a fixed node `π` at depth `l ≤ p` equals `expectedContention n l = n / 2 ^ l`
(§3.2.1, `main.tex:181`). -/
theorem expected_node_updates_eq_expectedContention {p l : ℕ} (hl : l ≤ p) (n : ℕ)
    (π : List Bool) (hπ : π.length = l) :
    (∑ _i ∈ Finset.range n, (((uniformList p).map (List.take l)) π).toReal) =
      expectedContention n l := by
  rw [uniformList_prefix_prob hl π hπ]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, expectedContention, div_eq_mul_inv,
    one_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- Sharp contention threshold (§3.2.1, `main.tex:181`): for `n ≥ 1` and `l ≥ ⌈log₂ n⌉`,
the expected contention per node satisfies `n / 2 ^ l ≤ 1`. -/
theorem expectedContention_le_one {n l : ℕ} (hl : Nat.clog 2 n ≤ l) :
    expectedContention n l ≤ 1 := by
  unfold expectedContention
  have hpow : n ≤ 2 ^ l :=
    le_trans (Nat.le_pow_clog (by decide : 1 < 2) n) (Nat.pow_le_pow_right (by decide) hl)
  have hpos : (0 : ℝ) < (2 ^ l : ℝ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast hpow

/-- Strictly beyond `⌈log₂ n⌉` (i.e. `l > ⌈log₂ n⌉`), expected contention is strictly `< 1`. -/
theorem expectedContention_lt_one_of_gt {n l : ℕ} (hl : Nat.clog 2 n < l) :
    expectedContention n l < 1 := by
  unfold expectedContention
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
  have hstrict : 2 ^ Nat.clog 2 n < 2 ^ l := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
  have hlt : n < 2 ^ l := lt_of_le_of_lt hle hstrict
  have hpos : (0 : ℝ) < (2 ^ l : ℝ) := by positivity
  rw [div_lt_one hpos]
  exact_mod_cast hlt

/-- At `l = ⌈log₂ n⌉`, expected contention is strictly `< 1` whenever `n` is not a power of `2`. -/
theorem expectedContention_lt_one_at_clog_of_not_pow {n : ℕ} (hnpow : ∀ k : ℕ, n ≠ 2 ^ k) :
    expectedContention n (Nat.clog 2 n) < 1 := by
  unfold expectedContention
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
  have hne : n ≠ 2 ^ Nat.clog 2 n := hnpow (Nat.clog 2 n)
  have hlt : n < 2 ^ Nat.clog 2 n := lt_of_le_of_ne hle hne
  have hpos : (0 : ℝ) < (2 ^ Nat.clog 2 n : ℝ) := by positivity
  rw [div_lt_one hpos]
  exact_mod_cast hlt

/-- Boundary note witness for §3.2.1 (`main.tex:181`): whenever `n = 2 ^ k` is a power of two,
at `l = ⌈log₂ n⌉ = k` the expected contention equals `1` (not strictly `< 1`). -/
theorem expectedContention_power_of_two_eq_one (k : ℕ) :
    expectedContention (2 ^ k) (Nat.clog 2 (2 ^ k)) = 1 := by
  rw [Nat.clog_pow 2 k (by decide : 1 < 2)]
  unfold expectedContention
  have hne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  exact_mod_cast div_self hne

/-! ### Counter Width Tapering (§3.4.1, §3.6.1, §3.7.1, `main.tex:191, 281, 306`) -/

/-- Tapered counter bit-width at level `l` for `n` keys: `⌈log₂ n⌉ - l`
(§3.4.1 & §3.6.1, `main.tex:191, 281`). -/
def taperedWidth (n l : ℕ) : ℕ :=
  Nat.clog 2 n - l

/-- Counter width reduces by exactly `1` bit per level for `l < ⌈log₂ n⌉` (`main.tex:191`). -/
theorem taperedWidth_step {n l : ℕ} (hl : l < Nat.clog 2 n) :
    taperedWidth n (l + 1) + 1 = taperedWidth n l := by
  unfold taperedWidth
  omega

/-- At levels `l ≥ ⌈log₂ n⌉`, the tapered excess width vanishes (`main.tex:191`). -/
theorem taperedWidth_at_leaf {n l : ℕ} (hl : Nat.clog 2 n ≤ l) :
    taperedWidth n l = 0 := by
  unfold taperedWidth
  omega

/-- Sum of tapered counter widths along a root-to-leaf path of length `L`:
`2 * ∑_{l=0}^{L-1} (L - l) = L * (L + 1)`, confirming average counter width
`(L + 1) / 2 ≈ log₂(n) / 2` along the key path (§3.7.1, `main.tex:306`). -/
theorem sum_taperedWidth_path (L : ℕ) :
    2 * ∑ l ∈ Finset.range L, (L - l) = L * (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hshift :
        ∑ l ∈ Finset.range L, (L + 1 - l) = (∑ l ∈ Finset.range L, (L - l)) + L := by
      have hcongr : ∀ l ∈ Finset.range L, L + 1 - l = (L - l) + 1 := by
        intro l hl
        rw [Finset.mem_range] at hl
        omega
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
      simp
    rw [hshift]
    have hlast : L + 1 - L = 1 := by omega
    rw [hlast]
    linarith

private theorem sum_two_pow_range (L : ℕ) :
    (∑ l ∈ Finset.range L, 2 ^ l) + 1 = 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ']
    omega

/-- Exact bit budget of a complete tapered binary tree of depth `L`:
`∑_{l=0}^{L-1} 2 ^ l * (L - l) + L + 2 = 2 ^ (L + 1)`, so total tapered storage is
`< 2 ^ (L + 1)` bits (bounded average `< 2` bits per node, versus `Θ(L · 2 ^ L)` untapered). -/
theorem sum_taperedWidth_full_tree (L : ℕ) :
    (∑ l ∈ Finset.range L, 2 ^ l * (L - l)) + L + 2 = 2 ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hshift :
        ∑ l ∈ Finset.range L, 2 ^ l * (L + 1 - l) =
          (∑ l ∈ Finset.range L, 2 ^ l * (L - l)) + ∑ l ∈ Finset.range L, 2 ^ l := by
      have hcongr : ∀ l ∈ Finset.range L, 2 ^ l * (L + 1 - l) = 2 ^ l * (L - l) + 2 ^ l := by
        intro l hl
        rw [Finset.mem_range] at hl
        have hsub : L + 1 - l = (L - l) + 1 := by omega
        rw [hsub, Nat.mul_add, mul_one]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
    rw [hshift]
    have hlast : L + 1 - L = 1 := by omega
    rw [hlast, mul_one]
    have hpowSum := sum_two_pow_range L
    have hpow1 : 2 ^ (L + 1) = 2 * 2 ^ L := Nat.pow_succ'
    have hpow2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := Nat.pow_succ'
    omega

/-- Total bit budget of a depth-`L` complete tapered binary tree is strictly below `2 ^ (L + 1)`. -/
theorem sum_taperedWidth_full_tree_lt (L : ℕ) :
    ∑ l ∈ Finset.range L, 2 ^ l * (L - l) < 2 ^ (L + 1) := by
  have h := sum_taperedWidth_full_tree L
  omega

/-- At trie depth `L = ⌈log₂ n⌉` (`n ≠ 0`), the complete tapered binary tree uses strictly
fewer than `4 * n` total bits (using `Nat.pow_clog_le_mul` from `CslibFrontier`). -/
theorem sum_taperedWidth_at_clog_lt_four_mul {n : ℕ} (hn : n ≠ 0) :
    ∑ l ∈ Finset.range (Nat.clog 2 n), 2 ^ l * (Nat.clog 2 n - l) < 4 * n := by
  have h1 := sum_taperedWidth_full_tree_lt (Nat.clog 2 n)
  have h2 : 2 ^ Nat.clog 2 n ≤ 2 * n := Nat.pow_clog_le_mul (by decide : 1 < 2) hn
  rw [Nat.pow_succ'] at h1
  omega

/-! ### Sparse Histogram Space Bounds and Sublinear Growth (§3.7.2 & §4.5) -/

/-- At most `2 ^ l` nodes can exist at level `l` of any binary histogram trie. -/
theorem activeAtLevel_le_two_pow (t : FractalTrie) (l : ℕ) :
    t.activeAtLevel l ≤ 2 ^ l := by
  induction t generalizing l with
  | empty => simp
  | node c left right ihl ihr =>
    cases l with
    | zero => simp
    | succ l' =>
      simp only [FractalTrie.activeAtLevel_node_succ, Nat.pow_succ']
      have h1 := ihl l'
      have h2 := ihr l'
      omega

private theorem activeAtLevel_insertPath_singleton (path : List Bool) (w l : ℕ) :
    (FractalTrie.insertPath path w .empty).activeAtLevel l ≤ 1 := by
  induction path generalizing l with
  | nil =>
    cases l <;> simp
  | cons b rest ih =>
    cases b <;> cases l <;> simp [ih]

/-- At most `n = keys.length` nodes are active at any level `l` of `FractalTrie.build p d keys`. -/
theorem activeAtLevel_build_le_length (p d l : ℕ) (keys : List ℕ) :
    (FractalTrie.build p d keys).activeAtLevel l ≤ keys.length := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    rw [FractalTrie.build_cons, FractalTrie.insertPath_eq_merge_singleton]
    have hmerge := FractalTrie.activeAtLevel_merge_le (FractalTrie.build p d ks)
      (FractalTrie.insertPath (keyPathMSB p d k) 1 .empty) l
    have hsing := activeAtLevel_insertPath_singleton (keyPathMSB p d k) 1 l
    simp only [List.length_cons]
    omega

/-- At every level `l`, the number of allocated histogram nodes is bounded by `min n (2 ^ l)`. -/
theorem activeAtLevel_build_le_min (p d l : ℕ) (keys : List ℕ) :
    (FractalTrie.build p d keys).activeAtLevel l ≤ min keys.length (2 ^ l) :=
  le_min (activeAtLevel_build_le_length p d l keys) (activeAtLevel_le_two_pow _ l)

/-- Piecewise sparse histogram storage bound from §3.7.2 (`main.tex:310-318`):
`n * w_c` if `n ≤ 2 ^ p`, and `2 ^ p * w_c` if `n > 2 ^ p`. -/
def histogramStorageBound (n p w_c : ℕ) : ℕ :=
  if n ≤ 2 ^ p then n * w_c else 2 ^ p * w_c

/-- Equivalence between the piecewise formula (`main.tex:310-318`) and `min n (2 ^ p) * w_c`. -/
theorem histogramStorageBound_eq_min (n p w_c : ℕ) :
    histogramStorageBound n p w_c = min n (2 ^ p) * w_c := by
  unfold histogramStorageBound
  by_cases h : n ≤ 2 ^ p
  · simp [h]
  · have hge : 2 ^ p ≤ n := by omega
    simp [h, hge]

/-- Exact verification of the §3.7.2 sparse histogram storage bound (`main.tex:310-318`):
storing a `w_c`-bit counter at every occupied leaf uses at most `histogramStorageBound n p w_c`. -/
theorem leafStorageBits_le_bound (p w_c : ℕ) (keys : List ℕ) :
    (FractalTrie.build p p keys).activeAtLevel p * w_c ≤
      histogramStorageBound keys.length p w_c := by
  rw [histogramStorageBound_eq_min]
  exact Nat.mul_le_mul_right w_c (activeAtLevel_build_le_min p p p keys)

private theorem nodeCount_le_two_pow_of_height {t : FractalTrie} {h : ℕ} (hh : t.height ≤ h) :
    t.nodeCount + 1 ≤ 2 ^ h := by
  induction t generalizing h with
  | empty =>
    have := Nat.two_pow_pos h
    simp only [FractalTrie.nodeCount_empty, zero_add]
    omega
  | node c l r ihl ihr =>
    cases h with
    | zero =>
      simp at hh
    | succ h' =>
      simp only [FractalTrie.height_node] at hh
      have hl := ihl (h := h') (by omega)
      have hr := ihr (h := h') (by omega)
      simp only [FractalTrie.nodeCount_node, Nat.pow_succ']
      omega

/-- Total allocated nodes in a depth-`d` histogram trie is strictly below `2 ^ (d + 1)`,
independent of the batch size `n` (§3.7.2, `main.tex:315`). -/
theorem nodeCount_build_lt_two_pow (p d : ℕ) (keys : List ℕ) :
    (FractalTrie.build p d keys).nodeCount < 2 ^ (d + 1) := by
  have h := nodeCount_le_two_pow_of_height (FractalTrie.height_build_le p d keys)
  omega

private theorem nodeCount_merge_le (t₁ t₂ : FractalTrie) :
    (FractalTrie.merge t₁ t₂).nodeCount ≤ t₁.nodeCount + t₂.nodeCount := by
  induction t₁ generalizing t₂ with
  | empty => simp
  | node c₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | empty => simp
    | node c₂ l₂ r₂ =>
      simp only [FractalTrie.merge_node, FractalTrie.nodeCount_node]
      have h1 := ihl l₂
      have h2 := ihr r₂
      omega

private theorem nodeCount_insertPath_singleton (path : List Bool) (w : ℕ) :
    (FractalTrie.insertPath path w .empty).nodeCount = path.length + 1 := by
  induction path with
  | nil => simp
  | cons b rest ih =>
    cases b <;> simp [ih] <;> omega

/-- Total allocated nodes in a depth-`d` sparse histogram trie is also bounded by `(d + 1) * n`. -/
theorem nodeCount_build_le_depth_mul (p d : ℕ) (keys : List ℕ) :
    (FractalTrie.build p d keys).nodeCount ≤ (d + 1) * keys.length := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    rw [FractalTrie.build_cons, FractalTrie.insertPath_eq_merge_singleton]
    have hmerge := nodeCount_merge_le (FractalTrie.build p d ks)
      (FractalTrie.insertPath (keyPathMSB p d k) 1 .empty)
    have hsing := nodeCount_insertPath_singleton (keyPathMSB p d k) 1
    rw [length_keyPathMSB] at hsing
    simp only [List.length_cons, Nat.mul_add, mul_one]
    omega

/-- Sublinear asymptotic histogram memory growth (`main.tex:117, 147, 520, 534`):
for every fixed key precision `p`, the large-`n` histogram footprint `2 ^ p * log₂(n)` is
`o(n)` as `n → ∞`. -/
theorem histogramMemory_logb_isLittleO (p : ℕ) :
    (fun n : ℕ => (2 ^ p : ℝ) * Real.logb 2 (n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hlog : (fun n : ℕ => Real.logb 2 (n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
    (Real.isLittleO_logb_id_atTop (b := 2)).comp_tendsto tendsto_natCast_atTop_atTop
  exact hlog.const_mul_left (2 ^ p : ℝ)

/-- Discrete ceiling-logarithm sublinear growth (`main.tex:520`):
for every fixed key precision `p`, `2 ^ p * ⌈log₂ n⌉` is `o(n)` as `n → ∞`. -/
theorem histogramMemory_clog_isLittleO (p : ℕ) :
    (fun n : ℕ => (2 ^ p : ℝ) * (Nat.clog 2 n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hbase : (fun n : ℕ => (Nat.clog 2 n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    have hlog : (fun n : ℕ => Real.logb 2 (n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
      (Real.isLittleO_logb_id_atTop (b := 2)).comp_tendsto tendsto_natCast_atTop_atTop
    have hconst : (fun _n : ℕ => (1 : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (1 / c))] with n hn
      have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hceil : 1 / c < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil (1 / c)) (by exact_mod_cast hn)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (le_of_lt hpos)]
      have hmul : 1 < c * (n : ℝ) := by
        have := (div_lt_iff₀ hc).mp hceil
        linarith
      linarith
    have hsum : (fun n : ℕ => Real.logb 2 (n : ℝ) + 1) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
      hlog.add hconst
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hsum
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hclog_pos : 1 ≤ Nat.clog 2 n := by
      have h1 : 1 < n := by omega
      have hne : Nat.clog 2 n ≠ 0 := by
        intro h0
        have hle := Nat.le_pow_clog (by decide : 1 < 2) n
        rw [h0, pow_zero] at hle
        omega
      omega
    have hlt_pow : 2 ^ (Nat.clog 2 n - 1) < n := by
      have hlt_clog : Nat.clog 2 n - 1 < Nat.clog 2 n := by omega
      exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt_clog
    have hlog_ge : (Nat.clog 2 n - 1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hcast : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) ≤ (n : ℝ) := by exact_mod_cast hlt_pow.le
      have hlog_mono : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 n - 1)) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hcast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_mono
      simpa [Nat.cast_sub hclog_pos] using hlog_mono
    have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith), one_mul]
    linarith
  exact hbase.const_mul_left (2 ^ p : ℝ)

/-! ### Register-Packing Complexity Identity (§3.7.1 & Table 1, `main.tex:306, 329`) -/

/-- Exact register-packing algebraic identity from §3.7.1 (`main.tex:306`):
with `n_L = W / w_c` counters packed per `W`-bit register, `p / n_L = p * w_c / W`. -/
theorem packedRegisterRatio_eq {p W w_c : ℝ} (hW : W ≠ 0) (hw : w_c ≠ 0) :
    p / (W / w_c) = p * w_c / W := by
  field_simp

/-- Parallel update complexity expression $2 \min(\lceil p / n_L \rceil, 2 \lceil \log_2 n \rceil)$
for precision `p`, register packing factor `n_L`, and batch size `n` (§3.7.1, `main.tex:306`). -/
noncomputable def parallelComplexity (p n_L : ℝ) (n : ℕ) : ℕ :=
  2 * min (Nat.ceil (p / n_L)) (2 * Nat.clog 2 n)

/-- Exact equality between the two parallel complexity expressions in §3.7.1 (`main.tex:306`):
with `n_L = W / w_c`, `parallelComplexity p (W / w_c) n = 2 * min ⌈p * w_c / W⌉ (2 * ⌈log₂ n⌉)`. -/
theorem parallelComplexity_eq {p W w_c : ℝ} (hW : W ≠ 0) (hw : w_c ≠ 0) (n : ℕ) :
    parallelComplexity p (W / w_c) n =
      2 * min (Nat.ceil (p * w_c / W)) (2 * Nat.clog 2 n) := by
  unfold parallelComplexity
  rw [packedRegisterRatio_eq hW hw]

/-- Fractal RMW path depth is bounded by the Table 1 complexity term `2 * min p (2 * ⌈log₂ n⌉)`
(`main.tex:329`). -/
theorem pathDepth_le_table1_bound (p n : ℕ) :
    pathDepth p n ≤ 2 * min p (2 * Nat.clog 2 n) := by
  rw [pathDepth_eq]
  omega

/-! ### Unit Throughput, Bandwidth Efficiency, and Memory Scaling (§4.3–§4.5) -/

/-- Unit throughput $T_{\mathrm{unit}} = \frac{n}{t \times n_c}$ in keys per second per core
(§4.4, `main.tex:493`). -/
noncomputable def unitThroughput (n : ℕ) (t : ℝ) (n_c : ℕ) : ℝ :=
  (n : ℝ) / (t * (n_c : ℝ))

/-- Ideal single-pass read+write throughput $T_{\mathrm{actual}} = \frac{2 n (p / 8)}{t}$
in bytes per second for sorting `n` keys of `p` bits in time `t` (§4.5.1, `main.tex:528`). -/
noncomputable def actualThroughput (n p : ℕ) (t : ℝ) : ℝ :=
  2 * (n : ℝ) * ((p : ℝ) / 8) / t

/-- Bandwidth efficiency $b_{\mathrm{eff}} = T_{\mathrm{actual}} / B_{\mathrm{DRAM}}$
(Equation `\label{eq:beff}`, §4.5.1, `main.tex:525`). -/
noncomputable def bandwidthEfficiency (T_actual B_DRAM : ℝ) : ℝ :=
  T_actual / B_DRAM

/-- Dimensionless time-cancellation identity for Equation `\label{eq:beff}` (`main.tex:525-528`):
when total DRAM traffic is `M_DRAM` bytes over elapsed time `t > 0` (`B_DRAM = M_DRAM / t`),
the elapsed time cancels out of `b_eff`. -/
theorem bandwidthEfficiency_time_invariant (n p : ℕ) {t M_DRAM : ℝ} (ht : t ≠ 0) :
    bandwidthEfficiency (actualThroughput n p t) (M_DRAM / t) =
      (2 * (n : ℝ) * ((p : ℝ) / 8)) / M_DRAM := by
  unfold bandwidthEfficiency actualThroughput
  field_simp

/-- Any sorting algorithm that transfers at least the input+output dataset across DRAM
(`B_DRAM ≥ T_actual > 0`) satisfies `b_eff ≤ 1` (§4.5.1, `main.tex:528`). -/
theorem bandwidthEfficiency_le_one {T_actual B_DRAM : ℝ}
    (hB : 0 < B_DRAM) (hle : T_actual ≤ B_DRAM) :
    bandwidthEfficiency T_actual B_DRAM ≤ 1 := by
  unfold bandwidthEfficiency
  exact (div_le_one hB).mpr hle

/-- Any `k`-pass algorithm (`k ≥ 1`) transferring at least `k * T_actual` DRAM bandwidth
has bandwidth efficiency at most `1 / k` (§4.5.1, `main.tex:528`). -/
theorem bandwidthEfficiency_multipass_le {T_actual B_DRAM : ℝ} {k : ℕ}
    (hT : 0 < T_actual) (hk : 1 ≤ k) (hpass : (k : ℝ) * T_actual ≤ B_DRAM) :
    bandwidthEfficiency T_actual B_DRAM ≤ 1 / (k : ℝ) := by
  unfold bandwidthEfficiency
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hB : 0 < B_DRAM := lt_of_lt_of_le (mul_pos hkpos hT) hpass
  rw [div_le_div_iff₀ hB hkpos, one_mul]
  linarith

/-- Increasing total DRAM traffic strictly lowers bandwidth efficiency (§4.5.1, `main.tex:528`). -/
theorem bandwidthEfficiency_strictAnti_traffic {T_actual B₁ B₂ : ℝ}
    (hT : 0 < T_actual) (hB₁ : 0 < B₁) (hlt : B₁ < B₂) :
    bandwidthEfficiency T_actual B₂ < bandwidthEfficiency T_actual B₁ := by
  unfold bandwidthEfficiency
  have hB₂ : 0 < B₂ := lt_trans hB₁ hlt
  rw [div_lt_div_iff₀ hB₂ hB₁]
  nlinarith

/-- Working-memory savings identity (§4.3 & §4.5, `main.tex:439, 520`):
`9n` bytes vs. `12n` bytes gives an exact `25%` (`1 / 4`) reduction, matching the reported
`4,608 MiB` vs. `6,144 MiB` at `n = 2 ^ 29` and `9,216 MiB` at `n = 2 ^ 30`. -/
theorem workingMemory_reduction_quarter {n : ℝ} (hn : n ≠ 0) :
    ((12 * n - 9 * n) / (12 * n) = 1 / 4) ∧
      (9 * (2 : ℕ) ^ 29 = 4608 * 2 ^ 20 ∧
       12 * (2 : ℕ) ^ 29 = 6144 * 2 ^ 20 ∧
       9 * (2 : ℕ) ^ 30 = 9216 * 2 ^ 20) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  field_simp
  ring

end Papers.arxiv_2605_10390
