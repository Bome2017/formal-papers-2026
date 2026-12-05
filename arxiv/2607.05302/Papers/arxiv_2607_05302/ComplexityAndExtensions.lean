module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Clausecker, Florian Schintke,
   "Parallel $\mathcal O(\sqrt n)$ Overhead LSD Radix Sort", arXiv:2607.05302,
   https://arxiv.org/abs/2607.05302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2607_05302.Finalize
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Analysis and Extensions of Radsort

This module formalizes Section 3 (Complexity Analysis) and Section 4 (Implementation Notes and
Optimisations) of Clausecker and Schintke (`arXiv:2607.05302`):

1. **Section 3 (Complexity Analysis, `main.tex:679-708`)**:
   - Operation-count models for `setup` ($\mathcal{O}(n/b + b) \subset \mathcal{O}(n)$),
     `sortPhase` ($\mathcal{O}(n)$), `fixupPhase` ($\mathcal{O}(n/b)$), `finalize`
     ($\mathcal{O}(b(n/b + \sigma)) \subset \mathcal{O}(n)$, linked to the executed block-copy
     bound `finalize_blockCopies_le`), and full `radSort` ($\mathcal{O}(n_t n)$).
   - Space overhead $\mathcal{O}(b + n/b)$, the AM-GM optimality bound
     $2\sqrt{y} \le x + y / x$, and the $\mathcal{O}(\sqrt{n})$ extra-space theorem for any
     $b \in \Theta(\sqrt{n})$ (instantiated concretely by `b n = max 1 (Nat.sqrt n)`).
2. **Section 4.1 (Algorithm 8, `truncate`, `main.tex:779-793`)**:
   - In-place truncation at logical block `i`, element `j`, preserving the exact logical prefix
     and (for strict partial truncation `j + 1 < b`) preserving `PartialTableValidAt`.
3. **Section 4.2 (Faster End-of-Block Checking, `main.tex:795-867`, Equations (5)–(7))**:
   - Alignment predicate `isAlignedAddr r q p₀` (Equation (5)), exact equivalence with bitwise
     masking `p₀ &&& ((2^q - 1) <<< r) = 0`, modular-inverse offset `alignOffset` (Equation (6))
     and its periodicity characterization, the head/tail shunting bound `o + (n - o) % b ≤ 2b - 2`
     (footnote 4), and the aligned partition identity (Equation (7)).
   - Public counterexample `alignment_pow_mul_counterexample` to the literal alignment requirement
     $2^{qr}$ on `main.tex:843`, together with the repaired sufficient condition $2^{q+r} \mid T$.
4. **Section 4.3 (Parallel Operation, `main.tex:869-894`)**:
   - Multi-thread scratch block count $n_\pi = \lfloor n / b \rfloor + 2\sigma p$, multi-thread
     unallocated-block availability, exact equivalence between parallel chunk bucket sorting plus
     fixup interleaving and `stableBucketSort`, and exact equivalence between MSD-first bucket
     splitting followed by sequential LSD sorting and `lsdRadixSort`.

## Main definitions

* `setupOps`, `sortPhaseOps`, `fixupPhaseOps`, `finalizeOps`, `radSortOps`, `extraSpace`
* `truncate` (Algorithm 8)
* `isAlignedAddr`, `alignOffset` (Equations (5)–(6))
* `numBlocksParallel`, `parallelBucketSort`, `msdThenLsdSort`

## Main results

* `setupOps_isBigO_linear`, `sortPhaseOps_isBigO_linear`, `fixupPhaseOps_isBigO_div`,
  `finalize_actual_cost_le`, `finalizeOps_isBigO_linear`, `radSortOps_isBigO`
* `extraSpace_isBigO_sum`, `space_overhead_amgm`, `extraSpace_isBigO_sqrt_of_isTheta`,
  `extraSpace_natSqrt_isBigO`
* `truncate_logicalElements`, `truncate_partialTableValid_of_lt`
* `isAlignedAddr_iff_bitmask_zero`, `alignOffset_aligned`, `aligned_iff_mod_eq_alignOffset`,
  `alignment_pow_mul_counterexample`, `alignment_pow_add_sufficient`, `shunted_elements_le`
* `parallel_unallocated_ge`, `parallelBucketSort_eq_stableBucketSort`,
  `msdThenLsdSort_eq_lsdRadixSort`
-/

namespace Papers.arxiv_2607_05302

open Filter Asymptotics

public section

/-! ### Section 3: Runtime and Space Complexity Analysis -/

section Complexity

/-- Elementary work of Algorithm 4 (`setup`, `main.tex:684-686`): initializing `π` of size
`n_π`, `P` of size `σ`, and copying at most `b` tail elements. -/
def setupOps (n σ b : ℕ) : ℕ :=
  numBlocks n σ b + σ + b

/-- Elementary work of Algorithm 5 (`sortPhase`, `main.tex:687-689`): scanning `n` array elements
across at most `n_π` blocks plus initializing `σ` bucket pointers. -/
def sortPhaseOps (n σ b : ℕ) : ℕ :=
  n + numBlocks n σ b + σ

/-- Elementary work of Algorithm 6 (`fixupPhase`, `main.tex:690-691`): rewriting `π'` across at
most `n_π` entries plus processing `σ` buckets. -/
def fixupPhaseOps (n σ b : ℕ) : ℕ :=
  numBlocks n σ b + σ

/-- Elementary work of Algorithm 7 (`finalize`, `main.tex:692-695`): traversing `π` (`n_π`
entries) plus at most `2 * ⌊n / b⌋ + σ` block copies of `b` elements each. -/
def finalizeOps (n σ b : ℕ) : ℕ :=
  numBlocks n σ b + b * (2 * (n / b) + σ)

/-- Elementary work of Algorithm 2 (`radSort`, `main.tex:696-699`): `setup`, `n_t` rounds of
`sortPhase + fixupPhase`, and `finalize`. -/
def radSortOps (n nt σ b : ℕ) : ℕ :=
  setupOps n σ b + nt * (sortPhaseOps n σ b + fixupPhaseOps n σ b) + finalizeOps n σ b

/-- Extra storage in element/word units (`main.tex:702-706`): `2σb` entries for `T`, `4 n_π`
entries for `U`, `π`, `π'`, `π⁻¹`, and `4σ` entries for `B`, `C`, `P`, `S`. -/
def extraSpace (n σ b : ℕ) : ℕ :=
  2 * σ * b + 4 * numBlocks n σ b + 4 * σ

/-- The actual work of executing Algorithm 7 (`finalize`) on any valid `RadsortState` is bounded
by `finalizeOps n σ b` (`main.tex:692-695`). -/
theorem finalize_actual_cost_le {α : Type*} {n σ b : ℕ} (hσ : 0 < σ) (hb : 0 < b)
    {st : RadsortState α n σ b} {expected : List α} (hinv : DataInvariant st expected) :
    numBlocks n σ b + b * (finalize hσ st).blockCopies ≤ finalizeOps n σ b := by
  unfold finalizeOps
  have hcop := (finalize_blockCopies_le hσ hb hinv).2
  exact Nat.add_le_add_left (Nat.mul_le_mul_left b hcop) _

/-- `n_π = ⌊n / b⌋ + 2σ = O(n / b)` whenever `1 ≤ b(n) ≤ n` eventually (`main.tex:685`). -/
theorem numBlocks_isBigO_div (σ : ℕ) {b : ℕ → ℕ}
    (hb : ∀ᶠ n in atTop, 1 ≤ b n ∧ b n ≤ n) :
    (fun n => (numBlocks n σ (b n) : ℝ)) =O[atTop] (fun n => ((n / b n : ℕ) : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨(1 + 2 * σ : ℝ), ?_⟩
  filter_upwards [hb] with n ⟨hb1, hbn⟩
  have hdiv1 : 1 ≤ n / b n := (Nat.le_div_iff_mul_le hb1).mpr (by simpa using hbn)
  have hdiv1_r : (1 : ℝ) ≤ ((n / b n : ℕ) : ℝ) := by exact_mod_cast hdiv1
  have hdiv0 : (0 : ℝ) ≤ ((n / b n : ℕ) : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hdiv0]
  rw [numBlocks_eq_div_add]
  push_cast
  nlinarith

/-- `setupOps` is `O(b + n / b)` whenever `1 ≤ b(n)` eventually (`main.tex:684-686`). -/
theorem setupOps_isBigO_sum (σ : ℕ) {b : ℕ → ℕ} (hb : ∀ᶠ n in atTop, 1 ≤ b n) :
    (fun n => (setupOps n σ (b n) : ℝ)) =O[atTop]
      (fun n => (b n : ℝ) + (n : ℝ) / (b n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨(1 + 3 * σ : ℝ), ?_⟩
  filter_upwards [hb] with n hb1
  have hb_pos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hb1
  have hb_ge1 : (1 : ℝ) ≤ (b n : ℝ) := by exact_mod_cast hb1
  have hdiv_le : ((n / b n : ℕ) : ℝ) ≤ (n : ℝ) / (b n : ℝ) := by
    rw [le_div_iff₀ hb_pos]
    exact_mod_cast Nat.div_mul_le_self n (b n)
  have hrhs_nn : (0 : ℝ) ≤ (b n : ℝ) + (n : ℝ) / (b n : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hrhs_nn]
  unfold setupOps
  rw [numBlocks_eq_div_add]
  push_cast
  nlinarith

/-- `setupOps` is `O(n)` whenever `1 ≤ b(n)` eventually and `b = O(n)` (`main.tex:686`). -/
theorem setupOps_isBigO_linear (σ : ℕ) {b : ℕ → ℕ}
    (hb : ∀ᶠ n in atTop, 1 ≤ b n)
    (hbO : (fun n => (b n : ℝ)) =O[atTop] (fun n => (n : ℝ))) :
    (fun n => (setupOps n σ (b n) : ℝ)) =O[atTop] (fun n => (n : ℝ)) := by
  rw [isBigO_iff] at hbO ⊢
  rcases hbO with ⟨C, hC⟩
  refine ⟨max C 0 + 1 + 3 * σ, ?_⟩
  filter_upwards [hb, hC, eventually_ge_atTop 1] with n hb1 hCn hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hbn_le : (b n : ℝ) ≤ max C 0 * (n : ℝ) := by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hCn
    exact hCn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  have hdiv_le : ((n / b n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n (b n)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  unfold setupOps
  rw [numBlocks_eq_div_add]
  push_cast
  nlinarith

/-- `sortPhaseOps` is `O(n)` whenever `1 ≤ b(n)` eventually (`main.tex:687-689`). -/
theorem sortPhaseOps_isBigO_linear (σ : ℕ) {b : ℕ → ℕ} (hb : ∀ᶠ n in atTop, 1 ≤ b n) :
    (fun n => (sortPhaseOps n σ (b n) : ℝ)) =O[atTop] (fun n => (n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨(2 + 3 * σ : ℝ), ?_⟩
  filter_upwards [hb, eventually_ge_atTop 1] with n _ hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hdiv_le : ((n / b n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n (b n)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  unfold sortPhaseOps
  rw [numBlocks_eq_div_add]
  push_cast
  nlinarith

/-- `fixupPhaseOps` is `O(n / b)` whenever `1 ≤ b(n) ≤ n` eventually (`main.tex:690-691`). -/
theorem fixupPhaseOps_isBigO_div (σ : ℕ) {b : ℕ → ℕ}
    (hb : ∀ᶠ n in atTop, 1 ≤ b n ∧ b n ≤ n) :
    (fun n => (fixupPhaseOps n σ (b n) : ℝ)) =O[atTop] (fun n => ((n / b n : ℕ) : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨(1 + 3 * σ : ℝ), ?_⟩
  filter_upwards [hb] with n ⟨hb1, hbn⟩
  have hdiv1 : 1 ≤ n / b n := (Nat.le_div_iff_mul_le hb1).mpr (by simpa using hbn)
  have hdiv1_r : (1 : ℝ) ≤ ((n / b n : ℕ) : ℝ) := by exact_mod_cast hdiv1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  unfold fixupPhaseOps
  rw [numBlocks_eq_div_add]
  push_cast
  nlinarith

/-- `finalizeOps` is `O(b(n/b + σ))` whenever `1 ≤ b(n)` eventually (`main.tex:692-695`). -/
theorem finalizeOps_isBigO_blocks (σ : ℕ) (hσ : 0 < σ) {b : ℕ → ℕ}
    (hb : ∀ᶠ n in atTop, 1 ≤ b n) :
    (fun n => (finalizeOps n σ (b n) : ℝ)) =O[atTop]
      (fun n => (b n : ℝ) * (((n / b n : ℕ) : ℝ) + (σ : ℝ))) := by
  rw [isBigO_iff]
  refine ⟨(3 : ℝ), ?_⟩
  filter_upwards [hb] with n hb1
  have hb_ge1 : (1 : ℝ) ≤ (b n : ℝ) := by exact_mod_cast hb1
  have hσ_ge1 : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
  have hdiv_nn : (0 : ℝ) ≤ ((n / b n : ℕ) : ℝ) := by positivity
  have hrhs_nn : (0 : ℝ) ≤ (b n : ℝ) * (((n / b n : ℕ) : ℝ) + (σ : ℝ)) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hrhs_nn]
  unfold finalizeOps
  rw [numBlocks_eq_div_add]
  push_cast
  nlinarith

/-- `finalizeOps` is `O(n)` whenever `1 ≤ b(n)` eventually and `b = O(n)` (`main.tex:695`). -/
theorem finalizeOps_isBigO_linear (σ : ℕ) {b : ℕ → ℕ}
    (hb : ∀ᶠ n in atTop, 1 ≤ b n)
    (hbO : (fun n => (b n : ℝ)) =O[atTop] (fun n => (n : ℝ))) :
    (fun n => (finalizeOps n σ (b n) : ℝ)) =O[atTop] (fun n => (n : ℝ)) := by
  rw [isBigO_iff] at hbO ⊢
  rcases hbO with ⟨C, hC⟩
  refine ⟨3 + 2 * σ + σ * max C 0, ?_⟩
  filter_upwards [hb, hC, eventually_ge_atTop 1] with n _ hCn hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hbn_le : (b n : ℝ) ≤ max C 0 * (n : ℝ) := by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hCn
    exact hCn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  have hdiv_le : ((n / b n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n (b n)
  have hmul_div : ((b n * (n / b n) : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.mul_div_le n (b n)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  unfold finalizeOps
  rw [numBlocks_eq_div_add]
  push_cast at hmul_div ⊢
  nlinarith

/-- Total runtime of Algorithm 2 (`radSort`) is `O(n_t · n)` for any positive key-position
schedule `nt` and block-size schedule `b = O(n)` (`main.tex:696-699`). -/
theorem radSortOps_isBigO (σ : ℕ) {nt b : ℕ → ℕ}
    (hnt : ∀ᶠ n in atTop, 1 ≤ nt n)
    (hb : ∀ᶠ n in atTop, 1 ≤ b n)
    (hbO : (fun n => (b n : ℝ)) =O[atTop] (fun n => (n : ℝ))) :
    (fun n => (radSortOps n (nt n) σ (b n) : ℝ)) =O[atTop]
      (fun n => ((nt n * n : ℕ) : ℝ)) := by
  rw [isBigO_iff] at hbO ⊢
  rcases hbO with ⟨C, hC⟩
  refine ⟨7 + 11 * σ + (1 + σ) * max C 0, ?_⟩
  filter_upwards [hnt, hb, hC, eventually_ge_atTop 1] with n hnt1 _ hCn hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnt_ge1 : (1 : ℝ) ≤ (nt n : ℝ) := by exact_mod_cast hnt1
  have hbn_le : (b n : ℝ) ≤ max C 0 * (n : ℝ) := by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hCn
    exact hCn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  have hdiv_le : ((n / b n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n (b n)
  have hmul_div : ((b n * (n / b n) : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.mul_div_le n (b n)
  have hnt_n : (n : ℝ) ≤ (nt n : ℝ) * (n : ℝ) := by nlinarith
  have hnt_div : (nt n : ℝ) * ((n / b n : ℕ) : ℝ) ≤ (nt n : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hdiv_le (by positivity)
  have hnt_σ : (nt n : ℝ) * (σ : ℝ) ≤ (σ : ℝ) * ((nt n : ℝ) * (n : ℝ)) := by
    calc
      (nt n : ℝ) * (σ : ℝ) = (σ : ℝ) * ((nt n : ℝ) * 1) := by ring
      _ ≤ (σ : ℝ) * ((nt n : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn_ge1 (by positivity)) (by positivity)
  have hσ_n : (σ : ℝ) ≤ (σ : ℝ) * ((nt n : ℝ) * (n : ℝ)) := by
    calc
      (σ : ℝ) = (σ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (σ : ℝ) * ((nt n : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hbn_nt : (b n : ℝ) ≤ max C 0 * ((nt n : ℝ) * (n : ℝ)) := by
    calc
      (b n : ℝ) ≤ max C 0 * (n : ℝ) := hbn_le
      _ ≤ max C 0 * ((nt n : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_left hnt_n (le_max_right C 0)
  have hbn_σ : (b n : ℝ) * (σ : ℝ) ≤ (σ : ℝ) * max C 0 * ((nt n : ℝ) * (n : ℝ)) := by
    calc
      (b n : ℝ) * (σ : ℝ) ≤ (max C 0 * ((nt n : ℝ) * (n : ℝ))) * (σ : ℝ) :=
        mul_le_mul_of_nonneg_right hbn_nt (by positivity)
      _ = (σ : ℝ) * max C 0 * ((nt n : ℝ) * (n : ℝ)) := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  unfold radSortOps setupOps sortPhaseOps fixupPhaseOps finalizeOps
  rw [numBlocks_eq_div_add]
  push_cast at hmul_div ⊢
  linarith

/-- Extra space of Radsort is `O(b + n / b)` whenever `1 ≤ b(n)` eventually
(`main.tex:702-706`). -/
theorem extraSpace_isBigO_sum (σ : ℕ) {b : ℕ → ℕ} (hb : ∀ᶠ n in atTop, 1 ≤ b n) :
    (fun n => (extraSpace n σ (b n) : ℝ)) =O[atTop]
      (fun n => (b n : ℝ) + (n : ℝ) / (b n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨(4 + 14 * σ : ℝ), ?_⟩
  filter_upwards [hb] with n hb1
  have hb_pos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hb1
  have hb_ge1 : (1 : ℝ) ≤ (b n : ℝ) := by exact_mod_cast hb1
  have hdiv_le : ((n / b n : ℕ) : ℝ) ≤ (n : ℝ) / (b n : ℝ) := by
    rw [le_div_iff₀ hb_pos]
    exact_mod_cast Nat.div_mul_le_self n (b n)
  have hrhs_nn : (0 : ℝ) ≤ (b n : ℝ) + (n : ℝ) / (b n : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hrhs_nn]
  unfold extraSpace
  rw [numBlocks_eq_div_add]
  push_cast
  nlinarith

/-- AM-GM optimality of the space overhead objective `x + y / x` (`main.tex:705-707`):
for `x > 0` and `y ≥ 0`, `2 √y ≤ x + y / x`, with equality at `x = √y` (`y > 0`). -/
theorem space_overhead_amgm {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    2 * Real.sqrt y ≤ x + y / x := by
  have hsq : 0 ≤ (x - Real.sqrt y) ^ 2 := sq_nonneg _
  have hmul : 0 ≤ x ^ 2 - 2 * x * Real.sqrt y + y := by
    have hysq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy
    nlinarith
  have hdiv : 2 * Real.sqrt y * x ≤ x ^ 2 + y := by linarith
  rw [le_iff_eq_or_lt]
  have hstep : 2 * Real.sqrt y ≤ (x ^ 2 + y) / x := (le_div_iff₀ hx).mpr hdiv
  have hident : (x ^ 2 + y) / x = x + y / x := by
    rw [add_div, sq, mul_div_cancel_right₀ x (ne_of_gt hx)]
  rw [hident] at hstep
  exact le_iff_eq_or_lt.mp hstep

/-- Equality case of `space_overhead_amgm`: `√y + y / √y = 2 √y` for `y > 0`. -/
theorem space_overhead_amgm_eq {y : ℝ} (hy : 0 < y) :
    Real.sqrt y + y / Real.sqrt y = 2 * Real.sqrt y := by
  have hpos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hdiv : y / Real.sqrt y = Real.sqrt y := by
    rw [div_eq_iff (ne_of_gt hpos), Real.mul_self_sqrt (le_of_lt hy)]
  linarith

/-- Choosing any block size `b ∈ Θ(√n)` yields `O(√n)` extra space (`main.tex:705-707`). -/
theorem extraSpace_isBigO_sqrt_of_isTheta (σ : ℕ) {b : ℕ → ℕ}
    (hb : (fun n => (b n : ℝ)) =Θ[atTop] (fun n => Real.sqrt n)) :
    (fun n => (extraSpace n σ (b n) : ℝ)) =O[atTop] (fun n => Real.sqrt n) := by
  obtain ⟨hupper, hlower⟩ := hb
  rw [isBigO_iff] at hupper hlower
  rcases hupper with ⟨C₂, hC₂⟩
  rcases hlower with ⟨C₁, hC₁⟩
  -- Ensure `b n ≥ 1` eventually from `Real.sqrt n ≤ C₁ * b n`.
  have hsum_bigO : (fun n => (b n : ℝ) + (n : ℝ) / (b n : ℝ)) =O[atTop]
      (fun n => Real.sqrt n) := by
    rw [isBigO_iff]
    refine ⟨max C₂ 0 + max C₁ 1, ?_⟩
    filter_upwards [hC₁, hC₂, eventually_ge_atTop 1] with n h1 h2 hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    rw [Real.norm_of_nonneg (le_of_lt hsq_pos), Real.norm_of_nonneg (by positivity)] at h1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (le_of_lt hsq_pos)] at h2
    have h1' : Real.sqrt n ≤ max C₁ 1 * (b n : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h2' : (b n : ℝ) ≤ max C₂ 0 * Real.sqrt n :=
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hsq_pos))
    have hbn_pos : (0 : ℝ) < (b n : ℝ) := by
      by_contra hle
      push Not at hle
      have h0 : (b n : ℝ) = 0 := le_antisymm hle (by positivity)
      rw [h0, mul_zero] at h1'
      linarith
    have hdiv_le : (n : ℝ) / (b n : ℝ) ≤ max C₁ 1 * Real.sqrt n := by
      rw [div_le_iff₀ hbn_pos]
      have hsq_eq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
      calc
        (n : ℝ) = Real.sqrt n * Real.sqrt n := hsq_eq.symm
        _ ≤ Real.sqrt n * (max C₁ 1 * (b n : ℝ)) :=
            mul_le_mul_of_nonneg_left h1' (le_of_lt hsq_pos)
        _ = max C₁ 1 * Real.sqrt n * (b n : ℝ) := by ring
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (le_of_lt hsq_pos)]
    linarith
  have hb_ge1 : ∀ᶠ n in atTop, 1 ≤ b n := by
    filter_upwards [hC₁, eventually_ge_atTop 1] with n h1 hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    rw [Real.norm_of_nonneg (le_of_lt hsq_pos), Real.norm_of_nonneg (by positivity)] at h1
    by_contra h0
    have hbn0 : b n = 0 := by omega
    rw [hbn0, Nat.cast_zero, mul_zero] at h1
    linarith
  exact (extraSpace_isBigO_sum σ hb_ge1).trans hsum_bigO

/-- Concrete `Θ(√n)` block-size schedule: `b n = max 1 (Nat.sqrt n)` satisfies `b =Θ √n`. -/
theorem natSqrt_isTheta_realSqrt :
    (fun n : ℕ => ((max 1 (Nat.sqrt n) : ℕ) : ℝ)) =Θ[atTop] (fun n : ℕ => Real.sqrt n) := by
  constructor
  · rw [isBigO_iff]
    refine ⟨(1 : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hsq1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    have hmax : max 1 (Nat.sqrt n) = Nat.sqrt n := max_eq_right hsq1
    rw [hmax, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      one_mul]
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    exact_mod_cast (by simpa [sq] using hsq : (Nat.sqrt n) ^ 2 ≤ n)
  · rw [isBigO_iff]
    refine ⟨(2 : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hsq1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    have hmax : max 1 (Nat.sqrt n) = Nat.sqrt n := max_eq_right hsq1
    rw [hmax, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
    rw [Real.sqrt_le_left (by positivity)]
    have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h2 : Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n := by omega
    have hle : n ≤ (2 * Nat.sqrt n) * (2 * Nat.sqrt n) :=
      le_trans (Nat.le_of_lt hlt) (Nat.mul_le_mul h2 h2)
    have hle_r : (n : ℝ) ≤ (2 * (Nat.sqrt n : ℝ)) * (2 * (Nat.sqrt n : ℝ)) := by
      exact_mod_cast hle
    linarith [sq (2 * (Nat.sqrt n : ℝ))]

/-- Concrete instantiation of the `O(√n)` extra-space theorem with `b n = max 1 (Nat.sqrt n)`. -/
theorem extraSpace_natSqrt_isBigO (σ : ℕ) :
    (fun n : ℕ => (extraSpace n σ (max 1 (Nat.sqrt n)) : ℝ)) =O[atTop]
      (fun n : ℕ => Real.sqrt n) :=
  extraSpace_isBigO_sqrt_of_isTheta σ natSqrt_isTheta_realSqrt

end Complexity

/-! ### Section 4.1: Algorithm 8 (`truncate`) -/

section Truncate

variable {α : Type*} {n σ b : ℕ}

/-- **Algorithm 8 (`truncate`, `main.tex:779-793`)**: truncate the permuted logical sequence in
place so that logical block `i`, element `j` is the final datum (`f ← i + 1` and the first
entry `P[i_P]` with `i ≤ (P[i_P]).1` is overwritten with `(i, j + 1)`). -/
def truncate (st : RadsortState α n σ b) (i j : ℕ) : RadsortState α n σ b :=
  let partialBlocks' :=
    match (List.finRange σ).find? (fun r => decide (i ≤ (st.partialBlocks r).1)) with
    | none => st.partialBlocks
    | some r₀ => Function.update st.partialBlocks r₀ (i, j + 1)
  { st with f := i + 1, partialBlocks := partialBlocks' }

/-- Auxiliary characterization of the first entry `r₀` found by `truncate` in a valid partial
table. -/
private theorem truncate_find_some {st : RadsortState α n σ b} {k : ℕ}
    (hp : PartialTableValidAt st k) {i : ℕ} (hi_lt : i < st.f) :
    ∃ (r₀ : Fin σ),
      (List.finRange σ).find? (fun r => decide (i ≤ (st.partialBlocks r).1)) = some r₀ ∧
      r₀.val < k ∧
      i ≤ (st.partialBlocks r₀).1 ∧
      (∀ (r : Fin σ), r.val < r₀.val → (st.partialBlocks r).1 < i) := by
  have hk1 := hp.active_pos
  have hk2 := hp.active_le
  have hlast_lt : k - 1 < σ := by omega
  have hlast_ge : i ≤ (st.partialBlocks ⟨k - 1, hlast_lt⟩).1 := by
    rw [hp.last_eq hlast_lt]
    omega
  cases hfind : (List.finRange σ).find? (fun r => decide (i ≤ (st.partialBlocks r).1)) with
  | none =>
      have hfalse := List.find?_eq_none.mp hfind ⟨k - 1, hlast_lt⟩ (List.mem_finRange _)
      simp [hlast_ge] at hfalse
  | some r₀ =>
      have hpred : i ≤ (st.partialBlocks r₀).1 := by
        have := List.find?_some hfind
        rwa [decide_eq_true_eq] at this
      have hlt_before : ∀ (r : Fin σ), r.val < r₀.val → (st.partialBlocks r).1 < i := by
        intro r hr
        have hpos : ∀ (m : ℕ) (hm : m < (List.finRange σ).length),
            (List.finRange σ)[m]'hm = r₀ →
            ∀ (m' : ℕ) (hm' : m' < m),
              decide (i ≤ (st.partialBlocks ((List.finRange σ)[m']'(by omega))).1) = false := by
          intro m hm hget m' hm'
          exact List.find?_eq_some_iff_getElem.mp hfind |>.2 |> fun ⟨m₀, hm₀, hget₀, hbef⟩ => by
            have hmeq : m = m₀ := by
              have h1 := congrArg Fin.val hget
              have h2 := congrArg Fin.val hget₀
              simp at h1 h2
              omega
            rw [hmeq] at hm'
            have hnb := hbef m' hm'
            simpa using hnb
        have hnot := hpos r₀.val (by simp) (by simp) r.val hr
        simp only [List.getElem_finRange, decide_eq_false_iff_not, not_le] at hnot
        exact hnot
      have hr₀_lt : r₀.val < k := by
        by_contra hge
        have hlt_last : (k - 1 : ℕ) < r₀.val := by omega
        have hcontr := hlt_before ⟨k - 1, hlast_lt⟩ hlt_last
        omega
      exact ⟨r₀, rfl, hr₀_lt, hpred, hlt_before⟩

/-- When `j + 1 < b` (the truncated final block `i` is strictly partial), Algorithm 8 preserves
the partial-block table invariant `PartialTableValidAt` (`main.tex:773-774, 413-416`). -/
theorem truncate_partialTableValid_of_lt {st : RadsortState α n σ b} {k : ℕ}
    (hp : PartialTableValidAt st k) {i j : ℕ}
    (hi_ge : σ ≤ i) (hi_lt : i < st.f) (hj_lt : j + 1 < b) :
    ∃ k', PartialTableValidAt (truncate st i j) k' := by
  obtain ⟨r₀, hfind, hr₀_lt, hr₀_ge, hlt_before⟩ := truncate_find_some hp hi_lt
  have hpart : (truncate st i j).partialBlocks =
      Function.update st.partialBlocks r₀ (i, j + 1) := by
    unfold truncate
    simp [hfind]
  have hf_eq : (truncate st i j).f = i + 1 := rfl
  refine ⟨r₀.val + 1, ?_⟩
  refine
    { active_pos := Nat.succ_pos _
      active_le := Nat.succ_le_of_lt r₀.isLt
      strictMono := ?_
      active_ge := ?_
      active_len_lt := ?_
      last_eq := ?_
      inactive_ge := ?_ }
  · intro r₁ r₂ h12 h2
    rw [hpart]
    have hr₁_ne : r₁ ≠ r₀ := fun h => by
      have := congrArg Fin.val h
      omega
    rw [Function.update_of_ne hr₁_ne]
    by_cases hr₂ : r₂ = r₀
    · subst hr₂
      rw [Function.update_self]
      exact hlt_before r₁ (by omega)
    · rw [Function.update_of_ne hr₂]
      exact hp.strictMono r₁ r₂ h12 (by omega)
  · intro r hr
    rw [hpart]
    by_cases hrr₀ : r = r₀
    · subst hrr₀
      rw [Function.update_self]
      exact hi_ge
    · rw [Function.update_of_ne hrr₀]
      exact hp.active_ge r (by omega)
  · intro r hr
    rw [hpart]
    by_cases hrr₀ : r = r₀
    · subst hrr₀
      rw [Function.update_self]
      exact hj_lt
    · rw [Function.update_of_ne hrr₀]
      exact hp.active_len_lt r (by omega)
  · intro hlt
    rw [hpart, hf_eq]
    have hfin : (⟨r₀.val + 1 - 1, hlt⟩ : Fin σ) = r₀ := Fin.ext (by simp)
    rw [hfin, Function.update_self]
    simp
  · intro r hr
    rw [hpart, hf_eq]
    have hne : r ≠ r₀ := fun h => by
      have := congrArg Fin.val h
      omega
    rw [Function.update_of_ne hne]
    by_cases hrk : r.val < k
    · have hstrict := hp.strictMono r₀ r (by omega) hrk
      omega
    · have hge := hp.inactive_ge r (Nat.le_of_not_lt hrk)
      omega

/-- Under `truncate st i j` (with `σ ≤ i < st.f` and `j + 1 < b`), `blockLenAt` agrees with `st`
on all blocks `u < i` and equals `j + 1` at block `i`. -/
theorem truncate_blockLenAt {st : RadsortState α n σ b} {k : ℕ}
    (hp : PartialTableValidAt st k) (hσf : σ < st.f) {i j : ℕ}
    (hi_ge : σ ≤ i) (hi_lt : i < st.f) (hj_lt : j + 1 < b) :
    (∀ u, σ ≤ u → u < i → blockLenAt (truncate st i j) u = blockLenAt st u) ∧
      blockLenAt (truncate st i j) i = j + 1 := by
  obtain ⟨r₀, hfind, hr₀_lt, hr₀_ge, hlt_before⟩ := truncate_find_some hp hi_lt
  obtain ⟨k', hp'⟩ := truncate_partialTableValid_of_lt hp hi_ge hi_lt hj_lt
  have hpart : (truncate st i j).partialBlocks =
      Function.update st.partialBlocks r₀ (i, j + 1) := by
    unfold truncate
    simp [hfind]
  have hf_eq : (truncate st i j).f = i + 1 := rfl
  have hσf' : σ < (truncate st i j).f := by omega
  have hk'_eq : k' = r₀.val + 1 := by
    have hlast := hp'.last_eq (by have := hp'.active_pos; have := hp'.active_le; omega)
    rw [hpart, hf_eq] at hlast
    have hlt_k' : k' - 1 < σ := by have := hp'.active_pos; have := hp'.active_le; omega
    by_cases heq : (⟨k' - 1, hlt_k'⟩ : Fin σ) = r₀
    · have hval : k' - 1 = r₀.val := congrArg Fin.val heq
      have := hp'.active_pos
      omega
    · rw [Function.update_of_ne heq] at hlast
      have hne_lt : ¬ (k' - 1 < r₀.val) := by
        intro hlt
        have := hlt_before ⟨k' - 1, hlt_k'⟩ hlt
        omega
      have hgt : r₀.val < k' - 1 := by
        have hne_val : k' - 1 ≠ r₀.val := fun h => heq (Fin.ext h)
        omega
      by_cases hlt_k : k' - 1 < k
      · have hstrict := hp.strictMono r₀ ⟨k' - 1, hlt_k'⟩ hgt hlt_k
        omega
      · have hge := hp.inactive_ge ⟨k' - 1, hlt_k'⟩ (Nat.le_of_not_lt hlt_k)
        omega
  subst hk'_eq
  constructor
  · intro u _ hu_lt
    by_cases hact : ∃ (r : Fin σ), r.val < r₀.val ∧ (st.partialBlocks r).1 = u
    · rcases hact with ⟨r, hr_lt, hru⟩
      have hr_ne : r ≠ r₀ := fun h => by
        have := congrArg Fin.val h
        omega
      have h1 := hp'.blockLenAt_of_active hσf' r (by omega)
      have h2 := hp.blockLenAt_of_active hσf r (by omega)
      rw [hpart, Function.update_of_ne hr_ne] at h1
      rw [hru] at h1 h2
      exact h1.trans h2.symm
    · push Not at hact
      have h1 := hp'.blockLenAt_of_not_active (i := u) (by omega) fun r hr => by
        rw [hpart]
        by_cases hr_eq : r = r₀
        · subst hr_eq
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hr_eq]
          exact hact r (by
            have : r.val ≠ r₀.val := fun h => hr_eq (Fin.ext h)
            omega)
      have h2 := hp.blockLenAt_of_not_active (i := u) (by omega) fun r hr => by
        by_cases hlt : r.val < r₀.val
        · exact hact r hlt
        · by_cases heq : r.val = r₀.val
          · have hfin : r = r₀ := Fin.ext heq
            rw [hfin]
            omega
          · have hstrict := hp.strictMono r₀ r (by omega) hr
            omega
      exact h1.trans h2.symm
  · have h1 := hp'.blockLenAt_of_active hσf' r₀ (by omega)
    rw [hpart, Function.update_self] at h1
    exact h1

/-- Correctness of Algorithm 8 (`truncate`, `main.tex:779-793`): for `σ ≤ i < st.f` and
`j + 1 < b`, the logical element sequence of `truncate st i j` equals all logical blocks
`σ .. i - 1` of `st` followed by the first `j + 1` elements of logical block `i`, and all
structural invariants (permutation bijectivity, fill bounds, and partial-block table validity)
are preserved. -/
theorem truncate_logicalElements {st : RadsortState α n σ b} {k : ℕ}
    (hp : PartialTableValidAt st k) (hσf : σ < st.f) (hf_le : st.f ≤ numBlocks n σ b)
    {i j : ℕ} (hi_ge : σ ≤ i) (hi_lt : i < st.f) (hj_lt : j + 1 < b) :
    logicalElements (truncate st i j) =
      ((List.range (i - σ)).flatMap fun off =>
          if h : σ + off < numBlocks n σ b then
            readBlockPrefix st.mem (st.perm ⟨σ + off, h⟩) (blockLenAt st (σ + off))
          else []) ++
        readBlockPrefix st.mem (st.perm ⟨i, Nat.lt_of_lt_of_le hi_lt hf_le⟩) (j + 1) := by
  obtain ⟨hprev, hcur⟩ := truncate_blockLenAt hp hσf hi_ge hi_lt hj_lt
  obtain ⟨k', hp'⟩ := truncate_partialTableValid_of_lt hp hi_ge hi_lt hj_lt
  have hf_eq : (truncate st i j).f = i + 1 := rfl
  have hmem_eq : (truncate st i j).mem = st.mem := rfl
  have hperm_eq : (truncate st i j).perm = st.perm := rfl
  rw [hp'.logicalElements_eq_flatMap (by omega), hf_eq, hmem_eq, hperm_eq]
  have hsub : i + 1 - σ = (i - σ) + 1 := by omega
  rw [hsub, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  congr 1
  · apply List.flatMap_congr
    intro off hoff
    rw [List.mem_range] at hoff
    split_ifs with h
    · rw [hprev (σ + off) (by omega) (by omega)]
    · rfl
  · have hadd : σ + (i - σ) = i := by omega
    have hi_nb : i < numBlocks n σ b := Nat.lt_of_lt_of_le hi_lt hf_le
    simp only [hadd, hi_nb, ↓reduceDIte, hcur]

end Truncate

/-! ### Section 4.2: Faster End-of-Block Checking -/

section FastEndOfBlock

/-- Alignment predicate of Equation (5) (`main.tex:825-827`): an address `p₀` with element size
`2^r · e` and block size `b = 2^q` is block-aligned iff `(p₀ >>> r) % 2^q = 0`. -/
@[expose]
def isAlignedAddr (r q p₀ : ℕ) : Prop :=
  (p₀ >>> r) % 2 ^ q = 0

/-- Bitwise-mask characterization of Equation (5) (`main.tex:829, 860-862`):
`(p₀ >>> r) % 2^q = 0` iff `p₀ &&& ((2^q - 1) <<< r) = 0`. -/
theorem isAlignedAddr_iff_bitmask_zero (r q p₀ : ℕ) :
    isAlignedAddr r q p₀ ↔ p₀ &&& ((2 ^ q - 1) <<< r) = 0 := by
  unfold isAlignedAddr
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases hk : r ≤ k
    · by_cases hkq : k - r < q
      · have hzero := congrArg (fun x => Nat.testBit x (k - r)) h
        rw [Nat.zero_testBit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hzero
        simp only [hkq, decide_true, Bool.true_and] at hzero
        have hadd : r + (k - r) = k := by omega
        rw [hadd] at hzero
        simp [hzero]
      · have hbit : (2 ^ q - 1).testBit (k - r) = false := by
          rw [Nat.testBit_two_pow_sub_one]
          simp [hkq]
        simp [hbit]
    · simp [hk]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hj : j < q
    · have hzero := congrArg (fun x => Nat.testBit x (r + j)) h
      rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftLeft] at hzero
      have hsub : r + j - r = j := by omega
      have hbit : (2 ^ q - 1).testBit j = true := by
        rw [Nat.testBit_two_pow_sub_one]
        simp [hj]
      simp only [Nat.le_add_right, decide_true, hsub, hbit, Bool.and_true] at hzero
      simp [hj, hzero]
    · simp [hj]

/-- Alignment offset of Equation (6) (`main.tex:833-837`):
`o = -(p >>> r) · e⁻¹ mod 2^q` in `0 .. 2^q - 1`. -/
def alignOffset (p r e q : ℕ) : ℕ :=
  (-((p >>> r : ℕ) : ZMod (2 ^ q)) * (e : ZMod (2 ^ q))⁻¹).val

/-- `alignOffset` always lies in `0 .. 2^q - 1` (`main.tex:833`). -/
theorem alignOffset_lt (p r e q : ℕ) : alignOffset p r e q < 2 ^ q := by
  have : NeZero (2 ^ q) := ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos q)⟩
  exact ZMod.val_lt _

/-- Exact periodicity characterization of Equations (5)–(6) (`main.tex:822-837`): for odd `e` and
arbitrary element address `p`, the `k`-th element `p + k · (2^r e)` satisfies Equation (5) if
and only if `k % 2^q = alignOffset p r e q`. -/
theorem aligned_iff_mod_eq_alignOffset {p r e q k : ℕ} (he : Odd e) :
    isAlignedAddr r q (p + k * (2 ^ r * e)) ↔ k % 2 ^ q = alignOffset p r e q := by
  have : NeZero (2 ^ q) := ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos q)⟩
  have hcop : Nat.Coprime e (2 ^ q) := (Nat.coprime_two_right.mpr he).pow_right q
  have hu : IsUnit (e : ZMod (2 ^ q)) := (ZMod.isUnit_iff_coprime e (2 ^ q)).mpr hcop
  have hinv_r : (e : ZMod (2 ^ q)) * (e : ZMod (2 ^ q))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit (e : ZMod (2 ^ q)) hu
  have hinv_l : (e : ZMod (2 ^ q))⁻¹ * (e : ZMod (2 ^ q)) = 1 := by
    rw [mul_comm, hinv_r]
  have hshift : (p + k * (2 ^ r * e)) >>> r = (p >>> r) + k * e := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hmul : k * (2 ^ r * e) = (k * e) * 2 ^ r := by ring
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r)]
  unfold isAlignedAddr
  rw [hshift, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  push_cast
  have hval_cast : ((alignOffset p r e q : ℕ) : ZMod (2 ^ q)) =
      -((p >>> r : ℕ) : ZMod (2 ^ q)) * (e : ZMod (2 ^ q))⁻¹ := by
    unfold alignOffset
    exact ZMod.natCast_zmod_val _
  constructor
  · intro h0
    have hk_eq : (k : ZMod (2 ^ q)) = ((alignOffset p r e q : ℕ) : ZMod (2 ^ q)) := by
      rw [hval_cast]
      have hke : (k : ZMod (2 ^ q)) * (e : ZMod (2 ^ q)) = -((p >>> r : ℕ) : ZMod (2 ^ q)) :=
        eq_neg_of_add_eq_zero_right h0
      calc
        (k : ZMod (2 ^ q)) = (k : ZMod (2 ^ q)) * ((e : ZMod (2 ^ q)) * (e : ZMod (2 ^ q))⁻¹) := by
          rw [hinv_r, mul_one]
        _ = ((k : ZMod (2 ^ q)) * (e : ZMod (2 ^ q))) * (e : ZMod (2 ^ q))⁻¹ := by ring
        _ = -((p >>> r : ℕ) : ZMod (2 ^ q)) * (e : ZMod (2 ^ q))⁻¹ := by rw [hke]
    have hval := congrArg ZMod.val hk_eq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (alignOffset_lt p r e q)] at hval
    exact hval
  · intro hmod
    have hk_eq : (k : ZMod (2 ^ q)) = ((alignOffset p r e q : ℕ) : ZMod (2 ^ q)) := by
      rw [← ZMod.natCast_mod k (2 ^ q), hmod]
    rw [hk_eq, hval_cast]
    calc
      ((p >>> r : ℕ) : ZMod (2 ^ q)) +
          (-((p >>> r : ℕ) : ZMod (2 ^ q)) * (e : ZMod (2 ^ q))⁻¹) * (e : ZMod (2 ^ q)) =
        ((p >>> r : ℕ) : ZMod (2 ^ q)) -
          ((p >>> r : ℕ) : ZMod (2 ^ q)) * ((e : ZMod (2 ^ q))⁻¹ * (e : ZMod (2 ^ q))) := by ring
      _ = 0 := by rw [hinv_l, mul_one, sub_self]

/-- Equation (6) satisfies Equation (5) (`main.tex:833-837`): for odd `e`, the element at
offset `o = alignOffset p r e q` from `p` has aligned address `p + o · (2^r e)`. -/
theorem alignOffset_aligned {p r e q : ℕ} (he : Odd e) :
    isAlignedAddr r q (p + alignOffset p r e q * (2 ^ r * e)) := by
  rw [aligned_iff_mod_eq_alignOffset he, Nat.mod_eq_of_lt (alignOffset_lt p r e q)]

/-- **Source discrepancy counterexample (`main.tex:843`)**: aligning the scratch array `T` to a
multiple of `2^(q * r)` does NOT ensure Equation (5) `(T >>> r) % 2^q = 0`. For `q = 2`,
`r = 1`, `addrT = 2^(2 * 1) = 4` satisfies `2^(q * r) ∣ addrT` yet `(4 >>> 1) % 2^2 = 2 ≠ 0`. -/
theorem alignment_pow_mul_counterexample :
    ∃ (q r addrT : ℕ), 0 < q ∧ 0 < r ∧ 2 ^ (q * r) ∣ addrT ∧ ¬ isAlignedAddr r q addrT := by
  refine ⟨2, 1, 4, by decide, by decide, by decide, ?_⟩
  unfold isAlignedAddr
  decide

/-- **Repaired alignment condition (`main.tex:843`)**: aligning `T` to a multiple of `2^(q + r)`
guarantees that `T` and every block start `T[i · b]` (`addrT + i · 2^q · (2^r e)`) satisfy
Equation (5). -/
theorem alignment_pow_add_sufficient {q r addrT : ℕ} (h : 2 ^ (q + r) ∣ addrT) (e i : ℕ) :
    isAlignedAddr r q (addrT + i * 2 ^ q * (2 ^ r * e)) := by
  rcases h with ⟨k, rfl⟩
  unfold isAlignedAddr
  rw [Nat.shiftRight_eq_div_pow]
  have hmul : 2 ^ (q + r) * k + i * 2 ^ q * (2 ^ r * e) =
      ((k + i * e) * 2 ^ q) * 2 ^ r := by
    rw [Nat.pow_add]
    ring
  rw [hmul, Nat.mul_div_cancel _ (Nat.two_pow_pos r), Nat.mul_mod_left]

/-- Footnote 4 (`main.tex:840-842`): the total number of elements shunted to the head (`o < b`)
and tail (`(n - o) % b < b`) is at most `2b - 2`, explaining why one additional scratch block
(`2σ + 1` in total) suffices. -/
theorem shunted_elements_le {n b o : ℕ} (hb : 0 < b) (ho : o < b) :
    o + (n - o) % b ≤ 2 * b - 2 := by
  have hrem : (n - o) % b < b := Nat.mod_lt _ hb
  omega

/-- Aligned element partition of Equation (7) (`main.tex:847-854`): when `o ≤ n` and `0 < b`,
the `o` head elements, `⌊(n - o) / b⌋` aligned full blocks of size `b`, and `(n - o) % b` tail
elements partition all `n` input elements. -/
theorem aligned_partition_eq {n b o : ℕ} (ho : o ≤ n) :
    o + ((n - o) / b) * b + (n - o) % b = n := by
  have hdiv := Nat.div_add_mod (n - o) b
  rw [Nat.mul_comm] at hdiv
  omega

end FastEndOfBlock

/-! ### Section 4.3: Parallel Operation -/

section Parallel

variable {α : Type*}

/-- Total physical blocks for `p`-thread parallel Radsort (`main.tex:873-874`):
`⌊n / b⌋` blocks overlaying `A` plus `2σp` scratch blocks in `T` (a head start of `σ` blocks
per thread plus `σ` active buckets per thread). -/
@[expose]
def numBlocksParallel (n σ b p : ℕ) : ℕ :=
  n / b + 2 * σ * p

/-- Single-thread specialization (`p = 1`) recovers `numBlocks n σ b`. -/
@[simp]
theorem numBlocksParallel_one (n σ b : ℕ) :
    numBlocksParallel n σ b 1 = numBlocks n σ b := by
  unfold numBlocksParallel
  rw [numBlocks_eq_div_add]
  omega

/-- Multi-thread analogue of Lemma 2 (`main.tex:873-876`): across `p` threads sorting `n`
elements into `p * σ` simultaneously active output buckets and `kFull` completed full blocks
(`kFull * b ≤ n`), at least `p * σ` unallocated blocks remain in the pool of
`numBlocksParallel n σ b p` blocks. -/
theorem parallel_unallocated_ge {n σ b p kFull : ℕ} (hb : 0 < b) (hfull : kFull * b ≤ n) :
    p * σ ≤ numBlocksParallel n σ b p - (kFull + p * σ) := by
  have hk : kFull ≤ n / b := (Nat.le_div_iff_mul_le hb).mpr hfull
  unfold numBlocksParallel
  have hmul : 2 * σ * p = 2 * (p * σ) := by ring
  omega

/-- Parallel bucket sort (`main.tex:871-877`): each thread sorts its chunk into `σ` stable
buckets, and the sequential fixup phase interleaves the threads' bucket arrays in bucket-major,
thread-minor order. -/
def parallelBucketSort {σ : ℕ} (key : α → Fin σ) (chunks : List (List α)) : List α :=
  (List.finRange σ).flatMap fun c =>
    chunks.flatMap fun chunk => chunk.filter (fun x => decide (key x = c))

/-- Exact equivalence of parallel sort + fixup interleaving (`main.tex:875-877`): interleaving
the per-thread bucket outputs in thread order produces the exact same sequence as sequential
`stableBucketSort` on `chunks.flatten`. -/
theorem parallelBucketSort_eq_stableBucketSort {σ : ℕ} (key : α → Fin σ)
    (chunks : List (List α)) :
    parallelBucketSort key chunks = stableBucketSort key chunks.flatten := by
  unfold parallelBucketSort
  rw [stableBucketSort_eq_flatMap]
  apply List.flatMap_congr
  intro c _
  rw [List.filter_flatten]
  induction chunks with
  | nil => rfl
  | cons ch rest ih => simp [ih]

/-- Filtering commutes with `stableBucketSort`. -/
private theorem stableBucketSort_filter_comm {σ : ℕ} (key : α → Fin σ)
    (p : α → Bool) (xs : List α) :
    (stableBucketSort key xs).filter p = stableBucketSort key (xs.filter p) := by
  rw [stableBucketSort_eq_flatMap, stableBucketSort_eq_flatMap, List.filter_flatMap]
  apply List.flatMap_congr
  intro c _
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro x _
  exact Bool.and_comm _ _

/-- Filtering commutes with `lsdRadixSortFrom`. -/
private theorem lsdRadixSortFrom_filter_comm {nt σ : ℕ} (key : α → Fin nt → Fin σ)
    (p : α → Bool) (d : ℕ) (xs : List α) :
    (lsdRadixSortFrom key d xs).filter p = lsdRadixSortFrom key d (xs.filter p) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [lsdRadixSortFrom_succ, lsdRadixSortFrom_succ]
      split_ifs
      · rw [stableBucketSort_filter_comm, ih]
      · exact ih

/-- `lsdRadixSortFrom` on the `d` trailing key positions agrees with `lsdRadixSortFrom` on the
restricted `(d)`-digit key function `fun x t => key x t.succ`. -/
private theorem lsdRadixSortFrom_shift {d σ : ℕ} (key : α → Fin (d + 1) → Fin σ)
    (m : ℕ) (hm : m ≤ d) (xs : List α) :
    lsdRadixSortFrom key m xs = lsdRadixSortFrom (fun x t => key x t.succ) m xs := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [lsdRadixSortFrom_succ, lsdRadixSortFrom_succ]
      have h1 : d + 1 - (m + 1) < d + 1 := by omega
      have h2 : d - (m + 1) < d := by omega
      simp only [h1, h2, ↓reduceDIte]
      rw [ih (Nat.le_of_succ_le hm)]
      have hidx : (⟨d + 1 - (m + 1), h1⟩ : Fin (d + 1)) = (⟨d - (m + 1), h2⟩ : Fin d).succ := by
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      simp only [hidx]

/-- Hybrid MSD-first parallel strategy (`main.tex:888-893`): split the input into `σ` buckets
by the most significant key position `0`, then sequentially LSD-radix-sort each bucket on the
remaining `d` key positions `1 .. d`. -/
def msdThenLsdSort {d σ : ℕ} (key : α → Fin (d + 1) → Fin σ) (xs : List α) : List α :=
  (List.finRange σ).flatMap fun c =>
    lsdRadixSort (fun x t => key x t.succ) (xs.filter (fun x => decide (key x 0 = c)))

/-- Exact equivalence of the MSD-first parallel partitioning strategy (`main.tex:888-893`):
splitting by key position `0` and running sequential LSD radix sort on positions `1 .. d`
within each bucket yields the exact same sorted, stable output as `lsdRadixSort`. -/
theorem msdThenLsdSort_eq_lsdRadixSort {d σ : ℕ} (key : α → Fin (d + 1) → Fin σ)
    (xs : List α) :
    msdThenLsdSort key xs = lsdRadixSort key xs := by
  rw [lsdRadixSort_eq_from, lsdRadixSortFrom_succ]
  have h0 : d + 1 - (d + 1) < d + 1 := by omega
  simp only [h0, ↓reduceDIte]
  have hfin0 : (⟨d + 1 - (d + 1), h0⟩ : Fin (d + 1)) = 0 := by
    apply Fin.ext
    simp
  rw [hfin0, lsdRadixSortFrom_shift key d (le_refl d) xs, stableBucketSort_eq_flatMap]
  unfold msdThenLsdSort
  apply List.flatMap_congr
  intro c _
  rw [lsdRadixSort_eq_from, ← lsdRadixSortFrom_filter_comm]

end Parallel

end

end Papers.arxiv_2607_05302
