module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Dortmann, Markus Vieth, Bertil Schmidt,
   "Cuckoo-GPU: Accelerating Cuckoo Filters on Modern GPUs", arXiv:2603.15486,
   https://arxiv.org/abs/2603.15486. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15486.Defs
public import Papers.arxiv_2603_15486.SWAR
public import Papers.arxiv_2603_15486.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.FinEnum
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.PairwiseIndependentHash
public import CslibFrontier.Probability.BitString.AffineHash
public import CslibFrontier.Foundations.Data.BitString.BitVec

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# False Positive Rate Formula and Probabilistic AMQ Bounds

Formalizes the false positive rate (FPR) analysis of *Cuckoo-GPU* (`arXiv:2603.15486`,
Sections 1, 2.1, 4.6.2, and 5.3):

- **Equation (4) (`eq:cuckoo-fpr`, `main.tex:192-197`)**: defines
  `cuckooFPR f b α = 1 - (1 - 2^(-f))^(2 * b * α)` and proves bounds (`0 ≤ ε ≤ 1`), strict
  antitonicity in fingerprint width `f` (`main.tex:197`), strict monotonicity in bucket size `b`
  (`main.tex:197, 661`, including the CPU `b = 4` vs GPU `b = 16` comparison of Section 5.3,
  `main.tex:657-662`), strict monotonicity in load factor `α`, the first-order upper bound
  `cuckooFPR f b α ≤ 2 * b * α * 2^(-f)`, and the 1-bit choice-bit trade-off
  `cuckooFPR f b α < cuckooFPR (f - 1) b α ≤ 2 * cuckooFPR f b α` (`main.tex:522`).
- **Exact discrete probabilistic derivation (`iid_uniform_collision_prob`)**: proves via
  `Cslib.Probability.PMF.iid` over `PMF.uniformOfFintype (BitVec f)` that a query tag collides
  with `k` independent uniform `f`-bit slot tags with exact probability `1 - (1 - 2^(-f))^k`,
  matching Equation (4) at `k = 2 * b` (`α = 1`).
- **Pairwise-independent hash family AMQ bounds (`pairwiseIndependent_xor_fpr_le`,
  `pairwiseIndependent_offset_fpr_le`)**: proves via `Cslib.Probability.IsPairwiseIndependentHash`
  that any well-placed Cuckoo filter over a pairwise-independent hash family has per-query
  false-positive probability at most `2 * #S / (2^k * 2^f) = 2 * b * α * 2^(-f)` under the XOR
  policy and at most `#S / (m * 2^f')` under the choice-bit Offset policy, instantiated
  unconditionally on `BitVec n` keys via
  `Cslib.BitString.LinearHash.isPairwiseIndependentHash_affineHash`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_15486

open Cslib.Probability
open Cslib.Probability.PMF
open Finset
open scoped NNReal

/-- Cardinality of `BitVec f` equals `2 ^ f`. -/
private theorem card_bitVec (f : ℕ) : Fintype.card (BitVec f) = 2 ^ f := by
  let e : BitVec f ≃ Fin (2 ^ f) :=
    { toFun := BitVec.toFin
      invFun := BitVec.ofFin
      left_inv := BitVec.ofFin_toFin
      right_inv := BitVec.toFin_ofFin }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-! ## Section 2.1, Equation (4): Analytical Cuckoo Filter FPR Formula -/

/-- Analytical Cuckoo filter false positive rate formula (Equation 4,
`main.tex:192-197`): `ε(f, b, α) = 1 - (1 - 2^(-f))^(2 * b * α)` for fingerprint bit width `f`,
bucket capacity `b`, and load factor `α`. -/
@[expose] noncomputable def cuckooFPR (f b : ℕ) (α : ℝ) : ℝ :=
  1 - (1 - (2 : ℝ) ^ (-(f : ℤ))) ^ (2 * (b : ℝ) * α)

/-- Helper: `0 < (2 : ℝ) ^ (-(f : ℤ))` and `(2 : ℝ) ^ (-(f : ℤ)) ≤ 1 / 2` for `1 ≤ f`. -/
private theorem two_zpow_neg_bounds {f : ℕ} (hf : 1 ≤ f) :
    0 < (2 : ℝ) ^ (-(f : ℤ)) ∧ (2 : ℝ) ^ (-(f : ℤ)) ≤ 1 / 2 := by
  constructor
  · positivity
  · rw [zpow_neg, zpow_natCast]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ f := by
      have : 2 ^ 1 ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) hf
      exact_mod_cast this
    rw [one_div]
    exact inv_anti₀ (by positivity) h2

/-- Helper: `0 < 1 - (2 : ℝ) ^ (-(f : ℤ)) < 1` for `1 ≤ f`. -/
private theorem one_sub_two_zpow_neg_mem {f : ℕ} (hf : 1 ≤ f) :
    0 < 1 - (2 : ℝ) ^ (-(f : ℤ)) ∧ 1 - (2 : ℝ) ^ (-(f : ℤ)) < 1 := by
  obtain ⟨hpos, hle⟩ := two_zpow_neg_bounds hf
  exact ⟨by linarith, by linarith⟩

/-- At zero load factor `α = 0`, the FPR formula evaluates to `0`. -/
@[simp]
theorem cuckooFPR_zero_load (f b : ℕ) : cuckooFPR f b 0 = 0 := by
  simp [cuckooFPR]

/-- Non-negativity of `cuckooFPR` for `1 ≤ f` and `0 ≤ α`. -/
theorem cuckooFPR_nonneg {f b : ℕ} {α : ℝ} (hf : 1 ≤ f) (hα : 0 ≤ α) :
    0 ≤ cuckooFPR f b α := by
  obtain ⟨hpos, hlt⟩ := one_sub_two_zpow_neg_mem hf
  have hexp : 0 ≤ 2 * (b : ℝ) * α := by positivity
  have hrpow : (1 - (2 : ℝ) ^ (-(f : ℤ))) ^ (2 * (b : ℝ) * α) ≤ 1 :=
    Real.rpow_le_one (le_of_lt hpos) (le_of_lt hlt) hexp
  simp only [cuckooFPR]
  linarith

/-- Upper bound `cuckooFPR f b α ≤ 1` for `1 ≤ f`. -/
theorem cuckooFPR_le_one {f b : ℕ} {α : ℝ} (hf : 1 ≤ f) :
    cuckooFPR f b α ≤ 1 := by
  obtain ⟨hpos, _⟩ := one_sub_two_zpow_neg_mem hf
  have hrpow : 0 ≤ (1 - (2 : ℝ) ^ (-(f : ℤ))) ^ (2 * (b : ℝ) * α) :=
    Real.rpow_nonneg (le_of_lt hpos) _
  simp only [cuckooFPR]
  linarith

/-- Increasing fingerprint bit width `f` strictly improves (decreases) the FPR
(Section 2.1, `main.tex:197`). -/
theorem cuckooFPR_strictAnti_fpBits {f₁ f₂ b : ℕ} {α : ℝ}
    (hf₁ : 1 ≤ f₁) (hfl : f₁ < f₂) (hb : 0 < b) (hα : 0 < α) :
    cuckooFPR f₂ b α < cuckooFPR f₁ b α := by
  have hf₂ : 1 ≤ f₂ := le_trans hf₁ (le_of_lt hfl)
  obtain ⟨hpos₁, _⟩ := one_sub_two_zpow_neg_mem hf₁
  have hpow_lt : (2 : ℝ) ^ (-(f₂ : ℤ)) < (2 : ℝ) ^ (-(f₁ : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have h2 : (2 : ℝ) ^ f₁ < (2 : ℝ) ^ f₂ := by
      exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < 2) hfl
    exact inv_strictAnti₀ (by positivity) h2
  have hbase : 1 - (2 : ℝ) ^ (-(f₁ : ℤ)) < 1 - (2 : ℝ) ^ (-(f₂ : ℤ)) := by linarith
  have hexp : 0 < 2 * (b : ℝ) * α := by positivity
  have hrpow : (1 - (2 : ℝ) ^ (-(f₁ : ℤ))) ^ (2 * (b : ℝ) * α) <
      (1 - (2 : ℝ) ^ (-(f₂ : ℤ))) ^ (2 * (b : ℝ) * α) :=
    Real.rpow_lt_rpow (le_of_lt hpos₁) hbase hexp
  simp only [cuckooFPR]
  linarith

/-- Increasing bucket size `b` strictly increases the FPR for fixed `f ≥ 1` and `α > 0`
(Section 2.1, `main.tex:197`; Section 5.3, `main.tex:661`). -/
theorem cuckooFPR_strictMono_bucketSize {f b₁ b₂ : ℕ} {α : ℝ}
    (hf : 1 ≤ f) (hb : b₁ < b₂) (hα : 0 < α) :
    cuckooFPR f b₁ α < cuckooFPR f b₂ α := by
  obtain ⟨hpos, hlt⟩ := one_sub_two_zpow_neg_mem hf
  have hexp : 2 * (b₁ : ℝ) * α < 2 * (b₂ : ℝ) * α := by
    have hbR : (b₁ : ℝ) < (b₂ : ℝ) := by exact_mod_cast hb
    nlinarith
  have hrpow : (1 - (2 : ℝ) ^ (-(f : ℤ))) ^ (2 * (b₂ : ℝ) * α) <
      (1 - (2 : ℝ) ^ (-(f : ℤ))) ^ (2 * (b₁ : ℝ) * α) :=
    Real.rpow_lt_rpow_of_exponent_gt hpos hlt hexp
  simp only [cuckooFPR]
  linarith

/-- Increasing load factor `α` strictly increases the FPR for fixed `f ≥ 1` and `b > 0`. -/
theorem cuckooFPR_strictMono_loadFactor {f b : ℕ} {α₁ α₂ : ℝ}
    (hf : 1 ≤ f) (hb : 0 < b) (hα : α₁ < α₂) :
    cuckooFPR f b α₁ < cuckooFPR f b α₂ := by
  obtain ⟨hpos, hlt⟩ := one_sub_two_zpow_neg_mem hf
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hexp : 2 * (b : ℝ) * α₁ < 2 * (b : ℝ) * α₂ := by nlinarith
  have hrpow : (1 - (2 : ℝ) ^ (-(f : ℤ))) ^ (2 * (b : ℝ) * α₂) <
      (1 - (2 : ℝ) ^ (-(f : ℤ))) ^ (2 * (b : ℝ) * α₁) :=
    Real.rpow_lt_rpow_of_exponent_gt hpos hlt hexp
  simp only [cuckooFPR]
  linarith

/-- Section 5.3 GPU vs. CPU bucket-size FPR comparison (`main.tex:657-662`): using bucket size
`b = 16` (Cuckoo-GPU) strictly increases the theoretical FPR relative to `b = 4` (CPU Cuckoo
filter) at any fingerprint width `f ≥ 1` and positive load factor `α > 0`. -/
theorem cuckooFPR_gpu_gt_cpu {f : ℕ} {α : ℝ} (hf : 1 ≤ f) (hα : 0 < α) :
    cuckooFPR f 4 α < cuckooFPR f 16 α :=
  cuckooFPR_strictMono_bucketSize hf (by omega) hα

/-- Helper (MVT): for `0 < t < u ≤ 1` and `1 ≤ r`, `(u ^ r - t ^ r) / (u - t) = r * c ^ (r - 1)`
for some `c ∈ (t, u)`. -/
private theorem exists_rpow_slope {t u r : ℝ} (ht : 0 < t) (htu : t < u) :
    ∃ c ∈ Set.Ioo t u, r * c ^ (r - 1) = (u ^ r - t ^ r) / (u - t) := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ r) (Set.Icc t u) := fun x hx =>
    (Real.continuousAt_rpow_const x r
      (Or.inl (ne_of_gt (lt_of_lt_of_le ht hx.1)))).continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo t u, HasDerivAt (fun y : ℝ => y ^ r) (r * x ^ (r - 1)) x :=
    fun x hx => Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_trans ht hx.1)))
  exact exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ r) (fun x => r * x ^ (r - 1)) htu hcont hdiff

/-- Bernoulli-type lower bound `1 - r * x ≤ (1 - x) ^ r` for `0 ≤ x < 1` and `1 ≤ r`. -/
private theorem one_sub_mul_le_rpow_one_sub {x r : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hr : 1 ≤ r) :
    1 - r * x ≤ (1 - x) ^ r := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · obtain ⟨c, ⟨hc_lo, hc_hi⟩, hslope⟩ :=
      exists_rpow_slope (t := 1 - x) (u := 1) (r := r) (by linarith) (by linarith)
    have hc_le : c ^ (r - 1) ≤ 1 :=
      Real.rpow_le_one (le_of_lt (by linarith)) (le_of_lt hc_hi) (by linarith)
    have hmul : (1 : ℝ) ^ r - (1 - x) ^ r = r * c ^ (r - 1) * x := by
      have hden : (1 : ℝ) - (1 - x) = x := by ring
      rw [hden] at hslope
      have hne : x ≠ 0 := ne_of_gt hpos
      field_simp [hne] at hslope
      linarith
    rw [Real.one_rpow] at hmul
    have hrx : 0 ≤ r * x := by positivity
    have hprod : r * c ^ (r - 1) * x ≤ r * x := by
      calc r * c ^ (r - 1) * x = (r * x) * c ^ (r - 1) := by ring
        _ ≤ (r * x) * 1 := mul_le_mul_of_nonneg_left hc_le hrx
        _ = r * x := mul_one _
    linarith

/-- First-order linear upper bound on Equation (4): for `1 ≤ f` and `1 ≤ 2 * b * α`,
`cuckooFPR f b α ≤ 2 * b * α * 2^(-f)`. -/
theorem cuckooFPR_le_linear_bound {f b : ℕ} {α : ℝ}
    (hf : 1 ≤ f) (hload : 1 ≤ 2 * (b : ℝ) * α) :
    cuckooFPR f b α ≤ 2 * (b : ℝ) * α * (2 : ℝ) ^ (-(f : ℤ)) := by
  obtain ⟨hpos, hle⟩ := two_zpow_neg_bounds hf
  have hber := one_sub_mul_le_rpow_one_sub (le_of_lt hpos) (by linarith) hload
  simp only [cuckooFPR]
  linarith

/-- **Choice-Bit 1-Bit FPR Trade-Off Theorem** (Section 4.6.2, `main.tex:522`):
Sacrificing one fingerprint bit for the choice bit (`f → f - 1`, `2 ≤ f`) strictly increases the
FPR (`cuckooFPR f b α < cuckooFPR (f - 1) b α`), and whenever `1 ≤ 2 * b * α` increases it by at
most a factor of `2` (`cuckooFPR (f - 1) b α ≤ 2 * cuckooFPR f b α`). -/
theorem cuckooFPR_choiceBit_tradeoff {f b : ℕ} {α : ℝ}
    (hf : 2 ≤ f) (hb : 0 < b) (hα : 0 < α) (hload : 1 ≤ 2 * (b : ℝ) * α) :
    cuckooFPR f b α < cuckooFPR (f - 1) b α ∧
    cuckooFPR (f - 1) b α ≤ 2 * cuckooFPR f b α := by
  have hlt := cuckooFPR_strictAnti_fpBits (f₁ := f - 1) (f₂ := f) (by omega) (by omega) hb hα
  refine ⟨hlt, ?_⟩
  set p : ℝ := (2 : ℝ) ^ (-(f : ℤ))
  set r : ℝ := 2 * (b : ℝ) * α
  have hp_pos : 0 < p := by positivity
  have h2p : (2 : ℝ) ^ (-((f - 1 : ℕ) : ℤ)) = 2 * p := by
    have hz : (-((f - 1 : ℕ) : ℤ)) = 1 + (-(f : ℤ)) := by omega
    rw [hz, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hp_le : p ≤ 1 / 4 := by
    simp only [p, zpow_neg, zpow_natCast]
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ f := by
      have : 2 ^ 2 ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) hf
      norm_num at this ⊢
      exact_mod_cast this
    rw [one_div]
    exact inv_anti₀ (by norm_num) h4
  -- Apply MVT on `[1 - 2p, 1 - p]` and `[1 - p, 1]` for `t ↦ t ^ r`.
  obtain ⟨c, ⟨hc_lo, hc_hi⟩, hslope1⟩ :=
    exists_rpow_slope (t := 1 - 2 * p) (u := 1 - p) (r := r) (by linarith) (by linarith)
  obtain ⟨d, ⟨hd_lo, hd_hi⟩, hslope2⟩ :=
    exists_rpow_slope (t := 1 - p) (u := 1) (r := r) (by linarith) (by linarith)
  have hcd : c ^ (r - 1) ≤ d ^ (r - 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hdiff1 : (1 - p) ^ r - (1 - 2 * p) ^ r = r * c ^ (r - 1) * p := by
    have hden : (1 - p) - (1 - 2 * p) = p := by ring
    rw [hden] at hslope1
    have hne : p ≠ 0 := ne_of_gt hp_pos
    field_simp [hne] at hslope1
    rw [mul_comm p 2] at hslope1
    linarith
  have hdiff2 : (1 : ℝ) ^ r - (1 - p) ^ r = r * d ^ (r - 1) * p := by
    have hden : (1 : ℝ) - (1 - p) = p := by ring
    rw [hden] at hslope2
    have hne : p ≠ 0 := ne_of_gt hp_pos
    field_simp [hne] at hslope2
    linarith
  rw [Real.one_rpow] at hdiff2
  have hcmp : (1 - p) ^ r - (1 - 2 * p) ^ r ≤ 1 - (1 - p) ^ r := by
    rw [hdiff1, hdiff2]
    have hrp : 0 ≤ r * p := by positivity
    nlinarith
  simp only [cuckooFPR, h2p]
  linarith

/-! ## Exact Discrete Probabilistic Derivation of Equation (4) (`Cslib.Probability.PMF.iid`) -/

/-- **Exact Independent-Slot Collision Probability** (Equation 4, `main.tex:192-195`):
When `k` occupied slots hold independent uniformly distributed `f`-bit fingerprints drawn from
`Cslib.Probability.PMF.iid (PMF.uniformOfFintype (BitVec f)) k`, the exact probability that a
fixed query fingerprint `q : BitVec f` matches at least one slot is `1 - (1 - 2^(-f)) ^ k`. -/
theorem iid_uniform_collision_prob (f k : ℕ) (q : BitVec f) :
    ((iid (PMF.uniformOfFintype (BitVec f)) k).toOuterMeasure
        {v : Fin k → BitVec f | ∃ j : Fin k, v j = q}).toReal =
      1 - (1 - (2 : ℝ) ^ (-(f : ℤ))) ^ k := by
  classical
  let μ := iid (PMF.uniformOfFintype (BitVec f)) k
  let E : Set (Fin k → BitVec f) := {v | ∃ j : Fin k, v j = q}
  have hcompl := toOuterMeasure_toReal_add_compl μ E
  have hμ_eq : μ = PMF.uniformOfFintype (Fin k → BitVec f) :=
    iid_uniformOfFintype (α := BitVec f) k
  have hEc_filter : (Finset.univ.filter fun v : Fin k → BitVec f => v ∈ Eᶜ) =
      Fintype.piFinset (fun _ : Fin k => Finset.univ.erase q) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
      Set.mem_ofPred_eq, E, not_exists, Fintype.mem_piFinset, Finset.mem_erase, and_true]
  have hEc_card : (Finset.univ.filter fun v : Fin k → BitVec f => v ∈ Eᶜ).card =
      (2 ^ f - 1) ^ k := by
    rw [hEc_filter, Fintype.card_piFinset]
    simp [Finset.card_erase_of_mem (Finset.mem_univ q), card_bitVec]
  have hEc_prob : (μ.toOuterMeasure Eᶜ).toReal = (1 - (2 : ℝ) ^ (-(f : ℤ))) ^ k := by
    rw [hμ_eq, toOuterMeasure_uniformOfFintype_toReal, hEc_card]
    have hcard_tot : (Fintype.card (Fin k → BitVec f) : ℝ) = ((2 : ℝ) ^ f) ^ k := by
      rw [Fintype.card_pi]
      simp [card_bitVec]
    rw [hcard_tot, Nat.cast_pow, ← div_pow]
    congr 1
    have h1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_div,
      div_self (by positivity : (2 : ℝ) ^ f ≠ 0), zpow_neg, zpow_natCast, one_div]
  linarith

/-- At full load (`α = 1`, `k = 2 * b` occupied slots across the two candidate buckets), the
exact independent-slot collision probability equals `cuckooFPR f b 1`. -/
theorem iid_uniform_collision_prob_full_load (f b : ℕ) (q : BitVec f) :
    ((iid (PMF.uniformOfFintype (BitVec f)) (2 * b)).toOuterMeasure
        {v : Fin (2 * b) → BitVec f | ∃ j : Fin (2 * b), v j = q}).toReal =
      cuckooFPR f b 1 := by
  rw [iid_uniform_collision_prob]
  simp only [cuckooFPR, mul_one]
  congr 1
  have hexp : (2 * (b : ℝ)) = ((2 * b : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

/-! ## Pairwise-Independent Hash Family AMQ Bounds (`IsPairwiseIndependentHash`) -/

/-- Pairwise collision predicate under `xorPolicy`: key `u` collides with key `x` if they share
the same fingerprint AND `u`'s primary bucket is either `x`'s primary bucket or `x`'s XOR
alternate bucket. -/
@[expose] def xorCollides {X : Type*} {k f : ℕ}
    (h : X → Fin (2 ^ k) × BitVec f) (fpHash : BitVec f → Fin (2 ^ k)) (x u : X) : Prop :=
  (h x).2 = (h u).2 ∧
    ((h u).1 = (h x).1 ∨ (h u).1 = (xorPolicy k f fpHash).altBucket (h x).1 (h x).2)

/-- Bridge from concrete bit-packed `containsKey` (Algorithm 2) to `xorCollides`: if `flt` stores
the exact orbit multiset of key set `S` under `xorPolicy`, then any positive query `containsKey`
on `u` implies `∃ x ∈ S, xorCollides h fpHash x u`. -/
theorem containsKey_implies_xorCollides (p : LayoutParams) (loadWidth : ℕ)
    (hlw : 0 < loadWidth) (hdvd : loadWidth ∣ p.wordsPerBucket) {X : Type*} {k : ℕ}
    (h : X → Fin (2 ^ k) × BitVec p.fpBits) (fpHash : BitVec p.fpBits → Fin (2 ^ k))
    (S : Finset X) (flt : PackedFilter p (2 ^ k)) (u : X)
    (hu_nz : (h u).2 ≠ 0)
    (hinv : filterItemMultiset p (xorPolicy k p.fpBits fpHash) flt =
      S.val.map fun x => (xorPolicy k p.fpBits fpHash).entryOrbit (h x).1 (h x).2)
    (hquery : containsKey p loadWidth hlw hdvd (xorPolicy k p.fpBits fpHash) flt
      (h u).1 (h u).2 = true) :
    ∃ x ∈ S, xorCollides h fpHash x u := by
  have hmem := (containsKey_eq_true_iff p loadWidth hlw hdvd (xorPolicy k p.fpBits fpHash) flt
    (h u).1 (h u).2 hu_nz hu_nz).mp hquery
  rw [hinv, Multiset.mem_map] at hmem
  obtain ⟨x, hxS, horb⟩ := hmem
  rw [BucketPolicy.entryOrbit_eq_iff] at horb
  refine ⟨x, hxS, ?_⟩
  rcases horb with ⟨hb, hfp⟩ | ⟨hb, hfp⟩
  · exact ⟨hfp, Or.inl hb.symm⟩
  · refine ⟨hfp, Or.inr ?_⟩
    set pol := xorPolicy k p.fpBits fpHash
    have hfp' : (h x).2 = (h u).2 := hfp
    have hinvol : pol.altBucket (pol.altBucket (h u).1 (h u).2) (h u).2 = (h u).1 :=
      pol.altBucket_invol (h u).1 (h u).2
    have h1 := congrArg (fun b => pol.altBucket b (h u).2) hb
    rw [hinvol] at h1
    rw [hfp']
    exact h1.symm

/-- Helper: for any pairwise-independent hash family `h : ι → X → Fin (2^k) × BitVec f`, the
seed density of a single pair `x ≠ u` colliding under `xorCollides` is at most
`2 / (2^k * 2^f)`. -/
private theorem dens_xorCollides_le {ι X : Type*} [Fintype ι] {k f : ℕ}
    {h : ι → X → Fin (2 ^ k) × BitVec f} (hh : IsPairwiseIndependentHash h)
    (fpHash : BitVec f → Fin (2 ^ k)) {x u : X} (hxu : x ≠ u)
    [DecidablePred fun i : ι => xorCollides (h i) fpHash x u] :
    dens {i : ι | xorCollides (h i) fpHash x u} ≤
      2 * ((Fintype.card (Fin (2 ^ k) × BitVec f) : ℚ≥0)⁻¹) := by
  set s : Finset ι := {i : ι | xorCollides (h i) fpHash x u}
  classical
  let Y := Fin (2 ^ k) × BitVec f
  have hYpos : 0 < (Fintype.card Y : ℚ≥0) := by
    have : 0 < Fintype.card Y := Fintype.card_pos
    exact_mod_cast this
  have hsub : s ⊆
      Finset.univ.biUnion fun y : Y =>
        (Finset.univ.filter fun i : ι => h i x = y ∧ h i u = y) ∪
        (Finset.univ.filter fun i : ι =>
          h i x = y ∧ h i u = ((xorPolicy k f fpHash).altBucket y.1 y.2, y.2)) := by
    intro i hi
    have hcol : xorCollides (h i) fpHash x u := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_biUnion]
    refine ⟨h i x, Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hcol.2 with h1 | h2
    · exact Or.inl (Prod.ext h1 hcol.1.symm)
    · exact Or.inr (Prod.ext h2 hcol.1.symm)
  have hcard_le : s.card ≤
      ∑ y : Y,
        ((Finset.univ.filter fun i : ι => h i x = y ∧ h i u = y).card +
         (Finset.univ.filter fun i : ι =>
            h i x = y ∧ h i u = ((xorPolicy k f fpHash).altBucket y.1 y.2, y.2)).card) := by
    calc s.card
        ≤ (Finset.univ.biUnion fun y : Y =>
            (Finset.univ.filter fun i : ι => h i x = y ∧ h i u = y) ∪
            (Finset.univ.filter fun i : ι =>
              h i x = y ∧ h i u = ((xorPolicy k f fpHash).altBucket y.1 y.2, y.2))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ y : Y,
            ((Finset.univ.filter fun i : ι => h i x = y ∧ h i u = y) ∪
             (Finset.univ.filter fun i : ι =>
                h i x = y ∧ h i u = ((xorPolicy k f fpHash).altBucket y.1 y.2, y.2))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ y : Y,
            ((Finset.univ.filter fun i : ι => h i x = y ∧ h i u = y).card +
             (Finset.univ.filter fun i : ι =>
                h i x = y ∧ h i u = ((xorPolicy k f fpHash).altBucket y.1 y.2, y.2)).card) :=
          Finset.sum_le_sum fun y _ => Finset.card_union_le _ _
  have hne_ι : Nonempty ι := hh.nonempty x (⟨0, Nat.two_pow_pos k⟩, 0)
  have hι_pos : (0 : ℚ≥0) < (Fintype.card ι : ℚ≥0) := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    exact_mod_cast this
  have hdens_le : dens s ≤
      ∑ y : Y,
        (dens {i : ι | h i x = y ∧ h i u = y} +
         dens {i : ι |
            h i x = y ∧ h i u = ((xorPolicy k f fpHash).altBucket y.1 y.2, y.2)}) := by
    simp only [Finset.dens, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [← add_div, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (le_of_lt hι_pos)
  calc dens s
      ≤ ∑ y : Y,
          (dens {i : ι | h i x = y ∧ h i u = y} +
           dens {i : ι |
              h i x = y ∧ h i u = ((xorPolicy k f fpHash).altBucket y.1 y.2, y.2)}) := hdens_le
    _ = ∑ _y : Y, (((Fintype.card Y : ℚ≥0) ^ 2)⁻¹ + ((Fintype.card Y : ℚ≥0) ^ 2)⁻¹) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hh.dens_filter_apply_eq_and_apply_eq hxu y y,
          hh.dens_filter_apply_eq_and_apply_eq hxu y
            ((xorPolicy k f fpHash).altBucket y.1 y.2, y.2)]
    _ = (Fintype.card Y : ℚ≥0) * (2 * ((Fintype.card Y : ℚ≥0) ^ 2)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ = 2 * (Fintype.card Y : ℚ≥0)⁻¹ := by
        have hYne : (Fintype.card Y : ℚ≥0) ≠ 0 := ne_of_gt hYpos
        field_simp [hYne]

/-- **Pairwise-Independent Hash Family AMQ False-Positive Bound (XOR Policy)**:
For any pairwise-independent hash family `h : ι → X → Fin (2^k) × BitVec f`, any stored key set
`S : Finset X`, and any non-member query `u ∉ S`, the false-positive probability under uniform
seed `PMF.uniformOfFintype ι` satisfies
`Pr[∃ x ∈ S, xorCollides (h i) fpHash x u] ≤ 2 * #S / (2^k * 2^f)`. -/
theorem pairwiseIndependent_xor_fpr_le {ι X : Type*} [Fintype ι] [Nonempty ι] {k f : ℕ}
    {h : ι → X → Fin (2 ^ k) × BitVec f} (hh : IsPairwiseIndependentHash h)
    (fpHash : BitVec f → Fin (2 ^ k)) (S : Finset X) {u : X} (hu : u ∉ S) :
    ((PMF.uniformOfFintype ι).toOuterMeasure
        {i : ι | ∃ x ∈ S, xorCollides (h i) fpHash x u}).toReal ≤
      (2 * (S.card : ℝ)) / ((2 ^ k : ℝ) * (2 ^ f : ℝ)) := by
  classical
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have hsub : (Finset.univ.filter fun i : ι => ∃ x ∈ S, xorCollides (h i) fpHash x u) ⊆
      S.biUnion fun x => Finset.univ.filter fun i : ι => xorCollides (h i) fpHash x u := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨x, hxS, hcol⟩ := hi
    exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcol⟩⟩
  have hcard_le : (Finset.univ.filter fun i : ι => ∃ x ∈ S, xorCollides (h i) fpHash x u).card ≤
      ∑ x ∈ S, (Finset.univ.filter fun i : ι => xorCollides (h i) fpHash x u).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    exact_mod_cast this
  have hcard_Y : (Fintype.card (Fin (2 ^ k) × BitVec f) : ℝ) = (2 ^ k : ℝ) * (2 ^ f : ℝ) := by
    simp [Fintype.card_prod, card_bitVec]
  have hfilt_eq : (Finset.univ.filter fun x : ι =>
      x ∈ {i : ι | ∃ x ∈ S, xorCollides (h i) fpHash x u}) =
      Finset.univ.filter fun i : ι => ∃ x ∈ S, xorCollides (h i) fpHash x u := by
    ext i; simp
  rw [hfilt_eq]
  calc ((Finset.univ.filter fun i : ι => ∃ x ∈ S, xorCollides (h i) fpHash x u).card : ℝ) /
        (Fintype.card ι : ℝ)
      ≤ (∑ x ∈ S, ((Finset.univ.filter fun i : ι => xorCollides (h i) fpHash x u).card : ℝ)) /
        (Fintype.card ι : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hι_pos)
        exact_mod_cast hcard_le
    _ = ∑ x ∈ S, (((Finset.univ.filter fun i : ι => xorCollides (h i) fpHash x u).card : ℝ) /
        (Fintype.card ι : ℝ)) := Finset.sum_div _ _ _
    _ ≤ ∑ _x ∈ S, (2 / ((2 ^ k : ℝ) * (2 ^ f : ℝ))) := by
        refine Finset.sum_le_sum fun x hxS => ?_
        have hxu : x ≠ u := fun heq => hu (heq ▸ hxS)
        have hd := dens_xorCollides_le hh fpHash hxu
        have hdR : ((dens {i : ι | xorCollides (h i) fpHash x u} : ℚ≥0) : ℝ) ≤
            ((2 * ((Fintype.card (Fin (2 ^ k) × BitVec f) : ℚ≥0)⁻¹) : ℚ≥0) : ℝ) := by
          exact_mod_cast hd
        simpa only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_mul,
          NNRat.cast_inv, NNRat.cast_ofNat, div_eq_mul_inv, hcard_Y] using hdR
    _ = (2 * (S.card : ℝ)) / ((2 ^ k : ℝ) * (2 ^ f : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Pairwise-Independent Hash Family AMQ False-Positive Bound (Offset + Choice-Bit Policy)**:
Under `offsetPolicy` (Section 4.6.2, `main.tex:507-522`), canonical choice-tagged orbit collisions
occur iff `h i x = h i u` (`offsetPolicy_orbit_eq_iff`). For any pairwise-independent hash family
into `Fin m × BitVec f'`, the false-positive probability for `u ∉ S` is at most
`#S / (m * 2^f')` (which equals `2 * #S / (m * 2^f)` when `f = f' + 1`, compensating for the
1-bit choice-bit width reduction). -/
theorem pairwiseIndependent_offset_fpr_le {ι X : Type*} [Fintype ι] [Nonempty ι] {m f' : ℕ}
    (hm : 0 < m) {h : ι → X → Fin m × BitVec f'} (hh : IsPairwiseIndependentHash h)
    (S : Finset X) {u : X} (hu : u ∉ S) :
    ((PMF.uniformOfFintype ι).toOuterMeasure
        {i : ι | ∃ x ∈ S, h i x = h i u}).toReal ≤
      (S.card : ℝ) / ((m : ℝ) * (2 ^ f' : ℝ)) := by
  classical
  let Y := Fin m × BitVec f'
  have hYpos : (0 : ℚ≥0) < (Fintype.card Y : ℚ≥0) := by
    have : 0 < m * 2 ^ f' := Nat.mul_pos hm (Nat.two_pow_pos f')
    have hc : Fintype.card Y = m * 2 ^ f' := by simp [Y, Fintype.card_prod, card_bitVec]
    rw [hc]
    exact_mod_cast this
  have hι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    exact_mod_cast this
  have hpair : ∀ x ∈ S,
      dens {i : ι | h i x = h i u} ≤ (Fintype.card Y : ℚ≥0)⁻¹ := by
    intro x hxS
    have hxu : x ≠ u := fun heq => hu (heq ▸ hxS)
    have hsub : (Finset.univ.filter fun i : ι => h i x = h i u) ⊆
        Finset.univ.biUnion fun y : Y => Finset.univ.filter fun i : ι => h i x = y ∧ h i u = y := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_biUnion.mpr ⟨h i x, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl, hi.symm⟩⟩
    have hcard_le : (Finset.univ.filter fun i : ι => h i x = h i u).card ≤
        ∑ y : Y, (Finset.univ.filter fun i : ι => h i x = y ∧ h i u = y).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hι_posQ : (0 : ℚ≥0) < (Fintype.card ι : ℚ≥0) := by
      have : 0 < Fintype.card ι := Fintype.card_pos
      exact_mod_cast this
    calc dens {i : ι | h i x = h i u}
        ≤ ∑ y : Y, dens {i : ι | h i x = y ∧ h i u = y} := by
          simp only [Finset.dens, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (le_of_lt hι_posQ)
      _ = ∑ _y : Y, ((Fintype.card Y : ℚ≥0) ^ 2)⁻¹ :=
          Finset.sum_congr rfl fun y _ => hh.dens_filter_apply_eq_and_apply_eq hxu y y
      _ = (Fintype.card Y : ℚ≥0) * ((Fintype.card Y : ℚ≥0) ^ 2)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card Y : ℚ≥0)⁻¹ := by
          have hYne : (Fintype.card Y : ℚ≥0) ≠ 0 := ne_of_gt hYpos
          field_simp [hYne]
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have hfilt_eq : (Finset.univ.filter fun x : ι => x ∈ {i : ι | ∃ x ∈ S, h i x = h i u}) =
      Finset.univ.filter fun i : ι => ∃ x ∈ S, h i x = h i u := by
    ext i; simp
  rw [hfilt_eq]
  have hsub : (Finset.univ.filter fun i : ι => ∃ x ∈ S, h i x = h i u) ⊆
      S.biUnion fun x => Finset.univ.filter fun i : ι => h i x = h i u := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨x, hxS, hcol⟩ := hi
    exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcol⟩⟩
  have hcard_le : (Finset.univ.filter fun i : ι => ∃ x ∈ S, h i x = h i u).card ≤
      ∑ x ∈ S, (Finset.univ.filter fun i : ι => h i x = h i u).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcard_Y : (Fintype.card Y : ℝ) = (m : ℝ) * (2 ^ f' : ℝ) := by
    simp [Y, Fintype.card_prod, card_bitVec]
  calc ((Finset.univ.filter fun i : ι => ∃ x ∈ S, h i x = h i u).card : ℝ) /
        (Fintype.card ι : ℝ)
      ≤ (∑ x ∈ S, ((Finset.univ.filter fun i : ι => h i x = h i u).card : ℝ)) /
        (Fintype.card ι : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hι_pos)
        exact_mod_cast hcard_le
    _ = ∑ x ∈ S, (((Finset.univ.filter fun i : ι => h i x = h i u).card : ℝ) /
        (Fintype.card ι : ℝ)) := Finset.sum_div _ _ _
    _ ≤ ∑ _x ∈ S, (1 / ((m : ℝ) * (2 ^ f' : ℝ))) := by
        refine Finset.sum_le_sum fun x hxS => ?_
        have hdR : ((dens {i : ι | h i x = h i u} : ℚ≥0) : ℝ) ≤
            (((Fintype.card Y : ℚ≥0)⁻¹ : ℚ≥0) : ℝ) := by
          exact_mod_cast hpair x hxS
        simpa only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_inv, one_div,
          hcard_Y] using hdR
    _ = (S.card : ℝ) / ((m : ℝ) * (2 ^ f' : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Unconditional existence of a pairwise-independent Cuckoo hash family into
`Fin (2^k) × BitVec f` over `n`-bit GPU keys `BitVec n`, obtained via
`Cslib.BitString.LinearHash.isPairwiseIndependentHash_affineHash` and
`Cslib.BitString.equivBitVec`. -/
theorem exists_pairwiseIndependent_cuckooHash (n k f : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (h : ι → BitVec n → Fin (2 ^ k) × BitVec f),
      IsPairwiseIndependentHash h := by
  have hcard : Fintype.card (Cslib.BitString (k + f)) = Fintype.card (Fin (2 ^ k) × BitVec f) := by
    simp [Cslib.BitString, Fintype.card_prod, card_bitVec, pow_add]
  let e : Cslib.BitString (k + f) ≃ Fin (2 ^ k) × BitVec f := Fintype.equivOfCardEq hcard
  let ι := (Fin (k + f) → Cslib.BitString n) × Cslib.BitString (k + f)
  have haff := Cslib.BitString.LinearHash.isPairwiseIndependentHash_affineHash (k + f) n
  refine ⟨ι, inferInstance, ⟨(fun _ _ => false, fun _ => false)⟩,
    fun seed x => e (Cslib.BitString.LinearHash.affineHash seed
      (Cslib.BitString.equivBitVec.symm x)), ?_⟩
  constructor
  · intro x y
    have h1 := haff.dens_filter_apply_eq (Cslib.BitString.equivBitVec.symm x) (e.symm y)
    have hset : (Finset.univ.filter fun i : ι =>
        e (Cslib.BitString.LinearHash.affineHash i (Cslib.BitString.equivBitVec.symm x)) = y) =
        Finset.univ.filter fun i : ι =>
          Cslib.BitString.LinearHash.affineHash i (Cslib.BitString.equivBitVec.symm x) =
            e.symm y := by
      ext i
      simp [Equiv.eq_symm_apply]
    rw [hset, h1, hcard]
  · intro x₁ x₂ hx y₁ y₂
    have hx' : Cslib.BitString.equivBitVec.symm x₁ ≠ Cslib.BitString.equivBitVec.symm x₂ :=
      fun heq => hx (Cslib.BitString.equivBitVec.symm.injective heq)
    have h2 := haff.dens_filter_apply_eq_and_apply_eq hx' (e.symm y₁) (e.symm y₂)
    have hset : (Finset.univ.filter fun i : ι =>
        e (Cslib.BitString.LinearHash.affineHash i (Cslib.BitString.equivBitVec.symm x₁)) = y₁ ∧
        e (Cslib.BitString.LinearHash.affineHash i (Cslib.BitString.equivBitVec.symm x₂)) = y₂) =
        Finset.univ.filter fun i : ι =>
          Cslib.BitString.LinearHash.affineHash i (Cslib.BitString.equivBitVec.symm x₁) =
            e.symm y₁ ∧
          Cslib.BitString.LinearHash.affineHash i (Cslib.BitString.equivBitVec.symm x₂) =
            e.symm y₂ := by
      ext i
      simp [Equiv.eq_symm_apply]
    rw [hset, h2, hcard]

end Papers.arxiv_2603_15486
