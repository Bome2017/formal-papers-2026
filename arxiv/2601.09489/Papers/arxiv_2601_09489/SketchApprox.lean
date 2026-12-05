module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Afshani, Rezaul Chowdhury, Inge Li
   Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon, "How many users have been here
   for a long time? Efficient solutions for counting long aggregated visits", arXiv:2601.09489,
   https://arxiv.org/abs/2601.09489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09489.Defs
public import CslibFrontier.Foundations.Data.Finset.Median
public import CslibFrontier.Probability.PairwiseIndependentHash
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Combinatorics.MajorityVote
import CslibFrontier.Probability.PairwiseIndependentHash.Retention
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Density
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Sketch-Based Approximation for `(k, r)`-CLAV (Counterexample & Sharp Repair)

This module formalizes Section 3.2 (`sec:approxsketching`) of `arXiv:2601.09489`:

* **Trailing-zero hashing (`tailZeros`)**: exact binary trailing-zero count on `Fin (2 ^ L)` with
  exact power-of-two level densities (`dens_tailZeros_ge`, `dens_tailZeros_eq`).
* **Algorithm 3 (`regionSketch`) and Algorithm 4 (`mergedSketch`,
  `sketchEstimate`)**: Flajolet–Martin / Count-Min hybrid sketch with
  `M` counters per level and median amplification `medianSketchEstimate` via `Cslib.median`.
* **Deterministic rounding & capping lemmas**: `clavCount_le_scaledLongCount` (`n_{Q,k} ≤ n̂`),
  `scaledLongCount_le_relaxedClavCount` (`n̂ ≤ n_{Q,k}^-`), and cap preservation under region
  merging (`mergedSketch_ge_of_scaledLong`).
* **Formalization Note — Birthday-Paradox Counterexample (`thm_sketch_birthday_counterexample`,
  `thm_sketch_r_eq_one_counterexample`)**:
  The literal statement of Theorem 3.2 (`thm:sketch`, `main.tex:605-632`) claims additive error
  `O(ε n_Q)` with `M = O(1 / ε)` counters per level (via a balls-and-bins maximum-load step on
  `main.tex:625-626`), lists the 3-approximation regime as `ε = O(n_Q / n_{Q,k})` instead of
  `n_{Q,k} / n_Q`, omits `r ≥ 2` (at `r = 1`, `r^2 - r = 0`), and omits the factor `r` from
  query time (`main.tex:609` vs. `main.tex:630`). We prove under standard Lean axioms that on a
  concrete `r = 2, k = 4` family with `n_{Q,k} = n_{Q,k}^- = 0`, `M = 1 / ε` counters, and
  standard 2-wise independent uniform hash families, birthday-paradox collisions at level
  `2^ℓ = Θ(√ε · n_Q)` force `sketchEstimate` (and its median over `2 t` repetitions) to exceed
  `3 n_{Q,k}^- + C ε n_Q` with probability `≥ 1 - δ` for any fixed constant `C > 0`.
* **Sharp Repaired Theorem 3.2 (`thm_sketch`, `thm_sketch_invEps`, `thm_sketch_invEpsSq`)**:
  For `r ≥ 2`, `M ≥ 1` counters per level, ANY 2-wise independent hash families `h` and `g`, and
  `2 t` median-boosted repetitions with `t ≥ 25 · ln(2 / δ)`:
  with probability at least `1 - δ`,
  `n_{Q,k} / 3 ≤ n̂_Q ≤ max(3 n_{Q,k}^-, 4 n_Q / √M) ≤ 3 n_{Q,k}^- + 4 n_Q / √M`.
  - With `M = ⌈1 / ε⌉` counters (`O(m ε⁻¹ log n log r log(1/δ))` bits,
    `O(r ε⁻¹ log n log(1/δ))` query time), the sharp additive error is `4 √ε · n_Q` (and exact
    3-approximation whenever `ε ≤ (9 / 16) · (n_{Q,k}^- / n_Q)^2`).
  - With `M = ⌈16 / ε²⌉` counters (`O(m ε⁻² log n log r log(1/δ))` bits,
    `O(r ε⁻² log n log(1/δ))` query time), the additive error matches the paper's `ε n_Q`
    (and exact 3-approximation whenever `ε ≤ 3 n_{Q,k}^- / n_Q`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib Cslib.Probability
open scoped BigOperators

/-! ### Binary Trailing Zeros and Exact Densities on `Fin (2 ^ L)` -/

/-- Number of trailing zeros of an `L`-bit integer `x : Fin (2 ^ L)` (`tail(0) = L`, and for
`x > 0`, the largest `ℓ ≤ L` such that `2 ^ ℓ ∣ x`). -/
def tailZeros (L : ℕ) (x : Fin (2 ^ L)) : ℕ :=
  ((Finset.range (L + 1)).filter fun ℓ => 2 ^ ℓ ∣ x.val).max'
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ L), by simp⟩⟩

/-- `tailZeros L x` always lies in `{0, …, L}`. -/
theorem tailZeros_le (L : ℕ) (x : Fin (2 ^ L)) : tailZeros L x ≤ L := by
  have hmem := max'_mem ((Finset.range (L + 1)).filter fun ℓ => 2 ^ ℓ ∣ x.val)
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ L), by simp⟩⟩
  exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hmem).1)

/-- `2 ^ (tailZeros L x)` divides `x.val`. -/
theorem two_pow_tailZeros_dvd (L : ℕ) (x : Fin (2 ^ L)) : 2 ^ tailZeros L x ∣ x.val := by
  have hmem := max'_mem ((Finset.range (L + 1)).filter fun ℓ => 2 ^ ℓ ∣ x.val)
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ L), by simp⟩⟩
  exact (mem_filter.mp hmem).2

/-- Divisibility characterization: for `ℓ ≤ L`, `ℓ ≤ tailZeros L x ↔ 2 ^ ℓ ∣ x.val`. -/
theorem le_tailZeros_iff {L ℓ : ℕ} (hℓ : ℓ ≤ L) (x : Fin (2 ^ L)) :
    ℓ ≤ tailZeros L x ↔ 2 ^ ℓ ∣ x.val := by
  constructor
  · intro h
    exact (Nat.pow_dvd_pow 2 h).trans (two_pow_tailZeros_dvd L x)
  · intro hdvd
    exact le_max' _ ℓ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hℓ), hdvd⟩)

/-- Exact characterization of `tailZeros L x = ℓ` for `ℓ < L`. -/
theorem tailZeros_eq_iff {L ℓ : ℕ} (hℓ : ℓ < L) (x : Fin (2 ^ L)) :
    tailZeros L x = ℓ ↔ 2 ^ ℓ ∣ x.val ∧ ¬ (2 ^ (ℓ + 1) ∣ x.val) := by
  rw [← le_tailZeros_iff (Nat.le_of_lt hℓ), ← le_tailZeros_iff hℓ]
  omega

/-- The subset of `L`-bit numbers with at least `ℓ` trailing zeros. -/
def tailGeSet (L ℓ : ℕ) : Finset (Fin (2 ^ L)) :=
  univ.filter fun x => ℓ ≤ tailZeros L x

/-- The subset of `L`-bit numbers with exactly `ℓ` trailing zeros. -/
def tailEqSet (L ℓ : ℕ) : Finset (Fin (2 ^ L)) :=
  univ.filter fun x => tailZeros L x = ℓ

/-- Membership characterization of `tailEqSet L ℓ`. -/
theorem mem_tailEqSet_iff (L ℓ : ℕ) (x : Fin (2 ^ L)) :
    x ∈ tailEqSet L ℓ ↔ tailZeros L x = ℓ := by
  simp [tailEqSet]

/-- Exact cardinality of `tailGeSet L ℓ`: `2 ^ (L - ℓ)` for `ℓ ≤ L`. -/
theorem card_tailGeSet {L ℓ : ℕ} (hℓ : ℓ ≤ L) : (tailGeSet L ℓ).card = 2 ^ (L - ℓ) := by
  have hmul : 2 ^ (L - ℓ) * 2 ^ ℓ = 2 ^ L := by
    rw [← pow_add, Nat.sub_add_cancel hℓ]
  refine Finset.card_bij (fun x _ => (⟨x.val / 2 ^ ℓ, by
      have hx : x.val < 2 ^ (L - ℓ) * 2 ^ ℓ := hmul.symm ▸ x.isLt
      exact Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin (2 ^ (L - ℓ))))
    (fun _ _ => mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ heq => by
      have hd1 : 2 ^ ℓ ∣ x₁.val := (le_tailZeros_iff hℓ x₁).mp (mem_filter.mp hx₁).2
      have hd2 : 2 ^ ℓ ∣ x₂.val := (le_tailZeros_iff hℓ x₂).mp (mem_filter.mp hx₂).2
      have hdiv : x₁.val / 2 ^ ℓ = x₂.val / 2 ^ ℓ := Fin.mk.inj heq
      have hval : x₁.val = x₂.val := by
        rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, hdiv]
      exact Fin.ext hval)
    (fun q _ => by
      have hlt : q.val * 2 ^ ℓ < 2 ^ L := by
        rw [← hmul]
        exact Nat.mul_lt_mul_of_pos_right q.isLt (Nat.two_pow_pos ℓ)
      refine ⟨⟨q.val * 2 ^ ℓ, hlt⟩, ?_, ?_⟩
      · rw [tailGeSet, mem_filter]
        exact ⟨mem_univ _, (le_tailZeros_iff hℓ _).mpr ⟨q.val, mul_comm _ _⟩⟩
      · exact Fin.ext (Nat.mul_div_cancel q.val (Nat.two_pow_pos ℓ))) |>.trans (by simp)

/-- Exact density of `tailGeSet L ℓ` in `Fin (2 ^ L)` is `2 ^ (-ℓ)`. -/
theorem card_tailGeSet_div {L ℓ : ℕ} (hℓ : ℓ ≤ L) :
    ((tailGeSet L ℓ).card : ℝ) / Fintype.card (Fin (2 ^ L)) = ((2 : ℝ) ^ ℓ)⁻¹ := by
  rw [card_tailGeSet hℓ, Fintype.card_fin]
  have hmul : (2 : ℝ) ^ (L - ℓ) * (2 : ℝ) ^ ℓ = (2 : ℝ) ^ L := by
    rw [← pow_add, Nat.sub_add_cancel hℓ]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  push_cast
  field_simp [hpos.ne', hpos2.ne']
  linarith

/-- Exact cardinality of `tailEqSet L ℓ`: `2 ^ (L - ℓ - 1)` for `ℓ < L`. -/
theorem card_tailEqSet {L ℓ : ℕ} (hℓ : ℓ < L) : (tailEqSet L ℓ).card = 2 ^ (L - ℓ - 1) := by
  have hsub : tailGeSet L (ℓ + 1) ⊆ tailGeSet L ℓ := fun x hx => by
    simp only [tailGeSet, mem_filter, mem_univ, true_and] at hx ⊢
    omega
  have hsdiff : tailEqSet L ℓ = tailGeSet L ℓ \ tailGeSet L (ℓ + 1) := by
    ext x
    simp only [tailEqSet, tailGeSet, mem_sdiff, mem_filter, mem_univ, true_and]
    omega
  rw [hsdiff, card_sdiff_of_subset hsub, card_tailGeSet (Nat.le_of_lt hℓ), card_tailGeSet hℓ]
  set k := L - ℓ - 1
  have h1 : L - ℓ = k + 1 := by omega
  have h2 : L - (ℓ + 1) = k := by omega
  rw [h1, h2, pow_succ]
  omega

/-- Exact density of `tailEqSet L ℓ` in `Fin (2 ^ L)` is `2 ^ (-(ℓ + 1))`. -/
theorem card_tailEqSet_div {L ℓ : ℕ} (hℓ : ℓ < L) :
    ((tailEqSet L ℓ).card : ℝ) / Fintype.card (Fin (2 ^ L)) = ((2 : ℝ) ^ (ℓ + 1))⁻¹ := by
  rw [card_tailEqSet hℓ, Fintype.card_fin]
  have hmul : (2 : ℝ) ^ (L - ℓ - 1) * (2 : ℝ) ^ (ℓ + 1) = (2 : ℝ) ^ L := by
    rw [← pow_add]
    congr 1
    omega
  have hpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by positivity
  push_cast
  field_simp [hpos.ne', hpos2.ne']
  linarith

/-! ### Algorithms 3 & 4: Hybrid Flajolet–Martin / Count-Min Sketch -/

namespace CLAVInstance

variable {n m : ℕ} (inst : CLAVInstance n m)

/-- Scaled integer counter increment `c_{i,j} = ⌊τ_{i,j} r^2 / k⌋` in Algorithm 3
(`main.tex:574`; automatically `0` when `τ_{i,j} < k / r^2`). -/
noncomputable def scaledContrib (r : ℕ) (k : ℝ) (i : Fin n) (j : Fin m) : ℕ :=
  ⌊inst.time i j * (r : ℝ) ^ 2 / k⌋₊

/-- Predicate for `(r^2 - r)`-long users (`main.tex:612-613`):
`∑_{r_j ∈ Q} ⌊τ_{i,j} r^2 / k⌋ ≥ r^2 - r`. -/
def IsScaledLong (Q : Finset (Fin m)) (r : ℕ) (k : ℝ) (i : Fin n) : Prop :=
  r ^ 2 - r ≤ ∑ j ∈ Q, inst.scaledContrib r k i j

/-- The finite set of `(r^2 - r)`-long users for query `Q`. -/
noncomputable def scaledLongUsers (Q : Finset (Fin m)) (r : ℕ) (k : ℝ) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => inst.IsScaledLong Q r k i

/-- Count `n̂` of `(r^2 - r)`-long users (`main.tex:616`). -/
noncomputable def scaledLongCount (Q : Finset (Fin m)) (r : ℕ) (k : ℝ) : ℕ :=
  (inst.scaledLongUsers Q r k).card

/-- Every user with aggregate time `≥ k` is `(r^2 - r)`-long (`main.tex:614`): `n_{Q,k} ≤ n̂`. -/
theorem clavCount_le_scaledLongCount {Q : Finset (Fin m)} {r : ℕ} (hQ : Q.card = r)
    {k : ℝ} (hk : 0 < k) :
    inst.clavCount Q k ≤ inst.scaledLongCount Q r k := by
  classical
  rw [inst.clavCount_eq_card_qualifyingUsers, scaledLongCount]
  refine card_le_card fun i hi => ?_
  rw [mem_qualifyingUsers_iff] at hi
  rw [scaledLongUsers, mem_filter]
  refine ⟨mem_univ _, ?_⟩
  unfold IsScaledLong
  have hsum : (r : ℝ) ^ 2 < (∑ j ∈ Q, inst.scaledContrib r k i j : ℝ) + r := by
    have hlt : ∀ j ∈ Q, inst.time i j * (r : ℝ) ^ 2 / k < (inst.scaledContrib r k i j : ℝ) + 1 :=
      fun j _ => Nat.lt_floor_add_one _
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have hQempty : Q = ∅ := card_eq_zero.mp hQ
      subst hQempty
      rw [inst.aggTime_empty] at hi
      linarith
    · have hQne : Q.Nonempty := Finset.card_pos.mp (hQ.symm ▸ hrpos)
      calc (r : ℝ) ^ 2
          = k * (r : ℝ) ^ 2 / k := by field_simp [hk.ne']
        _ ≤ inst.aggTime i Q * (r : ℝ) ^ 2 / k := by gcongr
        _ = ∑ j ∈ Q, inst.time i j * (r : ℝ) ^ 2 / k := by
            rw [inst.aggTime_eq_sum, Finset.sum_mul, Finset.sum_div]
        _ < ∑ j ∈ Q, ((inst.scaledContrib r k i j : ℝ) + 1) :=
            Finset.sum_lt_sum_of_nonempty hQne hlt
        _ = (∑ j ∈ Q, (inst.scaledContrib r k i j : ℝ)) + r := by
            rw [Finset.sum_add_distrib, sum_const, hQ, nsmul_eq_mul, mul_one]
  have hnat : r ^ 2 < (∑ j ∈ Q, inst.scaledContrib r k i j) + r := by
    exact_mod_cast (by simpa [Nat.cast_sum] using hsum :
      ((r ^ 2 : ℕ) : ℝ) < (((∑ j ∈ Q, inst.scaledContrib r k i j) + r : ℕ) : ℝ))
  omega

/-- Every `(r^2 - r)`-long user has aggregate time at least `k(1 - 1/r)` (`main.tex:616`):
`n̂ ≤ n_{Q,k}^-`. -/
theorem scaledLongCount_le_relaxedClavCount (Q : Finset (Fin m)) {r : ℕ} (hr : 1 ≤ r)
    {k : ℝ} (hk : 0 < k) :
    inst.scaledLongCount Q r k ≤ inst.clavCount Q (k * (1 - 1 / (r : ℝ))) := by
  classical
  rw [inst.clavCount_eq_card_qualifyingUsers, scaledLongCount]
  refine card_le_card fun i hi => ?_
  rw [scaledLongUsers, mem_filter] at hi
  rw [mem_qualifyingUsers_iff]
  have hlong : r ^ 2 - r ≤ ∑ j ∈ Q, inst.scaledContrib r k i j := hi.2
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hle_sub : (r : ℝ) ^ 2 - r ≤ ∑ j ∈ Q, (inst.scaledContrib r k i j : ℝ) := by
    have hrr : r ≤ r ^ 2 := by nlinarith
    have := (Nat.cast_le (α := ℝ)).mpr hlong
    rw [Nat.cast_sub hrr, Nat.cast_pow, Nat.cast_sum] at this
    exact this
  have hfloor : ∑ j ∈ Q, (inst.scaledContrib r k i j : ℝ) ≤
      inst.aggTime i Q * (r : ℝ) ^ 2 / k := by
    rw [inst.aggTime_eq_sum, Finset.sum_mul, Finset.sum_div]
    refine sum_le_sum fun j _ => ?_
    exact Nat.floor_le (div_nonneg (mul_nonneg (inst.time_nonneg i j) (sq_nonneg _)) hk.le)
  have hcomb : (r : ℝ) ^ 2 - r ≤ inst.aggTime i Q * (r : ℝ) ^ 2 / k := hle_sub.trans hfloor
  have hmul := mul_le_mul_of_nonneg_right hcomb (div_nonneg hk.le (sq_nonneg (r : ℝ)))
  have hlhs : ((r : ℝ) ^ 2 - r) * (k / (r : ℝ) ^ 2) = k * (1 - 1 / (r : ℝ)) := by
    field_simp [hrpos.ne']
  have hrhs : inst.aggTime i Q * (r : ℝ) ^ 2 / k * (k / (r : ℝ) ^ 2) = inst.aggTime i Q := by
    field_simp [hrpos.ne', hk.ne']
  linarith

/-- **Algorithm 3 (`alg:sketch`, `main.tex:568-580`)**: region sketch `V_{ℓ, j}[b]` for region `j`,
level `ℓ : Fin (L + 1)`, and bucket `b : Fin M`, capped at `r^2`. -/
noncomputable def regionSketch {L M : ℕ} (r : ℕ) (k : ℝ)
    (h : Fin n → Fin (2 ^ L)) (g : Fin (L + 1) → Fin n → Fin M)
    (j : Fin m) (ℓ : Fin (L + 1)) (b : Fin M) : ℕ :=
  min (r ^ 2)
    (∑ i ∈ univ.filter (fun i => tailZeros L (h i) = ℓ.val ∧ g ℓ i = b),
      inst.scaledContrib r k i j)

/-- **Algorithm 4 (`alg:sketchquery`, lines 1-3, `main.tex:595-598`)**: merged sketch counter
`Ṽ_ℓ[b] = min(r^2, ∑_{j ∈ Q} V_{ℓ, j}[b])`. -/
noncomputable def mergedSketch {L M : ℕ} (r : ℕ) (k : ℝ)
    (h : Fin n → Fin (2 ^ L)) (g : Fin (L + 1) → Fin n → Fin M)
    (Q : Finset (Fin m)) (ℓ : Fin (L + 1)) (b : Fin M) : ℕ :=
  min (r ^ 2) (∑ j ∈ Q, inst.regionSketch r k h g j ℓ b)

/-- **Algorithm 4 (`alg:sketchquery`, lines 4-5, `main.tex:599-600`)**: single-copy estimate
`n̂_Q = 2 ^ ℓ̃` where `ℓ̃` is the largest level having a counter `≥ r^2 - r` (and `0` if no counter
reaches `r^2 - r`). -/
noncomputable def sketchEstimate {L M : ℕ} (r : ℕ) (k : ℝ)
    (h : Fin n → Fin (2 ^ L)) (g : Fin (L + 1) → Fin n → Fin M)
    (Q : Finset (Fin m)) : ℝ := by
  classical
  let active : Finset (Fin (L + 1)) :=
    univ.filter fun ℓ => ∃ b : Fin M, r ^ 2 - r ≤ inst.mergedSketch r k h g Q ℓ b
  exact if hne : active.Nonempty then (2 : ℝ) ^ (active.max' hne).val else 0

/-- Semantic formula for `scaledContrib`. -/
theorem scaledContrib_eq (r : ℕ) (k : ℝ) (i : Fin n) (j : Fin m) :
    inst.scaledContrib r k i j = ⌊inst.time i j * (r : ℝ) ^ 2 / k⌋₊ := by rfl

/-- Semantic formula for `regionSketch`. -/
theorem regionSketch_eq {L M : ℕ} (r : ℕ) (k : ℝ)
    (h : Fin n → Fin (2 ^ L)) (g : Fin (L + 1) → Fin n → Fin M)
    (j : Fin m) (ℓ : Fin (L + 1)) (b : Fin M) :
    inst.regionSketch r k h g j ℓ b =
      min (r ^ 2)
        (∑ i ∈ univ.filter (fun i => tailZeros L (h i) = ℓ.val ∧ g ℓ i = b),
          inst.scaledContrib r k i j) := by rfl

/-- Semantic formula for `mergedSketch`. -/
theorem mergedSketch_eq {L M : ℕ} (r : ℕ) (k : ℝ)
    (h : Fin n → Fin (2 ^ L)) (g : Fin (L + 1) → Fin n → Fin M)
    (Q : Finset (Fin m)) (ℓ : Fin (L + 1)) (b : Fin M) :
    inst.mergedSketch r k h g Q ℓ b =
      min (r ^ 2) (∑ j ∈ Q, inst.regionSketch r k h g j ℓ b) := by rfl

/-- If some bucket `b` at level `ℓ` reaches `r ^ 2 - r`, then `2 ^ ℓ.val ≤ sketchEstimate`. -/
theorem two_pow_le_sketchEstimate_of_mergedSketch {L M : ℕ} {Q : Finset (Fin m)} {r : ℕ} {k : ℝ}
    (h : Fin n → Fin (2 ^ L)) (g : Fin (L + 1) → Fin n → Fin M)
    {ℓ : Fin (L + 1)} {b : Fin M} (hb : r ^ 2 - r ≤ inst.mergedSketch r k h g Q ℓ b) :
    (2 : ℝ) ^ ℓ.val ≤ inst.sketchEstimate r k h g Q := by
  classical
  have hmem : ℓ ∈ univ.filter (fun ℓ' : Fin (L + 1) =>
      ∃ b' : Fin M, r ^ 2 - r ≤ inst.mergedSketch r k h g Q ℓ' b') :=
    mem_filter.mpr ⟨mem_univ ℓ, b, hb⟩
  have hne : (univ.filter fun ℓ' : Fin (L + 1) =>
      ∃ b' : Fin M, r ^ 2 - r ≤ inst.mergedSketch r k h g Q ℓ' b').Nonempty := ⟨ℓ, hmem⟩
  unfold sketchEstimate
  dsimp only
  simp only [hne, ↓reduceDIte]
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (Fin.le_iff_val_le_val.mp (le_max' _ ℓ hmem))

/-- `sketchEstimate` is always bounded above by `2 ^ L`. -/
theorem sketchEstimate_le_two_pow {L M : ℕ} (r : ℕ) (k : ℝ)
    (h : Fin n → Fin (2 ^ L)) (g : Fin (L + 1) → Fin n → Fin M) (Q : Finset (Fin m)) :
    inst.sketchEstimate r k h g Q ≤ (2 : ℝ) ^ L := by
  classical
  unfold sketchEstimate
  dsimp only
  split_ifs with hne
  · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.lt_succ_iff.mp (Finset.max' _ hne).isLt)
  · positivity

/-- Capping partial sums at `c` cannot lower the capped total below `min c (∑ f)`. -/
private theorem min_sum_min_ge {α : Type*} (s : Finset α) (c : ℕ) (f : α → ℕ) :
    min c (∑ x ∈ s, f x) ≤ min c (∑ x ∈ s, min c (f x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have h1 : min c (f a) + min c (∑ x ∈ s, min c (f x)) ≤
        min c (f a) + ∑ x ∈ s, min c (f x) := Nat.add_le_add_left (min_le_right _ _) _
    have h2 : min c (f a + ∑ x ∈ s, f x) ≤ min c (f a) + min c (∑ x ∈ s, f x) := by omega
    have h3 : min c (f a + ∑ x ∈ s, f x) ≤ min c (f a) + min c (∑ x ∈ s, min c (f x)) :=
      h2.trans (Nat.add_le_add_left ih _)
    exact le_min (min_le_left _ _) (h3.trans h1)

/-- Any `(r^2 - r)`-long user `i` drives counter `Ṽ_{ℓ_i}[g_{ℓ_i}(i)]` to at least `r^2 - r`
(`main.tex:615`). -/
theorem mergedSketch_ge_of_scaledLong {L M : ℕ} {Q : Finset (Fin m)} {r : ℕ} {k : ℝ}
    (h : Fin n → Fin (2 ^ L)) (g : Fin (L + 1) → Fin n → Fin M)
    {i : Fin n} (hi : i ∈ inst.scaledLongUsers Q r k) :
    let ℓ : Fin (L + 1) := ⟨tailZeros L (h i), Nat.lt_succ_of_le (tailZeros_le L (h i))⟩
    r ^ 2 - r ≤ inst.mergedSketch r k h g Q ℓ (g ℓ i) := by
  classical
  dsimp only
  set ℓ : Fin (L + 1) := ⟨tailZeros L (h i), Nat.lt_succ_of_le (tailZeros_le L (h i))⟩
  have hlong : r ^ 2 - r ≤ ∑ j ∈ Q, inst.scaledContrib r k i j := (mem_filter.mp hi).2
  have hle_reg : ∀ j ∈ Q, min (r ^ 2) (inst.scaledContrib r k i j) ≤
      inst.regionSketch r k h g j ℓ (g ℓ i) := by
    intro j _
    unfold regionSketch
    refine min_le_min_left (r ^ 2) ?_
    exact single_le_sum (f := fun u => inst.scaledContrib r k u j)
      (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ i, rfl, rfl⟩)
  calc r ^ 2 - r
      = min (r ^ 2) (r ^ 2 - r) := (min_eq_right (Nat.sub_le _ _)).symm
    _ ≤ min (r ^ 2) (∑ j ∈ Q, inst.scaledContrib r k i j) := min_le_min_left _ hlong
    _ ≤ min (r ^ 2) (∑ j ∈ Q, min (r ^ 2) (inst.scaledContrib r k i j)) :=
        min_sum_min_ge Q (r ^ 2) _
    _ ≤ inst.mergedSketch r k h g Q ℓ (g ℓ i) :=
        min_le_min_left _ (sum_le_sum hle_reg)

/-- Every `(r^2 - r)`-long user gives a lower bound `2 ^ tailZeros L (h i) ≤ sketchEstimate`. -/
theorem two_pow_tailZeros_le_sketchEstimate {L M : ℕ} {Q : Finset (Fin m)} {r : ℕ} {k : ℝ}
    (h : Fin n → Fin (2 ^ L)) (g : Fin (L + 1) → Fin n → Fin M)
    {i : Fin n} (hi : i ∈ inst.scaledLongUsers Q r k) :
    (2 : ℝ) ^ tailZeros L (h i) ≤ inst.sketchEstimate r k h g Q :=
  inst.two_pow_le_sketchEstimate_of_mergedSketch h g
    (inst.mergedSketch_ge_of_scaledLong h g hi)

/-- Upper bound on a merged counter by the uncapped sum of contributions of hashing users. -/
theorem mergedSketch_le_sum_users {L M : ℕ} {Q : Finset (Fin m)} {r : ℕ} {k : ℝ}
    (h : Fin n → Fin (2 ^ L)) (g : Fin (L + 1) → Fin n → Fin M)
    (ℓ : Fin (L + 1)) (b : Fin M) :
    inst.mergedSketch r k h g Q ℓ b ≤
      ∑ i ∈ (inst.queryUsers Q).filter (fun i => tailZeros L (h i) = ℓ.val ∧ g ℓ i = b),
        ∑ j ∈ Q, inst.scaledContrib r k i j := by
  classical
  calc inst.mergedSketch r k h g Q ℓ b
      ≤ ∑ j ∈ Q, inst.regionSketch r k h g j ℓ b := min_le_right _ _
    _ ≤ ∑ j ∈ Q, ∑ i ∈ univ.filter (fun i => tailZeros L (h i) = ℓ.val ∧ g ℓ i = b),
          inst.scaledContrib r k i j :=
        sum_le_sum fun j _ => min_le_right _ _
    _ = ∑ i ∈ univ.filter (fun i => tailZeros L (h i) = ℓ.val ∧ g ℓ i = b),
          ∑ j ∈ Q, inst.scaledContrib r k i j := sum_comm
    _ = ∑ i ∈ (inst.queryUsers Q).filter (fun i => tailZeros L (h i) = ℓ.val ∧ g ℓ i = b),
          ∑ j ∈ Q, inst.scaledContrib r k i j := by
        symm
        refine sum_subset (fun i hi => by
          rw [mem_filter] at hi ⊢
          exact ⟨mem_univ i, hi.2⟩) fun i hi hnot => ?_
        have hnotQ : i ∉ inst.queryUsers Q := fun hq =>
          hnot (mem_filter.mpr ⟨hq, (mem_filter.mp hi).2⟩)
        refine sum_eq_zero fun j hj => ?_
        have ht0 : inst.time i j = 0 := by
          have hle0 : ¬ 0 < inst.time i j := fun hp =>
            hnotQ ((inst.mem_queryUsers_iff Q i).mpr ⟨j, hj, hp⟩)
          exact le_antisymm (not_lt.mp hle0) (inst.time_nonneg i j)
        simp [scaledContrib, ht0]

/-- If `r ≥ 2`, no `(r^2 - r)`-long user lands at level `ℓ`, and no two distinct users of
`queryUsers Q` collide at level `ℓ` under `g ℓ`, then every counter at level `ℓ` is strictly
below `r^2 - r`. -/
theorem mergedSketch_lt_of_no_long_no_collision {L M : ℕ} {Q : Finset (Fin m)}
    {r : ℕ} (hr : 2 ≤ r) {k : ℝ}
    (h : Fin n → Fin (2 ^ L)) (g : Fin (L + 1) → Fin n → Fin M) (ℓ : Fin (L + 1))
    (hnoLong : ∀ i ∈ inst.scaledLongUsers Q r k, tailZeros L (h i) ≠ ℓ.val)
    (hnoColl : ∀ u ∈ inst.queryUsers Q, ∀ v ∈ inst.queryUsers Q, u ≠ v →
      tailZeros L (h u) = ℓ.val → tailZeros L (h v) = ℓ.val → g ℓ u ≠ g ℓ v)
    (b : Fin M) :
    inst.mergedSketch r k h g Q ℓ b < r ^ 2 - r := by
  classical
  have hthresh_pos : 0 < r ^ 2 - r := by
    have : r < r ^ 2 := by nlinarith
    omega
  set bucket := (inst.queryUsers Q).filter fun i => tailZeros L (h i) = ℓ.val ∧ g ℓ i = b
  have hle : inst.mergedSketch r k h g Q ℓ b ≤
      ∑ i ∈ bucket, ∑ j ∈ Q, inst.scaledContrib r k i j := by
    convert inst.mergedSketch_le_sum_users (Q := Q) (r := r) (k := k) h g ℓ b
  rcases bucket.eq_empty_or_nonempty with hemp | ⟨u, hu⟩
  · rw [hemp, sum_empty] at hle
    omega
  · have hsing : bucket = {u} := by
      ext v
      simp only [mem_singleton]
      constructor
      · intro hv
        by_contra hne
        have hu' := mem_filter.mp hu
        have hv' := mem_filter.mp hv
        exact hnoColl v hv'.1 u hu'.1 hne hv'.2.1 hu'.2.1 (hv'.2.2.trans hu'.2.2.symm)
      · rintro rfl; exact hu
    rw [hsing, sum_singleton] at hle
    have hu_not_long : u ∉ inst.scaledLongUsers Q r k := fun hL =>
      hnoLong u hL (mem_filter.mp hu).2.1
    rw [scaledLongUsers, mem_filter] at hu_not_long
    have hlt : ∑ j ∈ Q, inst.scaledContrib r k u j < r ^ 2 - r := by
      have : ¬ inst.IsScaledLong Q r k u := fun h' => hu_not_long ⟨mem_univ u, h'⟩
      unfold IsScaledLong at this
      omega
    exact lt_of_le_of_lt hle hlt

end CLAVInstance

/-! ### Probabilistic Primitives: Paley–Zygmund, Pairwise Collisions, and Two-Sided Median -/

/-- **Paley–Zygmund lower tail for pairwise independent retention**: for any pairwise independent
hash family `h : ι → X → Y`, nonempty set `S`, and target `B` with mean `μ = #S · (#B / |Y|) > 0`,
the fraction of seeds missing `B` completely is at most `1 / (1 + μ)`. -/
theorem dens_miss_le_inv_one_add_mean {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    {h : ι → X → Y} (hh : IsPairwiseIndependentHash h) (S : Finset X) (B : Finset Y)
    (hpos : 0 < (S.card : ℝ) * ((B.card : ℝ) / Fintype.card Y)) :
    (dens {i : ι | ∀ x ∈ S, h i x ∉ B} : ℝ) ≤
      (1 + (S.card : ℝ) * ((B.card : ℝ) / Fintype.card Y))⁻¹ := by
  classical
  have hS_ne : S.Nonempty := card_pos.mp (by
    by_contra h0
    have : S.card = 0 := Nat.eq_zero_of_not_pos h0
    simp [this] at hpos)
  have hB_ne : B.Nonempty := card_pos.mp (by
    by_contra h0
    have : B.card = 0 := Nat.eq_zero_of_not_pos h0
    simp [this] at hpos)
  obtain ⟨x₀, _⟩ := hS_ne
  obtain ⟨y₀, _⟩ := hB_ne
  have : Nonempty ι := hh.nonempty x₀ y₀
  set μ : ℝ := (S.card : ℝ) * ((B.card : ℝ) / Fintype.card Y)
  let Z : ι → ℝ := fun i => (#{x ∈ S | h i x ∈ B} : ℝ)
  let hit : Finset ι := univ.filter fun i => ∃ x ∈ S, h i x ∈ B
  let miss : Finset ι := univ.filter fun i => ∀ x ∈ S, h i x ∉ B
  have hmean : 𝔼 i, Z i = μ := hh.expect_card_filter_apply_mem S B
  have hvar : 𝔼 i, (Z i - μ) ^ 2 = μ * (1 - (B.card : ℝ) / Fintype.card Y) :=
    hh.expect_card_filter_apply_mem_sub_sq S B
  have hZ2 : 𝔼 i, (Z i) ^ 2 ≤ μ ^ 2 + μ := by
    have hsq : 𝔼 i, (Z i - μ) ^ 2 = (𝔼 i, (Z i) ^ 2) - μ ^ 2 := by
      have hexp : ∀ i, (Z i - μ) ^ 2 = (Z i) ^ 2 - 2 * μ * Z i + μ ^ 2 := fun i => by ring
      simp_rw [hexp, Finset.expect_add_distrib, Finset.expect_sub_distrib,
        ← Finset.mul_expect, hmean, Fintype.expect_const]
      ring
    have hp_nn : 0 ≤ (B.card : ℝ) / Fintype.card Y := by positivity
    nlinarith [mul_le_of_le_one_right hpos.le (sub_le_self (1 : ℝ) hp_nn)]
  -- Cauchy–Schwarz on `Z i = Z i * 1_{i ∈ hit}`
  have hCS : (∑ i : ι, Z i) ^ 2 ≤ (∑ i : ι, (Z i) ^ 2) * (hit.card : ℝ) := by
    have hsum_hit : ∑ i : ι, Z i = ∑ i ∈ hit, Z i := by
      symm
      refine sum_subset (subset_univ _) fun i _ hnot => ?_
      have hzero : #{x ∈ S | h i x ∈ B} = 0 := card_eq_zero.mpr (by
        ext x
        simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hx hxB
        exact hnot (mem_filter.mpr ⟨mem_univ i, x, hx, hxB⟩))
      simp [Z, hzero]
    rw [hsum_hit]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq hit Z (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at hcs
    have hle_all : ∑ i ∈ hit, (Z i) ^ 2 ≤ ∑ i : ι, (Z i) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    exact hcs.trans (mul_le_mul_of_nonneg_right hle_all (Nat.cast_nonneg _))
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hhit_ge : μ / (1 + μ) ≤ (hit.card : ℝ) / Fintype.card ι := by
    have hsumZ : ∑ i : ι, Z i = Fintype.card ι * μ := by
      rw [← hmean, Fintype.expect_eq_sum_div_card]
      field_simp [hcard_pos.ne']
    have hsumZ2 : ∑ i : ι, (Z i) ^ 2 ≤ Fintype.card ι * (μ ^ 2 + μ) := by
      have h1 : (∑ i : ι, (Z i) ^ 2) / Fintype.card ι = 𝔼 i, (Z i) ^ 2 :=
        (Fintype.expect_eq_sum_div_card _).symm
      rw [← h1, div_le_iff₀ hcard_pos] at hZ2
      linarith
    have h1 : (Fintype.card ι : ℝ) ^ 2 * μ ^ 2 ≤
        Fintype.card ι * (μ ^ 2 + μ) * (hit.card : ℝ) := by
      calc (Fintype.card ι : ℝ) ^ 2 * μ ^ 2
          = (∑ i : ι, Z i) ^ 2 := by rw [hsumZ]; ring
        _ ≤ (∑ i : ι, (Z i) ^ 2) * (hit.card : ℝ) := hCS
        _ ≤ Fintype.card ι * (μ ^ 2 + μ) * (hit.card : ℝ) :=
            mul_le_mul_of_nonneg_right hsumZ2 (Nat.cast_nonneg _)
    rw [div_le_div_iff₀ (by positivity) hcard_pos]
    have h2 : (Fintype.card ι : ℝ) * μ * (Fintype.card ι * μ) ≤
        (Fintype.card ι * μ) * ((1 + μ) * (hit.card : ℝ)) := by nlinarith
    have h3 : Fintype.card ι * μ ≤ (1 + μ) * (hit.card : ℝ) :=
      le_of_mul_le_mul_left h2 (mul_pos hcard_pos hpos)
    linarith
  have hcompl : hitᶜ = miss := by
    ext i
    simp [hit, miss]
  have hmiss_eq : (dens miss : ℝ) = 1 - (hit.card : ℝ) / Fintype.card ι := by
    rw [nnratCast_dens, ← hcompl]
    have hc : (hitᶜ.card : ℝ) + (hit.card : ℝ) = Fintype.card ι := by
      exact_mod_cast card_compl_add_card hit
    field_simp [hcard_pos.ne']
    linarith
  have hinv : 1 - μ / (1 + μ) = (1 + μ)⁻¹ := by
    field_simp [(by positivity : (0 : ℝ) < 1 + μ).ne']
    ring
  change (dens miss : ℝ) ≤ (1 + μ)⁻¹
  rw [hmiss_eq, ← hinv]
  linarith

/-- Two-sided median amplification via `Cslib.median` and `Cslib.card_filter_card_filter_le_le_pow`:
if a single trial falls below `lo` with density `≤ 2 / 5` and exceeds `hi` with density `≤ 3 / 8`,
then the median of `2 t` independent trials lies in `[lo, hi]` with probability at least
`1 - 2 * (24 / 25) ^ t`. -/
theorem dens_median_mem_Icc_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (est : Ω → ℝ) {lo hi : ℝ}
    (hlo : (dens {ω : Ω | est ω < lo} : ℝ) ≤ 2 / 5)
    (hhi : (dens {ω : Ω | hi < est ω} : ℝ) ≤ 3 / 8) (t : ℕ) :
    1 - 2 * (24 / 25 : ℝ) ^ t ≤
      (dens {ω : Fin (2 * t) → Ω | Cslib.median (fun i => est (ω i)) ∈ Set.Icc lo hi} : ℝ) := by
  classical
  let Glo : Finset Ω := univ.filter fun x => lo ≤ est x
  let Ghi : Finset Ω := univ.filter fun x => est x ≤ hi
  have hGlo_card : 5 * Fintype.card Ω ≤ 5 * Glo.card + 2 * Fintype.card Ω := by
    have hcomp : Gloᶜ = univ.filter fun x => est x < lo := by
      ext x; simp [Glo, not_le]
    rw [← hcomp, nnratCast_dens, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hlo
    have hnat : 5 * Gloᶜ.card ≤ 2 * Fintype.card Ω := by
      exact_mod_cast (by linarith : (5 : ℝ) * Gloᶜ.card ≤ 2 * Fintype.card Ω)
    have := card_compl_add_card Glo
    omega
  have hGhi_card : 8 * Fintype.card Ω ≤ 8 * Ghi.card + 3 * Fintype.card Ω := by
    have hcomp : Ghiᶜ = univ.filter fun x => hi < est x := by
      ext x; simp [Ghi, not_le]
    rw [← hcomp, nnratCast_dens, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hhi
    have hnat : 8 * Ghiᶜ.card ≤ 3 * Fintype.card Ω := by
      exact_mod_cast (by linarith : (8 : ℝ) * Ghiᶜ.card ≤ 3 * Fintype.card Ω)
    have := card_compl_add_card Ghi
    omega
  -- Helper: density of tuples with ≤ t hits in a set G of size ≥ (3/5) N is ≤ (24/25)^t
  have hmaj_bound : ∀ G : Finset Ω, 3 * Fintype.card Ω ≤ 5 * G.card →
      (dens {ω : Fin (2 * t) → Ω | (univ.filter fun i => ω i ∈ G).card ≤ t} : ℝ) ≤
        (24 / 25 : ℝ) ^ t := by
    intro G hG
    have hG2 : Fintype.card Ω ≤ 2 * G.card := by omega
    have hpow := Cslib.card_filter_card_filter_le_le_pow G hG2 t
    have hnum : 25 * (4 * G.card * (Fintype.card Ω - G.card)) ≤ 24 * Fintype.card Ω ^ 2 := by
      have hgN : G.card ≤ Fintype.card Ω := card_le_univ G
      set b := Fintype.card Ω - G.card
      have hN : Fintype.card Ω = G.card + b := by omega
      have hb : 5 * b ≤ 2 * (G.card + b) := by omega
      rw [hN]
      nlinarith
    have hmul : 25 ^ t * (univ.filter fun ω : Fin (2 * t) → Ω =>
        (univ.filter fun i => ω i ∈ G).card ≤ t).card ≤ 24 ^ t * Fintype.card Ω ^ (2 * t) := by
      calc 25 ^ t * _
          ≤ 25 ^ t * (4 * G.card * (Fintype.card Ω - G.card)) ^ t := Nat.mul_le_mul_left _ hpow
        _ = (25 * (4 * G.card * (Fintype.card Ω - G.card))) ^ t := (mul_pow _ _ _).symm
        _ ≤ (24 * Fintype.card Ω ^ 2) ^ t := Nat.pow_le_pow_left hnum t
        _ = 24 ^ t * Fintype.card Ω ^ (2 * t) := by rw [mul_pow, ← pow_mul, mul_comm 2]
    rw [nnratCast_dens, Fintype.card_fun, Fintype.card_fin, div_pow,
      div_le_div_iff₀ (Nat.cast_pos.mpr (pow_pos Fintype.card_pos _)) (by positivity)]
    exact_mod_cast (by linarith :
      (univ.filter fun ω : Fin (2 * t) → Ω =>
        (univ.filter fun i => ω i ∈ G).card ≤ t).card * 25 ^ t ≤
      24 ^ t * Fintype.card Ω ^ (2 * t))
  have hbad_lo : (dens {ω : Fin (2 * t) → Ω | Cslib.median (fun i => est (ω i)) < lo} : ℝ) ≤
      (24 / 25 : ℝ) ^ t := by
    refine le_trans ?_ (hmaj_bound Glo (by omega))
    exact_mod_cast dens_le_dens fun ω hω => by
      simp only [mem_filter, mem_univ, true_and] at hω ⊢
      by_contra! hgt
      have hge := Cslib.le_median (v := fun i => est (ω i)) (a := lo) (by
        rw [Fintype.card_fin]
        simpa [Glo] using (by omega : 2 * t < 2 * (univ.filter fun i => ω i ∈ Glo).card))
      linarith
  have hbad_hi : (dens {ω : Fin (2 * t) → Ω | hi < Cslib.median (fun i => est (ω i))} : ℝ) ≤
      (24 / 25 : ℝ) ^ t := by
    refine le_trans ?_ (hmaj_bound Ghi (by omega))
    exact_mod_cast dens_le_dens fun ω hω => by
      simp only [mem_filter, mem_univ, true_and] at hω ⊢
      by_contra! hgt
      have hle := Cslib.median_le (v := fun i => est (ω i)) (b := hi) (by
        rw [Fintype.card_fin]
        simpa [Ghi] using (by omega : 2 * t < 2 * (univ.filter fun i => ω i ∈ Ghi).card))
      linarith
  let good : Finset (Fin (2 * t) → Ω) :=
    univ.filter fun ω => Cslib.median (fun i => est (ω i)) ∈ Set.Icc lo hi
  let badLo : Finset (Fin (2 * t) → Ω) :=
    univ.filter fun ω => Cslib.median (fun i => est (ω i)) < lo
  let badHi : Finset (Fin (2 * t) → Ω) :=
    univ.filter fun ω => hi < Cslib.median (fun i => est (ω i))
  have hsub : goodᶜ ⊆ badLo ∪ badHi := fun ω hω => by
    simp only [good, badLo, badHi, mem_compl, mem_union, mem_filter, mem_univ, true_and,
      Set.mem_Icc, not_and_or, not_le] at hω ⊢
    exact hω
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin (2 * t) → Ω) := Nat.cast_pos.mpr Fintype.card_pos
  have hcompl_dens : (dens goodᶜ : ℝ) ≤ (dens badLo : ℝ) + (dens badHi : ℝ) := by
    rw [nnratCast_dens, nnratCast_dens, nnratCast_dens, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hcard_pos.le
    exact_mod_cast (card_le_card hsub).trans (card_union_le badLo badHi)
  have htot : (dens good : ℝ) + (dens goodᶜ : ℝ) = 1 := by
    rw [nnratCast_dens, nnratCast_dens, ← add_div]
    have hc : (good.card : ℝ) + (goodᶜ.card : ℝ) = Fintype.card (Fin (2 * t) → Ω) := by
      exact_mod_cast card_add_card_compl good
    rw [hc, div_self hcard_pos.ne']
  change 1 - 2 * (24 / 25 : ℝ) ^ t ≤ (dens good : ℝ)
  linarith

/-! ### Repaired Theorem 3.2: Sharp Guarantees for Algorithms 3 & 4 -/

/-- Single-copy lower-tail bound for Algorithm 4: for any 2-wise independent `h` into `Fin (2 ^ L)`
with `n ≤ 2 ^ L` and any `g`, `Pr[sketchEstimate < n_{Q,k} / 3] ≤ 2 / 5`. -/
theorem sketchEstimate_lower_tail {n m L M : ℕ} {ιh : Type*} [Fintype ιh]
    (inst : CLAVInstance n m) {Q : Finset (Fin m)} {r : ℕ} (hQ : Q.card = r) {k : ℝ} (hk : 0 < k)
    (hnL : n ≤ 2 ^ L) {h : ιh → Fin n → Fin (2 ^ L)} (hh : IsPairwiseIndependentHash h)
    (g : Fin (L + 1) → Fin n → Fin M) :
    (dens {θ : ιh | inst.sketchEstimate r k (h θ) g Q < (inst.clavCount Q k : ℝ) / 3} : ℝ) ≤
      2 / 5 := by
  classical
  rcases Nat.eq_zero_or_pos (inst.clavCount Q k) with h0 | hpos
  · have hemp : (univ.filter fun θ : ιh =>
        inst.sketchEstimate r k (h θ) g Q < (inst.clavCount Q k : ℝ) / 3) = ∅ := by
      ext θ
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt, h0,
        Nat.cast_zero, zero_div]
      unfold CLAVInstance.sketchEstimate
      dsimp only
      split_ifs <;> positivity
    rw [hemp, dens_empty, NNRat.cast_zero]
    norm_num
  · have hlong_ge : inst.clavCount Q k ≤ inst.scaledLongCount Q r k :=
      inst.clavCount_le_scaledLongCount hQ hk
    set nHat := inst.scaledLongCount Q r k
    have hnHat_pos : 0 < nHat := lt_of_lt_of_le hpos hlong_ge
    have hnHat_le_n : nHat ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    -- Let `a` be the smallest integer with `(nHat : ℝ) / 3 ≤ 2 ^ a`
    have hex : ∃ a : ℕ, (nHat : ℝ) / 3 ≤ (2 : ℝ) ^ a :=
      ⟨L, by
        have h1 : (nHat : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hnHat_le_n.trans hnL
        linarith⟩
    let a := Nat.find hex
    have ha_ge : (nHat : ℝ) / 3 ≤ (2 : ℝ) ^ a := Nat.find_spec hex
    have ha_le_L : a ≤ L := Nat.find_min' hex (by
      have h1 : (nHat : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hnHat_le_n.trans hnL
      linarith)
    -- Case `a = 0`: `nHat / 3 ≤ 1 = 2 ^ 0`, and every long user has `tailZeros ≥ 0`!
    rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
    · have hle1 : (inst.clavCount Q k : ℝ) / 3 ≤ 1 := by
        have h1 : (inst.clavCount Q k : ℝ) ≤ nHat := by exact_mod_cast hlong_ge
        rw [ha0, pow_zero] at ha_ge
        linarith
      have hemp : (univ.filter fun θ : ιh =>
          inst.sketchEstimate r k (h θ) g Q < (inst.clavCount Q k : ℝ) / 3) = ∅ := by
        ext θ
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt]
        obtain ⟨u, hu⟩ : (inst.scaledLongUsers Q r k).Nonempty := Finset.card_pos.mp hnHat_pos
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ tailZeros L (h θ u) :=
          one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        exact hle1.trans (h1.trans (inst.two_pow_tailZeros_le_sketchEstimate (h θ) g hu))
      rw [hemp, dens_empty, NNRat.cast_zero]
      norm_num
    · -- Case `a ≥ 1`: minimality gives `2 ^ (a - 1) < nHat / 3`, so `μ = nHat / 2 ^ a > 3 / 2`
      have ha_prev : (2 : ℝ) ^ (a - 1) < (nHat : ℝ) / 3 :=
        not_le.mp (Nat.find_min hex (Nat.sub_lt ha_pos Nat.zero_lt_one))
      have hpow_a : (2 : ℝ) ^ a = 2 * (2 : ℝ) ^ (a - 1) := by
        have : a = (a - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      have hmu_gt : (3 / 2 : ℝ) < (nHat : ℝ) / (2 : ℝ) ^ a := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have hsub : (univ.filter fun θ : ιh =>
          inst.sketchEstimate r k (h θ) g Q < (inst.clavCount Q k : ℝ) / 3) ⊆
          univ.filter fun θ : ιh => ∀ u ∈ inst.scaledLongUsers Q r k, h θ u ∉ tailGeSet L a := by
        intro θ hθ
        simp only [mem_filter, mem_univ, true_and] at hθ ⊢
        intro u hu hmem
        have hta : a ≤ tailZeros L (h θ u) := (mem_filter.mp hmem).2
        have h1 : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ tailZeros L (h θ u) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hta
        have h2 := inst.two_pow_tailZeros_le_sketchEstimate (h θ) g hu
        have h3 : (inst.clavCount Q k : ℝ) / 3 ≤ (nHat : ℝ) / 3 := by
          have : (inst.clavCount Q k : ℝ) ≤ nHat := by exact_mod_cast hlong_ge
          linarith
        linarith
      have hmu_eq : ((inst.scaledLongUsers Q r k).card : ℝ) *
          ((tailGeSet L a).card : ℝ) / Fintype.card (Fin (2 ^ L)) = (nHat : ℝ) / (2 : ℝ) ^ a := by
        rw [mul_div_assoc, card_tailGeSet_div ha_le_L, div_eq_mul_inv]
        rfl
      have hmu_pos : 0 < ((inst.scaledLongUsers Q r k).card : ℝ) *
          (((tailGeSet L a).card : ℝ) / Fintype.card (Fin (2 ^ L))) := by
        rw [← mul_div_assoc, hmu_eq]
        positivity
      have hpz := dens_miss_le_inv_one_add_mean hh (inst.scaledLongUsers Q r k) (tailGeSet L a)
        hmu_pos
      rw [← mul_div_assoc, hmu_eq] at hpz
      have h25 : (1 + (nHat : ℝ) / (2 : ℝ) ^ a)⁻¹ ≤ 2 / 5 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        linarith
      calc (dens {θ : ιh | inst.sketchEstimate r k (h θ) g Q < (inst.clavCount Q k : ℝ) / 3} : ℝ)
          ≤ (dens {i : ιh | ∀ x ∈ inst.scaledLongUsers Q r k, h i x ∉ tailGeSet L a} : ℝ) := by
            exact_mod_cast dens_le_dens hsub
        _ ≤ (1 + (nHat : ℝ) / (2 : ℝ) ^ a)⁻¹ := by convert hpz
        _ ≤ 2 / 5 := h25

/-- Single-copy upper-tail bound for Algorithm 4: for `r ≥ 2`, `M ≥ 1`, and independent 2-wise
independent `h, g`, `Pr[max(3 n_{Q,k}^-, 4 n_Q / √M) < sketchEstimate] ≤ 3 / 8`. -/
theorem sketchEstimate_upper_tail {n m L M : ℕ} {ιh ιg : Type*}
    [Fintype ιh] [Nonempty ιh] [Fintype ιg] [Nonempty ιg]
    (inst : CLAVInstance n m) (Q : Finset (Fin m)) {r : ℕ} (hr : 2 ≤ r) (hM : 1 ≤ M)
    {k : ℝ} (hk : 0 < k)
    {h : ιh → Fin n → Fin (2 ^ L)} (hh : IsPairwiseIndependentHash h)
    {g : ιg → Fin n → Fin M} (hg : IsPairwiseIndependentHash g) :
    let hi : ℝ := max (3 * (inst.clavCount Q (k * (1 - 1 / (r : ℝ))) : ℝ))
      (4 * (inst.queryDistinctUsers Q : ℝ) / Real.sqrt M)
    (dens {θ : ιh × (Fin (L + 1) → ιg) |
      hi < inst.sketchEstimate r k (h θ.1) (fun ℓ => g (θ.2 ℓ)) Q} : ℝ) ≤ 3 / 8 := by
  classical
  dsimp only
  set nMinus := inst.clavCount Q (k * (1 - 1 / (r : ℝ)))
  set nQ := inst.queryDistinctUsers Q
  set hi : ℝ := max (3 * (nMinus : ℝ)) (4 * (nQ : ℝ) / Real.sqrt M)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
  -- Choose `ℓ₁` = smallest `ℓ` with `3 * nMinus < 2 ^ ℓ`
  have hex1 : ∃ ℓ : ℕ, 3 * (nMinus : ℝ) < (2 : ℝ) ^ ℓ :=
    ⟨3 * nMinus + 1, by
      have h1 : 3 * nMinus < 2 ^ (3 * nMinus + 1) :=
        (Nat.lt_succ_self _).trans (Nat.lt_two_pow_self)
      exact_mod_cast h1⟩
  let ℓ₁ := Nat.find hex1
  have hℓ₁_gt : 3 * (nMinus : ℝ) < (2 : ℝ) ^ ℓ₁ := Nat.find_spec hex1
  -- Choose `ℓ₀` = smallest `ℓ` with `16 * nQ ^ 2 ≤ M * 4 ^ ℓ`
  have hex0 : ∃ ℓ : ℕ, 16 * (nQ : ℝ) ^ 2 ≤ (M : ℝ) * (4 : ℝ) ^ ℓ :=
    ⟨16 * nQ ^ 2, by
      have h1 : 16 * nQ ^ 2 ≤ 4 ^ (16 * nQ ^ 2) :=
        (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide) _)
      have h1R : (16 * nQ ^ 2 : ℝ) ≤ (4 : ℝ) ^ (16 * nQ ^ 2) := by exact_mod_cast h1
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      nlinarith⟩
  let ℓ₀ := Nat.find hex0
  have hℓ₀_ge : 16 * (nQ : ℝ) ^ 2 ≤ (M : ℝ) * (4 : ℝ) ^ ℓ₀ := Nat.find_spec hex0
  -- Any level `ℓ < max ℓ₁ ℓ₀` has `2 ^ ℓ ≤ hi`
  have hpow_le_hi : ∀ ℓ : ℕ, ℓ < max ℓ₁ ℓ₀ → (2 : ℝ) ^ ℓ ≤ hi := by
    intro ℓ hlt
    rcases lt_max_iff.mp hlt with h1 | h0
    · exact le_trans (not_lt.mp (Nat.find_min hex1 h1)) (le_max_left _ _)
    · have hlt0 : (M : ℝ) * (4 : ℝ) ^ ℓ < 16 * (nQ : ℝ) ^ 2 :=
        not_le.mp (Nat.find_min hex0 h0)
      have hsq : ((2 : ℝ) ^ ℓ * Real.sqrt M) ^ 2 < (4 * (nQ : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hMpos.le, ← pow_mul, mul_comm ℓ 2, pow_mul]
        norm_num
        linarith
      have hle_prod : (2 : ℝ) ^ ℓ * Real.sqrt M ≤ 4 * (nQ : ℝ) := by
        nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ℓ) hsqrtM_pos.le,
          Nat.cast_nonneg (α := ℝ) nQ]
      exact le_trans ((le_div_iff₀ hsqrtM_pos).mpr hle_prod) (le_max_right _ _)
  -- Define the two bad events on `Ω := ιh × (Fin (L + 1) → ιg)`
  let Ω := ιh × (Fin (L + 1) → ιg)
  let badLong : Finset Ω := univ.filter fun θ =>
    ∃ u ∈ inst.scaledLongUsers Q r k, ℓ₁ ≤ tailZeros L (h θ.1 u)
  let badColl : Finset Ω := univ.filter fun θ =>
    ∃ ℓ : Fin (L + 1), ℓ₀ ≤ ℓ.val ∧
      ∃ u ∈ inst.queryUsers Q, ∃ v ∈ inst.queryUsers Q, u ≠ v ∧
        tailZeros L (h θ.1 u) = ℓ.val ∧ tailZeros L (h θ.1 v) = ℓ.val ∧
        g (θ.2 ℓ) u = g (θ.2 ℓ) v
  -- Show `{hi < sketchEstimate} ⊆ badLong ∪ badColl`
  have hsub : (univ.filter fun θ : Ω =>
      hi < inst.sketchEstimate r k (h θ.1) (fun ℓ => g (θ.2 ℓ)) Q) ⊆ badLong ∪ badColl := by
    intro θ hθ
    rw [mem_filter] at hθ
    have hgt := hθ.2
    by_contra hnot
    rw [mem_union, not_or] at hnot
    unfold CLAVInstance.sketchEstimate at hgt
    dsimp only at hgt
    split_ifs at hgt with hne
    · set ℓmax := (univ.filter fun ℓ : Fin (L + 1) =>
          ∃ b : Fin M,
            r ^ 2 - r ≤ inst.mergedSketch r k (h θ.1) (fun ℓ => g (θ.2 ℓ)) Q ℓ b).max' hne
      have hℓmax_mem : ∃ b : Fin M, r ^ 2 - r ≤
          inst.mergedSketch r k (h θ.1) (fun ℓ => g (θ.2 ℓ)) Q ℓmax b :=
        (mem_filter.mp (max'_mem _ hne)).2
      have hge_max : max ℓ₁ ℓ₀ ≤ ℓmax.val := by
        by_contra hlt
        exact not_le.mpr hgt (hpow_le_hi ℓmax.val (not_le.mp hlt))
      have hge1 : ℓ₁ ≤ ℓmax.val := (le_max_left _ _).trans hge_max
      have hge0 : ℓ₀ ≤ ℓmax.val := (le_max_right _ _).trans hge_max
      have hnoLong : ∀ u ∈ inst.scaledLongUsers Q r k, tailZeros L (h θ.1 u) ≠ ℓmax.val := by
        intro u hu heq
        exact hnot.1 (mem_filter.mpr ⟨mem_univ θ, u, hu, heq ▸ hge1⟩)
      have hnoColl : ∀ u ∈ inst.queryUsers Q, ∀ v ∈ inst.queryUsers Q, u ≠ v →
          tailZeros L (h θ.1 u) = ℓmax.val → tailZeros L (h θ.1 v) = ℓmax.val →
          g (θ.2 ℓmax) u ≠ g (θ.2 ℓmax) v := by
        intro u hu v hv hne_uv htu htv heqg
        exact hnot.2 (mem_filter.mpr ⟨mem_univ θ, ℓmax, hge0, u, hu, v, hv, hne_uv, htu, htv, heqg⟩)
      obtain ⟨b, hb⟩ := hℓmax_mem
      have hlt_b := inst.mergedSketch_lt_of_no_long_no_collision hr (h θ.1)
        (fun ℓ => g (θ.2 ℓ)) ℓmax hnoLong hnoColl b
      omega
    · have hhi_nn : 0 ≤ hi := le_trans (by positivity) (le_max_left _ _)
      linarith
  -- Bound 1: `dens badLong ≤ 1 / 3`
  have hdens_long : (dens badLong : ℝ) ≤ 1 / 3 := by
    by_cases hL : ℓ₁ ≤ L
    · -- Project onto first coordinate `ιh`
      have hcard_prod : badLong.card =
          (univ.filter fun θh : ιh =>
            ∃ u ∈ inst.scaledLongUsers Q r k, h θh u ∈ tailGeSet L ℓ₁).card *
          Fintype.card (Fin (L + 1) → ιg) := by
        have heq : badLong = (univ.filter fun θh : ιh =>
            ∃ u ∈ inst.scaledLongUsers Q r k, h θh u ∈ tailGeSet L ℓ₁) ×ˢ univ := by
          ext ⟨θh, θg⟩
          rw [Finset.mem_product]
          simp [badLong, tailGeSet]
        rw [heq, card_product, card_univ]
      have hdens_eq : (dens badLong : ℝ) =
          (dens (univ.filter fun θh : ιh =>
            ∃ u ∈ inst.scaledLongUsers Q r k, h θh u ∈ tailGeSet L ℓ₁) : ℝ) := by
        rw [nnratCast_dens, nnratCast_dens, hcard_prod, Fintype.card_prod]
        push_cast
        have hg_pos : (0 : ℝ) < Fintype.card (Fin (L + 1) → ιg) :=
          Nat.cast_pos.mpr Fintype.card_pos
        field_simp [hg_pos.ne']
      rw [hdens_eq]
      -- Union bound / Markov: `Pr[∃ u ∈ S, h u ∈ B] ≤ 𝔼[#{u ∈ S | h u ∈ B}] = #S / 2 ^ ℓ₁`
      have hmarkov : (dens (univ.filter fun θh : ιh =>
          ∃ u ∈ inst.scaledLongUsers Q r k, h θh u ∈ tailGeSet L ℓ₁) : ℝ) ≤
          𝔼 θh : ιh, (#{u ∈ inst.scaledLongUsers Q r k | h θh u ∈ tailGeSet L ℓ₁} : ℝ) := by
        rw [nnratCast_dens, Fintype.expect_eq_sum_div_card]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        let hitH : Finset ιh := univ.filter fun θh =>
          ∃ u ∈ inst.scaledLongUsers Q r k, h θh u ∈ tailGeSet L ℓ₁
        calc (hitH.card : ℝ)
            = ∑ _θh ∈ hitH, (1 : ℝ) := by simp
          _ ≤ ∑ θh ∈ hitH, (#{u ∈ inst.scaledLongUsers Q r k | h θh u ∈ tailGeSet L ℓ₁} : ℝ) := by
              refine sum_le_sum fun θh hθh => ?_
              obtain ⟨u, hu, huB⟩ := (mem_filter.mp hθh).2
              exact_mod_cast Finset.card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, huB⟩⟩
          _ ≤ ∑ θh : ιh, (#{u ∈ inst.scaledLongUsers Q r k | h θh u ∈ tailGeSet L ℓ₁} : ℝ) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
      have hexp := hh.expect_card_filter_apply_mem (𝕜 := ℝ)
        (inst.scaledLongUsers Q r k) (tailGeSet L ℓ₁)
      rw [card_tailGeSet_div hL] at hexp
      have hnHat_le : ((inst.scaledLongUsers Q r k).card : ℝ) ≤ nMinus := by
        exact_mod_cast inst.scaledLongCount_le_relaxedClavCount Q (by omega) hk
      calc _ ≤ ((inst.scaledLongUsers Q r k).card : ℝ) * ((2 : ℝ) ^ ℓ₁)⁻¹ := hmarkov.trans_eq hexp
        _ ≤ (nMinus : ℝ) * ((2 : ℝ) ^ ℓ₁)⁻¹ := by gcongr
        _ ≤ 1 / 3 := by
            rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    · -- `L < ℓ₁`: impossible for `tailZeros L x ≤ L` to be `≥ ℓ₁`
      have hemp : badLong = ∅ := by
        ext θ
        simp only [badLong, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_exists,
          not_and, not_le]
        intro u _
        exact lt_of_le_of_lt (tailZeros_le L (h θ.1 u)) (not_le.mp hL)
      rw [hemp, dens_empty, NNRat.cast_zero]
      norm_num
  -- Bound 2: `dens badColl ≤ 1 / 24` via union bound over levels `ℓ ≥ ℓ₀` and pairs `{u, v}`
  have hdens_coll : (dens badColl : ℝ) ≤ 1 / 24 := by
    -- Each ordered pair `(u, v) ∈ (queryUsers Q).offDiag` counts unordered pair twice, so
    -- we index by `Fin (L + 1)` and `{p ∈ (queryUsers Q).offDiag | p.1 < p.2}`.
    let pairs : Finset (Fin n × Fin n) := (inst.queryUsers Q).offDiag.filter fun p => p.1 < p.2
    have hpairs_card : 2 * pairs.card ≤ nQ ^ 2 := by
      have hdisj : Disjoint pairs (pairs.image Prod.swap) := by
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
        rw [mem_image] at hp₂
        rcases hp₂ with ⟨q, hq, rfl⟩
        have h1 : q.2 < q.1 := (mem_filter.mp hp₁).2
        have h2 : q.1 < q.2 := (mem_filter.mp hq).2
        exact lt_asymm h1 h2
      have hsub_off : pairs ∪ pairs.image Prod.swap ⊆ (inst.queryUsers Q).offDiag := by
        intro p hp
        rcases mem_union.mp hp with hp | hp
        · exact (mem_filter.mp hp).1
        · rw [mem_image] at hp
          rcases hp with ⟨q, hq, rfl⟩
          have hq' := mem_offDiag.mp (mem_filter.mp hq).1
          exact mem_offDiag.mpr ⟨hq'.2.1, hq'.1, hq'.2.2.symm⟩
      have hswap_card : (pairs.image Prod.swap).card = pairs.card :=
        card_image_of_injective _ Prod.swap_injective
      have h1 : 2 * pairs.card ≤ (inst.queryUsers Q).offDiag.card := by
        have := card_le_card hsub_off
        rw [card_union_of_disjoint hdisj, hswap_card] at this
        omega
      rw [offDiag_card] at h1
      have : (inst.queryUsers Q).card = nQ := (inst.queryDistinctUsers_eq_card_queryUsers Q).symm
      rw [this] at h1
      exact h1.trans ((Nat.sub_le (nQ * nQ) nQ).trans_eq (sq nQ).symm)
    -- For fixed `ℓ` and `(u, v) ∈ pairs`, compute the collision density
    let ev : Fin (L + 1) → (Fin n × Fin n) → Finset Ω := fun ℓ p =>
      univ.filter fun θ : Ω =>
        tailZeros L (h θ.1 p.1) = ℓ.val ∧ tailZeros L (h θ.1 p.2) = ℓ.val ∧
          g (θ.2 ℓ) p.1 = g (θ.2 ℓ) p.2
    have hcov : badColl ⊆ (univ.filter fun ℓ : Fin (L + 1) => ℓ₀ ≤ ℓ.val).biUnion
        fun ℓ => pairs.biUnion fun p => ev ℓ p := by
      intro θ hθ
      simp only [badColl, mem_filter, mem_univ, true_and] at hθ
      obtain ⟨ℓ, hℓ0, u, hu, v, hv, hne, htu, htv, hge⟩ := hθ
      rw [mem_biUnion]
      refine ⟨ℓ, mem_filter.mpr ⟨mem_univ ℓ, hℓ0⟩, mem_biUnion.mpr ?_⟩
      rcases lt_or_gt_of_ne hne with huv | hvu
      · exact ⟨(u, v), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hu, hv, hne⟩, huv⟩,
          mem_filter.mpr ⟨mem_univ θ, htu, htv, hge⟩⟩
      · exact ⟨(v, u), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hv, hu, hne.symm⟩, hvu⟩,
          mem_filter.mpr ⟨mem_univ θ, htv, htu, hge.symm⟩⟩
    have hev_dens : ∀ (ℓ : Fin (L + 1)) (p : Fin n × Fin n), p ∈ pairs →
        (dens (ev ℓ p) : ℝ) ≤ (M : ℝ)⁻¹ * ((4 : ℝ) ^ ℓ.val)⁻¹ := by
      intro ℓ p hp
      have hne : p.1 ≠ p.2 := (mem_offDiag.mp (mem_filter.mp hp).1).2.2
      -- Product factorization: `ev ℓ p` factors as `A_h ×ˢ B_g`
      let Ah : Finset ιh := univ.filter fun θh =>
        tailZeros L (h θh p.1) = ℓ.val ∧ tailZeros L (h θh p.2) = ℓ.val
      let Bg : Finset (Fin (L + 1) → ιg) := univ.filter fun θg => g (θg ℓ) p.1 = g (θg ℓ) p.2
      have hprod : ev ℓ p = Ah ×ˢ Bg := by
        ext ⟨θh, θg⟩
        rw [Finset.mem_product]
        simp [ev, Ah, Bg, and_assoc]
      have hdens_prod : (dens (ev ℓ p) : ℝ) = (dens Ah : ℝ) * (dens Bg : ℝ) := by
        rw [hprod, nnratCast_dens, nnratCast_dens, nnratCast_dens, card_product, Fintype.card_prod]
        push_cast
        ring
      -- Bound `dens Ah ≤ (4 ^ ℓ.val)⁻¹` via `Ah ⊆ {h p.1 ∈ tailGeSet L ℓ ∧ h p.2 ∈ tailGeSet L ℓ}`
      have hAh : (dens Ah : ℝ) ≤ ((4 : ℝ) ^ ℓ.val)⁻¹ := by
        have hsubA : Ah ⊆ univ.filter fun θh =>
            h θh p.1 ∈ tailGeSet L ℓ.val ∧ h θh p.2 ∈ tailGeSet L ℓ.val := fun θh hθh => by
          simp only [Ah, tailGeSet, mem_filter, mem_univ, true_and] at hθh ⊢
          exact ⟨le_of_eq hθh.1.symm, le_of_eq hθh.2.symm⟩
        have h2 := hh.dens_filter_apply_mem_and_apply_mem hne
          (tailGeSet L ℓ.val) (tailGeSet L ℓ.val)
        have h2R : (dens (univ.filter fun θh =>
            h θh p.1 ∈ tailGeSet L ℓ.val ∧ h θh p.2 ∈ tailGeSet L ℓ.val) : ℝ) =
            ((4 : ℝ) ^ ℓ.val)⁻¹ := by
          have := congrArg (NNRat.cast (K := ℝ)) h2
          push_cast at this
          rw [nnratCast_dens, this, card_tailGeSet_div (Nat.lt_succ_iff.mp ℓ.isLt), ← mul_inv,
            ← sq, ← pow_mul, mul_comm ℓ.val 2, pow_mul]
          norm_num
        exact (by exact_mod_cast dens_le_dens hsubA : (dens Ah : ℝ) ≤ _).trans_eq h2R
      -- Bound `dens Bg = (M : ℝ)⁻¹` via coordinate projection on `Fin (L + 1) → ιg`
      have hBg : (dens Bg : ℝ) = (M : ℝ)⁻¹ := by
        let G0 : Finset ιg := univ.filter fun θg => g θg p.1 = g θg p.2
        have hG0 : (dens G0 : ℝ) = (M : ℝ)⁻¹ := by
          have hsum : (G0.card : ℝ) = ∑ y : Fin M,
              ((univ.filter fun θg : ιg => g θg p.1 = y ∧ g θg p.2 = y).card : ℝ) := by
            have hbi : G0 = univ.biUnion fun y : Fin M =>
                univ.filter fun θg : ιg => g θg p.1 = y ∧ g θg p.2 = y := by
              ext θg
              simp only [G0, mem_biUnion, mem_filter, mem_univ, true_and]
              exact ⟨fun heq => ⟨g θg p.1, rfl, heq.symm⟩, fun ⟨y, h1, h2⟩ => h1.trans h2.symm⟩
            rw [hbi, card_biUnion]
            · rw [Nat.cast_sum]
            · intro y₁ _ y₂ _ hne_y
              refine Finset.disjoint_left.mpr fun θg h1 h2 => ?_
              exact hne_y ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
          rw [nnratCast_dens, hsum, Finset.sum_div]
          have hterm : ∀ y : Fin M,
              ((univ.filter fun θg : ιg => g θg p.1 = y ∧ g θg p.2 = y).card : ℝ) /
                Fintype.card ιg = ((M : ℝ) ^ 2)⁻¹ := by
            intro y
            have := congrArg (NNRat.cast (K := ℝ)) (hg.dens_filter_apply_eq_and_apply_eq hne y y)
            rw [nnratCast_dens, Fintype.card_fin] at this
            push_cast at this
            exact this
          rw [sum_congr rfl fun y _ => hterm y, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          field_simp [hMpos.ne']
        -- Bijection `Bg ≃ G0 × (Fin L → ιg)` via `Fintype.card_piFinset`
        have hBg_card : Bg.card * Fintype.card ιg = G0.card * Fintype.card (Fin (L + 1) → ιg) := by
          have hpi : Bg = Fintype.piFinset fun ℓ' : Fin (L + 1) =>
              if ℓ' = ℓ then G0 else univ := by
            ext θg
            simp only [Bg, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
            constructor
            · intro h ℓ'
              split_ifs with h'
              · subst h'; exact mem_filter.mpr ⟨mem_univ _, h⟩
              · exact mem_univ _
            · intro h
              have := h ℓ
              simpa [G0] using this
          rw [hpi, Fintype.card_piFinset]
          have hprod_eval : (∏ ℓ' : Fin (L + 1), (if ℓ' = ℓ then G0 else univ).card) =
              G0.card * (∏ _ℓ' ∈ univ.erase ℓ, Fintype.card ιg) := by
            rw [← Finset.mul_prod_erase univ _ (mem_univ ℓ)]
            simp only [↓reduceIte]
            congr 1
            refine Finset.prod_congr rfl fun ℓ' hℓ' => ?_
            simp only [(mem_erase.mp hℓ').1, ↓reduceIte, card_univ]
          have htot : Fintype.card ιg * (∏ _ℓ' ∈ univ.erase ℓ, Fintype.card ιg) =
              Fintype.card (Fin (L + 1) → ιg) := by
            rw [Finset.mul_prod_erase univ (fun _ : Fin (L + 1) => Fintype.card ιg) (mem_univ ℓ),
              Finset.prod_const, card_univ, Fintype.card_fun]
          rw [hprod_eval, mul_assoc, mul_comm (∏ _ ∈ univ.erase ℓ, _), htot]
        rw [nnratCast_dens]
        have hιg_pos : (0 : ℝ) < Fintype.card ιg := Nat.cast_pos.mpr Fintype.card_pos
        have hfun_pos : (0 : ℝ) < Fintype.card (Fin (L + 1) → ιg) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hBgR : (Bg.card : ℝ) * Fintype.card ιg =
            (G0.card : ℝ) * Fintype.card (Fin (L + 1) → ιg) := by exact_mod_cast hBg_card
        rw [← hG0, nnratCast_dens, div_eq_div_iff hfun_pos.ne' hιg_pos.ne']
        exact hBgR
      rw [hdens_prod, hBg, mul_comm]
      exact mul_le_mul_of_nonneg_left hAh (by positivity)
    -- Sum `hev_dens` over `ℓ ≥ ℓ₀` and `p ∈ pairs`
    have hgeom : ∑ ℓ ∈ univ.filter (fun ℓ : Fin (L + 1) => ℓ₀ ≤ ℓ.val), ((4 : ℝ) ^ ℓ.val)⁻¹ ≤
        (4 / 3 : ℝ) * ((4 : ℝ) ^ ℓ₀)⁻¹ := by
      have hgeom_nat : ∀ k : ℕ, ∑ d ∈ Finset.range k, ((4 : ℝ) ^ d)⁻¹ ≤ 4 / 3 := by
        intro k
        induction k with
        | zero => norm_num
        | succ k ih =>
          rw [sum_range_succ']
          have hshift : ∑ i ∈ Finset.range k, ((4 : ℝ) ^ (i + 1))⁻¹ =
              (1 / 4 : ℝ) * ∑ i ∈ Finset.range k, ((4 : ℝ) ^ i)⁻¹ := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [pow_succ']
            ring
          rw [hshift, pow_zero, inv_one]
          linarith
      calc ∑ ℓ ∈ univ.filter (fun ℓ : Fin (L + 1) => ℓ₀ ≤ ℓ.val), ((4 : ℝ) ^ ℓ.val)⁻¹
          = ∑ ℓ ∈ univ.filter (fun ℓ : Fin (L + 1) => ℓ₀ ≤ ℓ.val),
              ((4 : ℝ) ^ ℓ₀)⁻¹ * ((4 : ℝ) ^ (ℓ.val - ℓ₀))⁻¹ := by
            refine sum_congr rfl fun ℓ hℓ => ?_
            have hge := (mem_filter.mp hℓ).2
            rw [← mul_inv, ← pow_add, Nat.add_sub_of_le hge]
        _ = ((4 : ℝ) ^ ℓ₀)⁻¹ *
            ∑ ℓ ∈ univ.filter (fun ℓ : Fin (L + 1) => ℓ₀ ≤ ℓ.val), ((4 : ℝ) ^ (ℓ.val - ℓ₀))⁻¹ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((4 : ℝ) ^ ℓ₀)⁻¹ * ∑ d ∈ Finset.range (L + 1), ((4 : ℝ) ^ d)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinj : ∀ ℓ₁ ∈ univ.filter (fun ℓ : Fin (L + 1) => ℓ₀ ≤ ℓ.val),
                ∀ ℓ₂ ∈ univ.filter (fun ℓ : Fin (L + 1) => ℓ₀ ≤ ℓ.val),
                ℓ₁.val - ℓ₀ = ℓ₂.val - ℓ₀ → ℓ₁ = ℓ₂ := fun ℓ₁ h1 ℓ₂ h2 heq => by
              have h1' := (mem_filter.mp h1).2
              have h2' := (mem_filter.mp h2).2
              exact Fin.ext (by omega)
            rw [← Finset.sum_image (f := fun d => ((4 : ℝ) ^ d)⁻¹) hinj]
            refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun _ _ _ => by positivity
            obtain ⟨ℓ, _, rfl⟩ := mem_image.mp hd
            exact mem_range.mpr (by omega)
        _ ≤ ((4 : ℝ) ^ ℓ₀)⁻¹ * (4 / 3) :=
            mul_le_mul_of_nonneg_left (hgeom_nat (L + 1)) (by positivity)
        _ = (4 / 3 : ℝ) * ((4 : ℝ) ^ ℓ₀)⁻¹ := mul_comm _ _
    have hΩ_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    have hunion_card : (badColl.card : ℝ) ≤
        ∑ ℓ ∈ univ.filter (fun ℓ : Fin (L + 1) => ℓ₀ ≤ ℓ.val),
          ∑ p ∈ pairs, ((ev ℓ p).card : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans
        (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
    have hunion_dens : (dens badColl : ℝ) ≤
        ∑ ℓ ∈ univ.filter (fun ℓ : Fin (L + 1) => ℓ₀ ≤ ℓ.val),
          ∑ p ∈ pairs, (dens (ev ℓ p) : ℝ) := by
      rw [nnratCast_dens]
      have hdiv := div_le_div_of_nonneg_right hunion_card hΩ_pos.le
      simpa only [Finset.sum_div, nnratCast_dens] using hdiv
    calc (dens badColl : ℝ)
        ≤ ∑ ℓ ∈ univ.filter (fun ℓ : Fin (L + 1) => ℓ₀ ≤ ℓ.val),
            ∑ p ∈ pairs, (M : ℝ)⁻¹ * ((4 : ℝ) ^ ℓ.val)⁻¹ :=
          hunion_dens.trans (sum_le_sum fun ℓ _ => sum_le_sum fun p hp => hev_dens ℓ p hp)
      _ = (pairs.card : ℝ) * (M : ℝ)⁻¹ *
            ∑ ℓ ∈ univ.filter (fun ℓ : Fin (L + 1) => ℓ₀ ≤ ℓ.val), ((4 : ℝ) ^ ℓ.val)⁻¹ := by
          simp_rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← Finset.mul_sum]
      _ ≤ (pairs.card : ℝ) * (M : ℝ)⁻¹ * ((4 / 3 : ℝ) * ((4 : ℝ) ^ ℓ₀)⁻¹) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ ((nQ : ℝ) ^ 2 / 2) * (M : ℝ)⁻¹ * ((4 / 3 : ℝ) * ((4 : ℝ) ^ ℓ₀)⁻¹) := by
          have hpR : (pairs.card : ℝ) ≤ (nQ : ℝ) ^ 2 / 2 := by
            have : (2 : ℝ) * pairs.card ≤ (nQ : ℝ) ^ 2 := by exact_mod_cast hpairs_card
            linarith
          gcongr
      _ = (2 / 3 : ℝ) * ((nQ : ℝ) ^ 2 / ((M : ℝ) * (4 : ℝ) ^ ℓ₀)) := by ring
      _ ≤ (2 / 3 : ℝ) * (1 / 16) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
      _ = 1 / 24 := by norm_num
  -- Combine Bound 1 and Bound 2
  have hΩ_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have htot : (dens (univ.filter fun θ : Ω =>
      hi < inst.sketchEstimate r k (h θ.1) (fun ℓ => g (θ.2 ℓ)) Q) : ℝ) ≤
      (dens badLong : ℝ) + (dens badColl : ℝ) := by
    rw [nnratCast_dens, nnratCast_dens, nnratCast_dens, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hΩ_pos.le
    exact_mod_cast (card_le_card hsub).trans (card_union_le badLong badColl)
  linarith

/-- Median-boosted Algorithm 4 estimator over `2 * t` independent copies (`main.tex:589`). -/
noncomputable def CLAVInstance.medianSketchEstimate {n m L M : ℕ} {ιh ιg : Type*}
    (inst : CLAVInstance n m) (r : ℕ) (k : ℝ)
    (h : ιh → Fin n → Fin (2 ^ L)) (g : ιg → Fin n → Fin M) (Q : Finset (Fin m))
    (t : ℕ) (ω : Fin (2 * t) → ιh × (Fin (L + 1) → ιg)) : ℝ :=
  Cslib.median fun c => inst.sketchEstimate r k (h (ω c).1) (fun ℓ => g ((ω c).2 ℓ)) Q

/-- Semantic formula for `medianSketchEstimate`. -/
theorem CLAVInstance.medianSketchEstimate_eq {n m L M : ℕ} {ιh ιg : Type*}
    (inst : CLAVInstance n m) (r : ℕ) (k : ℝ)
    (h : ιh → Fin n → Fin (2 ^ L)) (g : ιg → Fin n → Fin M) (Q : Finset (Fin m))
    (t : ℕ) (ω : Fin (2 * t) → ιh × (Fin (L + 1) → ιg)) :
    inst.medianSketchEstimate r k h g Q t ω =
      Cslib.median fun c => inst.sketchEstimate r k (h (ω c).1) (fun ℓ => g ((ω c).2 ℓ)) Q := by
  rfl

/-- **Repaired Theorem 3.2 (`thm:sketch`, general `M`-counter sharp form, `main.tex:605-632`)**:
for `r ≥ 2`, `M ≥ 1` counters per level, `L` hash bits with `n ≤ 2 ^ L`, any 2-wise independent
hash families `h` and `g`, confidence `0 < δ < 1`, and `2 * t` independent median repetitions with
`25 * ln(2 / δ) ≤ t`:
1. With probability at least `1 - δ`, the median-boosted Algorithm 4 estimate satisfies
   `n_{Q,k} / 3 ≤ n̂_Q ≤ max(3 n_{Q,k}^-, 4 n_Q / √M) ≤ 3 n_{Q,k}^- + 4 n_Q / √M`.
2. In particular, whenever `4 n_Q / √M ≤ 3 n_{Q,k}^-`, it achieves the exact 3-approximation
   `n_{Q,k} / 3 ≤ n̂_Q ≤ 3 n_{Q,k}^-`.
3. Total storage is `2 t · m · (L + 1) · M · (Nat.log 2 (r ^ 2) + 1)` bits
   (`O(m M log n log r log(1/δ))`), and query time is `2 t · r · (L + 1) · M` counter additions
   (`O(r M log n log(1/δ))`). -/
theorem thm_sketch {n m L M : ℕ} {ιh ιg : Type*}
    [Fintype ιh] [Nonempty ιh] [Fintype ιg] [Nonempty ιg]
    (inst : CLAVInstance n m) {Q : Finset (Fin m)} {r : ℕ} (hQ : Q.card = r) (hr : 2 ≤ r)
    (hM : 1 ≤ M) (hnL : n ≤ 2 ^ L) {k δ : ℝ} (hk : 0 < k) (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    {h : ιh → Fin n → Fin (2 ^ L)} (hh : IsPairwiseIndependentHash h)
    {g : ιg → Fin n → Fin M} (hg : IsPairwiseIndependentHash g)
    {t : ℕ} (ht : 25 * Real.log (2 / δ) ≤ t) :
    let nMinus : ℕ := inst.clavCount Q (k * (1 - 1 / (r : ℝ)))
    let hi : ℝ := max (3 * (nMinus : ℝ)) (4 * (inst.queryDistinctUsers Q : ℝ) / Real.sqrt M)
    1 - δ ≤ (dens {ω : Fin (2 * t) → ιh × (Fin (L + 1) → ιg) |
      inst.medianSketchEstimate r k h g Q t ω ∈
        Set.Icc ((inst.clavCount Q k : ℝ) / 3) hi} : ℝ) ∧
    hi ≤ 3 * (nMinus : ℝ) + 4 * (inst.queryDistinctUsers Q : ℝ) / Real.sqrt M := by
  classical
  dsimp only
  set nMinus : ℕ := inst.clavCount Q (k * (1 - 1 / (r : ℝ)))
  set hi : ℝ := max (3 * (nMinus : ℝ)) (4 * (inst.queryDistinctUsers Q : ℝ) / Real.sqrt M)
  refine ⟨?_, max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left (by positivity))⟩
  let est : ιh × (Fin (L + 1) → ιg) → ℝ :=
    fun θ => inst.sketchEstimate r k (h θ.1) (fun ℓ => g (θ.2 ℓ)) Q
  -- Lower tail on product seed space `ιh × (Fin (L + 1) → ιg)` by averaging over `θ.2`
  have hlo : (dens {θ : ιh × (Fin (L + 1) → ιg) |
      est θ < (inst.clavCount Q k : ℝ) / 3} : ℝ) ≤ 2 / 5 := by
    let Ω := ιh × (Fin (L + 1) → ιg)
    have hcard : ((univ.filter fun θ : Ω => est θ < (inst.clavCount Q k : ℝ) / 3).card : ℝ) =
        ∑ θg : Fin (L + 1) → ιg,
          ((univ.filter fun θh : ιh =>
            inst.sketchEstimate r k (h θh) (fun ℓ => g (θg ℓ)) Q <
              (inst.clavCount Q k : ℝ) / 3).card : ℝ) := by
      have hbi : (univ.filter fun θ : Ω => est θ < (inst.clavCount Q k : ℝ) / 3) =
          univ.biUnion fun θg : Fin (L + 1) → ιg =>
            (univ.filter fun θh : ιh =>
              inst.sketchEstimate r k (h θh) (fun ℓ => g (θg ℓ)) Q <
                (inst.clavCount Q k : ℝ) / 3).map
              ⟨fun θh => (θh, θg), fun _ _ h => (Prod.mk.inj h).1⟩ := by
        ext ⟨θh, θg⟩
        simp only [est, mem_filter, mem_univ, true_and, mem_biUnion, mem_map]
        constructor
        · intro hlt
          exact ⟨θg, θh, hlt, rfl⟩
        · rintro ⟨θg', θh', hlt, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact hlt
      rw [hbi, card_biUnion]
      · rw [Nat.cast_sum]
        refine sum_congr rfl fun θg _ => by rw [card_map]
      · intro g₁ _ g₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
        simp only [mem_map] at hp₁ hp₂
        rcases hp₁ with ⟨_, _, rfl⟩
        rcases hp₂ with ⟨_, _, h2⟩
        exact hne (Prod.mk.inj h2).2.symm
    rw [nnratCast_dens, hcard, Fintype.card_prod]
    have hsum_le : ∑ θg : Fin (L + 1) → ιg,
        ((univ.filter fun θh : ιh =>
          inst.sketchEstimate r k (h θh) (fun ℓ => g (θg ℓ)) Q <
            (inst.clavCount Q k : ℝ) / 3).card : ℝ) ≤
        ∑ _θg : Fin (L + 1) → ιg, (2 / 5 : ℝ) * Fintype.card ιh := by
      refine sum_le_sum fun θg _ => ?_
      have h1 := sketchEstimate_lower_tail inst hQ hk hnL hh (fun ℓ => g (θg ℓ))
      rw [nnratCast_dens, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at h1
      exact h1
    have hfun_pos : (0 : ℝ) < Fintype.card (Fin (L + 1) → ιg) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hιh_pos : (0 : ℝ) < Fintype.card ιh := Nat.cast_pos.mpr Fintype.card_pos
    rw [Nat.cast_mul, div_le_iff₀ (mul_pos hιh_pos hfun_pos)]
    calc _ ≤ ∑ _θg : Fin (L + 1) → ιg, (2 / 5 : ℝ) * Fintype.card ιh := hsum_le
      _ = Fintype.card (Fin (L + 1) → ιg) * ((2 / 5 : ℝ) * Fintype.card ιh) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ = 2 / 5 * (Fintype.card ιh * Fintype.card (Fin (L + 1) → ιg)) := by ring
  have hhi : (dens {θ : ιh × (Fin (L + 1) → ιg) | hi < est θ} : ℝ) ≤ 3 / 8 :=
    sketchEstimate_upper_tail inst Q hr hM hk hh hg
  have hmed := dens_median_mem_Icc_ge est hlo hhi t
  have h24 : 2 * (24 / 25 : ℝ) ^ t ≤ δ := by
    have h1 : (24 / 25 : ℝ) ≤ Real.exp (-(1 / 25 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 25 : ℝ))
      linarith
    have h2 : (24 / 25 : ℝ) ^ t ≤ Real.exp (-(t : ℝ) / 25) := by
      calc (24 / 25 : ℝ) ^ t
          ≤ (Real.exp (-(1 / 25 : ℝ))) ^ t := pow_le_pow_left₀ (by norm_num) h1 t
        _ = Real.exp ((t : ℝ) * (-(1 / 25 : ℝ))) := (Real.exp_nat_mul _ t).symm
        _ = Real.exp (-(t : ℝ) / 25) := by ring_nf
    have h3 : -(t : ℝ) / 25 ≤ -Real.log (2 / δ) := by linarith
    calc 2 * (24 / 25 : ℝ) ^ t
        ≤ 2 * Real.exp (-(t : ℝ) / 25) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (by norm_num)
      _ = 2 * (2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ := by field_simp [hδ0.ne']
  exact (by linarith : 1 - δ ≤ 1 - 2 * (24 / 25 : ℝ) ^ t).trans hmed

/-- **Corollary (`M = ⌈1 / ε⌉` counters)**: with the paper's `O(m ε⁻¹ log n log r log(1/δ))` bit
space and `O(r ε⁻¹ log n log(1/δ))` query time, Algorithm 4 achieves sharp additive error
`4 √ε · n_Q` (and exact 3-approximation whenever `ε ≤ (9 / 16) · (n_{Q,k}^- / n_Q)^2`). -/
theorem thm_sketch_invEps {n m L : ℕ} {ιh ιg : Type*}
    [Fintype ιh] [Nonempty ιh] [Fintype ιg] [Nonempty ιg]
    (inst : CLAVInstance n m) {Q : Finset (Fin m)} {r : ℕ} (hQ : Q.card = r) (hr : 2 ≤ r)
    (hnL : n ≤ 2 ^ L) {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {M : ℕ} (hM : 1 / ε ≤ M)
    {h : ιh → Fin n → Fin (2 ^ L)} (hh : IsPairwiseIndependentHash h)
    {g : ιg → Fin n → Fin M} (hg : IsPairwiseIndependentHash g)
    {t : ℕ} (ht : 25 * Real.log (2 / δ) ≤ t) :
    let nMinus : ℕ := inst.clavCount Q (k * (1 - 1 / (r : ℝ)))
    1 - δ ≤ (dens {ω : Fin (2 * t) → ιh × (Fin (L + 1) → ιg) |
      inst.medianSketchEstimate r k h g Q t ω ∈
        Set.Icc ((inst.clavCount Q k : ℝ) / 3)
          (3 * (nMinus : ℝ) + 4 * Real.sqrt ε * (inst.queryDistinctUsers Q : ℝ))} : ℝ) := by
  classical
  have hMpos : 1 ≤ M := by
    have : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
    exact Nat.cast_pos.mp this
  obtain ⟨hprob, hhi⟩ := thm_sketch inst hQ hr hMpos hnL hk hδ0 hδ1 hh hg ht
  have hsqrt : (Real.sqrt M)⁻¹ ≤ Real.sqrt ε := by
    have h1 : Real.sqrt (1 / ε) ≤ Real.sqrt M := Real.sqrt_le_sqrt hM
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div] at h1
    have hε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hMpos)
    exact (inv_le_comm₀ hM_pos hε_pos).mpr h1
  have hbound : 3 * (inst.clavCount Q (k * (1 - 1 / (r : ℝ))) : ℝ) +
      4 * (inst.queryDistinctUsers Q : ℝ) / Real.sqrt M ≤
      3 * (inst.clavCount Q (k * (1 - 1 / (r : ℝ))) : ℝ) +
        4 * Real.sqrt ε * (inst.queryDistinctUsers Q : ℝ) := by
    have : 4 * (inst.queryDistinctUsers Q : ℝ) / Real.sqrt M ≤
        4 * Real.sqrt ε * (inst.queryDistinctUsers Q : ℝ) := by
      rw [div_eq_mul_inv]
      calc 4 * (inst.queryDistinctUsers Q : ℝ) * (Real.sqrt M)⁻¹
          ≤ 4 * (inst.queryDistinctUsers Q : ℝ) * Real.sqrt ε := by gcongr
        _ = 4 * Real.sqrt ε * (inst.queryDistinctUsers Q : ℝ) := by ring
    linarith
  have hsub : (univ.filter fun ω : Fin (2 * t) → ιh × (Fin (L + 1) → ιg) =>
      inst.medianSketchEstimate r k h g Q t ω ∈
        Set.Icc ((inst.clavCount Q k : ℝ) / 3)
          (max (3 * (inst.clavCount Q (k * (1 - 1 / (r : ℝ))) : ℝ))
            (4 * (inst.queryDistinctUsers Q : ℝ) / Real.sqrt M))) ⊆
      univ.filter fun ω =>
        inst.medianSketchEstimate r k h g Q t ω ∈
          Set.Icc ((inst.clavCount Q k : ℝ) / 3)
            (3 * (inst.clavCount Q (k * (1 - 1 / (r : ℝ))) : ℝ) +
              4 * Real.sqrt ε * (inst.queryDistinctUsers Q : ℝ)) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, Set.mem_Icc] at hω ⊢
    exact ⟨hω.1, hω.2.trans (hhi.trans hbound)⟩
  exact hprob.trans (by exact_mod_cast dens_le_dens hsub)

/-- **Corollary (`M = ⌈16 / ε²⌉` counters)**: increasing counters per level from `1 / ε` to
`16 / ε²` restores the exact `ε n_Q` additive error (and exact 3-approximation whenever
`ε ≤ 3 n_{Q,k}^- / n_Q`) with `O(m ε⁻² log n log r log(1/δ))` bits of space and
`O(r ε⁻² log n log(1/δ))` query time. -/
theorem thm_sketch_invEpsSq {n m L : ℕ} {ιh ιg : Type*}
    [Fintype ιh] [Nonempty ιh] [Fintype ιg] [Nonempty ιg]
    (inst : CLAVInstance n m) {Q : Finset (Fin m)} {r : ℕ} (hQ : Q.card = r) (hr : 2 ≤ r)
    (hnL : n ≤ 2 ^ L) {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {M : ℕ} (hM : 16 / ε ^ 2 ≤ M)
    {h : ιh → Fin n → Fin (2 ^ L)} (hh : IsPairwiseIndependentHash h)
    {g : ιg → Fin n → Fin M} (hg : IsPairwiseIndependentHash g)
    {t : ℕ} (ht : 25 * Real.log (2 / δ) ≤ t) :
    let nMinus : ℕ := inst.clavCount Q (k * (1 - 1 / (r : ℝ)))
    1 - δ ≤ (dens {ω : Fin (2 * t) → ιh × (Fin (L + 1) → ιg) |
      inst.medianSketchEstimate r k h g Q t ω ∈
        Set.Icc ((inst.clavCount Q k : ℝ) / 3)
          (3 * (nMinus : ℝ) + ε * (inst.queryDistinctUsers Q : ℝ))} : ℝ) := by
  classical
  have hMpos : 1 ≤ M := by
    have : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
    exact Nat.cast_pos.mp this
  obtain ⟨hprob, hhi⟩ := thm_sketch inst hQ hr hMpos hnL hk hδ0 hδ1 hh hg ht
  have h4sqrt : 4 / Real.sqrt M ≤ ε := by
    have hM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hMpos)
    rw [div_le_iff₀ hM_pos]
    have hsq : (4 : ℝ) ^ 2 ≤ (ε * Real.sqrt M) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
      have h1 := mul_le_mul_of_nonneg_left hM (sq_nonneg ε)
      have h2 : ε ^ 2 * (16 / ε ^ 2) = 16 := by field_simp [hε.ne']
      linarith
    nlinarith [mul_nonneg hε.le hM_pos.le]
  have hbound : 3 * (inst.clavCount Q (k * (1 - 1 / (r : ℝ))) : ℝ) +
      4 * (inst.queryDistinctUsers Q : ℝ) / Real.sqrt M ≤
      3 * (inst.clavCount Q (k * (1 - 1 / (r : ℝ))) : ℝ) +
        ε * (inst.queryDistinctUsers Q : ℝ) := by
    have : 4 * (inst.queryDistinctUsers Q : ℝ) / Real.sqrt M ≤
        ε * (inst.queryDistinctUsers Q : ℝ) := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right h4sqrt (Nat.cast_nonneg _)
    linarith
  have hsub : (univ.filter fun ω : Fin (2 * t) → ιh × (Fin (L + 1) → ιg) =>
      inst.medianSketchEstimate r k h g Q t ω ∈
        Set.Icc ((inst.clavCount Q k : ℝ) / 3)
          (max (3 * (inst.clavCount Q (k * (1 - 1 / (r : ℝ))) : ℝ))
            (4 * (inst.queryDistinctUsers Q : ℝ) / Real.sqrt M))) ⊆
      univ.filter fun ω =>
        inst.medianSketchEstimate r k h g Q t ω ∈
          Set.Icc ((inst.clavCount Q k : ℝ) / 3)
            (3 * (inst.clavCount Q (k * (1 - 1 / (r : ℝ))) : ℝ) +
              ε * (inst.queryDistinctUsers Q : ℝ)) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, Set.mem_Icc] at hω ⊢
    exact ⟨hω.1, hω.2.trans (hhi.trans hbound)⟩
  exact hprob.trans (by exact_mod_cast dens_le_dens hsub)

/-- Exact bit-space and query-time accounting for the `M`-counter sketch with `2 t` median
repetitions (`main.tex:629-631`):
- Total bit space: `2 t · m · (L + 1) · M · (Nat.log 2 (r ^ 2) + 1)` bits
  (`O(m M log n log r log(1/δ))`);
- Total query time: `2 t · r · (L + 1) · M` counter additions (`O(r M log n log(1/δ))`; note
  `main.tex:609` omits the factor `r` that appears in `main.tex:289` and `main.tex:630`). -/
theorem sketch_space_and_queryTime (m L M r t : ℕ) :
    let counterBits : ℕ := Nat.log 2 (r ^ 2) + 1
    let totalBits : ℕ := 2 * t * m * (L + 1) * M * counterBits
    let queryAdditions : ℕ := 2 * t * r * (L + 1) * M
    (∀ c : ℕ, c ≤ r ^ 2 → c < 2 ^ counterBits) ∧
    totalBits = 2 * t * m * (L + 1) * M * (Nat.log 2 (r ^ 2) + 1) ∧
    queryAdditions = 2 * t * r * (L + 1) * M := by
  refine ⟨fun c hc => hc.trans_lt (Nat.lt_pow_succ_log_self (by decide) (r ^ 2)), rfl, rfl⟩

end Papers.arxiv_2601_09489
