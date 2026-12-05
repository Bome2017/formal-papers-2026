module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.Cumulants
public import PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.Edgeworth
public import Papers.arxiv_2608_16144.Basic

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Multinomial
import Papers.arxiv_2608_16144.GaussianMoments

/-!
# Bulk Taylor Expansion Setup and Coefficient Identities

This module sets up the bulk truncation window $M_n(s)$, the Edgeworth polynomial sum $R_n(x)$,
the bulk Rényi sum $I(M_n(s))$, the expansion coefficients $b_j$, and the partition-combinatorial
Taylor identities used in Section 7 of Zhen Fu and Jiange Li, *"Central limit theorem in Rényi
divergence for lattice random variables"* (`arXiv:2608.16144`).

## Main declarations

* `Papers.arxiv_2608_16144.bulkRadiusM` ($M_n(s)$),
  `Papers.arxiv_2608_16144.bulkIndexFinset`, and
  `Papers.arxiv_2608_16144.latticeBulkSum` ($I(M_n(s))$).
* `Papers.arxiv_2608_16144.bulkEdgeworthPolySum` ($R_n(x)$) and `abs_bulkEdgeworthPolySum_le`.
* `Papers.arxiv_2608_16144.bulkExpansionCoeff` ($b_j$), `bulkExpansionCoeff_zero`,
  `sum_taylor_bulkEdgeworthPolySum_integral_eq`, and
  `tendsto_bulkTaylor_sub_expansion_zero`.

## Source correspondence

* Section 7 (`sec:bulk`, `eq:I_Mn`, `eq:p/q-expansion`--`eq:I_M discrete`, lines 1608--1740) of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Nat Pointwise Topology

namespace Papers.arxiv_2608_16144

/-! ### 1. Canonical Bulk Definitions and Evaluation APIs -/

/-- Truncation radius `M_n(s) = √((s - 2) * log n)` for the bulk window `|x_{n,k}| ≤ M_n(s)`. -/
def bulkRadiusM (s n : ℕ) : ℝ := Real.sqrt (((s : ℝ) - 2) * Real.log (n : ℝ))

/-- Definitional unfolding of `bulkRadiusM`. -/
theorem bulkRadiusM_def (s n : ℕ) :
    bulkRadiusM s n = Real.sqrt (((s : ℝ) - 2) * Real.log (n : ℝ)) := rfl

/-- Nonnegativity of `bulkRadiusM s n`. -/
theorem bulkRadiusM_nonneg (s n : ℕ) : 0 ≤ bulkRadiusM s n := Real.sqrt_nonneg _

/-- Strict positivity of `bulkRadiusM s n` when `3 ≤ s` and `2 ≤ n`. -/
theorem bulkRadiusM_pos {s n : ℕ} (hs : 3 ≤ s) (hn : 2 ≤ n) : 0 < bulkRadiusM s n :=
  Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 2 < s)))
    (Real.log_pos (by exact_mod_cast hn)))

/-- Square identity `(bulkRadiusM s n) ^ 2 = ((s : ℝ) - 2) * log n` for `2 ≤ s`, `1 ≤ n`. -/
theorem bulkRadiusM_sq {s n : ℕ} (hs : 2 ≤ s) (hn : 1 ≤ n) :
    bulkRadiusM s n ^ 2 = ((s : ℝ) - 2) * Real.log (n : ℝ) :=
  Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hs))
    (Real.log_nonneg (by exact_mod_cast hn)))

/-- Convergence `(√n)⁻¹ → 0` as `n → ∞`. -/
theorem tendsto_inv_sqrt_zero : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- Divergence `M_n(s) → ∞` as `n → ∞` when `3 ≤ s`. -/
theorem tendsto_bulkRadiusM_atTop {s : ℕ} (hs : 3 ≤ s) :
    Tendsto (bulkRadiusM s) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).const_mul_atTop
      (sub_pos.mpr (by exact_mod_cast (by omega : 2 < s))))

/-- Convergence `M_n(s) ^ k * (√n)⁻¹ → 0` as `n → ∞`. -/
theorem tendsto_bulkRadiusM_pow_mul_inv_sqrt_zero (s k : ℕ) :
    Tendsto (fun n : ℕ ↦ bulkRadiusM s n ^ k * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
  by_cases hs : s ≤ 2
  · have hle : ∀ n : ℕ, 1 ≤ n → bulkRadiusM s n = 0 := fun n hn ↦ by
      rw [bulkRadiusM_def, Real.sqrt_eq_zero']
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hs))
        (Real.log_nonneg (by exact_mod_cast hn))
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using tendsto_inv_sqrt_zero
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hle n hn, zero_pow hk.ne', zero_mul]
  · have hs_pos : (0 : ℝ) < (s : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < s))
    have hlo : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ ((k : ℝ) / 2) / (n : ℝ) ^ (1 / 2 : ℝ))
        atTop (𝓝 0) :=
      ((_root_.isLittleO_log_rpow_rpow_atTop ((k : ℝ) / 2)
        one_half_pos).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have hlo' : Tendsto (fun n : ℕ ↦ Real.sqrt ((s : ℝ) - 2) ^ k *
        (Real.log (n : ℝ) ^ ((k : ℝ) / 2) / (n : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using hlo.const_mul (Real.sqrt ((s : ℝ) - 2) ^ k)
    refine hlo'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [bulkRadiusM_def, Real.sqrt_mul hs_pos.le, mul_pow, Real.sqrt_eq_rpow (n : ℝ),
      ← div_eq_mul_inv, mul_div_assoc]
    congr 2; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (Real.log_nonneg (by exact_mod_cast hn))]; congr 1; ring

/-- Finite index set of lattice indices `k : ℤ` inside `|latticePoint a h n k| ≤ M_n(s)`. -/
def bulkIndexFinset (a h : ℝ) (s n : ℕ) : Finset ℤ :=
  let M := bulkRadiusM s n
  Finset.Icc ⌈(-M * Real.sqrt n - (n : ℝ) * a) / h⌉ ⌊(M * Real.sqrt n - (n : ℝ) * a) / h⌋

/-- Definitional unfolding of `bulkIndexFinset`. -/
theorem bulkIndexFinset_def (a h : ℝ) (s n : ℕ) :
    bulkIndexFinset a h s n = let M := bulkRadiusM s n
      Finset.Icc ⌈(-M * Real.sqrt n - (n : ℝ) * a) / h⌉ ⌊(M * Real.sqrt n - (n : ℝ) * a) / h⌋ :=
  rfl

/-- Membership characterization for `bulkIndexFinset` when `0 < h` and `1 ≤ n`. -/
theorem mem_bulkIndexFinset_iff {a h : ℝ} (hh : 0 < h) (s : ℕ) {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    k ∈ bulkIndexFinset a h s n ↔ |latticePoint a h n k| ≤ bulkRadiusM s n := by
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [bulkIndexFinset_def, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le, latticePoint_def,
    le_div_iff₀ hsqn, div_le_iff₀ hsqn, div_le_iff₀ hh, le_div_iff₀ hh]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Bulk Rényi sum `I(M_n(s)) = ∑_{|x_{n,k}| ≤ M_n(s)} p_{n,k}^α / q_{n,k}^{α-1}`. -/
def latticeBulkSum (ν : Measure ℝ) (a h : ℝ) (s n : ℕ) (α : ℝ) : ℝ :=
  ∑' k : ℤ, if |latticePoint a h n k| ≤ bulkRadiusM s n then
    (ν.real {latticePoint a h n k}) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1) else 0

/-- Definitional unfolding of `latticeBulkSum`. -/
theorem latticeBulkSum_def (ν : Measure ℝ) (a h : ℝ) (s n : ℕ) (α : ℝ) :
    latticeBulkSum ν a h s n α = ∑' k : ℤ, if |latticePoint a h n k| ≤ bulkRadiusM s n then
      (ν.real {latticePoint a h n k}) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1) else 0 :=
  rfl

/-- Finite-sum form of `latticeBulkSum` over `bulkIndexFinset a h s n` for `0 < h`, `1 ≤ n`. -/
theorem latticeBulkSum_eq_sum (ν : Measure ℝ) {a h : ℝ} (hh : 0 < h) (s : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (α : ℝ) :
    latticeBulkSum ν a h s n α = ∑ k ∈ bulkIndexFinset a h s n,
      (ν.real {latticePoint a h n k}) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1) := by
  rw [latticeBulkSum_def, tsum_eq_sum (s := bulkIndexFinset a h s n)]
  · exact Finset.sum_congr rfl fun k hk ↦ by simp [(mem_bulkIndexFinset_iff hh s hn k).mp hk]
  · exact fun k hk ↦ by simp [mt (mem_bulkIndexFinset_iff hh s hn k).mpr hk]

/-- Edgeworth correction polynomial sum `R_n(x) = ∑_{ℓ=1}^{s-2} Q_ℓ(x) * n ^ (-ℓ / 2)`. -/
def bulkEdgeworthPolySum (μ : Measure ℝ) (s n : ℕ) (x : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 (s - 2),
    Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) ℓ) * (Real.sqrt n)⁻¹ ^ ℓ

/-- Definitional unfolding of `bulkEdgeworthPolySum`. -/
theorem bulkEdgeworthPolySum_def (μ : Measure ℝ) (s n : ℕ) (x : ℝ) :
    bulkEdgeworthPolySum μ s n x = ∑ ℓ ∈ Finset.Icc 1 (s - 2),
      Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) ℓ) * (Real.sqrt n)⁻¹ ^ ℓ := rfl

/-- When `s ≤ 2`, `bulkEdgeworthPolySum μ s n x = 0`. -/
@[simp] theorem bulkEdgeworthPolySum_of_le (μ : Measure ℝ) {s : ℕ} (hs : s ≤ 2) (n : ℕ) (x : ℝ) :
    bulkEdgeworthPolySum μ s n x = 0 := by
  rw [bulkEdgeworthPolySum_def, Nat.sub_eq_zero_of_le hs]; simp

/-- At `s = 3`, `bulkEdgeworthPolySum μ 3 n x = eval x (edgeworthPoly ... 1) * (√n)⁻¹`. -/
theorem bulkEdgeworthPolySum_three (μ : Measure ℝ) (n : ℕ) (x : ℝ) :
    bulkEdgeworthPolySum μ 3 n x =
      Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) 1) * (Real.sqrt n)⁻¹ := by
  rw [bulkEdgeworthPolySum_def]; simp

/-- Decomposition `edgeworthDensity ... = stdGaussianPDF x * (1 + bulkEdgeworthPolySum ...)`. -/
theorem edgeworthDensity_eq_stdGaussianPDF_mul_one_add (μ : Measure ℝ) (s n : ℕ) (x : ℝ) :
    edgeworthDensity (measureMomentCumulant μ) s n x =
      stdGaussianPDF x * (1 + bulkEdgeworthPolySum μ s n x) := by
  rw [edgeworthDensity_def, stdGaussianPDF_def, bulkEdgeworthPolySum_def]

/-- Uniform polynomial growth bound on `bulkEdgeworthPolySum μ s n x` for `n ≥ 1`. -/
theorem abs_bulkEdgeworthPolySum_le (μ : Measure ℝ) (s : ℕ) :
    ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      |bulkEdgeworthPolySum μ s n x| ≤ C * (Real.sqrt n)⁻¹ * (1 + |x| ^ (3 * (s - 2))) := by
  let Q := edgeworthPoly (measureMomentCumulant μ)
  let B : ℕ → ℝ := fun ℓ ↦ ∑ d ∈ Finset.range ((Q ℓ).natDegree + 1), |(Q ℓ).coeff d|
  refine ⟨∑ ℓ ∈ Finset.Icc 1 (s - 2), B ℓ,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun n hn x ↦ ?_⟩
  have hsq1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hinv_le : (Real.sqrt n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq1
  have hinv_nn : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [bulkEdgeworthPolySum_def, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
  have hdeg := (natDegree_edgeworthPoly_le (measureMomentCumulant μ) ℓ).trans
    (Nat.mul_le_mul_left 3 (Finset.mem_Icc.mp hℓ).2)
  have hQ : |Polynomial.eval x (Q ℓ)| ≤ B ℓ * (1 + |x| ^ (3 * (s - 2))) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    have hd_le : d ≤ 3 * (s - 2) := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)).trans hdeg
    have hxpow : |x| ^ d ≤ 1 + |x| ^ (3 * (s - 2)) := (le_total |x| 1).elim
      (fun h ↦ (pow_le_one₀ (abs_nonneg x) h).trans (le_add_of_nonneg_right (by positivity)))
      (fun h ↦ (pow_le_pow_right₀ h hd_le).trans (le_add_of_nonneg_left zero_le_one))
    rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left hxpow (abs_nonneg _)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hinv_nn ℓ)]
  calc _ ≤ (B ℓ * (1 + |x| ^ (3 * (s - 2)))) * (Real.sqrt n)⁻¹ :=
        mul_le_mul hQ ((pow_le_pow_of_le_one hinv_nn hinv_le
          (Finset.mem_Icc.mp hℓ).1).trans_eq (pow_one _)) (pow_nonneg hinv_nn ℓ)
          (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
    _ = B ℓ * (Real.sqrt n)⁻¹ * (1 + |x| ^ (3 * (s - 2))) := by ring

/-- `j`-th coefficient `b_j` in the bulk Rényi divergence expansion (`prop:bulk-expansion`). -/
def bulkExpansionCoeff (μ : Measure ℝ) (α : ℝ) (j : ℕ) : ℝ :=
  ∑ p : Nat.Partition (2 * j),
    (∏ i ∈ Finset.range p.parts.card, (α - (i : ℝ))) /
      (∏ r ∈ Finset.Icc 1 (2 * j), ((p.parts.count r).factorial : ℝ)) *
      ∫ x : ℝ, (∏ r ∈ Finset.Icc 1 (2 * j),
        (Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) r)) ^ (p.parts.count r)) *
        stdGaussianPDF x

/-- Definitional unfolding of `bulkExpansionCoeff`. -/
theorem bulkExpansionCoeff_def (μ : Measure ℝ) (α : ℝ) (j : ℕ) :
    bulkExpansionCoeff μ α j = ∑ p : Nat.Partition (2 * j),
      (∏ i ∈ Finset.range p.parts.card, (α - (i : ℝ))) /
        (∏ r ∈ Finset.Icc 1 (2 * j), ((p.parts.count r).factorial : ℝ)) *
        ∫ x : ℝ, (∏ r ∈ Finset.Icc 1 (2 * j),
          (Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) r)) ^
            (p.parts.count r)) * stdGaussianPDF x := rfl

/-- At `j = 0`, `bulkExpansionCoeff μ α 0 = 1`. -/
@[simp] theorem bulkExpansionCoeff_zero (μ : Measure ℝ) (α : ℝ) :
    bulkExpansionCoeff μ α 0 = 1 := by
  rw [bulkExpansionCoeff_def, Nat.mul_zero, Fintype.sum_unique]
  simp only [Nat.Partition.partition_zero_parts, Multiset.card_zero, Finset.range_zero,
    Finset.prod_empty, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Multiset.count_zero, pow_zero,
    one_mul, div_one]
  simpa [stdGaussianPDF_def] using integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-! ### 2. Partition Expansion of `(1 + R_n)^α` -/

private lemma multiset_prod_map_mul {α : Type*} (m : Multiset α) (f g : α → ℝ) :
    (m.map fun r ↦ f r * g r).prod = (m.map f).prod * (m.map g).prod := by
  induction m using Multiset.induction_on <;> simp [*, mul_mul_mul_comm]

private lemma multiset_prod_map_pow (m : Multiset ℕ) (c : ℝ) :
    (m.map fun r ↦ c ^ r).prod = c ^ m.sum := by
  induction m using Multiset.induction_on <;> simp [*, pow_add]

private lemma multiset_card_le_sum (m : Multiset ℕ) (hm : ∀ r ∈ m, 1 ≤ r) : m.card ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have ha := hm a (Multiset.mem_cons_self _ _)
    have hm' := ih fun r hr ↦ hm r (Multiset.mem_cons_of_mem hr); omega

private lemma inv_factorial_mul_countPerms (s : Finset ℕ) (m : Multiset ℕ) (hm : ∀ r ∈ m, r ∈ s) :
    ((m.card.factorial : ℝ)⁻¹ * (m.countPerms : ℝ)) = ∏ r ∈ s, ((m.count r).factorial : ℝ)⁻¹ := by
  have hsub : m.toFinsupp.support ⊆ s := fun r hr ↦ hm r (Multiset.count_pos.mp
    (Nat.pos_of_ne_zero (by simpa [Multiset.toFinsupp_apply] using Finsupp.mem_support_iff.mp hr)))
  have hspec := Nat.multinomial_spec m.toFinsupp.support m.toFinsupp
  have hsum : ∑ r ∈ m.toFinsupp.support, m.toFinsupp r = m.card := by
    rw [← Multiset.toFinset_sum_count_eq m]; exact Finset.sum_congr (by ext r; simp) fun _ _ ↦ rfl
  rw [show Nat.multinomial m.toFinsupp.support m.toFinsupp = m.countPerms from rfl, hsum] at hspec
  have hprod_eq : ∏ r ∈ s, (m.count r).factorial =
      ∏ r ∈ m.toFinsupp.support, (m.toFinsupp r).factorial := by
    symm; refine Finset.prod_subset hsub fun r _ hr ↦ ?_
    simp [show m.count r = 0 by
      rw [← Multiset.toFinsupp_apply]; exact Finsupp.notMem_support_iff.mp hr]
  have hreal : (∏ r ∈ s, ((m.count r).factorial : ℝ)) * (m.countPerms : ℝ) =
      (m.card.factorial : ℝ) := by
    exact_mod_cast (by rwa [hprod_eq] :
      (∏ r ∈ s, (m.count r).factorial) * m.countPerms = m.card.factorial)
  have hpos : (0 : ℝ) < ∏ r ∈ s, ((m.count r).factorial : ℝ) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  rw [Finset.prod_inv_distrib]; field_simp [hpos.ne']; linarith [hreal]

private lemma partition_count_prod_eq_of_subset {N : ℕ} (p : Nat.Partition N) {s : Finset ℕ}
    (hs : ∀ r ∈ p.parts, r ∈ s) {f : ℕ → ℝ} (hf : ∀ r, p.parts.count r = 0 → f r = 1) :
    (∏ r ∈ Finset.Icc 1 N, f r) = ∏ r ∈ s, f r := by
  have hsub1 : p.parts.toFinset ⊆ Finset.Icc 1 N := fun r hr ↦ by
    have hm := Multiset.mem_toFinset.mp hr
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hm, Nat.Partition.le_of_mem_parts hm⟩
  rw [← Finset.prod_subset hsub1 fun r _ hr ↦
      hf r (Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hr)),
    ← Finset.prod_subset (fun r hr ↦ hs r (Multiset.mem_toFinset.mp hr)) fun r _ hr ↦
      hf r (Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hr))]

/-- Expansion of `(bulkEdgeworthPolySum μ s n x) ^ m` as a symmetric sum over `Sym ℕ m`. -/
theorem bulkEdgeworthPolySum_pow_eq (μ : Measure ℝ) (s n m : ℕ) (x : ℝ) :
    bulkEdgeworthPolySum μ s n x ^ m = ∑ σ ∈ (Finset.Icc 1 (s - 2)).sym m,
      (σ.val.countPerms : ℝ) * (Real.sqrt n)⁻¹ ^ σ.val.sum * Polynomial.eval x
        (∏ r ∈ Finset.Icc 1 (s - 2),
          edgeworthPoly (measureMomentCumulant μ) r ^ σ.val.count r) := by
  rw [bulkEdgeworthPolySum_def, Finset.sum_pow]; refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [multiset_prod_map_mul, multiset_prod_map_pow, Finset.prod_multiset_map_count]
  have hprod : (∏ r ∈ σ.val.toFinset,
      Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) r) ^ σ.val.count r) =
      Polynomial.eval x (∏ r ∈ Finset.Icc 1 (s - 2),
        edgeworthPoly (measureMomentCumulant μ) r ^ σ.val.count r) := by
    rw [Polynomial.eval_prod]; simp_rw [Polynomial.eval_pow]
    exact Finset.prod_subset (fun r hr ↦
        Finset.mem_sym_iff.mp hσ r (Sym.mem_coe.mp (Multiset.mem_toFinset.mp hr)))
      fun r _ hr ↦ by
        rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hr), pow_zero]
  rw [hprod]; ring

private lemma integral_partition_edgeworthPoly_odd_eq_zero (μ : Measure ℝ) {N : ℕ} (hN : Odd N)
    (p : Nat.Partition N) :
    ∫ x : ℝ, (∏ r ∈ Finset.Icc 1 N,
      (Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) r)) ^ (p.parts.count r)) *
      stdGaussianPDF x = 0 := by
  let g : ℝ → ℝ := fun x ↦ (∏ r ∈ Finset.Icc 1 N,
    (Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) r)) ^ (p.parts.count r)) *
    stdGaussianPDF x
  have hsum_deg : ∑ r ∈ Finset.Icc 1 N, r * p.parts.count r = N := by
    have hsub : p.parts.toFinset ⊆ Finset.Icc 1 N := fun r hr ↦ by
      have hm := Multiset.mem_toFinset.mp hr
      exact Finset.mem_Icc.mpr ⟨p.parts_pos hm, Nat.Partition.le_of_mem_parts hm⟩
    rw [← Finset.sum_subset hsub fun r _ hr ↦ by
      rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hr), mul_zero]]
    simpa [smul_eq_mul, mul_comm, p.parts_sum] using (Finset.sum_multiset_count p.parts).symm
  have hodd : ∀ x : ℝ, g (-x) = -g x := fun x ↦ by
    have hterm : ∀ r ∈ Finset.Icc 1 N,
        (Polynomial.eval (-x) (edgeworthPoly (measureMomentCumulant μ) r)) ^ (p.parts.count r) =
          (-1 : ℝ) ^ (r * p.parts.count r) *
            (Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) r)) ^ (p.parts.count r) :=
      fun r _ ↦ by
        rw [show Polynomial.eval (-x) (edgeworthPoly (measureMomentCumulant μ) r) =
          (-1 : ℝ) ^ r * Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) r) from by
            simpa using aeval_neg_edgeworthPoly (measureMomentCumulant μ) r x, mul_pow, ← pow_mul]
    dsimp only [g]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      hsum_deg, Odd.neg_one_pow hN, stdGaussianPDF_neg]; ring
  have hint := integral_neg_eq_self g volume
  have hneg : ∫ x : ℝ, g (-x) = -∫ x : ℝ, g x := by simp_rw [hodd]; exact integral_neg g
  linarith

private lemma inv_sqrt_pow_two_mul (n j : ℕ) :
    (Real.sqrt n)⁻¹ ^ (2 * j) = (n : ℝ) ^ (-(j : ℤ)) := by
  rw [pow_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), zpow_neg, zpow_natCast, inv_pow]

private def bulkFilteredCoeff (μ : Measure ℝ) (α : ℝ) (s N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Nat.Partition N)).filter
      (fun p ↦ (∀ r ∈ p.parts, r ≤ s - 2) ∧ 1 ≤ p.parts.card ∧ p.parts.card ≤ s - 2),
    (∏ i ∈ Finset.range p.parts.card, (α - (i : ℝ))) /
      (∏ r ∈ Finset.Icc 1 N, ((p.parts.count r).factorial : ℝ)) *
      ∫ x : ℝ, (∏ r ∈ Finset.Icc 1 N,
        (Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) r)) ^ (p.parts.count r)) *
        stdGaussianPDF x

private lemma bulkFilteredCoeff_eq_bulkExpansionCoeff (μ : Measure ℝ) (α : ℝ) {s j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ (s - 2) / 2) :
    bulkFilteredCoeff μ α s (2 * j) = bulkExpansionCoeff μ α j := by
  have h2j_le : 2 * j ≤ s - 2 := by omega
  rw [bulkFilteredCoeff, bulkExpansionCoeff_def]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  rw [Finset.filter_eq_self]; intro p _
  have hcard1 : 1 ≤ p.parts.card := by
    by_contra hc
    have hsum := p.parts_sum
    rw [Multiset.card_eq_zero.mp (by omega : p.parts.card = 0), Multiset.sum_zero] at hsum; omega
  exact ⟨fun r hr ↦ (Nat.Partition.le_of_mem_parts hr).trans h2j_le, hcard1,
    (multiset_card_le_sum p.parts fun _ hr ↦ p.parts_pos hr).trans (p.parts_sum.trans_le h2j_le)⟩

private lemma sum_taylor_bulkEdgeworthPolySum_integral_eq_filtered (μ : Measure ℝ) (α : ℝ)
    {s : ℕ} (hs : 3 ≤ s) (n : ℕ) :
    1 + ∑ m ∈ Finset.Icc 1 (s - 2), (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
        ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x =
      (1 + ∑ j ∈ Finset.Icc 1 ((s - 2) / 2), bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))) +
      ∑ j ∈ Finset.Icc ((s - 2) / 2 + 1) ((s - 2) ^ 2 / 2),
        bulkFilteredCoeff μ α s (2 * j) * (n : ℝ) ^ (-(j : ℤ)) := by
  let Q := edgeworthPoly (measureMomentCumulant μ)
  have hterm : ∀ m ∈ Finset.Icc 1 (s - 2),
      (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
        ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x =
      ∑ σ ∈ (Finset.Icc 1 (s - 2)).sym m, ((∏ i ∈ Finset.range m, (α - (i : ℝ))) /
        (∏ r ∈ Finset.Icc 1 (s - 2), ((σ.val.count r).factorial : ℝ)) *
        ∫ x : ℝ, (∏ r ∈ Finset.Icc 1 (s - 2), Polynomial.eval x (Q r) ^ σ.val.count r) *
          stdGaussianPDF x) * (Real.sqrt n)⁻¹ ^ σ.val.sum := fun m _ ↦ by
    rw [show (fun x : ℝ ↦ bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x) =
        fun x : ℝ ↦ ∑ σ ∈ (Finset.Icc 1 (s - 2)).sym m,
          ((σ.val.countPerms : ℝ) * (Real.sqrt n)⁻¹ ^ σ.val.sum) *
            (Polynomial.eval x (∏ r ∈ Finset.Icc 1 (s - 2), Q r ^ σ.val.count r) *
              stdGaussianPDF x) by
        ext x; rw [bulkEdgeworthPolySum_pow_eq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum _ fun _ _ ↦ (integrable_eval_mul_stdGaussianPDF _).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hcf := inv_factorial_mul_countPerms (Finset.Icc 1 (s - 2)) σ.val
      fun r hr ↦ Finset.mem_sym_iff.mp hσ r (Sym.mem_coe.mp hr)
    rw [σ.2, Finset.prod_inv_distrib] at hcf
    rw [integral_const_mul, show (fun x : ℝ ↦
        Polynomial.eval x (∏ r ∈ Finset.Icc 1 (s - 2), Q r ^ σ.val.count r) * stdGaussianPDF x) =
        fun x : ℝ ↦ (∏ r ∈ Finset.Icc 1 (s - 2), Polynomial.eval x (Q r) ^ σ.val.count r) *
          stdGaussianPDF x from funext fun x ↦ by
          rw [Polynomial.eval_prod]; simp_rw [Polynomial.eval_pow]]
    calc _ = (∏ i ∈ Finset.range m, (α - (i : ℝ))) *
          ((m.factorial : ℝ)⁻¹ * (σ.val.countPerms : ℝ)) *
          (∫ x : ℝ, (∏ r ∈ Finset.Icc 1 (s - 2), Polynomial.eval x (Q r) ^ σ.val.count r) *
            stdGaussianPDF x) * (Real.sqrt n)⁻¹ ^ σ.val.sum := by ring
      _ = _ := by rw [hcf, div_eq_mul_inv]
  have hsum_sigma : (∑ m ∈ Finset.Icc 1 (s - 2),
        (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
          ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x) =
      ∑ N ∈ Finset.Icc 1 ((s - 2) ^ 2), bulkFilteredCoeff μ α s N * (Real.sqrt n)⁻¹ ^ N := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sigma']
    have hsplit : ∀ x ∈ (Finset.Icc 1 (s - 2)).sigma (fun m ↦ (Finset.Icc 1 (s - 2)).sym m),
        x.2.val.sum ∈ Finset.Icc 1 ((s - 2) ^ 2) := fun x hx ↦ by
      rcases Finset.mem_sigma.mp hx with ⟨hm, hσ⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
      have hbd : ∀ r ∈ x.2.val, 1 ≤ r ∧ r ≤ s - 2 := fun r hr ↦
        Finset.mem_Icc.mp (Finset.mem_sym_iff.mp hσ r (Sym.mem_coe.mp hr))
      have hhi : ∀ l : Multiset ℕ, (∀ r ∈ l, r ≤ s - 2) → l.sum ≤ l.card * (s - 2) := fun l hl ↦ by
        induction l using Multiset.induction_on with
        | empty => simp
        | cons a l ih =>
          simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, Nat.one_mul]
          have := hl a (Multiset.mem_cons_self _ _)
          have := ih fun r hr ↦ hl r (Multiset.mem_cons_of_mem hr); omega
      have h1 := x.2.2 ▸ multiset_card_le_sum x.2.val fun r hr ↦ (hbd r hr).1
      have h2 := x.2.2 ▸ hhi x.2.val fun r hr ↦ (hbd r hr).2
      exact Finset.mem_Icc.mpr ⟨hm1.trans h1, h2.trans
        ((Nat.mul_le_mul_right _ hm2).trans_eq (sq (s - 2)).symm)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hsplit]; refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [bulkFilteredCoeff, Finset.sum_mul]
    refine Finset.sum_bij (fun x hx ↦ ⟨x.2.val, fun {r} hr ↦ (Finset.mem_Icc.mp
        (Finset.mem_sym_iff.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1).2
          r (Sym.mem_coe.mp hr))).1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
    · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hx1, _⟩
      rcases Finset.mem_sigma.mp hx1 with ⟨hm, hσ⟩; rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr ↦
        (Finset.mem_Icc.mp (Finset.mem_sym_iff.mp hσ r (Sym.mem_coe.mp hr))).2,
        by simpa [x.2.2] using hm1, by simpa [x.2.2] using hm2⟩
    · intro ⟨m₁, σ₁⟩ _ ⟨m₂, σ₂⟩ _ heq
      have hval : σ₁.val = σ₂.val := congrArg Nat.Partition.parts heq
      have hcard : m₁ = m₂ := by rw [← σ₁.2, ← σ₂.2]; exact congrArg Multiset.card hval
      subst hcard; congr 1; exact Sym.ext hval
    · intro p hp; rcases Finset.mem_filter.mp hp with ⟨_, hparts, hc1, hc2⟩
      exact ⟨⟨p.parts.card, ⟨p.parts, rfl⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨hc1, hc2⟩, Finset.mem_sym_iff.mpr fun r hr ↦
          Finset.mem_Icc.mpr ⟨p.parts_pos hr, hparts r hr⟩⟩, p.parts_sum⟩, by ext; rfl⟩
    · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hx1, hsumN⟩
      rcases Finset.mem_sigma.mp hx1 with ⟨_, hσ⟩
      let p : Nat.Partition N := ⟨x.2.val, fun {r} hr ↦ (Finset.mem_Icc.mp
        (Finset.mem_sym_iff.mp hσ r (Sym.mem_coe.mp hr))).1, hsumN⟩
      have hp_sub : ∀ r ∈ p.parts, r ∈ Finset.Icc 1 (s - 2) := fun r hr ↦
        Finset.mem_sym_iff.mp hσ r (Sym.mem_coe.mp hr)
      have hden := partition_count_prod_eq_of_subset p hp_sub
        (f := fun r ↦ ((p.parts.count r).factorial : ℝ)) fun r hr ↦ by simp [hr]
      have hnum : ∀ y : ℝ, (∏ r ∈ Finset.Icc 1 N, Polynomial.eval y (Q r) ^ p.parts.count r) =
          ∏ r ∈ Finset.Icc 1 (s - 2), Polynomial.eval y (Q r) ^ p.parts.count r := fun y ↦
        partition_count_prod_eq_of_subset p hp_sub
          (f := fun r ↦ Polynomial.eval y (Q r) ^ p.parts.count r) fun r hr ↦ by simp [hr]
      have hrg : (∏ i ∈ Finset.range x.1, (α - (i : ℝ))) =
          ∏ i ∈ Finset.range p.parts.card, (α - (i : ℝ)) := by
        have : x.1 = p.parts.card := x.2.2.symm; rw [this]
      dsimp only
      rw [hrg, hsumN, ← hden]
      congr 2
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [Q, p]
      congr 1
      exact (hnum y).symm
  have hodd_zero : ∀ N : ℕ, Odd N → bulkFilteredCoeff μ α s N = 0 := fun N hN ↦
    Finset.sum_eq_zero fun p _ ↦ by
      rw [integral_partition_edgeworthPoly_odd_eq_zero μ hN p, mul_zero]
  have heven_sum : (∑ N ∈ Finset.Icc 1 ((s - 2) ^ 2),
        bulkFilteredCoeff μ α s N * (Real.sqrt n)⁻¹ ^ N) =
      ∑ j ∈ Finset.Icc 1 ((s - 2) ^ 2 / 2),
        bulkFilteredCoeff μ α s (2 * j) * (n : ℝ) ^ (-(j : ℤ)) := by
    rw [← Finset.sum_filter_of_ne (p := Even) fun N _ hne ↦
        Nat.not_odd_iff_even.mp fun hodd ↦ hne (by simp [hodd_zero N hodd])]
    refine (Finset.sum_bij (fun j _ ↦ 2 * j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
          by have := (Finset.mem_Icc.mp hj).2; omega⟩, ⟨j, by omega⟩⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun N hN ↦ by
        rcases Finset.mem_filter.mp hN with ⟨hNI, ⟨_, _⟩⟩; rcases Finset.mem_Icc.mp hNI with ⟨_, _⟩
        exact ⟨N / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j _ ↦ by rw [inv_sqrt_pow_two_mul])).symm
  have hle_div : (s - 2) / 2 ≤ (s - 2) ^ 2 / 2 := Nat.div_le_div_right (by
    calc s - 2 = (s - 2) * 1 := (mul_one _).symm
      _ ≤ (s - 2) * (s - 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (s - 2) ^ 2 := (sq _).symm)
  rw [hsum_sigma, heven_sum, ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
    ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ (s - 2) / 2 + 1) (by omega :
      (s - 2) / 2 + 1 ≤ (s - 2) ^ 2 / 2 + 1),
    ← Order.succ_eq_add_one ((s - 2) / 2), ← Order.succ_eq_add_one ((s - 2) ^ 2 / 2),
    Finset.Ico_succ_right_eq_Icc, Finset.Ico_succ_right_eq_Icc, add_assoc]
  congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [bulkFilteredCoeff_eq_bulkExpansionCoeff μ α (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]

/-- Exact algebraic identity expressing the degree-`(s - 2)` Taylor polynomial integral in terms of
`bulkExpansionCoeff μ α j * n ^ (-j)` plus higher-order `n ^ (-j)` terms. -/
theorem sum_taylor_bulkEdgeworthPolySum_integral_eq (μ : Measure ℝ) (α : ℝ) {s : ℕ}
    (hs : 3 ≤ s) :
    ∃ c : ℕ → ℝ, ∀ n : ℕ, 1 ≤ n →
      1 + ∑ m ∈ Finset.Icc 1 (s - 2),
          (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
            ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x =
        (1 + ∑ j ∈ Finset.Icc 1 ((s - 2) / 2), bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))) +
        ∑ j ∈ Finset.Icc ((s - 2) / 2 + 1) ((s - 2) ^ 2 / 2), c j * (n : ℝ) ^ (-(j : ℤ)) :=
  ⟨fun j ↦ bulkFilteredCoeff μ α s (2 * j), fun n _ ↦
    sum_taylor_bulkEdgeworthPolySum_integral_eq_filtered μ α hs n⟩

private lemma tendsto_rpow_mul_zpow_neg_zero {s j : ℕ} (hs : 2 ≤ s) (hj : (s - 2) / 2 < j) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) * (n : ℝ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
  have hlt : ((s : ℝ) - 2) / 2 < (j : ℝ) := by
    have hreal : ((s - 2 + 1 : ℕ) : ℝ) ≤ ((2 * j : ℕ) : ℝ) :=
      by exact_mod_cast (by omega : s - 2 + 1 ≤ 2 * j)
    rw [Nat.cast_add, Nat.cast_sub hs] at hreal; push_cast at hreal; linarith
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2 - (j : ℝ))) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop).congr
      fun n ↦ by rw [Function.comp_apply, neg_sub]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← Real.rpow_intCast (n : ℝ) (-(j : ℤ)), ← Real.rpow_add (Nat.cast_pos.mpr hn)]
  push_cast; ring_nf

/-- Asymptotic cancellation of higher-order Taylor integral terms at rate
`o(n ^ (-(s - 2) / 2))`. -/
theorem tendsto_bulkTaylor_sub_expansion_zero (μ : Measure ℝ) (α : ℝ) {s : ℕ}
    (hs : 3 ≤ s) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      |1 + (∑ m ∈ Finset.Icc 1 (s - 2),
        (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) *
          ∫ x : ℝ, bulkEdgeworthPolySum μ s n x ^ m * stdGaussianPDF x) -
        (1 + ∑ j ∈ Finset.Icc 1 ((s - 2) / 2),
          bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ)))|) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := sum_taylor_bulkEdgeworthPolySum_integral_eq μ α hs
  have hbound : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc ((s - 2) / 2 + 1) ((s - 2) ^ 2 / 2),
      |c j| * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * (n : ℝ) ^ (-(j : ℤ)))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _ ∈ Finset.Icc ((s - 2) / 2 + 1) ((s - 2) ^ 2 / 2), 0 by
      rw [Finset.sum_const_zero]]
    exact tendsto_finsetSum _ fun j hj ↦ by
      simpa only [mul_zero] using (tendsto_rpow_mul_zpow_neg_zero (by omega : 2 ≤ s)
        (Finset.mem_Icc.mp hj).1).const_mul |c j|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (abs_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hc n hn, add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hznn : 0 ≤ (n : ℝ) ^ (-(j : ℤ)) := zpow_nonneg (Nat.cast_nonneg n) _
  rw [abs_mul, abs_of_nonneg hznn, mul_left_comm]

/-! ### 3. Taylor Expansion and Pointwise Bulk Approximation -/

/-- Elementary power inequality `(1 + t)^m ≤ 2^m * (1 + t^m)` for `0 ≤ t`. -/
theorem one_add_pow_le_two_pow_mul {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    (1 + t) ^ m ≤ 2 ^ m * (1 + t ^ m) := by
  have hmp : max 1 t ^ m ≤ 1 + t ^ m := (le_total 1 t).elim
    (fun h ↦ by rw [max_eq_right h]; linarith [pow_nonneg ht m])
    (fun h ↦ by rw [max_eq_left h, one_pow]; linarith [pow_nonneg ht m])
  calc (1 + t) ^ m ≤ (2 * max 1 t) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith [le_max_left 1 t, le_max_right 1 t]) m
    _ = 2 ^ m * max 1 t ^ m := mul_pow _ _ _
    _ ≤ 2 ^ m * (1 + t ^ m) := by gcongr

/-- Mean-value Lipschitz bound `|x^α - y^α| ≤ α * 2^(α - 1) * |x - y|` on `[1/4, 2]`. -/
theorem rpow_sub_rpow_le_of_mem_Icc {α : ℝ} (hα : 1 < α) {x y : ℝ}
    (hx : x ∈ Set.Icc (1 / 4 : ℝ) 2) (hy : y ∈ Set.Icc (1 / 4 : ℝ) 2) :
    |x ^ α - y ^ α| ≤ α * 2 ^ (α - 1) * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (x ^ α) (y ^ α)]; exact this hy hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α)
    (fun t : ℝ ↦ α * t ^ (α - 1)) hlt
    (fun t ht ↦ (Real.continuousAt_rpow_const t α
      (Or.inl (by linarith [hx.1, ht.1]))).continuousWithinAt)
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1, ht.1])))
  have hyx_pos : 0 < y - x := sub_pos.mpr hlt
  have hc_pos : 0 < c := by linarith [hx.1, hc.1]
  have hdiff : x ^ α - y ^ α = -(α * c ^ (α - 1) * (y - x)) := by
    have h1 := congrArg (· * (y - x)) hslope; rw [div_mul_cancel₀ _ hyx_pos.ne'] at h1; linarith
  have hc_le : c ^ (α - 1) ≤ 2 ^ (α - 1) :=
    Real.rpow_le_rpow hc_pos.le (hc.2.le.trans hy.2) (sub_pos.mpr hα).le
  rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm x y, abs_of_pos hyx_pos]
  gcongr

/-- Order-`K` Taylor remainder bound for `(1 + u)^α` on `[-1/2, 1/2]`. -/
theorem taylor_one_add_rpow_bound (α : ℝ) (K : ℕ) :
    ∃ C ≥ 0, ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      |(1 + u) ^ α - ∑ m ∈ Finset.range (K + 1),
          (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) * u ^ m| ≤
        C * |u| ^ (K + 1) := by
  let f : ℝ → ℝ := fun u ↦ (1 + u) ^ α
  let B : ℝ := (1 / 2 : ℝ) ^ (α - ((K + 1 : ℕ) : ℝ)) + (3 / 2 : ℝ) ^ (α - ((K + 1 : ℕ) : ℝ))
  let C : ℝ := |∏ i ∈ Finset.range (K + 1), (α - (i : ℝ))| * B / ((K + 1).factorial : ℝ)
  refine ⟨C, by positivity, fun u hu ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [Finset.sum_range_succ']
  have hcd_all : ∀ z ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ContDiffAt ℝ (K + 1 : ℕ) f z :=
    fun z hz ↦ by
      rw [show f = fun y : ℝ ↦ (y + 1) ^ α from funext fun y ↦ by dsimp only [f]; rw [add_comm]]
      exact (Real.contDiffAt_rpow_const_of_ne (by linarith [hz.1])).comp z
        (contDiffAt_id.add contDiffAt_const)
  have hsub : Set.uIcc (0 : ℝ) u ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
    Set.uIcc_subset_Icc (by constructor <;> norm_num) hu
  have hderiv_eq : ∀ (k : ℕ) (y : ℝ),
      iteratedDeriv k f y = (∏ i ∈ Finset.range k, (α - (i : ℝ))) * (1 + y) ^ (α - (k : ℝ)) :=
    fun k y ↦ by
      have hf_eq : f = fun z : ℝ ↦ (z + 1) ^ α := funext fun z ↦ by dsimp only [f]; rw [add_comm]
      rw [hf_eq, iteratedDeriv_comp_add_const (f := fun z : ℝ ↦ z ^ α) (s := 1)]; dsimp only
      rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, descPochhammer_eval_eq_prod_range,
        add_comm y 1]
  obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (x := u) (x₀ := 0)
    (n := K) hu0.symm fun z hz ↦ (hcd_all z (hsub hz)).contDiffWithinAt
  have htay : taylorWithinEval f K (Set.uIcc 0 u) 0 u = ∑ m ∈ Finset.range (K + 1),
      (∏ i ∈ Finset.range m, (α - (i : ℝ))) / (m.factorial : ℝ) * u ^ m := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [sub_zero, smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hu0.symm)
        ((hcd_all 0 (by constructor <;> norm_num)).of_le (by exact_mod_cast (by omega : m ≤ K + 1)))
        left_mem_uIcc,
      hderiv_eq m 0, add_zero, Real.one_rpow, mul_one, div_eq_mul_inv]; ring
  have hξ_mem := hsub (Set.Ioo_subset_Icc_self hξ)
  have hrpow_bd : |(1 + ξ) ^ (α - ((K + 1 : ℕ) : ℝ))| ≤ B := by
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith [hξ_mem.1]) _)]
    rcases le_total 0 (α - ((K + 1 : ℕ) : ℝ)) with hr | hr
    · exact (Real.rpow_le_rpow (by linarith [hξ_mem.1]) (by linarith [hξ_mem.2]) hr).trans
        (le_add_of_nonneg_left (by positivity))
    · exact (Real.rpow_le_rpow_of_nonpos (by linarith [hξ_mem.1]) (by linarith [hξ_mem.1]) hr).trans
        (le_add_of_nonneg_right (by positivity))
  rw [← htay, show (1 + u) ^ α = f u from rfl, hlag, sub_zero, hderiv_eq (K + 1) ξ, abs_div,
    abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ ((K + 1).factorial : ℝ))]
  calc _ ≤ |∏ i ∈ Finset.range (K + 1), (α - (i : ℝ))| * B * |u| ^ (K + 1) /
          ((K + 1).factorial : ℝ) := by gcongr
    _ = C * |u| ^ (K + 1) := by dsimp only [C]; ring

private lemma card_latticePoint_mem_Icc_le {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n)
    (F : Finset ℤ) (L : ℝ)
    (hF : ∀ k ∈ F, L ≤ latticePoint a h n k ∧ latticePoint a h n k ≤ L + 1) :
    (F.card : ℝ) ≤ 1 + Real.sqrt n / h := by
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let c : ℤ := ⌈(L * Real.sqrt n - (n : ℝ) * a) / h⌉
  have hsub : F ⊆ Finset.Ico c (c + ⌊Real.sqrt n / h⌋ + 1) := fun k hk ↦ by
    obtain ⟨hL, hU⟩ := hF k hk
    rw [latticePoint_def, le_div_iff₀ hsqn] at hL; rw [latticePoint_def, div_le_iff₀ hsqn] at hU
    have h1 : (L * Real.sqrt n - (n : ℝ) * a) / h ≤ (k : ℝ) := (div_le_iff₀ hh).mpr (by linarith)
    have h2 : (k : ℝ) ≤ (L * Real.sqrt n - (n : ℝ) * a) / h + Real.sqrt n / h := by
      rw [← add_div, le_div_iff₀ hh]; linarith
    have h4 : k - c ≤ ⌊Real.sqrt n / h⌋ := Int.le_floor.mpr (by
      push_cast; linarith [Int.le_ceil ((L * Real.sqrt n - (n : ℝ) * a) / h)])
    exact Finset.mem_Ico.mpr ⟨Int.ceil_le.mpr h1, by omega⟩
  have hnn : 0 ≤ ⌊Real.sqrt n / h⌋ := Int.floor_nonneg.mpr (by positivity)
  have hcard : ((Finset.Ico c (c + ⌊Real.sqrt n / h⌋ + 1)).card : ℝ) =
      (⌊Real.sqrt n / h⌋ : ℝ) + 1 := by
    rw [Int.card_Ico, show c + ⌊Real.sqrt n / h⌋ + 1 - c = ⌊Real.sqrt n / h⌋ + 1 by ring]
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (hcard.symm ▸ by linarith [Int.floor_le (Real.sqrt n / h)])

/-- Uniform bound on `∑ k ∈ bulkIndexFinset a h s n, (1 + |x_{n,k}|^s)⁻¹` when `2 ≤ s`. -/
theorem sum_inv_one_add_abs_pow_bulk_le {a h : ℝ} (hh : 0 < h) {s : ℕ} (hs : 2 ≤ s)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ bulkIndexFinset a h s n, (1 + |latticePoint a h n k| ^ s)⁻¹ ≤
      6 * (1 + Real.sqrt n / h) := by
  let N : ℕ := Nat.floor (bulkRadiusM s n) + 1
  have hmaps : ∀ k ∈ bulkIndexFinset a h s n, Nat.floor |latticePoint a h n k| ∈ Finset.range N :=
    fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      ((mem_bulkIndexFinset_iff hh s hn k).mp hk)))
  have hblock : ∀ m : ℕ, ∑ k ∈ (bulkIndexFinset a h s n).filter
      (fun k ↦ Nat.floor |latticePoint a h n k| = m), (1 + |latticePoint a h n k| ^ s)⁻¹ ≤
        2 * (1 + Real.sqrt n / h) * (1 + (m : ℝ) ^ 2)⁻¹ := fun m ↦ by
    let F := (bulkIndexFinset a h s n).filter (fun k ↦ Nat.floor |latticePoint a h n k| = m)
    let A := F.filter (fun k ↦ 0 ≤ latticePoint a h n k)
    let B := F.filter (fun k ↦ latticePoint a h n k < 0)
    have hF_card : F.card ≤ A.card + B.card :=
      (Finset.card_le_card fun k hk ↦ (le_or_gt 0 (latticePoint a h n k)).elim
        (fun h0 ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, h0⟩))
        (fun h0 ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, h0⟩))).trans
        (Finset.card_union_le _ _)
    have hcardA : (A.card : ℝ) ≤ 1 + Real.sqrt n / h :=
      card_latticePoint_mem_Icc_le (a := a) hh hn A (m : ℝ) fun k hk ↦ by
        rcases Finset.mem_filter.mp hk with ⟨hkF, hk0⟩
        rw [← abs_of_nonneg hk0, ← (Finset.mem_filter.mp hkF).2]
        exact ⟨Nat.floor_le (abs_nonneg _), (Nat.lt_floor_add_one _).le⟩
    have hcardB : (B.card : ℝ) ≤ 1 + Real.sqrt n / h :=
      card_latticePoint_mem_Icc_le (a := a) hh hn B (-((m : ℝ) + 1)) fun k hk ↦ by
        rcases Finset.mem_filter.mp hk with ⟨hkF, hk0⟩
        have hfl := (Finset.mem_filter.mp hkF).2
        have hlo : (m : ℝ) ≤ -latticePoint a h n k := by
          rw [← abs_of_neg hk0, ← hfl]; exact Nat.floor_le (abs_nonneg _)
        have hhi : -latticePoint a h n k < (m : ℝ) + 1 := by
          rw [← abs_of_neg hk0, ← hfl]; exact Nat.lt_floor_add_one _
        exact ⟨by linarith, by linarith⟩
    have hterm_le : ∀ k ∈ F, (1 + |latticePoint a h n k| ^ s)⁻¹ ≤ (1 + (m : ℝ) ^ 2)⁻¹ :=
      fun k hk ↦ by
        have hm_le : (m : ℝ) ≤ |latticePoint a h n k| := by
          rw [← (Finset.mem_filter.mp hk).2]; exact Nat.floor_le (abs_nonneg _)
        have hpow : (m : ℝ) ^ 2 ≤ |latticePoint a h n k| ^ s := by
          rcases eq_or_ne m 0 with rfl | hm0
          · simp
          · exact (pow_le_pow_right₀ (by exact_mod_cast Nat.pos_of_ne_zero hm0) hs).trans
              (pow_le_pow_left₀ (by positivity) hm_le s)
        exact inv_anti₀ (by positivity) (by gcongr)
    calc ∑ k ∈ F, (1 + |latticePoint a h n k| ^ s)⁻¹
        ≤ (F.card : ℝ) * (1 + (m : ℝ) ^ 2)⁻¹ :=
          (Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ ((A.card : ℝ) + B.card) * (1 + (m : ℝ) ^ 2)⁻¹ := by gcongr; exact_mod_cast hF_card
      _ ≤ 2 * (1 + Real.sqrt n / h) * (1 + (m : ℝ) ^ 2)⁻¹ := by gcongr; linarith
  have hsum_inv : ∑ m ∈ Finset.range N, (1 + (m : ℝ) ^ 2)⁻¹ ≤ 3 := by
    rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      inv_one]
    have htel := Finset.sum_range_sub' (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) (N - 1)
    simp only [Nat.cast_zero, zero_add, inv_one, Nat.cast_add, Nat.cast_one] at htel
    have hstep : ∀ j : ℕ, (1 + ((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        2 * ((j + 1 : ℝ)⁻¹ - (j + 1 + 1 : ℝ)⁻¹) := fun j ↦ by
      rw [show (j + 1 : ℝ)⁻¹ - (j + 1 + 1 : ℝ)⁻¹ = ((j + 1 : ℝ) * (j + 2 : ℝ))⁻¹ by
          field_simp; ring,
        show 2 * ((j + 1 : ℝ) * (j + 2 : ℝ))⁻¹ = (((j + 1 : ℝ) * (j + 2 : ℝ)) / 2)⁻¹
          by field_simp]
      exact inv_anti₀ (by positivity) (by push_cast; nlinarith)
    calc (∑ j ∈ Finset.range (N - 1), (1 + ((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) + 1
        ≤ (∑ j ∈ Finset.range (N - 1), 2 * ((j + 1 : ℝ)⁻¹ - (j + 1 + 1 : ℝ)⁻¹)) + 1 := by
          gcongr with j _; exact hstep j
      _ = 2 * (1 - ((N - 1 : ℕ) + 1 : ℝ)⁻¹) + 1 := by rw [← Finset.mul_sum, htel]
      _ ≤ 2 * 1 + 1 := by gcongr; exact sub_le_self _ (by positivity)
      _ = 3 := by norm_num
  calc _ = ∑ m ∈ Finset.range N, ∑ k ∈ (bulkIndexFinset a h s n).filter
          (fun k ↦ Nat.floor |latticePoint a h n k| = m), (1 + |latticePoint a h n k| ^ s)⁻¹ :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _ ∈ Finset.range N, 2 * (1 + Real.sqrt n / h) * (1 + (_ : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun m _ ↦ hblock m
    _ = 2 * (1 + Real.sqrt n / h) * ∑ m ∈ Finset.range N, (1 + (m : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (1 + Real.sqrt n / h) * 3 := by gcongr
    _ = 6 * (1 + Real.sqrt n / h) := by ring

end Papers.arxiv_2608_16144
