module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "The differentiation and
   integration operator on weighted spaces of analytic functions in the weight sequence
   setting", arXiv:2610.11902, https://arxiv.org/abs/2610.11902. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedAnalytic.EntireSpace
public import PaperLib.Analysis.Complex.WeightedAnalytic.WeightSeq
public import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2610_11902.WeightEssential
public import Papers.arxiv_2610_11902.WeightSeqBasics

import Mathlib.Data.Nat.Factorial.Basic
import Papers.arxiv_2610_11902.AssocFunTheory
import Papers.arxiv_2610_11902.EntireHypercycl
import Papers.arxiv_2610_11902.EntireOperatorsA

/-!
# Hypercyclicity Counterexamples and Oscillating Weight Sequences (`arXiv:2610.11902`, §3.2)

Formalizes the three piecewise block-constructed weight sequence examples and their arbitrary-rate
generalizations in Section 3.2 (TeX lines 1170–1217) of Gerhard Schindl, *The differentiation and
integration operator on weighted spaces of analytic functions in the weight sequence setting*
(`arXiv:2610.11902`):
* Strongly log-convex weight sequences $M \approx G^1$ satisfying $\liminf_{p \to \infty} M_p / p!
  = 0$ at an arbitrary prescribed decay rate (`\label{example1}`, `\eqref{Mdef}`,
  `\eqref{example1mudef}`, `exists_stronglyLogConvex_hypercyclEq_of_rates`), together with a
  concrete hypercyclic differentiation witness on $H^0_{v_M}(\mathbb{C})$
  (`exists_stronglyLogConvex_hypercyclic`).
* Failure of invariance of $\liminf_{p \to \infty} M_p / p! = 0$ and hypercyclicity under positive
  exponential rescaling $M \mapsto M^c$ with $c = b_0^{-1} > 1$ (`\label{example2}`,
  `\eqref{example2mudef}`, `scaleSeq_inv_not_hypercyclEq_of_blockQuot`,
  `exists_stronglyLogConvex_scaleSeq_not_hypercyclic`).
* Log-convex weight sequences satisfying $\liminf_{p \to \infty} M_p / p! = 0$ whose normalized
  quotients $\mu_p / p$ are unbounded above (`\eqref{hypercyclthmequviol}`) and strongly
  oscillating with $\liminf_{p \to \infty} \mu_p / p \le 1$ (`\eqref{hypercycliccounterex2equ}`,
  `exists_logConvex_hypercyclEq_unbounded_quot_of_rates`,
  `exists_logConvex_hypercyclEq_unbounded_quot`).

## Main declarations

* `Papers.arxiv_2610_11902.exists_stronglyLogConvex_hypercyclEq_of_rates`
* `Papers.arxiv_2610_11902.exists_stronglyLogConvex_hypercyclic`
* `Papers.arxiv_2610_11902.scaleSeq_inv_not_hypercyclEq_of_blockQuot`
* `Papers.arxiv_2610_11902.exists_stronglyLogConvex_scaleSeq_not_hypercyclic`
* `Papers.arxiv_2610_11902.exists_logConvex_hypercyclEq_unbounded_quot_of_rates`
* `Papers.arxiv_2610_11902.exists_logConvex_hypercyclEq_unbounded_quot`

## Source correspondence

* `\label{example1}`, `\eqref{Mdef}`, `\eqref{example1mudef}`:
  `exists_stronglyLogConvex_hypercyclEq_of_rates`, `exists_stronglyLogConvex_hypercyclic`
* `\label{example2}`, `\eqref{example2mudef}`:
  `scaleSeq_inv_not_hypercyclEq_of_blockQuot`,
  `exists_stronglyLogConvex_scaleSeq_not_hypercyclic`
* Unlabelled oscillating unbounded-quotient example (TeX lines 1200–1216),
  `\eqref{hypercyclthmequviol}`, `\eqref{hypercycliccounterex2equ}`:
  `exists_logConvex_hypercyclEq_unbounded_quot_of_rates`,
  `exists_logConvex_hypercyclEq_unbounded_quot`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_11902

open Complex.WeightedAnalytic Filter Finset Metric Set Topology

/-! ### Section 1: Private Block-Partition, Telescoping Product, and Differentiation Helpers -/

private lemma strictMono_ge_succ {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1) (j : ℕ) :
    j + 1 ≤ a j := by
  induction j with
  | zero => simp [ha0]
  | succ k ih =>
    have hlt : a k < a (k + 1) := ha (Nat.lt_succ_self k)
    omega

private lemma exists_lt_block {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1) (p : ℕ) :
    ∃ j : ℕ, p < a (j + 1) :=
  ⟨p, by have := strictMono_ge_succ ha ha0 (p + 1); omega⟩

private def blockIdx {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1) (p : ℕ) : ℕ :=
  Nat.find (exists_lt_block ha ha0 p)

private lemma blockIdx_lt {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1) (p : ℕ) :
    p < a (blockIdx ha ha0 p + 1) :=
  Nat.find_spec (exists_lt_block ha ha0 p)

private lemma le_of_blockIdx {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1) {p : ℕ}
    (hp : 1 ≤ p) : a (blockIdx ha ha0 p) ≤ p := by
  cases h : blockIdx ha ha0 p with
  | zero => simpa [ha0] using hp
  | succ k =>
    have hlt : k < blockIdx ha ha0 p := by omega
    exact not_lt.mp (Nat.find_min (exists_lt_block ha ha0 p) hlt)

private lemma blockIdx_eq_of_mem {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1) {j p : ℕ}
    (hlo : a j ≤ p) (hhi : p < a (j + 1)) : blockIdx ha ha0 p = j := by
  have hle : blockIdx ha ha0 p ≤ j := Nat.find_min' (exists_lt_block ha ha0 p) hhi
  by_contra hne
  have hlt : blockIdx ha ha0 p + 1 ≤ j := by omega
  have hbad := (ha.monotone hlt).trans hlo
  have hspec := blockIdx_lt ha ha0 p
  omega

private lemma blockIdx_mono {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1) {p q : ℕ}
    (hpq : p ≤ q) : blockIdx ha ha0 p ≤ blockIdx ha ha0 q :=
  Nat.find_min' (exists_lt_block ha ha0 p) (hpq.trans_lt (blockIdx_lt ha ha0 q))

private lemma prod_Icc_natCast_eq_factorial (p : ℕ) :
    ∏ i ∈ Finset.Icc 1 p, (i : ℝ) = (p.factorial : ℝ) := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma factorialDiv_eq_prod_Icc {M : ℕ → ℝ} (hM : ∀ k, M k ≠ 0) (h0 : M 0 = 1) (p : ℕ) :
    M p / (p.factorial : ℝ) = ∏ i ∈ Finset.Icc 1 p, (quotSeq M i / (i : ℝ)) := by
  rw [Finset.prod_div_distrib, prod_quotSeq_eq hM h0 p, prod_Icc_natCast_eq_factorial]

private lemma Icc_pred_eq_Ico {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1) (k : ℕ) :
    Finset.Icc 1 (a (k + 1) - 1) = Finset.Ico (a 0) (a (k + 1)) := by
  have hpos : a 0 < a (k + 1) := ha (Nat.succ_pos k)
  ext i
  simp only [Finset.mem_Icc, Finset.mem_Ico, ha0]
  omega

private lemma prod_Ico_blocks {a : ℕ → ℕ} (ha : StrictMono a) (f : ℕ → ℝ) (k : ℕ) :
    ∏ i ∈ Finset.Ico (a 0) (a k), f i =
      ∏ m ∈ Finset.range k, ∏ i ∈ Finset.Ico (a m) (a (m + 1)), f i := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih,
      Finset.prod_Ico_consecutive f (ha.monotone (Nat.zero_le n)) (ha.monotone (Nat.le_succ n))]

private lemma sum_range_sub_of_strictMono {a : ℕ → ℕ} (ha : StrictMono a) (k : ℕ) :
    ∑ m ∈ Finset.range k, (a (m + 1) - a m) = a k - a 0 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h0n : a 0 ≤ a n := ha.monotone (Nat.zero_le n)
    have hn1 : a n ≤ a (n + 1) := ha.monotone (Nat.le_succ n)
    omega

private lemma exists_continuous_entireDiffZero_of_seqPreceq {M : ℕ → ℝ}
    (hM : IsLogConvexWeightSeq M) (hpre : SeqPreceq (gevreySeq 1) M) :
    ∃ D : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
        WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      ∀ f z, D f z = deriv f z := by
  have hO : ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight (seqWeight M) t ≤ C * t + C := by
    simpa only [omegaOfWeight_apply] using ((diffop_seqWeight_tfae hM).out 4 2).mp hpre
  exact (isContinuousEntireDiff_of_omega_bigO
    (isLogConvexEntireWeight_seqWeight hM.isWeightSeq) hO).2

/-! ### Section 2: Strongly Log-Convex Hypercyclic Weight Sequences -/

private lemma exists_next_pow_le_inv {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {c : ℝ} (hc : 0 < c)
    (m : ℕ) : ∃ next : ℕ, m < next ∧ b ^ (next - 1) ≤ c⁻¹ := by
  have htend : Tendsto (fun n : ℕ ↦ b ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hb0.le hb1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds (inv_pos.mpr hc)))
  refine ⟨max N m + 1, by omega, ?_⟩
  simpa using (hN (max N m) (le_max_left N m)).le

/-- `\label{example1}` (`\eqref{Mdef}`, `\eqref{example1mudef}`, and arbitrary decay-rate remark,
TeX lines 1172–1186): for any strictly increasing sequence `b : ℕ → ℝ` in `(0, 1)` and any
positive sequence `c : ℕ → ℝ`, there exist a strictly increasing block sequence `a : ℕ → ℕ` with
`a 0 = 1` and a strongly log-convex weight sequence `M` with `M 0 = 1` and `SeqEquiv M (gevreySeq
1)` such that $\mu_p = b_j p$ for $a_j \le p < a_{j+1}$, $b_0 \le \mu_p / p \le 1$ for $p \ge 1$,
$M_{a_{j+1}-1} / (a_{j+1}-1)! \le b_j^{a_{j+1}-1} \le c_j^{-1}$, and
$\liminf_{p \to \infty} M_p / p! = 0$ whenever $c_j \to +\infty$. -/
theorem exists_stronglyLogConvex_hypercyclEq_of_rates {b c : ℕ → ℝ}
    (hb_mono : StrictMono b) (hb : ∀ j, 0 < b j ∧ b j < 1) (hc : ∀ j, 0 < c j) :
    ∃ (a : ℕ → ℕ) (M : ℕ → ℝ),
      StrictMono a ∧
      a 0 = 1 ∧
      M 0 = 1 ∧
      (∀ p : ℕ, M p = ∏ i ∈ Finset.Icc 1 p, quotSeq M i) ∧
      (∀ j p : ℕ, a j ≤ p → p < a (j + 1) → quotSeq M p = b j * (p : ℝ)) ∧
      IsLogConvexWeightSeq M ∧
      IsStronglyLogConvexSeq M ∧
      SeqEquiv M (gevreySeq 1) ∧
      (∀ p ≥ 1, b 0 ≤ quotSeq M p / (p : ℝ) ∧ quotSeq M p / (p : ℝ) ≤ 1) ∧
      (∀ j : ℕ,
        M (a (j + 1) - 1) / ((a (j + 1) - 1).factorial : ℝ) =
          ∏ m ∈ Finset.range (j + 1), (b m) ^ (a (m + 1) - a m) ∧
        M (a (j + 1) - 1) / ((a (j + 1) - 1).factorial : ℝ) ≤ (b j) ^ (a (j + 1) - 1) ∧
        (b j) ^ (a (j + 1) - 1) ≤ (c j)⁻¹) ∧
      (Tendsto c atTop atTop →
        Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0) := by
  let step : ℕ → ℕ → ℕ := fun j m ↦
    Classical.choose (exists_next_pow_le_inv (hb j).1 (hb j).2 (hc j) m)
  let a : ℕ → ℕ := Nat.rec 1 step
  have ha0 : a 0 = 1 := rfl
  have ha_step : ∀ j : ℕ, a j < a (j + 1) ∧ (b j) ^ (a (j + 1) - 1) ≤ (c j)⁻¹ := fun j ↦
    Classical.choose_spec (exists_next_pow_le_inv (hb j).1 (hb j).2 (hc j) (a j))
  have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun j ↦ (ha_step j).1
  let μ : ℕ → ℝ := fun p ↦ if p = 0 then 1 else b (blockIdx ha_strict ha0 p) * (p : ℝ)
  let M : ℕ → ℝ := fun p ↦ ∏ i ∈ Finset.Icc 1 p, μ i
  have hM0 : M 0 = 1 := by simp [M]
  have hμ_pos : ∀ p : ℕ, 0 < μ p := fun p ↦ by
    dsimp only [μ]
    split_ifs with hp0
    · exact zero_lt_one
    · exact mul_pos (hb _).1 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0))
  have hM_pos : ∀ p : ℕ, 0 < M p := fun p ↦ Finset.prod_pos fun i _ ↦ hμ_pos i
  have hquot : ∀ p : ℕ, quotSeq M p = μ p := fun p ↦ by
    cases p with
    | zero => simp [quotSeq_zero, μ]
    | succ n =>
      rw [quotSeq_succ]
      dsimp only [M]
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos n)]
      exact mul_div_cancel_left₀ _ (hM_pos n).ne'
  have hM_prod : ∀ p : ℕ, M p = ∏ i ∈ Finset.Icc 1 p, quotSeq M i := fun p ↦ by
    simp_rw [hquot]; rfl
  have hblock_quot : ∀ j p : ℕ, a j ≤ p → p < a (j + 1) → quotSeq M p = b j * (p : ℝ) :=
    fun j p hlo hhi ↦ by
      have hp1 : 1 ≤ p := (strictMono_ge_succ ha_strict ha0 j).trans hlo |>.trans' (by omega)
      have hp0 : p ≠ 0 := by omega
      rw [hquot p]
      dsimp only [μ]
      simp only [hp0, ↓reduceIte, blockIdx_eq_of_mem ha_strict ha0 hlo hhi]
  have hratio_eq : ∀ {p : ℕ}, 1 ≤ p → quotSeq M p / (p : ℝ) = b (blockIdx ha_strict ha0 p) :=
    fun {p} hp ↦ by
      have hp0 : p ≠ 0 := by omega
      have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
      rw [hquot p]
      dsimp only [μ]
      simp only [hp0, ↓reduceIte, mul_div_cancel_right₀ _ hpR]
  have hratio_bd : ∀ p ≥ 1, b 0 ≤ quotSeq M p / (p : ℝ) ∧ quotSeq M p / (p : ℝ) ≤ 1 :=
    fun p hp ↦ by
      rw [hratio_eq hp]
      exact ⟨hb_mono.monotone (Nat.zero_le _), (hb _).2.le⟩
  have hSLC : IsStronglyLogConvexSeq M := by
    rw [isStronglyLogConvexSeq_iff_monotoneOn]
    refine ⟨hM_pos, fun p hp q hq hpq ↦ ?_⟩
    dsimp only
    rw [hratio_eq hp, hratio_eq hq]
    exact hb_mono.monotone (blockIdx_mono ha_strict ha0 hpq)
  have hquot_top : Tendsto (quotSeq M) atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (hb 0).1)
    exact (le_div_iff₀ (Nat.cast_pos.mpr hp)).mp (hratio_bd p hp).1
  have hM_wt : IsLogConvexWeightSeq M :=
    isLogConvexWeightSeq_of_tendsto_quotSeq hSLC.isLogConvexSeq hM0 hquot_top
  have h21 : (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
        ∀ p ≥ 1, c ≤ quotSeq M p / (p : ℝ) ∧ quotSeq M p / (p : ℝ) ≤ C) ↔
      SeqEquiv M (gevreySeq 1) :=
    (seqEquiv_gevreyOne_tfae hM_wt).out 2 1
  have hEq : SeqEquiv M (gevreySeq 1) := h21.mp ⟨b 0, 1, (hb 0).1, (hb 0).2.le, hratio_bd⟩
  have hdecay : ∀ j : ℕ,
      M (a (j + 1) - 1) / ((a (j + 1) - 1).factorial : ℝ) =
        ∏ m ∈ Finset.range (j + 1), (b m) ^ (a (m + 1) - a m) ∧
      M (a (j + 1) - 1) / ((a (j + 1) - 1).factorial : ℝ) ≤ (b j) ^ (a (j + 1) - 1) ∧
      (b j) ^ (a (j + 1) - 1) ≤ (c j)⁻¹ := fun j ↦ by
    have hprod_eq : M (a (j + 1) - 1) / ((a (j + 1) - 1).factorial : ℝ) =
        ∏ m ∈ Finset.range (j + 1), (b m) ^ (a (m + 1) - a m) := by
      rw [factorialDiv_eq_prod_Icc hM_wt.ne_zero hM0, Icc_pred_eq_Ico ha_strict ha0 j,
        prod_Ico_blocks ha_strict _ (j + 1)]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hconst : ∀ i ∈ Finset.Ico (a m) (a (m + 1)), quotSeq M i / (i : ℝ) = b m :=
        fun i hi ↦ by
          obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
          have hi1 : 1 ≤ i := (ha0 ▸ ha_strict.monotone (Nat.zero_le m)).trans hlo
          rw [hblock_quot m i hlo hhi, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, Nat.card_Ico]
    have hprod_le : ∏ m ∈ Finset.range (j + 1), (b m) ^ (a (m + 1) - a m) ≤
        (b j) ^ (a (j + 1) - 1) := by
      calc ∏ m ∈ Finset.range (j + 1), (b m) ^ (a (m + 1) - a m)
          ≤ ∏ m ∈ Finset.range (j + 1), (b j) ^ (a (m + 1) - a m) :=
            Finset.prod_le_prod₀ (fun m _ ↦ pow_nonneg (hb m).1.le _) fun m hm ↦
              pow_le_pow_left₀ (hb m).1.le
                (hb_mono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) _
        _ = (b j) ^ (∑ m ∈ Finset.range (j + 1), (a (m + 1) - a m)) :=
            Finset.prod_pow_eq_pow_sum (Finset.range (j + 1))
              (fun m ↦ a (m + 1) - a m) (b j)
        _ = (b j) ^ (a (j + 1) - 1) := by
            rw [sum_range_sub_of_strictMono ha_strict (j + 1), ha0]
    exact ⟨hprod_eq, hprod_eq ▸ hprod_le, (ha_step j).2⟩
  have hlim : Tendsto c atTop atTop →
      Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 := by
    intro hc_top
    rw [liminf_nonneg_eq_zero_iff fun p ↦ div_nonneg (hM_pos p).le (Nat.cast_nonneg _)]
    have hinv : Tendsto (fun j : ℕ ↦ (c j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hc_top
    intro ε hε N
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hinv.eventually (Iio_mem_nhds hε))
    let j : ℕ := max J N
    refine ⟨a (j + 1) - 1, ?_, ?_⟩
    · have hj : j + 2 ≤ a (j + 1) := strictMono_ge_succ ha_strict ha0 (j + 1)
      have hN : N ≤ j := le_max_right J N
      omega
    · exact ((hdecay j).2.1.trans (hdecay j).2.2).trans_lt (hJ j (le_max_left J N))
  exact ⟨a, M, ha_strict, ha0, hM0, hM_prod, hblock_quot, hM_wt, hSLC, hEq, hratio_bd, hdecay,
    hlim⟩

/-- `\label{example1}` (concrete specialization): there exists a strongly log-convex weight
sequence `M` growth-equivalent to `gevreySeq 1` such that $\liminf_{p \to \infty} M_p / p! = 0$
and differentiation is continuous and hypercyclic on $H^0_{v_M}(\mathbb{C})$. -/
theorem exists_stronglyLogConvex_hypercyclic :
    ∃ M : ℕ → ℝ, ∃ hM : IsLogConvexWeightSeq M,
      IsStronglyLogConvexSeq M ∧
      SeqEquiv M (gevreySeq 1) ∧
      Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 ∧
      ∃ D : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
          WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
        (∀ f z, D f z = deriv f z) ∧ Dynamics.IsHypercyclic D := by
  let b : ℕ → ℝ := fun j ↦ 1 - ((j : ℝ) + 2)⁻¹
  let c : ℕ → ℝ := fun j ↦ (j : ℝ) + 1
  have hb_mono : StrictMono b := fun i j hij ↦ by
    dsimp only [b]
    have hi_pos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hij_R : (i : ℝ) + 2 < (j : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hij 2
    linarith [inv_strictAnti₀ hi_pos hij_R]
  have hb : ∀ j : ℕ, 0 < b j ∧ b j < 1 := fun j ↦ by
    dsimp only [b]
    have hj1 : (1 : ℝ) < (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hj1), sub_lt_self 1 (by positivity)⟩
  have hc : ∀ j : ℕ, 0 < c j := fun j ↦ by dsimp only [c]; positivity
  have hc_top : Tendsto c atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨_, M, _, _, _, _, _, hM, hSLC, hEq, _, _, hlim_imp⟩ :=
    exists_stronglyLogConvex_hypercyclEq_of_rates hb_mono hb hc
  have hlim : Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 :=
    hlim_imp hc_top
  obtain ⟨D, hD⟩ := exists_continuous_entireDiffZero_of_seqPreceq hM ((seqEquiv_iff _ _).mp hEq).2
  have hHc : Dynamics.IsHypercyclic D :=
    ((hypercyclic_diff_seqWeight_tfae hM D hD).out 1 3).mpr hlim
  exact ⟨M, hM, hSLC, hEq, hlim, D, hD, hHc⟩

/-! ### Section 3: Non-Invariance Under Rescaling $M \mapsto M^c$ -/

/-- `\label{example2}` (`\eqref{example2mudef}`, TeX lines 1190–1198): for any strongly
log-convex weight sequence `M` with block quotients $\mu_p = b_j p$ on $[a_j, a_{j+1})$ where
`b : ℕ → ℝ` is strictly increasing in `(0, 1)`, the rescaling factor $c = b_0^{-1} > 1$ yields a
strongly log-convex weight sequence `scaleSeq M (b 0)⁻¹` equivalent to `gevreySeq 1` with
quotients $\mu^c_p = b_0^{-1} b_j p \ge p$, factorial lower bound $p! \le M^c_p$,
$\liminf_{p \to \infty} M^c_p / p! \ne 0$, and continuous non-hypercyclic differentiation on
$H^0_{v_{M^c}}(\mathbb{C})$. -/
theorem scaleSeq_inv_not_hypercyclEq_of_blockQuot {b : ℕ → ℝ} (hb_mono : StrictMono b)
    (hb : ∀ j, 0 < b j ∧ b j < 1) {a : ℕ → ℕ} (ha_mono : StrictMono a) (ha0 : a 0 = 1)
    {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) (hSLC : IsStronglyLogConvexSeq M)
    (hquot : ∀ j p : ℕ, a j ≤ p → p < a (j + 1) → quotSeq M p = b j * (p : ℝ)) :
    let c : ℝ := (b 0)⁻¹
    1 < c ∧
    (∀ j p : ℕ, a j ≤ p → p < a (j + 1) → quotSeq (scaleSeq M c) p = c * b j * (p : ℝ)) ∧
    ∃ hMc : IsLogConvexWeightSeq (scaleSeq M c),
      IsStronglyLogConvexSeq (scaleSeq M c) ∧
      SeqEquiv (scaleSeq M c) (gevreySeq 1) ∧
      (∀ p ≥ (1 : ℕ), (p : ℝ) ≤ quotSeq (scaleSeq M c) p) ∧
      (∀ p : ℕ, (p.factorial : ℝ) ≤ scaleSeq M c p) ∧
      Filter.liminf (fun p : ℕ ↦
        ((scaleSeq M c p / (p.factorial : ℝ) : ℝ) : EReal)) atTop ≠ 0 ∧
      ∃ Dc : WeightedEntireZero (seqWeight (scaleSeq M c))
            (isEntireWeight_seqWeight hMc.isWeightSeq) →L[ℂ]
          WeightedEntireZero (seqWeight (scaleSeq M c))
            (isEntireWeight_seqWeight hMc.isWeightSeq),
        (∀ f z, Dc f z = deriv f z) ∧ ¬ Dynamics.IsHypercyclic Dc := by
  intro c
  have hc_gt1 : 1 < c := one_lt_inv₀ (hb 0).1 |>.mpr (hb 0).2
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt1
  have hMc : IsLogConvexWeightSeq (scaleSeq M c) := isLogConvexWeightSeq_scaleSeq hM hc_pos
  have hSLCc : IsStronglyLogConvexSeq (scaleSeq M c) := isStronglyLogConvexSeq_scaleSeq hSLC hc_pos
  have hquot_c : ∀ j p : ℕ, a j ≤ p → p < a (j + 1) →
      quotSeq (scaleSeq M c) p = c * b j * (p : ℝ) := fun j p hlo hhi ↦ by
    have hp1 : 1 ≤ p := by have := strictMono_ge_succ ha_mono ha0 j; omega
    rw [quotSeq_scaleSeq M hc_pos.ne' hp1, hquot j p hlo hhi, mul_assoc]
  have hbd_c : ∀ p ≥ 1, 1 ≤ quotSeq (scaleSeq M c) p / (p : ℝ) ∧
      quotSeq (scaleSeq M c) p / (p : ℝ) ≤ c := fun p hp ↦ by
    let j := blockIdx ha_mono ha0 p
    have hlo : a j ≤ p := le_of_blockIdx ha_mono ha0 hp
    have hhi : p < a (j + 1) := blockIdx_lt ha_mono ha0 p
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hquot_c j p hlo hhi, mul_div_cancel_right₀ _ hpR]
    refine ⟨?_, ?_⟩
    · calc (1 : ℝ) = (b 0)⁻¹ * b 0 := (inv_mul_cancel₀ (hb 0).1.ne').symm
        _ ≤ c * b j := mul_le_mul_of_nonneg_left (hb_mono.monotone (Nat.zero_le j)) hc_pos.le
    · exact mul_le_of_le_one_right hc_pos.le (hb j).2.le
  have h21 : (∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
        ∀ p ≥ 1, c₀ ≤ quotSeq (scaleSeq M c) p / (p : ℝ) ∧
          quotSeq (scaleSeq M c) p / (p : ℝ) ≤ C₀) ↔
      SeqEquiv (scaleSeq M c) (gevreySeq 1) :=
    (seqEquiv_gevreyOne_tfae hMc).out 2 1
  have hEqc : SeqEquiv (scaleSeq M c) (gevreySeq 1) :=
    h21.mp ⟨1, c, zero_lt_one, hc_gt1.le, hbd_c⟩
  have hge_p : ∀ p ≥ (1 : ℕ), (p : ℝ) ≤ quotSeq (scaleSeq M c) p := fun p hp ↦ by
    simpa using (le_div_iff₀ (Nat.cast_pos.mpr hp)).mp (hbd_c p hp).1
  have hfac_le : ∀ p : ℕ, (p.factorial : ℝ) ≤ scaleSeq M c p := fun p ↦ by
    rw [← prod_quotSeq_eq hMc.ne_zero hMc.zero_eq p, ← prod_Icc_natCast_eq_factorial p]
    exact Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg i) fun i hi ↦
      hge_p i (Finset.mem_Icc.mp hi).1
  have hlim_ne : Filter.liminf (fun p : ℕ ↦
      ((scaleSeq M c p / (p.factorial : ℝ) : ℝ) : EReal)) atTop ≠ 0 := by
    intro h0
    rw [liminf_nonneg_eq_zero_iff fun p ↦ div_nonneg (hMc.pos p).le (Nat.cast_nonneg _)] at h0
    obtain ⟨p, _, hp_lt⟩ := h0 1 zero_lt_one 0
    have hfp : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    exact hp_lt.not_ge ((one_le_div hfp).mpr (hfac_le p))
  obtain ⟨Dc, hDc⟩ :=
    exists_continuous_entireDiffZero_of_seqPreceq hMc ((seqEquiv_iff _ _).mp hEqc).2
  have hnotHc : ¬ Dynamics.IsHypercyclic Dc := fun hHc ↦
    hlim_ne (((hypercyclic_diff_seqWeight_tfae hMc Dc hDc).out 1 3).mp hHc)
  exact ⟨hc_gt1, hquot_c, hMc, hSLCc, hEqc, hge_p, hfac_le, hlim_ne, Dc, hDc, hnotHc⟩

/-- `\label{example2}`: there exist a strongly log-convex weight sequence `M` and `c > 1` such
that `M` satisfies $\liminf_{p \to \infty} M_p / p! = 0$ (so differentiation on
$H^0_{v_M}(\mathbb{C})$ is continuous and hypercyclic), while `scaleSeq M c` remains strongly
log-convex and growth-equivalent to `gevreySeq 1` yet satisfies $\mu^c_p \ge p$ for $p \ge 1$,
$M^c_p \ge p!$ for all $p$, and $\liminf_{p \to \infty} M^c_p / p! \ne 0$ (so differentiation on
$H^0_{v_{M^c}}(\mathbb{C})$ is continuous and not hypercyclic). -/
theorem exists_stronglyLogConvex_scaleSeq_not_hypercyclic :
    ∃ (M : ℕ → ℝ) (hM : IsLogConvexWeightSeq M) (c : ℝ)
      (hMc : IsLogConvexWeightSeq (scaleSeq M c)),
      1 < c ∧
      IsStronglyLogConvexSeq M ∧
      SeqEquiv M (gevreySeq 1) ∧
      Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 ∧
      (∃ D : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
          WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
        (∀ f z, D f z = deriv f z) ∧ Dynamics.IsHypercyclic D) ∧
      IsStronglyLogConvexSeq (scaleSeq M c) ∧
      SeqEquiv (scaleSeq M c) (gevreySeq 1) ∧
      (∀ p ≥ (1 : ℕ), (p : ℝ) ≤ quotSeq (scaleSeq M c) p) ∧
      (∀ p : ℕ, (p.factorial : ℝ) ≤ scaleSeq M c p) ∧
      Filter.liminf (fun p : ℕ ↦
        ((scaleSeq M c p / (p.factorial : ℝ) : ℝ) : EReal)) atTop ≠ 0 ∧
      (∃ Dc : WeightedEntireZero (seqWeight (scaleSeq M c))
            (isEntireWeight_seqWeight hMc.isWeightSeq) →L[ℂ]
          WeightedEntireZero (seqWeight (scaleSeq M c))
            (isEntireWeight_seqWeight hMc.isWeightSeq),
        (∀ f z, Dc f z = deriv f z) ∧ ¬ Dynamics.IsHypercyclic Dc) := by
  let b : ℕ → ℝ := fun j ↦ 1 - ((j : ℝ) + 2)⁻¹
  let cRate : ℕ → ℝ := fun j ↦ (j : ℝ) + 1
  have hb_mono : StrictMono b := fun i j hij ↦ by
    dsimp only [b]
    have hi_pos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hij_R : (i : ℝ) + 2 < (j : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hij 2
    linarith [inv_strictAnti₀ hi_pos hij_R]
  have hb : ∀ j : ℕ, 0 < b j ∧ b j < 1 := fun j ↦ by
    dsimp only [b]
    have hj1 : (1 : ℝ) < (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hj1), sub_lt_self 1 (by positivity)⟩
  have hcRate : ∀ j : ℕ, 0 < cRate j := fun j ↦ by dsimp only [cRate]; positivity
  have hcRate_top : Tendsto cRate atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨a, M, ha_strict, ha0, _, _, hblock_quot, hM, hSLC, hEq, _, _, hlim_imp⟩ :=
    exists_stronglyLogConvex_hypercyclEq_of_rates hb_mono hb hcRate
  have hlim : Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 :=
    hlim_imp hcRate_top
  obtain ⟨D, hD⟩ := exists_continuous_entireDiffZero_of_seqPreceq hM ((seqEquiv_iff _ _).mp hEq).2
  have hHc : Dynamics.IsHypercyclic D :=
    ((hypercyclic_diff_seqWeight_tfae hM D hD).out 1 3).mpr hlim
  obtain ⟨hc_gt1, _, hMc, hSLCc, hEqc, hge_p, hfac_le, hlim_ne, Dc, hDc, hnotHc⟩ :=
    scaleSeq_inv_not_hypercyclEq_of_blockQuot hb_mono hb ha_strict ha0 hM hSLC hblock_quot
  exact ⟨M, hM, (b 0)⁻¹, hMc, hc_gt1, hSLC, hEq, hlim, ⟨D, hD, hHc⟩, hSLCc, hEqc, hge_p,
    hfac_le, hlim_ne, ⟨Dc, hDc, hnotHc⟩⟩

/-! ### Section 4: Strongly Oscillating Unbounded-Quotient Example
(`\eqref{hypercyclthmequviol}`, `\eqref{hypercycliccounterex2equ}`) -/

private lemma exists_next_osc_block {m : ℕ} (hm : 1 ≤ m) {bj δ : ℝ} (hbj : 0 < bj) (hδ : 0 < δ) :
    ∃ next : ℕ, m < next ∧
      ∏ i ∈ Finset.Ico m next, (((m : ℝ) * bj) / (i : ℝ)) ≤ δ := by
  let μ₀ : ℝ := (m : ℝ) * bj
  have hμ₀_pos : 0 < μ₀ := mul_pos (Nat.cast_pos.mpr hm) hbj
  let m' : ℕ := max (Nat.ceil (2 * μ₀)) m + 1
  have hm_lt : m < m' := by dsimp only [m']; omega
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (hm.trans hm_lt.le)
  have hm'_ge : 2 * μ₀ ≤ (m' : ℝ) := by
    have hceil : 2 * μ₀ ≤ (Nat.ceil (2 * μ₀) : ℝ) := Nat.le_ceil (2 * μ₀)
    have hle : (Nat.ceil (2 * μ₀) : ℝ) ≤ (m' : ℝ) := by
      exact_mod_cast (le_max_left (Nat.ceil (2 * μ₀)) m).trans (Nat.le_succ _)
    exact hceil.trans hle
  let K : ℝ := ∏ i ∈ Finset.Ico m (m' + 1), (μ₀ / (i : ℝ))
  have hlim : Tendsto (fun r : ℕ ↦ K * ((2 : ℝ)⁻¹) ^ r) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul K
  obtain ⟨r, hr⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hδ))
  refine ⟨m' + 1 + r, by omega, ?_⟩
  rw [← Finset.prod_Ico_consecutive (fun i : ℕ ↦ μ₀ / (i : ℝ)) (hm_lt.le.trans (Nat.le_succ m'))
    (Nat.le_add_right (m' + 1) r)]
  have hK_nn : 0 ≤ K := Finset.prod_nonneg fun i _ ↦ div_nonneg hμ₀_pos.le (Nat.cast_nonneg i)
  have htail : ∏ i ∈ Finset.Ico (m' + 1) (m' + 1 + r), (μ₀ / (i : ℝ)) ≤ ((2 : ℝ)⁻¹) ^ r := by
    calc ∏ i ∈ Finset.Ico (m' + 1) (m' + 1 + r), (μ₀ / (i : ℝ))
        ≤ ∏ _i ∈ Finset.Ico (m' + 1) (m' + 1 + r), (2 : ℝ)⁻¹ :=
          Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg hμ₀_pos.le (Nat.cast_nonneg i)) fun i hi ↦ by
            have hi_ge : m' ≤ i := by have := (Finset.mem_Ico.mp hi).1; omega
            have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (hm.trans (hm_lt.le.trans hi_ge))
            rw [div_le_iff₀ hi_pos]
            have hi_R : (m' : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi_ge
            linarith
      _ = ((2 : ℝ)⁻¹) ^ r := by simp [Nat.card_Ico]
  exact (mul_le_mul_of_nonneg_left htail hK_nn).trans (hr r le_rfl).le

/-- Strongly oscillating unbounded-quotient example with prescribed divergence and decay rates
(`\eqref{hypercyclthmequviol}`, `\eqref{hypercycliccounterex2equ}`, TeX lines 1200–1216): for any
strictly increasing positive sequence `b : ℕ → ℝ` with $b_j \to +\infty$ and any positive sequence
`c : ℕ → ℝ`, there exist a strictly increasing block sequence `a : ℕ → ℕ` with `a 0 = 1` and a
log-convex weight sequence `M` with `M 0 = 1` such that $\mu_p = a_j b_j$ on $[a_j, a_{j+1})$,
$\mu_{a_j} / a_j = b_j$, $\sup_{p \ge 1} \mu_p / p = +\infty$, each block factor satisfies
$\prod_{i=a_j}^{a_{j+1}-1} (\mu_i / i) \le \min(2^{-1}, c_j)$,
$M_{a_{k+1}-1} / (a_{k+1}-1)! \le \min(2^{-(k+1)}, c_k)$, $\liminf_{p \to \infty} M_p / p! = 0$,
and $\liminf_{p \to \infty} \mu_p / p \le 1$. -/
theorem exists_logConvex_hypercyclEq_unbounded_quot_of_rates {b c : ℕ → ℝ}
    (hb_mono : StrictMono b) (hb_pos : ∀ j, 0 < b j) (hb_top : Tendsto b atTop atTop)
    (hc_pos : ∀ j, 0 < c j) :
    ∃ (a : ℕ → ℕ) (M : ℕ → ℝ),
      StrictMono a ∧
      a 0 = 1 ∧
      M 0 = 1 ∧
      (∀ p : ℕ, M p = ∏ i ∈ Finset.Icc 1 p, quotSeq M i) ∧
      (∀ j p : ℕ, a j ≤ p → p < a (j + 1) → quotSeq M p = (a j : ℝ) * b j) ∧
      IsLogConvexWeightSeq M ∧
      (∀ j : ℕ, quotSeq M (a j) / (a j : ℝ) = b j) ∧
      ¬ BddAbove (Set.range fun p : Set.Ioi (0 : ℕ) ↦ quotSeq M p.1 / (p.1 : ℝ)) ∧
      (∀ j : ℕ,
        (∏ i ∈ Finset.Ico (a j) (a (j + 1)), quotSeq M i) /
            (∏ i ∈ Finset.Ico (a j) (a (j + 1)), (i : ℝ)) ≤
          min ((2 : ℝ)⁻¹) (c j)) ∧
      (∀ k : ℕ,
        M (a (k + 1) - 1) / ((a (k + 1) - 1).factorial : ℝ) ≤
          min ((2 : ℝ)⁻¹ ^ (k + 1)) (c k)) ∧
      Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 ∧
      Filter.liminf (fun p : ℕ ↦ ((quotSeq M p / (p : ℝ) : ℝ) : EReal)) atTop ≤ 1 := by
  let step : ℕ → { m : ℕ // 1 ≤ m } → { m : ℕ // 1 ≤ m } := fun j s ↦
    let hδ : 0 < min ((2 : ℝ)⁻¹) (c j) := lt_min (by norm_num) (hc_pos j)
    let next := Classical.choose (exists_next_osc_block s.2 (hb_pos j) hδ)
    have hlt := (Classical.choose_spec (exists_next_osc_block s.2 (hb_pos j) hδ)).1
    ⟨next, s.2.trans hlt.le⟩
  let S : ℕ → { m : ℕ // 1 ≤ m } := Nat.rec ⟨1, le_rfl⟩ step
  let a : ℕ → ℕ := fun j ↦ (S j).1
  have ha0 : a 0 = 1 := rfl
  have ha1 : ∀ j : ℕ, 1 ≤ a j := fun j ↦ (S j).2
  have ha_step : ∀ j : ℕ, a j < a (j + 1) ∧
      ∏ i ∈ Finset.Ico (a j) (a (j + 1)), (((a j : ℝ) * b j) / (i : ℝ)) ≤
        min ((2 : ℝ)⁻¹) (c j) := fun j ↦
    Classical.choose_spec
      (exists_next_osc_block (S j).2 (hb_pos j) (lt_min (by norm_num) (hc_pos j)))
  have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun j ↦ (ha_step j).1
  let μ : ℕ → ℝ := fun p ↦
    if p = 0 then 1 else (a (blockIdx ha_strict ha0 p) : ℝ) * b (blockIdx ha_strict ha0 p)
  let M : ℕ → ℝ := fun p ↦ ∏ i ∈ Finset.Icc 1 p, μ i
  have hM0 : M 0 = 1 := by simp [M]
  have hμ_pos : ∀ p : ℕ, 0 < μ p := fun p ↦ by
    dsimp only [μ]
    split_ifs with hp0
    · exact zero_lt_one
    · exact mul_pos (Nat.cast_pos.mpr (ha1 _)) (hb_pos _)
  have hM_pos : ∀ p : ℕ, 0 < M p := fun p ↦ Finset.prod_pos fun i _ ↦ hμ_pos i
  have hquot : ∀ p : ℕ, quotSeq M p = μ p := fun p ↦ by
    cases p with
    | zero => simp [quotSeq_zero, μ]
    | succ n =>
      rw [quotSeq_succ]
      dsimp only [M]
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos n)]
      exact mul_div_cancel_left₀ _ (hM_pos n).ne'
  have hM_prod : ∀ p : ℕ, M p = ∏ i ∈ Finset.Icc 1 p, quotSeq M i := fun p ↦ by
    simp_rw [hquot]; rfl
  have hblock_quot : ∀ j p : ℕ, a j ≤ p → p < a (j + 1) → quotSeq M p = (a j : ℝ) * b j :=
    fun j p hlo hhi ↦ by
      have hp0 : p ≠ 0 := by have := ha1 j; omega
      rw [hquot p]
      dsimp only [μ]
      simp only [hp0, ↓reduceIte, blockIdx_eq_of_mem ha_strict ha0 hlo hhi]
  have hM_lc : IsLogConvexSeq M := by
    refine isLogConvexSeq_of_monotoneOn_quotSeq hM_pos fun p hp q hq hpq ↦ ?_
    have hp1 : 1 ≤ p := hp
    have hq1 : 1 ≤ q := hq
    have hp0 : p ≠ 0 := by omega
    have hq0 : q ≠ 0 := by omega
    rw [hquot p, hquot q]
    dsimp only [μ]
    simp only [hp0, hq0, ↓reduceIte]
    have hidx : blockIdx ha_strict ha0 p ≤ blockIdx ha_strict ha0 q :=
      blockIdx_mono ha_strict ha0 hpq
    exact mul_le_mul (Nat.cast_le.mpr (ha_strict.monotone hidx)) (hb_mono.monotone hidx)
      (hb_pos _).le (Nat.cast_nonneg _)
  have hquot_top : Tendsto (quotSeq M) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.mp hb_top B
    refine ⟨a J, fun p hp ↦ ?_⟩
    have hp1 : 1 ≤ p := (ha1 J).trans hp
    have hp0 : p ≠ 0 := by omega
    have hj_ge : J ≤ blockIdx ha_strict ha0 p := by
      by_contra hlt
      have hidx_le : blockIdx ha_strict ha0 p + 1 ≤ J := by omega
      have hle : a (blockIdx ha_strict ha0 p + 1) ≤ a J := ha_strict.monotone hidx_le
      have hspec := blockIdx_lt ha_strict ha0 p
      omega
    have ha_one : (1 : ℝ) ≤ (a (blockIdx ha_strict ha0 p) : ℝ) :=
      Nat.one_le_cast.mpr (ha1 _)
    rw [hquot p]
    dsimp only [μ]
    simp only [hp0, ↓reduceIte]
    calc B ≤ b (blockIdx ha_strict ha0 p) := hJ _ hj_ge
      _ = 1 * b (blockIdx ha_strict ha0 p) := (one_mul _).symm
      _ ≤ (a (blockIdx ha_strict ha0 p) : ℝ) * b (blockIdx ha_strict ha0 p) :=
          mul_le_mul_of_nonneg_right ha_one (hb_pos _).le
  have hM_wt : IsLogConvexWeightSeq M :=
    isLogConvexWeightSeq_of_tendsto_quotSeq hM_lc hM0 hquot_top
  have hquot_aj : ∀ j : ℕ, quotSeq M (a j) / (a j : ℝ) = b j := fun j ↦ by
    have haj_ne : (a j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha1 j; omega)
    rw [hblock_quot j (a j) le_rfl (ha_step j).1, mul_div_cancel_left₀ _ haj_ne]
  have hunbdd : ¬ BddAbove (Set.range fun p : Set.Ioi (0 : ℕ) ↦ quotSeq M p.1 / (p.1 : ℝ)) := by
    rintro ⟨B, hB⟩
    obtain ⟨j, hj⟩ := tendsto_atTop_atTop.mp hb_top (B + 1)
    let p : Set.Ioi (0 : ℕ) := ⟨a j, ha1 j⟩
    have hle : quotSeq M (a j) / (a j : ℝ) ≤ B := hB ⟨p, rfl⟩
    rw [hquot_aj j] at hle
    linarith [hj j le_rfl]
  have hC_le : ∀ j : ℕ,
      (∏ i ∈ Finset.Ico (a j) (a (j + 1)), quotSeq M i) /
          (∏ i ∈ Finset.Ico (a j) (a (j + 1)), (i : ℝ)) ≤
        min ((2 : ℝ)⁻¹) (c j) := fun j ↦ by
    rw [← Finset.prod_div_distrib]
    have hcongr : ∀ i ∈ Finset.Ico (a j) (a (j + 1)),
        quotSeq M i / (i : ℝ) = ((a j : ℝ) * b j) / (i : ℝ) := fun i hi ↦ by
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
      rw [hblock_quot j i hlo hhi]
    rw [Finset.prod_congr rfl hcongr]
    exact (ha_step j).2
  have hcum_le : ∀ k : ℕ,
      M (a (k + 1) - 1) / ((a (k + 1) - 1).factorial : ℝ) ≤
        min ((2 : ℝ)⁻¹ ^ (k + 1)) (c k) := fun k ↦ by
    let C : ℕ → ℝ := fun j ↦
      (∏ i ∈ Finset.Ico (a j) (a (j + 1)), quotSeq M i) /
        (∏ i ∈ Finset.Ico (a j) (a (j + 1)), (i : ℝ))
    have hC_nn : ∀ j : ℕ, 0 ≤ C j := fun j ↦
      div_nonneg (Finset.prod_nonneg fun i _ ↦ (hM_wt.quotSeq_pos i).le)
        (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg i)
    have hprod_C : M (a (k + 1) - 1) / ((a (k + 1) - 1).factorial : ℝ) =
        ∏ j ∈ Finset.range (k + 1), C j := by
      rw [factorialDiv_eq_prod_Icc hM_wt.ne_zero hM0, Icc_pred_eq_Ico ha_strict ha0 k,
        prod_Ico_blocks ha_strict _ (k + 1)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Finset.prod_div_distrib]
    rw [hprod_C]
    refine le_min ?_ ?_
    · calc ∏ j ∈ Finset.range (k + 1), C j
          ≤ ∏ _j ∈ Finset.range (k + 1), (2 : ℝ)⁻¹ :=
            Finset.prod_le_prod₀ (fun j _ ↦ hC_nn j) fun j _ ↦
              (hC_le j).trans (min_le_left _ _)
        _ = (2 : ℝ)⁻¹ ^ (k + 1) := by simp
    · rw [Finset.prod_range_succ]
      have hpref : ∏ j ∈ Finset.range k, C j ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ ↦ hC_nn j) fun j _ ↦
          ((hC_le j).trans (min_le_left _ _)).trans (by norm_num)
      have hlast : C k ≤ c k := (hC_le k).trans (min_le_right _ _)
      calc (∏ j ∈ Finset.range k, C j) * C k
          ≤ 1 * c k := mul_le_mul hpref hlast (hC_nn k) zero_le_one
        _ = c k := one_mul (c k)
  have hlim0 :
      Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 := by
    rw [liminf_nonneg_eq_zero_iff fun p ↦ div_nonneg (hM_pos p).le (Nat.cast_nonneg _)]
    have hpow0 : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)
    intro ε hε N
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hpow0.eventually (Iio_mem_nhds hε))
    let k : ℕ := max K N
    refine ⟨a (k + 1) - 1, ?_, ?_⟩
    · have hk : k + 2 ≤ a (k + 1) := strictMono_ge_succ ha_strict ha0 (k + 1)
      have hN : N ≤ k := le_max_right K N
      omega
    · exact ((hcum_le k).trans (min_le_left _ _)).trans_lt (hK k (le_max_left K N))
  have hlim_quot :
      Filter.liminf (fun p : ℕ ↦ ((quotSeq M p / (p : ℝ) : ℝ) : EReal)) atTop ≤ 1 := by
    by_contra hgt
    push Not at hgt
    exact (liminf_quot_gt_one_implies_liminf_factorialDiv_pos hM_pos hgt).2 hlim0
  exact ⟨a, M, ha_strict, ha0, hM0, hM_prod, hblock_quot, hM_wt, hquot_aj, hunbdd, hC_le,
    hcum_le, hlim0, hlim_quot⟩

/-- Concrete strongly oscillating unbounded-quotient example (`\eqref{hypercyclthmequviol}`,
TeX lines 1200–1216): there exists a log-convex weight sequence `M` satisfying
$\liminf_{p \to \infty} M_p / p! = 0$ and $\liminf_{p \to \infty} \mu_p / p \le 1$, while
$\sup_{p \ge 1} \mu_p / p = +\infty$ (so `M` is neither strongly log-convex nor growth-equivalent
to `gevreySeq 1`). -/
theorem exists_logConvex_hypercyclEq_unbounded_quot :
    ∃ M : ℕ → ℝ,
      IsLogConvexWeightSeq M ∧
      Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 ∧
      ¬ BddAbove (Set.range fun p : Set.Ioi (0 : ℕ) ↦ quotSeq M p.1 / (p.1 : ℝ)) ∧
      Filter.liminf (fun p : ℕ ↦ ((quotSeq M p / (p : ℝ) : ℝ) : EReal)) atTop ≤ 1 ∧
      ¬ IsStronglyLogConvexSeq M ∧
      ¬ SeqEquiv M (gevreySeq 1) := by
  let b : ℕ → ℝ := fun j ↦ (j : ℝ) + 1
  let c : ℕ → ℝ := fun j ↦ (2 : ℝ)⁻¹ ^ (j + 1)
  have hb_mono : StrictMono b := fun i j hij ↦ by
    dsimp only [b]; exact_mod_cast Nat.add_lt_add_right hij 1
  have hb_pos : ∀ j : ℕ, 0 < b j := fun j ↦ by dsimp only [b]; positivity
  have hb_top : Tendsto b atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hc_pos : ∀ j : ℕ, 0 < c j := fun j ↦ by dsimp only [c]; positivity
  obtain ⟨_, M, _, _, _, _, _, hM, _, hunbdd, _, _, hlim0, hlim_quot⟩ :=
    exists_logConvex_hypercyclEq_unbounded_quot_of_rates hb_mono hb_pos hb_top hc_pos
  have h12 : SeqEquiv M (gevreySeq 1) ↔
      ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
        ∀ p ≥ 1, c₀ ≤ quotSeq M p / (p : ℝ) ∧ quotSeq M p / (p : ℝ) ≤ C₀ :=
    (seqEquiv_gevreyOne_tfae hM).out 1 2
  have hnotEq : ¬ SeqEquiv M (gevreySeq 1) := fun hEq ↦ by
    obtain ⟨_, C, _, _, hbd⟩ := h12.mp hEq
    exact hunbdd ⟨C, fun _ ⟨p, hp⟩ ↦ hp ▸ (hbd p.1 p.2).2⟩
  have hnotSLC : ¬ IsStronglyLogConvexSeq M := fun hSLC ↦
    hnotEq (stronglyLogConvex_hypercyclic_implies_seqEquiv hM hSLC hlim0).1
  exact ⟨M, hM, hlim0, hunbdd, hlim_quot, hnotSLC, hnotEq⟩

end Papers.arxiv_2610_11902
