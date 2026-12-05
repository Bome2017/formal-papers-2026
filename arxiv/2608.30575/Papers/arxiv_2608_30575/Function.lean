module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ushangi Goginava, "A Counterexample to Belinsky's Conjecture on Cesàro Means at Lebesgue
Points", arXiv:2608.30575 (v1), https://arxiv.org/abs/2608.30575. Original paper copyright (c)
2026 Ushangi Goginava, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2608_30575.Defs
public import Papers.arxiv_2608_30575.Subsequence

/-!
# Counterexample Function Construction and Inductive Sign Selection

This module formalizes the integrable counterexample function $f \in L^1(\mathbb{T})$ and the
inductive sign selection $(\varepsilon_j)_{j \ge 1}$ from Section 2 (Steps 4 and 6) of Ushangi
Goginava, *A Counterexample to Belinsky's Conjecture on Cesàro Means at Lebesgue Points*
(`arXiv:2608.30575v1`).

Given the block endpoints $N_v$ (`Papers.arxiv_2608_30575.blockEnd`) and strictly convex
subsequence $a_m$ (`Papers.arxiv_2608_30575.belinskySeq`), we define the auxiliary parameters
$M_v = N_v + N_v^2$, $A_v = a_{M_v} + 1$, $x_v = 4\pi / (4 a_{N_v} + 2)$, $c_j = 2^{-j}$, and
$R_j = 2^{2j}$, choose the sparse index sequence $(v_j)_{j \ge 1}$ and decay thresholds
$(\beta_j)_{j \ge 1}$ recursively so that $2^{R_j} x_{v_j} < \beta_j$, construct the disjointly
supported block functions $u_j$ on $(x_{v_j}, \beta_j) \subset (0, \pi)$, select greedy signs
$\varepsilon_j \in \{-1, 1\}$ aligning the partial sums $g_j = \sum_{k=1}^j \varepsilon_k u_k$
with the subsequential Dirichlet kernels $K_{M_{v_j}}$, and assemble the even $2\pi$-periodic
counterexample function $f(t) = g(|t|)$ on `AddCircle (2 * Real.pi)`.

## Main declarations

* `Papers.arxiv_2608_30575.MSeq`, `Papers.arxiv_2608_30575.MSeq_eq_blockEnd_succ`,
  `Papers.arxiv_2608_30575.MSeq_pos`, `Papers.arxiv_2608_30575.blockEnd_lt_MSeq`,
  `Papers.arxiv_2608_30575.ASeq`, `Papers.arxiv_2608_30575.ASeq_pos`,
  `Papers.arxiv_2608_30575.four_mul_belinskySeq_add_two_lt_four_mul_ASeq`,
  `Papers.arxiv_2608_30575.xSeq`, `Papers.arxiv_2608_30575.xSeq_pos`,
  `Papers.arxiv_2608_30575.tendsto_xSeq_zero`, `Papers.arxiv_2608_30575.cSeq`,
  `Papers.arxiv_2608_30575.cSeq_pos`, `Papers.arxiv_2608_30575.cSeq_succ`,
  `Papers.arxiv_2608_30575.RSeq`, `Papers.arxiv_2608_30575.RSeq_pos`,
  `Papers.arxiv_2608_30575.four_le_RSeq`: Step 4 sequence parameters.
* `Papers.arxiv_2608_30575.vSeq`, `Papers.arxiv_2608_30575.betaSeq`,
  `Papers.arxiv_2608_30575.betaSeq_one`, `Papers.arxiv_2608_30575.betaSeq_succ`,
  `Papers.arxiv_2608_30575.betaSeq_succ_le_div_four`, `Papers.arxiv_2608_30575.vSeq_pos`,
  `Papers.arxiv_2608_30575.vSeq_strictMonoOn`, `Papers.arxiv_2608_30575.betaSeq_pos`,
  `Papers.arxiv_2608_30575.two_pow_RSeq_mul_xSeq_lt_betaSeq`,
  `Papers.arxiv_2608_30575.betaSeq_le_four_inv_pow`, `Papers.arxiv_2608_30575.betaSeq_le_one`,
  `Papers.arxiv_2608_30575.betaSeq_strictAntiOn`, `Papers.arxiv_2608_30575.betaSeq_le_of_le`,
  `Papers.arxiv_2608_30575.tendsto_betaSeq_zero`, `Papers.arxiv_2608_30575.betaSeq_succ_le_xSeq`,
  `Papers.arxiv_2608_30575.betaSeq_succ_le_inv_ASeq`,
  `Papers.arxiv_2608_30575.betaSeq_le_xSeq_of_lt`: recursive choice of
  $(v_j)$ and $(\beta_j)$ and their monotonicity and decay bounds.
* `Papers.arxiv_2608_30575.rhoSeq`, `Papers.arxiv_2608_30575.centerPoint`,
  `Papers.arxiv_2608_30575.blockInterval`, `Papers.arxiv_2608_30575.signWeight`,
  `Papers.arxiv_2608_30575.blockFun`, `Papers.arxiv_2608_30575.rhoSeq_pos`,
  `Papers.arxiv_2608_30575.centerPoint_pos`,
  `Papers.arxiv_2608_30575.three_div_two_mul_xSeq_le_centerPoint`,
  `Papers.arxiv_2608_30575.rhoSeq_div_xSeq_lt`, `Papers.arxiv_2608_30575.rhoSeq_lt_xSeq_div_two`,
  `Papers.arxiv_2608_30575.rhoSeq_lt_centerPoint_div_three`,
  `Papers.arxiv_2608_30575.blockInterval_subset_Ioo`,
  `Papers.arxiv_2608_30575.blockInterval_subset_Ioo_zero_one`,
  `Papers.arxiv_2608_30575.blockInterval_subset_Ioo_zero_pi`,
  `Papers.arxiv_2608_30575.blockInterval_disjoint_same`,
  `Papers.arxiv_2608_30575.blockInterval_disjoint_diff`,
  `Papers.arxiv_2608_30575.blockFun_eq_zero_of_notMem_Ioo`,
  `Papers.arxiv_2608_30575.abs_blockFun_eq`, `Papers.arxiv_2608_30575.measurable_blockFun`,
  `Papers.arxiv_2608_30575.integrable_blockFun`,
  `Papers.arxiv_2608_30575.integral_indicator_blockInterval`,
  `Papers.arxiv_2608_30575.integral_abs_blockFun_eq`,
  `Papers.arxiv_2608_30575.integral_abs_blockFun_le`,
  `Papers.arxiv_2608_30575.integral_abs_blockFun_lt_betaSeq`,
  `Papers.arxiv_2608_30575.integral_abs_blockFun_le_cSeq`,
  `Papers.arxiv_2608_30575.intervalIntegral_abs_blockFun_zero_pi`:
  support intervals $H_{j,r}$, block functions $u_j$, disjointness, and $L^1$ bounds.
* `Papers.arxiv_2608_30575.partialG`, `Papers.arxiv_2608_30575.partialB`,
  `Papers.arxiv_2608_30575.signChoice`, `Papers.arxiv_2608_30575.partialG_zero`,
  `Papers.arxiv_2608_30575.partialG_succ`, `Papers.arxiv_2608_30575.partialG_eq_sum`,
  `Papers.arxiv_2608_30575.partialB_zero`, `Papers.arxiv_2608_30575.partialB_succ`,
  `Papers.arxiv_2608_30575.partialB_of_pos`, `Papers.arxiv_2608_30575.signChoice_eq_ite`,
  `Papers.arxiv_2608_30575.abs_signChoice`, `Papers.arxiv_2608_30575.signChoice_sq`,
  `Papers.arxiv_2608_30575.signChoice_mul_partialB_eq_abs`,
  `Papers.arxiv_2608_30575.integrable_partialG`,
  `Papers.arxiv_2608_30575.abs_intervalIntegral_partialG_mul_kernel`: recursive
  partial sums $g_j$, prefix integrals $B_j$, and greedy sign alignment $\varepsilon_j$.
* `Papers.arxiv_2608_30575.limitG`, `Papers.arxiv_2608_30575.summable_signChoice_mul_blockFun`,
  `Papers.arxiv_2608_30575.summable_abs_blockFun`, `Papers.arxiv_2608_30575.abs_limitG_eq_tsum`,
  `Papers.arxiv_2608_30575.limitG_eq_of_mem_Ioo`,
  `Papers.arxiv_2608_30575.limitG_eq_zero_of_not_pos`,
  `Papers.arxiv_2608_30575.limitG_eq_zero_of_one_le`, `Papers.arxiv_2608_30575.integrable_limitG`,
  `Papers.arxiv_2608_30575.limitG_sub_partialG_eq`,
  `Papers.arxiv_2608_30575.integrable_limitG_sub_partialG`, `Papers.arxiv_2608_30575.belinskyFun`,
  `Papers.arxiv_2608_30575.belinskyComplexFun`, `Papers.arxiv_2608_30575.belinskyFun_zero`,
  `Papers.arxiv_2608_30575.belinskyComplexFun_zero`, `Papers.arxiv_2608_30575.belinskyFun_even`,
  `Papers.arxiv_2608_30575.belinskyFun_coe_of_mem_Icc`,
  `Papers.arxiv_2608_30575.belinskyFun_coe_of_mem_Icc_nonneg`,
  `Papers.arxiv_2608_30575.integrable_belinskyFun`,
  `Papers.arxiv_2608_30575.integrable_belinskyComplexFun`: the infinite block
  series $g$ and the $2\pi$-periodic counterexample function $f \in L^1(\mathbb{T})$.

## Source correspondence

* Section 2, Step 4 (`belinsky_counterexample_31.08.tex`, 239–328):
  * Parameters $M_v, A_v, x_v, c_j, R_j$: `Papers.arxiv_2608_30575.MSeq`,
    `Papers.arxiv_2608_30575.ASeq`, `Papers.arxiv_2608_30575.xSeq`,
    `Papers.arxiv_2608_30575.cSeq`, `Papers.arxiv_2608_30575.RSeq`.
  * Recursive selection `\eqref{beta}`, `\eqref{seq2}`: `Papers.arxiv_2608_30575.vSeq`,
    `Papers.arxiv_2608_30575.betaSeq`, `Papers.arxiv_2608_30575.betaSeq_succ`,
    `Papers.arxiv_2608_30575.two_pow_RSeq_mul_xSeq_lt_betaSeq`.
  * Support bounds `\eqref{rho-x}`, `\eqref{support}`: `Papers.arxiv_2608_30575.rhoSeq`,
    `Papers.arxiv_2608_30575.centerPoint`, `Papers.arxiv_2608_30575.blockInterval`,
    `Papers.arxiv_2608_30575.signWeight`, `Papers.arxiv_2608_30575.rhoSeq_div_xSeq_lt`,
    `Papers.arxiv_2608_30575.blockInterval_subset_Ioo`,
    `Papers.arxiv_2608_30575.blockInterval_disjoint_same`,
    `Papers.arxiv_2608_30575.blockInterval_disjoint_diff`.
  * Block functions $u_j$, `\eqref{uj}`, series $g$, and periodic extension $f$:
    `Papers.arxiv_2608_30575.blockFun`, `Papers.arxiv_2608_30575.integral_abs_blockFun_eq`,
    `Papers.arxiv_2608_30575.integral_abs_blockFun_le`,
    `Papers.arxiv_2608_30575.integral_abs_blockFun_lt_betaSeq`, `Papers.arxiv_2608_30575.limitG`,
    `Papers.arxiv_2608_30575.integrable_limitG`, `Papers.arxiv_2608_30575.belinskyFun`,
    `Papers.arxiv_2608_30575.belinskyComplexFun`, `Papers.arxiv_2608_30575.integrable_belinskyFun`,
    `Papers.arxiv_2608_30575.integrable_belinskyComplexFun`.
* Section 2, Step 6 sign selection (`belinsky_counterexample_31.08.tex`, lines 397–446):
  * Partial sums $g_j$, prefix integrals $B_j$, signs $\varepsilon_j$, and `\eqref{sg}`:
    `Papers.arxiv_2608_30575.partialG`, `Papers.arxiv_2608_30575.partialB`,
    `Papers.arxiv_2608_30575.signChoice`, `Papers.arxiv_2608_30575.signChoice_mul_partialB_eq_abs`,
    `Papers.arxiv_2608_30575.abs_intervalIntegral_partialG_mul_kernel`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Finset Topology

namespace Papers.arxiv_2608_30575

attribute [local instance] factTwoPiPos

/-! ### 1. Step 4 Sequence Parameters `MSeq`, `ASeq`, `xSeq`, `cSeq`, and `RSeq` -/

/-- Endpoint index $M_v = N_v + N_v^2$ of block $v + 1$ (`0` at `v = 0`). -/
def MSeq (v : ℕ) : ℕ := blockEnd v + blockEnd v ^ 2

/-- Definitional unfolding of `Papers.arxiv_2608_30575.MSeq`. -/
theorem MSeq_def (v : ℕ) : MSeq v = blockEnd v + blockEnd v ^ 2 := by rfl

@[simp, grind =] theorem MSeq_zero : MSeq 0 = 0 := by simp [MSeq]

/-- For `v ≥ 1`, `MSeq v` coincides with the next block endpoint `blockEnd (v + 1)`. -/
theorem MSeq_eq_blockEnd_succ {v : ℕ} (hv : 1 ≤ v) : MSeq v = blockEnd (v + 1) :=
  (blockEnd_succ hv).symm

/-- Every `MSeq v` with `v ≥ 1` is strictly positive. -/
theorem MSeq_pos {v : ℕ} (hv : 1 ≤ v) : 0 < MSeq v := by
  have h4 : 4 ≤ blockEnd v := four_le_blockEnd hv
  rw [MSeq_def]; nlinarith

/-- For `v ≥ 1`, `blockEnd v < MSeq v`. -/
theorem blockEnd_lt_MSeq {v : ℕ} (hv : 1 ≤ v) : blockEnd v < MSeq v := by
  rw [MSeq_eq_blockEnd_succ hv]; exact blockEnd_strictMonoOn hv

/-- Kernel-bound parameter $A_v = a_{M_v} + 1$. -/
def ASeq (v : ℕ) : ℕ := belinskySeq (MSeq v) + 1

/-- Definitional unfolding of `Papers.arxiv_2608_30575.ASeq`. -/
theorem ASeq_def (v : ℕ) : ASeq v = belinskySeq (MSeq v) + 1 := by rfl

/-- Positivity of `Papers.arxiv_2608_30575.ASeq v` for every `v : ℕ`. -/
theorem ASeq_pos (v : ℕ) : 0 < ASeq v := by rw [ASeq_def]; omega

/-- For `v ≥ 1`, `4 * belinskySeq (blockEnd v) + 2 < 4 * ASeq v`. -/
theorem four_mul_belinskySeq_add_two_lt_four_mul_ASeq {v : ℕ} (hv : 1 ≤ v) :
    4 * belinskySeq (blockEnd v) + 2 < 4 * ASeq v := by
  have hlt : belinskySeq (blockEnd v) < belinskySeq (MSeq v) :=
    strictMono_belinskySeq (blockEnd_lt_MSeq hv)
  rw [ASeq_def]; omega

/-- Scale sequence $x_v = 4\pi / (4 a_{N_v} + 2)$. -/
def xSeq (v : ℕ) : ℝ := 4 * Real.pi / (4 * (belinskySeq (blockEnd v) : ℝ) + 2)

/-- Definitional unfolding of `Papers.arxiv_2608_30575.xSeq`. -/
theorem xSeq_def (v : ℕ) : xSeq v = 4 * Real.pi / (4 * (belinskySeq (blockEnd v) : ℝ) + 2) := by rfl

/-- Strict positivity of `Papers.arxiv_2608_30575.xSeq v` for every `v : ℕ`. -/
theorem xSeq_pos (v : ℕ) : 0 < xSeq v := by rw [xSeq_def]; positivity

private lemma strictMono_belinskySeq_blockEnd :
    StrictMono (fun v : ℕ ↦ belinskySeq (blockEnd v)) :=
  strictMono_belinskySeq.comp strictMono_blockEnd

private lemma xSeq_le_four_pi_div_nat_add_two (v : ℕ) :
    xSeq v ≤ 4 * Real.pi / (4 * (v : ℝ) + 2) := by
  rw [xSeq_def]
  have hv : (v : ℝ) ≤ (belinskySeq (blockEnd v) : ℝ) :=
    Nat.cast_le.mpr (strictMono_belinskySeq_blockEnd.id_le v)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- The scale sequence `xSeq v` tends to `0` as `v → ∞`. -/
theorem tendsto_xSeq_zero : Tendsto xSeq atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun v ↦ (xSeq_pos v).le)
    (Eventually.of_forall xSeq_le_four_pi_div_nat_add_two)
  have hden : Tendsto (fun v : ℕ ↦ 4 * (v : ℝ) + 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
      tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop hden

/-- Dyadic block weight $c_j = 2^{-j}$. -/
def cSeq (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j

/-- Definitional unfolding of `Papers.arxiv_2608_30575.cSeq`. -/
theorem cSeq_def (j : ℕ) : cSeq j = (2 : ℝ)⁻¹ ^ j := by rfl

@[simp, grind =] theorem cSeq_zero : cSeq 0 = 1 := by simp [cSeq]

/-- Strict positivity of `Papers.arxiv_2608_30575.cSeq j` for every `j : ℕ`. -/
theorem cSeq_pos (j : ℕ) : 0 < cSeq j := by rw [cSeq_def]; positivity

/-- Step relation `cSeq (j + 1) = cSeq j / 2`. -/
theorem cSeq_succ (j : ℕ) : cSeq (j + 1) = cSeq j / 2 := by rw [cSeq_def, cSeq_def, pow_succ]; ring

/-- Subinterval count $R_j = 2^{2j}$ in the `j`-th block. -/
def RSeq (j : ℕ) : ℕ := 2 ^ (2 * j)

/-- Definitional unfolding of `Papers.arxiv_2608_30575.RSeq`. -/
theorem RSeq_def (j : ℕ) : RSeq j = 2 ^ (2 * j) := by rfl

/-- Strict positivity of `Papers.arxiv_2608_30575.RSeq j` for every `j : ℕ`. -/
theorem RSeq_pos (j : ℕ) : 0 < RSeq j := by rw [RSeq_def]; positivity

/-- For every `j ≥ 1`, `4 ≤ RSeq j`. -/
theorem four_le_RSeq {j : ℕ} (hj : 1 ≤ j) : 4 ≤ RSeq j := by
  rw [RSeq_def]
  exact (show 4 = 2 ^ (2 * 1) by norm_num) ▸ Nat.pow_le_pow_right (by omega) (by omega)

/-! ### 2. Recursive Construction of `vSeq` and `betaSeq` -/

private def chooseNextV (v₀ R : ℕ) (β : ℝ) : ℕ :=
  max (v₀ + 1) (⌈(2 : ℝ) ^ R * (4 * Real.pi) / β⌉₊ + 1)

private lemma lt_chooseNextV (v₀ R : ℕ) (β : ℝ) : v₀ < chooseNextV v₀ R β := by
  unfold chooseNextV; omega

private lemma two_pow_mul_xSeq_chooseNextV_lt (v₀ R : ℕ) {β : ℝ} (hβ : 0 < β) :
    (2 : ℝ) ^ R * xSeq (chooseNextV v₀ R β) < β := by
  set v := chooseNextV v₀ R β
  have hv_gt_ceil : (⌈(2 : ℝ) ^ R * (4 * Real.pi) / β⌉₊ : ℝ) < (v : ℝ) := by
    exact_mod_cast (show ⌈(2 : ℝ) ^ R * (4 * Real.pi) / β⌉₊ < v by unfold v chooseNextV; omega)
  have hv_lt_den : (v : ℝ) < 4 * (belinskySeq (blockEnd v) : ℝ) + 2 := by
    have hv_le : (v : ℝ) ≤ (belinskySeq (blockEnd v) : ℝ) :=
      Nat.cast_le.mpr (strictMono_belinskySeq_blockEnd.id_le v)
    linarith [Nat.cast_nonneg (α := ℝ) v]
  have hden_pos : (0 : ℝ) < 4 * (belinskySeq (blockEnd v) : ℝ) + 2 := by positivity
  have hmul_lt : (2 : ℝ) ^ R * (4 * Real.pi) < (4 * (belinskySeq (blockEnd v) : ℝ) + 2) * β :=
    (div_lt_iff₀ hβ).mp (((Nat.le_ceil _).trans_lt hv_gt_ceil).trans hv_lt_den)
  rw [xSeq_def, ← mul_div_assoc]
  exact (div_lt_iff₀ hden_pos).mpr (by rw [mul_comm β]; exact hmul_lt)

private abbrev VBetaState (k : ℕ) : Type :=
  { p : ℕ × ℝ // 1 ≤ p.1 ∧ 0 < p.2 ∧ (2 : ℝ) ^ RSeq (k + 1) * xSeq p.1 < p.2 }

private def vbetaBase : VBetaState 0 :=
  ⟨(chooseNextV 0 (RSeq 1) 1, 1), by have h := lt_chooseNextV 0 (RSeq 1) 1; omega,
    zero_lt_one, two_pow_mul_xSeq_chooseNextV_lt 0 (RSeq 1) zero_lt_one⟩

private def vbetaStep (k : ℕ) (st : VBetaState k) : VBetaState (k + 1) :=
  let β' : ℝ := min (st.1.2 / 4) (min (xSeq st.1.1) ((ASeq st.1.1 : ℝ)⁻¹))
  have hβ' : 0 < β' :=
    lt_min (by linarith [st.2.2.1])
      (lt_min (xSeq_pos st.1.1) (inv_pos.mpr (Nat.cast_pos.mpr (ASeq_pos st.1.1))))
  let v' : ℕ := chooseNextV st.1.1 (RSeq (k + 2)) β'
  ⟨(v', β'), by have h := lt_chooseNextV st.1.1 (RSeq (k + 2)) β'; omega,
    hβ', two_pow_mul_xSeq_chooseNextV_lt st.1.1 (RSeq (k + 2)) hβ'⟩

private def vbetaAux (k : ℕ) : VBetaState k := Nat.rec vbetaBase vbetaStep k

/-- Sparse block-index sequence $(v_j)_{j \ge 1}$ (`0` at `j = 0`) selected recursively so that
$v_{j+1} > v_j$ and $2^{R_j} x_{v_j} < \beta_j$. -/
def vSeq : ℕ → ℕ | 0 => 0 | k + 1 => (vbetaAux k).1.1

/-- Rapidly decaying positive threshold sequence $(\beta_j)_{j \ge 1}$ (`0` at `j = 0`), starting
at $\beta_1 = 1$ and satisfying $\beta_{j+1} = \min(\beta_j / 4, x_{v_j}, A_{v_j}^{-1})$. -/
def betaSeq : ℕ → ℝ | 0 => 0 | k + 1 => (vbetaAux k).1.2

@[simp, grind =] theorem vSeq_zero : vSeq 0 = 0 := by rfl
@[simp, grind =] theorem betaSeq_zero : betaSeq 0 = 0 := by rfl

/-- Initial value $\beta_1 = 1$. -/
@[simp, grind =] theorem betaSeq_one : betaSeq 1 = 1 := by rfl

/-- Recursive formula $\beta_{j+1} = \min(\beta_j / 4, \min(x_{v_j}, A_{v_j}^{-1}))$ for `j ≥ 1`. -/
theorem betaSeq_succ {j : ℕ} (hj : 1 ≤ j) :
    betaSeq (j + 1) = min (betaSeq j / 4) (min (xSeq (vSeq j)) ((ASeq (vSeq j) : ℝ)⁻¹)) := by
  obtain _ | k := j; · omega
  rfl

/-- Quartering bound $\beta_{j+1} \le \beta_j / 4$ for `j ≥ 1`. -/
theorem betaSeq_succ_le_div_four {j : ℕ} (hj : 1 ≤ j) : betaSeq (j + 1) ≤ betaSeq j / 4 := by
  rw [betaSeq_succ hj]; exact min_le_left _ _

/-- Every selected index `vSeq j` (`j ≥ 1`) satisfies `1 ≤ vSeq j`. -/
theorem vSeq_pos {j : ℕ} (hj : 1 ≤ j) : 1 ≤ vSeq j := by
  obtain _ | k := j; · omega
  exact (vbetaAux k).2.1

/-- On `j ≥ 1`, the index sequence `vSeq` is strictly increasing (`vSeq j < vSeq (j + 1)`). -/
theorem vSeq_strictMonoOn {j : ℕ} (hj : 1 ≤ j) : vSeq j < vSeq (j + 1) := by
  obtain _ | k := j; · omega
  exact lt_chooseNextV (vbetaAux k).1.1 (RSeq (k + 2)) _

/-- Strict positivity `0 < betaSeq j` for every `j ≥ 1`. -/
theorem betaSeq_pos {j : ℕ} (hj : 1 ≤ j) : 0 < betaSeq j := by
  obtain _ | k := j; · omega
  exact (vbetaAux k).2.2.1

/-- Scale separation inequality $2^{R_j} x_{v_j} < \beta_j$ (`\eqref{seq2}`) for `j ≥ 1`. -/
theorem two_pow_RSeq_mul_xSeq_lt_betaSeq {j : ℕ} (hj : 1 ≤ j) :
    (2 : ℝ) ^ RSeq j * xSeq (vSeq j) < betaSeq j := by
  obtain _ | k := j; · omega
  exact (vbetaAux k).2.2.2

/-- Geometric decay bound $\beta_j \le 4^{-(j - 1)}$ for `j ≥ 1`. -/
theorem betaSeq_le_four_inv_pow {j : ℕ} (hj : 1 ≤ j) : betaSeq j ≤ (4 : ℝ)⁻¹ ^ (j - 1) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep := betaSeq_succ_le_div_four hk
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]; linarith

/-- Uniform upper bound $\beta_j \le 1$ for `j ≥ 1`. -/
theorem betaSeq_le_one {j : ℕ} (hj : 1 ≤ j) : betaSeq j ≤ 1 :=
  (betaSeq_le_four_inv_pow hj).trans (pow_le_one₀ (by positivity) (by norm_num))

/-- Strict decrease $\beta_{j+1} < \beta_j$ for `j ≥ 1`. -/
theorem betaSeq_strictAntiOn {j : ℕ} (hj : 1 ≤ j) : betaSeq (j + 1) < betaSeq j := by
  linarith [betaSeq_pos hj, betaSeq_succ_le_div_four hj]

/-- Antitonicity of `betaSeq` across `1 ≤ k ≤ j`. -/
theorem betaSeq_le_of_le {k j : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j) : betaSeq j ≤ betaSeq k := by
  induction j, hkj using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (betaSeq_strictAntiOn (by omega)).le.trans ih

/-- The threshold sequence `betaSeq j` converges to `0` as `j → ∞`. -/
theorem tendsto_betaSeq_zero : Tendsto betaSeq atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (4 : ℝ)⁻¹ < 1))
    (Eventually.of_forall fun k ↦ (betaSeq_pos (by omega : 1 ≤ k + 1)).le)
    (Eventually.of_forall fun k ↦ by simpa using betaSeq_le_four_inv_pow (j := k + 1) (by omega))

/-- Upper bound $\beta_{j+1} \le x_{v_j}$ for `j ≥ 1`. -/
theorem betaSeq_succ_le_xSeq {j : ℕ} (hj : 1 ≤ j) : betaSeq (j + 1) ≤ xSeq (vSeq j) := by
  rw [betaSeq_succ hj]; exact (min_le_right _ _).trans (min_le_left _ _)

/-- Upper bound $\beta_{j+1} \le A_{v_j}^{-1}$ for `j ≥ 1`. -/
theorem betaSeq_succ_le_inv_ASeq {j : ℕ} (hj : 1 ≤ j) :
    betaSeq (j + 1) ≤ (ASeq (vSeq j) : ℝ)⁻¹ := by
  rw [betaSeq_succ hj]; exact (min_le_right _ _).trans (min_le_right _ _)

/-- Separation across distinct blocks: if `1 ≤ k < j`, then $\beta_j \le x_{v_k}$. -/
theorem betaSeq_le_xSeq_of_lt {j k : ℕ} (hk : 1 ≤ k) (hkj : k < j) :
    betaSeq j ≤ xSeq (vSeq k) :=
  (betaSeq_le_of_le (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ j)).trans (betaSeq_succ_le_xSeq hk)

/-! ### 3. Block Intervals `H_{j,r}`, Sign Weights, and Block Functions `u_j` -/

/-- Half-width $\rho_j = (16 A_{v_j})^{-1}$ of the subintervals in block `j`. -/
def rhoSeq (j : ℕ) : ℝ := (16 * (ASeq (vSeq j) : ℝ))⁻¹

/-- Definitional unfolding of `Papers.arxiv_2608_30575.rhoSeq`. -/
theorem rhoSeq_def (j : ℕ) : rhoSeq j = (16 * (ASeq (vSeq j) : ℝ))⁻¹ := by rfl

/-- Strict positivity of `Papers.arxiv_2608_30575.rhoSeq j` for every `j : ℕ`. -/
theorem rhoSeq_pos (j : ℕ) : 0 < rhoSeq j := by
  rw [rhoSeq_def]; exact inv_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr (ASeq_pos _)))

/-- Center point $t_{j,r} = x_{v_j} (2^r + 1/2)$ of the `r`-th subinterval in block `j`. -/
def centerPoint (j r : ℕ) : ℝ := xSeq (vSeq j) * ((2 : ℝ) ^ r + 1 / 2)

/-- Definitional unfolding of `Papers.arxiv_2608_30575.centerPoint`. -/
theorem centerPoint_def (j r : ℕ) : centerPoint j r = xSeq (vSeq j) * ((2 : ℝ) ^ r + 1 / 2) := by
  rfl

/-- Strict positivity of `Papers.arxiv_2608_30575.centerPoint j r`. -/
theorem centerPoint_pos (j r : ℕ) : 0 < centerPoint j r := by
  rw [centerPoint_def]; have hx := xSeq_pos (vSeq j); positivity

/-- Lower bound $\frac{3}{2} x_{v_j} \le t_{j,r}$ for every `j, r : ℕ`. -/
theorem three_div_two_mul_xSeq_le_centerPoint (j r : ℕ) :
    (3 / 2 : ℝ) * xSeq (vSeq j) ≤ centerPoint j r := by
  rw [centerPoint_def]
  have hx : 0 < xSeq (vSeq j) := xSeq_pos (vSeq j)
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  nlinarith

/-- Closed support interval $H_{j,r} = [t_{j,r} - \rho_j, t_{j,r} + \rho_j]$. -/
def blockInterval (j r : ℕ) : Set ℝ :=
  Set.Icc (centerPoint j r - rhoSeq j) (centerPoint j r + rhoSeq j)

/-- Definitional unfolding of `Papers.arxiv_2608_30575.blockInterval`. -/
theorem blockInterval_def (j r : ℕ) :
    blockInterval j r = Set.Icc (centerPoint j r - rhoSeq j) (centerPoint j r + rhoSeq j) := by rfl

/-- Alternating sign weight $\sigma_{j,r} \in \{-1, 1\}$ (`-1` at `r = 0`, `1` for `r ≥ 1`). -/
def signWeight (r : ℕ) : ℝ := if r = 0 then -1 else 1

/-- Definitional unfolding of `Papers.arxiv_2608_30575.signWeight`. -/
theorem signWeight_def (r : ℕ) : signWeight r = if r = 0 then -1 else 1 := by rfl

@[simp, grind =] theorem signWeight_zero : signWeight 0 = -1 := by rfl
@[simp, grind =] theorem signWeight_of_ne_zero {r : ℕ} (hr : r ≠ 0) : signWeight r = 1 := by
  simp [signWeight, hr]
@[simp, grind =] theorem abs_signWeight (r : ℕ) : |signWeight r| = 1 := by
  rw [signWeight_def]; split_ifs <;> norm_num
@[simp, grind =] theorem signWeight_sq (r : ℕ) : signWeight r * signWeight r = 1 := by
  rw [signWeight_def]; split_ifs <;> norm_num

/-- The `j`-th block function
$u_j(t) = c_j A_{v_j} \sum_{r=0}^{R_j - 1} \sigma_{j,r} t_{j,r} \mathbf{1}_{H_{j,r}}(t)$. -/
def blockFun (j : ℕ) (t : ℝ) : ℝ :=
  cSeq j * (ASeq (vSeq j) : ℝ) *
    ∑ r ∈ Finset.range (RSeq j),
      signWeight r * centerPoint j r * Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ)) t

/-- Function-level definitional formula for `Papers.arxiv_2608_30575.blockFun`. -/
theorem blockFun_def (j : ℕ) :
    blockFun j = fun t ↦ cSeq j * (ASeq (vSeq j) : ℝ) *
      ∑ r ∈ Finset.range (RSeq j),
        signWeight r * centerPoint j r *
          Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ)) t := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2608_30575.blockFun`. -/
@[grind =] theorem blockFun_apply (j : ℕ) (t : ℝ) :
    blockFun j t = cSeq j * (ASeq (vSeq j) : ℝ) *
      ∑ r ∈ Finset.range (RSeq j),
        signWeight r * centerPoint j r *
          Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ)) t := by rfl

/-- Ratio estimate $\rho_j / x_{v_j} < 1 / (16\pi)$ (`\eqref{rho-x}`). -/
theorem rhoSeq_div_xSeq_lt (j : ℕ) : rhoSeq j / xSeq (vSeq j) < 1 / (16 * Real.pi) := by
  have hlt_nat : 4 * belinskySeq (blockEnd (vSeq j)) + 2 < 4 * ASeq (vSeq j) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [ASeq_def]
    · exact four_mul_belinskySeq_add_two_lt_four_mul_ASeq (vSeq_pos hj)
  have hlt : 4 * (belinskySeq (blockEnd (vSeq j)) : ℝ) + 2 < 4 * (ASeq (vSeq j) : ℝ) := by
    exact_mod_cast hlt_nat
  have hA : (0 : ℝ) < (ASeq (vSeq j) : ℝ) := Nat.cast_pos.mpr (ASeq_pos (vSeq j))
  have hpi : 0 < Real.pi := Real.pi_pos
  have heq : rhoSeq j / xSeq (vSeq j) =
      (4 * (belinskySeq (blockEnd (vSeq j)) : ℝ) + 2) /
        (64 * Real.pi * (ASeq (vSeq j) : ℝ)) := by
    rw [rhoSeq_def, xSeq_def]; field_simp [hpi.ne', hA.ne']; ring
  rw [heq]
  calc (4 * (belinskySeq (blockEnd (vSeq j)) : ℝ) + 2) / (64 * Real.pi * (ASeq (vSeq j) : ℝ))
      < (4 * (ASeq (vSeq j) : ℝ)) / (64 * Real.pi * (ASeq (vSeq j) : ℝ)) :=
        div_lt_div_of_pos_right hlt (by positivity)
    _ = 1 / (16 * Real.pi) := by field_simp [hpi.ne', hA.ne']; ring

/-- Half-spacing bound $\rho_j < x_{v_j} / 2$. -/
theorem rhoSeq_lt_xSeq_div_two (j : ℕ) : rhoSeq j < xSeq (vSeq j) / 2 := by
  have hratio : rhoSeq j / xSeq (vSeq j) < 1 / 2 := by
    refine (rhoSeq_div_xSeq_lt j).trans ?_
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.two_le_pi]
  linarith [(div_lt_iff₀ (xSeq_pos (vSeq j))).mp hratio]

/-- Center-ratio bound $\rho_j < t_{j,r} / 3$. -/
theorem rhoSeq_lt_centerPoint_div_three (j r : ℕ) : rhoSeq j < centerPoint j r / 3 := by
  linarith [rhoSeq_lt_xSeq_div_two j, three_div_two_mul_xSeq_le_centerPoint j r]

/-- Support inclusion $H_{j,r} \subseteq (x_{v_j}, \beta_j)$ (`\eqref{support}`) for `1 ≤ j` and
`r < RSeq j`. -/
theorem blockInterval_subset_Ioo {j r : ℕ} (hj : 1 ≤ j) (hr : r < RSeq j) :
    blockInterval j r ⊆ Set.Ioo (xSeq (vSeq j)) (betaSeq j) := by
  intro t ht
  rw [blockInterval_def, Set.mem_Icc] at ht
  have hx : 0 < xSeq (vSeq j) := xSeq_pos (vSeq j)
  have hrho : rhoSeq j < xSeq (vSeq j) / 2 := rhoSeq_lt_xSeq_div_two j
  have hlow_c := three_div_two_mul_xSeq_le_centerPoint j r
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have hpow_le : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ RSeq j := pow_le_pow_right₀ (by norm_num) (by omega)
  have hr_bound : (2 : ℝ) ^ r + 1 ≤ (2 : ℝ) ^ RSeq j := by rw [pow_succ] at hpow_le; linarith
  have hup : centerPoint j r + rhoSeq j < betaSeq j :=
    calc centerPoint j r + rhoSeq j
        < xSeq (vSeq j) * ((2 : ℝ) ^ r + 1 / 2) + xSeq (vSeq j) / 2 := by
          rw [centerPoint_def]; linarith
      _ = xSeq (vSeq j) * ((2 : ℝ) ^ r + 1) := by ring
      _ ≤ xSeq (vSeq j) * (2 : ℝ) ^ RSeq j := mul_le_mul_of_nonneg_left hr_bound hx.le
      _ = (2 : ℝ) ^ RSeq j * xSeq (vSeq j) := mul_comm _ _
      _ < betaSeq j := two_pow_RSeq_mul_xSeq_lt_betaSeq hj
  exact ⟨by linarith [ht.1], ht.2.trans_lt hup⟩

/-- Every subinterval $H_{j,r}$ (`1 ≤ j`, `r < RSeq j`) lies inside `(0, 1)`. -/
theorem blockInterval_subset_Ioo_zero_one {j r : ℕ} (hj : 1 ≤ j) (hr : r < RSeq j) :
    blockInterval j r ⊆ Set.Ioo 0 1 := fun _ ht ↦
  let hmem := blockInterval_subset_Ioo hj hr ht
  ⟨(xSeq_pos (vSeq j)).trans hmem.1, hmem.2.trans_le (betaSeq_le_one hj)⟩

/-- Every subinterval $H_{j,r}$ (`1 ≤ j`, `r < RSeq j`) lies inside `(0, π)`. -/
theorem blockInterval_subset_Ioo_zero_pi {j r : ℕ} (hj : 1 ≤ j) (hr : r < RSeq j) :
    blockInterval j r ⊆ Set.Ioo 0 Real.pi := fun _ ht ↦
  let hmem := blockInterval_subset_Ioo_zero_one hj hr ht
  ⟨hmem.1, hmem.2.trans (by linarith [Real.two_le_pi])⟩

private lemma blockInterval_disjoint_same_of_lt {j r₁ r₂ : ℕ} (hr : r₁ < r₂) :
    Disjoint (blockInterval j r₁) (blockInterval j r₂) := by
  rw [Set.disjoint_left]; intro t ht₁ ht₂
  rw [blockInterval_def, Set.mem_Icc] at ht₁ ht₂
  have hx : 0 < xSeq (vSeq j) := xSeq_pos (vSeq j)
  have hrho : rhoSeq j < xSeq (vSeq j) / 2 := rhoSeq_lt_xSeq_div_two j
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ r₁ := one_le_pow₀ (by norm_num)
  have hpow_le : (2 : ℝ) ^ (r₁ + 1) ≤ (2 : ℝ) ^ r₂ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hdiff : (1 : ℝ) ≤ (2 : ℝ) ^ r₂ - (2 : ℝ) ^ r₁ := by rw [pow_succ] at hpow_le; linarith
  have hcdiff : xSeq (vSeq j) ≤ centerPoint j r₂ - centerPoint j r₁ := by
    rw [centerPoint_def, centerPoint_def,
      show xSeq (vSeq j) * (2 ^ r₂ + 1 / 2) - xSeq (vSeq j) * (2 ^ r₁ + 1 / 2) =
        xSeq (vSeq j) * (2 ^ r₂ - 2 ^ r₁) by ring]
    nlinarith
  linarith [ht₁.2, ht₂.1]

/-- Distinct subintervals within the same block `j` are disjoint. -/
theorem blockInterval_disjoint_same {j r₁ r₂ : ℕ} (hr : r₁ ≠ r₂) :
    Disjoint (blockInterval j r₁) (blockInterval j r₂) := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact blockInterval_disjoint_same_of_lt hlt
  · exact (hr rfl).elim
  · exact (blockInterval_disjoint_same_of_lt hgt).symm

/-- Subintervals from distinct blocks `1 ≤ j₁ < j₂` (with `r₂ < RSeq j₂`) are disjoint. -/
theorem blockInterval_disjoint_diff {j₁ j₂ r₁ r₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj : j₁ < j₂)
    (hr₂ : r₂ < RSeq j₂) : Disjoint (blockInterval j₁ r₁) (blockInterval j₂ r₂) := by
  rw [Set.disjoint_left]; intro t ht₁ ht₂
  rw [blockInterval_def, Set.mem_Icc] at ht₁
  linarith [ht₁.1, three_div_two_mul_xSeq_le_centerPoint j₁ r₁, rhoSeq_lt_xSeq_div_two j₁,
    (blockInterval_subset_Ioo (by omega : 1 ≤ j₂) hr₂ ht₂).2, betaSeq_le_xSeq_of_lt hj₁ hj]

/-- Outside `(xSeq (vSeq j), betaSeq j)`, the block function `blockFun j` vanishes (`1 ≤ j`). -/
theorem blockFun_eq_zero_of_notMem_Ioo {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : t ∉ Set.Ioo (xSeq (vSeq j)) (betaSeq j)) : blockFun j t = 0 := by
  rw [blockFun_apply]
  suffices hsum : ∑ r ∈ Finset.range (RSeq j),
      signWeight r * centerPoint j r *
        Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ)) t = 0 by rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [Set.indicator_of_notMem
    (fun hmem ↦ ht (blockInterval_subset_Ioo hj (Finset.mem_range.mp hr) hmem)), mul_zero]

/-- Pointwise absolute value of `blockFun j`: because the intervals `blockInterval j r` are
pairwise disjoint and `|signWeight r| = 1`, `|blockFun j t|` drops the alternating signs. -/
theorem abs_blockFun_eq (j : ℕ) (t : ℝ) :
    |blockFun j t| = cSeq j * (ASeq (vSeq j) : ℝ) *
      ∑ r ∈ Finset.range (RSeq j),
        centerPoint j r * Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ)) t := by
  rw [blockFun_apply, abs_mul,
    abs_of_nonneg (mul_nonneg (cSeq_pos j).le (Nat.cast_nonneg _))]
  congr 1
  by_cases hex : ∃ r₀ ∈ Finset.range (RSeq j), t ∈ blockInterval j r₀
  · obtain ⟨r₀, hr₀_mem, hr₀⟩ := hex
    have hother : ∀ r ∈ Finset.range (RSeq j), r ≠ r₀ → t ∉ blockInterval j r :=
      fun r _ hne hmem ↦ Set.disjoint_left.mp (blockInterval_disjoint_same hne) hmem hr₀
    rw [Finset.sum_eq_single r₀
        (fun r hr hne ↦ by rw [Set.indicator_of_notMem (hother r hr hne), mul_zero])
        (fun hnot ↦ (hnot hr₀_mem).elim),
      Finset.sum_eq_single r₀
        (fun r hr hne ↦ by rw [Set.indicator_of_notMem (hother r hr hne), mul_zero])
        (fun hnot ↦ (hnot hr₀_mem).elim),
      Set.indicator_of_mem hr₀, mul_one, mul_one, abs_mul, abs_signWeight, one_mul,
      abs_of_nonneg (centerPoint_pos j r₀).le]
  · push Not at hex
    rw [Finset.sum_eq_zero fun r hr ↦ by rw [Set.indicator_of_notMem (hex r hr), mul_zero],
      Finset.sum_eq_zero fun r hr ↦ by rw [Set.indicator_of_notMem (hex r hr), mul_zero],
      abs_zero]

/-- Measurability of `Papers.arxiv_2608_30575.blockFun j`. -/
@[fun_prop] theorem measurable_blockFun (j : ℕ) : Measurable (blockFun j) := by
  rw [blockFun_def]
  exact (Finset.measurable_sum _ fun r _ ↦
    (measurable_const.indicator measurableSet_Icc).const_mul _).const_mul _

private lemma integrable_indicator_blockInterval (j r : ℕ) :
    Integrable (Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ))) volume := by
  rw [blockInterval_def, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (hs := measure_Icc_lt_top.ne)

/-- Integrability of `blockFun j` with respect to Lebesgue measure on `ℝ`. -/
theorem integrable_blockFun (j : ℕ) : Integrable (blockFun j) volume := by
  rw [blockFun_def]
  exact (integrable_finsetSum _ fun r _ ↦
    (integrable_indicator_blockInterval j r).const_mul _).const_mul _

/-- Lebesgue integral of the indicator of `blockInterval j r` equals `2 * rhoSeq j`. -/
theorem integral_indicator_blockInterval (j r : ℕ) :
    ∫ t, Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ)) t = 2 * rhoSeq j := by
  have hle : centerPoint j r - rhoSeq j ≤ centerPoint j r + rhoSeq j := by linarith [rhoSeq_pos j]
  rw [blockInterval_def, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    mul_one, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  ring

/-- Exact $L^1(\mathbb{R})$ norm formula
$\int_{\mathbb{R}} |u_j(t)|\,dt = \frac{c_j x_{v_j}}{8} (2^{R_j} - 1 + R_j / 2)$ (`\eqref{uj}`). -/
theorem integral_abs_blockFun_eq (j : ℕ) :
    ∫ t, |blockFun j t| =
      cSeq j * xSeq (vSeq j) / 8 * ((2 : ℝ) ^ RSeq j - 1 + (RSeq j : ℝ) / 2) := by
  simp_rw [abs_blockFun_eq j]
  rw [integral_const_mul,
    integral_finsetSum _ fun r _ ↦ (integrable_indicator_blockInterval j r).const_mul _]
  have hterm : ∀ r ∈ Finset.range (RSeq j),
      ∫ t, centerPoint j r * Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ)) t =
        xSeq (vSeq j) * (2 * rhoSeq j) * ((2 : ℝ) ^ r + 1 / 2) := fun r _ ↦ by
    rw [integral_const_mul, integral_indicator_blockInterval, centerPoint_def]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum : ∑ r ∈ Finset.range (RSeq j), ((2 : ℝ) ^ r + 1 / 2) =
      (2 : ℝ) ^ RSeq j - 1 + (RSeq j : ℝ) / 2 := by
    rw [Finset.sum_add_distrib, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]; ring
  have hA_ne : (ASeq (vSeq j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ASeq_pos (vSeq j)).ne'
  rw [hsum, rhoSeq_def]; field_simp [hA_ne]; ring

/-- Global $L^1$ bound $\int_{\mathbb{R}} |u_j(t)|\,dt \le \frac{3}{16} c_j (2^{R_j} x_{v_j})$
(`\eqref{uj}`). -/
theorem integral_abs_blockFun_le (j : ℕ) :
    ∫ t, |blockFun j t| ≤ (3 / 16 : ℝ) * cSeq j * ((2 : ℝ) ^ RSeq j * xSeq (vSeq j)) := by
  rw [integral_abs_blockFun_eq]
  have hR_lt : (RSeq j : ℝ) < (2 : ℝ) ^ RSeq j := by exact_mod_cast (RSeq j).lt_two_pow_self
  have hcx : 0 ≤ cSeq j * xSeq (vSeq j) / 8 := by
    have hc := cSeq_pos j; have hx := xSeq_pos (vSeq j); positivity
  calc cSeq j * xSeq (vSeq j) / 8 * ((2 : ℝ) ^ RSeq j - 1 + (RSeq j : ℝ) / 2)
      ≤ cSeq j * xSeq (vSeq j) / 8 * ((3 / 2 : ℝ) * (2 : ℝ) ^ RSeq j) :=
        mul_le_mul_of_nonneg_left (by linarith) hcx
    _ = (3 / 16 : ℝ) * cSeq j * ((2 : ℝ) ^ RSeq j * xSeq (vSeq j)) := by ring

/-- Strict $L^1$ bound $\int_{\mathbb{R}} |u_j(t)|\,dt < \frac{3}{16} c_j \beta_j$ (`\eqref{uj}`)
for `j ≥ 1`. -/
theorem integral_abs_blockFun_lt_betaSeq {j : ℕ} (hj : 1 ≤ j) :
    ∫ t, |blockFun j t| < (3 / 16 : ℝ) * cSeq j * betaSeq j :=
  (integral_abs_blockFun_le j).trans_lt
    (mul_lt_mul_of_pos_left (two_pow_RSeq_mul_xSeq_lt_betaSeq hj)
      (mul_pos (by norm_num) (cSeq_pos j)))

/-- Dyadic $L^1$ bound $\int_{\mathbb{R}} |u_j(t)|\,dt \le \frac{3}{16} c_j$ (`\eqref{uj}`) for
`j ≥ 1`. -/
theorem integral_abs_blockFun_le_cSeq {j : ℕ} (hj : 1 ≤ j) :
    ∫ t, |blockFun j t| ≤ (3 / 16 : ℝ) * cSeq j := by
  refine (integral_abs_blockFun_lt_betaSeq hj).le.trans ?_
  simpa using mul_le_mul_of_nonneg_left (betaSeq_le_one hj)
    (mul_nonneg (by norm_num) (cSeq_pos j).le)

/-- Because `blockFun j` (`1 ≤ j`) is supported inside `(0, π)`, its $L^1$ norm on `[0, π]` agrees
with its $L^1$ norm on `ℝ`. -/
theorem intervalIntegral_abs_blockFun_zero_pi {j : ℕ} (hj : 1 ≤ j) :
    ∫ t in (0 : ℝ)..Real.pi, |blockFun j t| = ∫ t, |blockFun j t| := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
  have hnot : t ∉ Set.Ioo (xSeq (vSeq j)) (betaSeq j) := fun hmem ↦
    ht ⟨(xSeq_pos (vSeq j)).trans hmem.1,
      ((hmem.2.trans_le (betaSeq_le_one hj)).le.trans (by linarith [Real.two_le_pi]))⟩
  rw [blockFun_eq_zero_of_notMem_Ioo hj hnot, abs_zero]

/-! ### 4. Greedy Sign Selection `signChoice`, Partial Sums `partialG`, and Limit `limitG` -/

/-- Recursive partial sums $g_j(t) = \sum_{k=1}^j \varepsilon_k u_k(t)$ (`0` at `j = 0`), choosing
$\varepsilon_{k+1} \in \{-1, 1\}$ to align with the prefix integral against $K_{M_{v_{k+1}}}$. -/
def partialG : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 =>
    let b := ∫ t in (0 : ℝ)..Real.pi,
      partialG k t *
        (subseqDirichletKernel belinskySeq (MSeq (vSeq (k + 1))) (t : AddCircle (2 * Real.pi))).re
    fun t ↦ partialG k t + (if 0 ≤ b then (1 : ℝ) else -1) * blockFun (k + 1) t

/-- Prefix integral $B_j = \int_0^\pi g_{j-1}(t) \mathrm{Re}\,K_{M_{v_j}}(t)\,dt$ (`0` at
`j = 0`). -/
def partialB : ℕ → ℝ
  | 0 => 0
  | k + 1 => ∫ t in (0 : ℝ)..Real.pi,
      partialG k t *
        (subseqDirichletKernel belinskySeq (MSeq (vSeq (k + 1))) (t : AddCircle (2 * Real.pi))).re

/-- Greedy sign $\varepsilon_j \in \{-1, 1\}$, defined as `1` if `0 ≤ partialB j` and `-1`
otherwise. -/
def signChoice (j : ℕ) : ℝ := if 0 ≤ partialB j then 1 else -1

/-- Definitional unfolding of `Papers.arxiv_2608_30575.partialG`. -/
theorem partialG_def (j : ℕ) :
    partialG j = match j with
      | 0 => fun _ ↦ 0
      | k + 1 => fun t ↦ partialG k t + signChoice (k + 1) * blockFun (k + 1) t := by
  cases j <;> rfl

@[simp, grind =] theorem partialG_zero (t : ℝ) : partialG 0 t = 0 := by rfl

/-- Step recurrence $g_{j+1}(t) = g_j(t) + \varepsilon_{j+1} u_{j+1}(t)$. -/
theorem partialG_succ (j : ℕ) (t : ℝ) :
    partialG (j + 1) t = partialG j t + signChoice (j + 1) * blockFun (j + 1) t := by rfl

/-- Finite-sum representation $g_j(t) = \sum_{k=0}^{j-1} \varepsilon_{k+1} u_{k+1}(t)$. -/
theorem partialG_eq_sum (j : ℕ) (t : ℝ) :
    partialG j t = ∑ k ∈ Finset.range j, signChoice (k + 1) * blockFun (k + 1) t := by
  induction j with
  | zero => simp
  | succ k ih => rw [partialG_succ, ih, Finset.sum_range_succ]

/-- Definitional unfolding of `Papers.arxiv_2608_30575.partialB`. -/
theorem partialB_def (j : ℕ) :
    partialB j = match j with
      | 0 => 0
      | k + 1 => ∫ t in (0 : ℝ)..Real.pi, partialG k t *
          (subseqDirichletKernel belinskySeq (MSeq (vSeq (k + 1)))
            (t : AddCircle (2 * Real.pi))).re := by
  cases j <;> rfl

@[simp, grind =] theorem partialB_zero : partialB 0 = 0 := by rfl

/-- Evaluation of `partialB (j + 1)` as the prefix kernel integral on `[0, π]`. -/
theorem partialB_succ (j : ℕ) :
    partialB (j + 1) = ∫ t in (0 : ℝ)..Real.pi, partialG j t *
      (subseqDirichletKernel belinskySeq (MSeq (vSeq (j + 1)))
        (t : AddCircle (2 * Real.pi))).re := by rfl

/-- For `j ≥ 1`, `partialB j` equals the integral of `partialG (j - 1)` against
`Re (subseqDirichletKernel belinskySeq (MSeq (vSeq j)))` over `[0, π]`. -/
theorem partialB_of_pos {j : ℕ} (hj : 1 ≤ j) :
    partialB j = ∫ t in (0 : ℝ)..Real.pi, partialG (j - 1) t *
      (subseqDirichletKernel belinskySeq (MSeq (vSeq j)) (t : AddCircle (2 * Real.pi))).re := by
  obtain _ | k := j; · omega
  rfl

/-- Function-level definitional formula for `Papers.arxiv_2608_30575.signChoice`. -/
theorem signChoice_def : signChoice = fun j ↦ if 0 ≤ partialB j then 1 else -1 := by rfl

/-- Explicit `if`-characterization of `Papers.arxiv_2608_30575.signChoice`. -/
theorem signChoice_eq_ite (j : ℕ) : signChoice j = if 0 ≤ partialB j then 1 else -1 := by rfl

@[simp, grind =] theorem abs_signChoice (j : ℕ) : |signChoice j| = 1 := by
  rw [signChoice_eq_ite]; split_ifs <;> norm_num
@[simp, grind =] theorem signChoice_sq (j : ℕ) : signChoice j * signChoice j = 1 := by
  rw [signChoice_eq_ite]; split_ifs <;> norm_num

/-- Sign alignment identity $\varepsilon_j B_j = |B_j|$. -/
theorem signChoice_mul_partialB_eq_abs (j : ℕ) : signChoice j * partialB j = |partialB j| := by
  rw [signChoice_eq_ite]; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (not_le.mp h)]

@[fun_prop] private lemma measurable_partialG (j : ℕ) : Measurable (partialG j) := by
  induction j with
  | zero => exact measurable_const
  | succ k ih =>
    rw [funext (partialG_succ k)]; exact ih.add ((measurable_blockFun (k + 1)).const_mul _)

/-- Integrability of every partial sum `partialG j` with respect to Lebesgue measure on `ℝ`. -/
theorem integrable_partialG (j : ℕ) : Integrable (partialG j) volume := by
  induction j with
  | zero => exact integrable_zero ℝ ℝ volume
  | succ k ih =>
    rw [funext (partialG_succ k)]; exact ih.add ((integrable_blockFun (k + 1)).const_mul _)

private lemma intervalIntegrable_mul_subseqDirichletKernel_re {h : ℝ → ℝ}
    (hh : Integrable h volume) (m : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦
      h t * (subseqDirichletKernel belinskySeq m (t : AddCircle (2 * Real.pi))).re)
      volume 0 Real.pi := by
  have hK_circle : Continuous (fun y : AddCircle (2 * Real.pi) ↦
      (subseqDirichletKernel belinskySeq m y).re) :=
    Complex.continuous_re.comp (continuous_subseqDirichletKernel belinskySeq m)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK_circle.continuousOn
  have hK_real : Continuous (fun t : ℝ ↦
      (subseqDirichletKernel belinskySeq m (t : AddCircle (2 * Real.pi))).re) :=
    hK_circle.comp continuous_quotient_mk'
  refine Integrable.intervalIntegrable ((hh.norm.mul_const C).mono'
    (hh.aestronglyMeasurable.mul hK_real.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using hC (t : AddCircle (2 * Real.pi)) (Set.mem_univ _))
    (abs_nonneg _)

/-- Greedy sign alignment identity (`\eqref{sg}`) for `j ≥ 1`:
`|(∫_0^π g_j K_{M_{v_j}})| = |(|B_j| + ∫_0^π u_j K_{M_{v_j}})|`. -/
theorem abs_intervalIntegral_partialG_mul_kernel {j : ℕ} (hj : 1 ≤ j) :
    |∫ t in (0 : ℝ)..Real.pi, partialG j t *
        (subseqDirichletKernel belinskySeq (MSeq (vSeq j)) (t : AddCircle (2 * Real.pi))).re| =
      |(|partialB j| + ∫ t in (0 : ℝ)..Real.pi, blockFun j t *
        (subseqDirichletKernel belinskySeq (MSeq (vSeq j)) (t : AddCircle (2 * Real.pi))).re)| := by
  obtain _ | k := j; · omega
  set K : ℝ → ℝ := fun t ↦
    (subseqDirichletKernel belinskySeq (MSeq (vSeq (k + 1))) (t : AddCircle (2 * Real.pi))).re
  have hsplit : (fun t : ℝ ↦ partialG (k + 1) t * K t) =
      fun t : ℝ ↦ partialG k t * K t + signChoice (k + 1) * (blockFun (k + 1) t * K t) := by
    ext t; rw [partialG_succ]; ring
  have hint1 := intervalIntegrable_mul_subseqDirichletKernel_re (integrable_partialG k)
    (MSeq (vSeq (k + 1)))
  have hint2 := intervalIntegrable_mul_subseqDirichletKernel_re (integrable_blockFun (k + 1))
    (MSeq (vSeq (k + 1)))
  rw [hsplit, intervalIntegral.integral_add hint1 (hint2.const_mul _),
    intervalIntegral.integral_const_mul, ← partialB_succ k]
  set I := ∫ t in (0 : ℝ)..Real.pi, blockFun (k + 1) t * K t
  calc |partialB (k + 1) + signChoice (k + 1) * I|
      = |signChoice (k + 1) * (partialB (k + 1) + signChoice (k + 1) * I)| := by
        rw [abs_mul, abs_signChoice, one_mul]
    _ = |signChoice (k + 1) * partialB (k + 1) +
          (signChoice (k + 1) * signChoice (k + 1)) * I| := by ring_nf
    _ = |(|partialB (k + 1)| + I)| := by
        rw [signChoice_mul_partialB_eq_abs, signChoice_sq, one_mul]

/-- Infinite block series $g(t) = \sum_{k=0}^\infty \varepsilon_{k+1} u_{k+1}(t)$. -/
def limitG (t : ℝ) : ℝ := ∑' k : ℕ, signChoice (k + 1) * blockFun (k + 1) t

/-- Function-level definitional formula for `Papers.arxiv_2608_30575.limitG`. -/
theorem limitG_def : limitG = fun t ↦ ∑' k : ℕ, signChoice (k + 1) * blockFun (k + 1) t := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2608_30575.limitG`. -/
theorem limitG_apply (t : ℝ) : limitG t = ∑' k : ℕ, signChoice (k + 1) * blockFun (k + 1) t := by
  rfl

private lemma disjoint_support_Ioo {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) (hne : j₁ ≠ j₂)
    {t : ℝ} (ht₁ : t ∈ Set.Ioo (xSeq (vSeq j₁)) (betaSeq j₁)) :
    t ∉ Set.Ioo (xSeq (vSeq j₂)) (betaSeq j₂) := fun ht₂ ↦ by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · linarith [betaSeq_le_xSeq_of_lt hj₁ hlt, ht₁.1, ht₂.2]
  · exact hne rfl
  · linarith [betaSeq_le_xSeq_of_lt hj₂ hgt, ht₂.1, ht₁.2]

/-- Pointwise summability of `k ↦ signChoice (k + 1) * blockFun (k + 1) t` at every `t : ℝ`
(at most one term is nonzero). -/
theorem summable_signChoice_mul_blockFun (t : ℝ) :
    Summable fun k : ℕ ↦ signChoice (k + 1) * blockFun (k + 1) t := by
  by_cases hex : ∃ k₀ : ℕ, t ∈ Set.Ioo (xSeq (vSeq (k₀ + 1))) (betaSeq (k₀ + 1))
  · obtain ⟨k₀, hk₀⟩ := hex
    refine summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ ?_
    have hne : k₀ + 1 ≠ k + 1 := by simp only [Finset.mem_singleton] at hk; omega
    rw [blockFun_eq_zero_of_notMem_Ioo (by omega)
      (disjoint_support_Ioo (by omega) (by omega) hne hk₀), mul_zero]
  · push Not at hex
    have hzero : (fun k : ℕ ↦ signChoice (k + 1) * blockFun (k + 1) t) = 0 := funext fun k ↦ by
      rw [blockFun_eq_zero_of_notMem_Ioo (by omega) (hex k), mul_zero, Pi.zero_apply]
    rw [hzero]; exact summable_zero

/-- Pointwise summability of `k ↦ |blockFun (k + 1) t|` at every `t : ℝ`. -/
theorem summable_abs_blockFun (t : ℝ) : Summable fun k : ℕ ↦ |blockFun (k + 1) t| := by
  refine (summable_signChoice_mul_blockFun t).norm.congr fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_signChoice, one_mul]

/-- Because the open intervals `(xSeq (vSeq j), betaSeq j)` are pairwise disjoint, `|limitG t|`
equals `∑' k : ℕ, |blockFun (k + 1) t|` at every `t : ℝ`. -/
theorem abs_limitG_eq_tsum (t : ℝ) : |limitG t| = ∑' k : ℕ, |blockFun (k + 1) t| := by
  rw [limitG_apply]
  by_cases hex : ∃ k₀ : ℕ, t ∈ Set.Ioo (xSeq (vSeq (k₀ + 1))) (betaSeq (k₀ + 1))
  · obtain ⟨k₀, hk₀⟩ := hex
    have hnot : ∀ k : ℕ, k ≠ k₀ → t ∉ Set.Ioo (xSeq (vSeq (k + 1))) (betaSeq (k + 1)) :=
      fun k hne ↦ disjoint_support_Ioo (by omega) (by omega) (by omega) hk₀
    rw [tsum_eq_single k₀ fun k hne ↦ by
        rw [blockFun_eq_zero_of_notMem_Ioo (by omega) (hnot k hne), mul_zero],
      tsum_eq_single k₀ fun k hne ↦ by
        rw [blockFun_eq_zero_of_notMem_Ioo (by omega) (hnot k hne), abs_zero],
      abs_mul, abs_signChoice, one_mul]
  · push Not at hex
    have hz₁ : ∀ k : ℕ, signChoice (k + 1) * blockFun (k + 1) t = 0 :=
      fun k ↦ by rw [blockFun_eq_zero_of_notMem_Ioo (by omega) (hex k), mul_zero]
    have hz₂ : ∀ k : ℕ, |blockFun (k + 1) t| = 0 :=
      fun k ↦ by rw [blockFun_eq_zero_of_notMem_Ioo (by omega) (hex k), abs_zero]
    simp only [hz₁, hz₂, tsum_zero, abs_zero]

/-- On `(xSeq (vSeq j), betaSeq j)` (`1 ≤ j`), `limitG` collapses to the single signed block
`signChoice j * blockFun j`. -/
theorem limitG_eq_of_mem_Ioo {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : t ∈ Set.Ioo (xSeq (vSeq j)) (betaSeq j)) : limitG t = signChoice j * blockFun j t := by
  obtain _ | k₀ := j; · omega
  rw [limitG_apply]; refine tsum_eq_single k₀ fun k hne ↦ ?_
  rw [blockFun_eq_zero_of_notMem_Ioo (by omega)
    (disjoint_support_Ioo (by omega) (by omega) (by omega : k₀ + 1 ≠ k + 1) ht), mul_zero]

/-- For `t ≤ 0`, `limitG t = 0`. -/
theorem limitG_eq_zero_of_not_pos {t : ℝ} (ht : t ≤ 0) : limitG t = 0 := by
  rw [limitG_apply]
  have hz : ∀ k : ℕ, signChoice (k + 1) * blockFun (k + 1) t = 0 := fun k ↦ by
    rw [blockFun_eq_zero_of_notMem_Ioo (by omega)
      (fun hmem ↦ by linarith [xSeq_pos (vSeq (k + 1)), hmem.1]), mul_zero]
  simp only [hz, tsum_zero]

/-- For `1 ≤ t`, `limitG t = 0`. -/
theorem limitG_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : limitG t = 0 := by
  rw [limitG_apply]
  have hz : ∀ k : ℕ, signChoice (k + 1) * blockFun (k + 1) t = 0 := fun k ↦ by
    rw [blockFun_eq_zero_of_notMem_Ioo (by omega)
      (fun hmem ↦ by linarith [betaSeq_le_one (by omega : 1 ≤ k + 1), hmem.2]), mul_zero]
  simp only [hz, tsum_zero]

@[fun_prop] private lemma measurable_limitG : Measurable limitG :=
  measurable_of_tendsto_metrizable (fun j ↦ measurable_partialG j)
    (tendsto_pi_nhds.mpr fun t ↦ by
      simpa [partialG_eq_sum, limitG_apply] using
        (summable_signChoice_mul_blockFun t).hasSum.tendsto_sum_nat)

/-- Integrability of `Papers.arxiv_2608_30575.limitG` with respect to Lebesgue measure on `ℝ`. -/
theorem integrable_limitG : Integrable limitG volume := by
  have hsum_int : Summable fun k : ℕ ↦ ∫ t, |blockFun (k + 1) t| := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      (((summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp_injective
        (add_left_injective 1)).mul_left (3 / 16 : ℝ))
    simpa [cSeq_def, Function.comp_apply] using
      integral_abs_blockFun_le_cSeq (j := k + 1) (by omega)
  refine ⟨measurable_limitG.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have henorm : (fun t : ℝ ↦ ‖limitG t‖ₑ) =
      fun t : ℝ ↦ ∑' k : ℕ, ENNReal.ofReal |blockFun (k + 1) t| := funext fun t ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_limitG_eq_tsum,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) (summable_abs_blockFun t)]
  have hm : ∀ k : ℕ, AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal |blockFun (k + 1) t|) volume :=
    fun k ↦
      ((continuous_abs.measurable.comp (measurable_blockFun (k + 1))).ennreal_ofReal).aemeasurable
  rw [henorm, lintegral_tsum hm]
  have hlin : (fun k : ℕ ↦ ∫⁻ t, ENNReal.ofReal |blockFun (k + 1) t|) =
      fun k : ℕ ↦ ENNReal.ofReal (∫ t, |blockFun (k + 1) t|) := funext fun k ↦
    (ofReal_integral_eq_lintegral_ofReal (integrable_blockFun (k + 1)).abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
  rw [hlin, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    hsum_int]
  exact ENNReal.ofReal_lt_top

/-- Tail series formula $g(t) - g_j(t) = \sum_{k=0}^\infty \varepsilon_{j+1+k} u_{j+1+k}(t)$. -/
theorem limitG_sub_partialG_eq (j : ℕ) (t : ℝ) :
    limitG t - partialG j t = ∑' k : ℕ, signChoice (j + 1 + k) * blockFun (j + 1 + k) t := by
  have hsplit := (summable_signChoice_mul_blockFun t).sum_add_tsum_nat_add j
  rw [← partialG_eq_sum j t, ← limitG_apply t] at hsplit
  have htail : (∑' k : ℕ, signChoice (k + j + 1) * blockFun (k + j + 1) t) =
      ∑' k : ℕ, signChoice (j + 1 + k) * blockFun (j + 1 + k) t :=
    tsum_congr fun k ↦ by rw [show k + j + 1 = j + 1 + k by omega]
  linarith

/-- Integrability of the tail `t ↦ limitG t - partialG j t` on `ℝ`. -/
theorem integrable_limitG_sub_partialG (j : ℕ) :
    Integrable (fun t ↦ limitG t - partialG j t) volume :=
  integrable_limitG.sub (integrable_partialG j)

/-! ### 5. The Periodic Counterexample Function `belinskyFun` on `AddCircle (2π)` -/

/-- Even $2\pi$-periodic real counterexample function $f(x) = g(|t|)$ (`t ∈ (-π, π]`) on
`AddCircle (2 * Real.pi)`. -/
def belinskyFun (x : AddCircle (2 * Real.pi)) : ℝ :=
  AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun t ↦ limitG |t|) x

/-- Function-level definitional formula for `Papers.arxiv_2608_30575.belinskyFun`. -/
theorem belinskyFun_def :
    belinskyFun = AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun t ↦ limitG |t|) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2608_30575.belinskyFun`. -/
theorem belinskyFun_apply (x : AddCircle (2 * Real.pi)) :
    belinskyFun x = AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun t ↦ limitG |t|) x := by rfl

/-- Complex-valued coercion $x \mapsto (f(x) : \mathbb{C})$ of
`Papers.arxiv_2608_30575.belinskyFun`. -/
def belinskyComplexFun (x : AddCircle (2 * Real.pi)) : ℂ := (belinskyFun x : ℂ)

/-- Function-level definitional formula for `Papers.arxiv_2608_30575.belinskyComplexFun`. -/
theorem belinskyComplexFun_def : belinskyComplexFun = fun x ↦ (belinskyFun x : ℂ) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2608_30575.belinskyComplexFun`. -/
@[simp, grind =] theorem belinskyComplexFun_apply (x : AddCircle (2 * Real.pi)) :
    belinskyComplexFun x = (belinskyFun x : ℂ) := by rfl

/-- Evaluation of `Papers.arxiv_2608_30575.belinskyFun` on the full closed fundamental interval
`[-π, π]`. -/
theorem belinskyFun_coe_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    belinskyFun (t : AddCircle (2 * Real.pi)) = limitG |t| := by
  rw [belinskyFun_apply]
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · have hcoe : ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (Real.pi : AddCircle (2 * Real.pi)) :=
      by simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
        (AddCircle.coe_add_period (2 * Real.pi) (-Real.pi)).symm
    rw [hcoe, AddCircle.liftIoc_coe_apply ⟨by linarith [Real.pi_pos], by linarith⟩, abs_neg]
  · exact AddCircle.liftIoc_coe_apply
      ⟨hgt, by rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]; exact ht.2⟩

/-- On `[0, π]`, `belinskyFun (t : AddCircle (2 * Real.pi))` agrees with `limitG t`. -/
theorem belinskyFun_coe_of_mem_Icc_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) :
    belinskyFun (t : AddCircle (2 * Real.pi)) = limitG t := by
  rw [belinskyFun_coe_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩, abs_of_nonneg ht.1]

/-- At the origin `0 : AddCircle (2 * Real.pi)`, `belinskyFun 0 = 0`. -/
@[simp, grind =] theorem belinskyFun_zero : belinskyFun 0 = 0 := by
  simpa [limitG_eq_zero_of_not_pos le_rfl] using
    belinskyFun_coe_of_mem_Icc_nonneg (t := 0) ⟨le_rfl, Real.pi_pos.le⟩

/-- At the origin `0 : AddCircle (2 * Real.pi)`, `belinskyComplexFun 0 = 0`. -/
theorem belinskyComplexFun_zero : belinskyComplexFun 0 = 0 := by simp

/-- Evenness `belinskyFun (-x) = belinskyFun x` on `AddCircle (2 * Real.pi)`. -/
theorem belinskyFun_even (x : AddCircle (2 * Real.pi)) : belinskyFun (-x) = belinskyFun x := by
  set y := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) x
  have hy_coe : ((y : ℝ) : AddCircle (2 * Real.pi)) = x :=
    (AddCircle.equivIoc (2 * Real.pi) (-Real.pi)).symm_apply_apply x
  have hy_mem : (y : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := ⟨y.2.1.le, by linarith [y.2.2]⟩
  rw [← hy_coe, ← QuotientAddGroup.mk_neg,
    belinskyFun_coe_of_mem_Icc ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩,
    belinskyFun_coe_of_mem_Icc hy_mem, abs_neg]

private lemma integrableOn_limitG_abs_Ioc :
    IntegrableOn (fun t : ℝ ↦ limitG |t|) (Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) volume := by
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
  have hint_pos : IntervalIntegrable (fun t : ℝ ↦ limitG |t|) volume 0 Real.pi :=
    integrable_limitG.intervalIntegrable.congr fun t ht ↦ by
      rw [Set.uIoc_of_le Real.pi_pos.le] at ht; rw [abs_of_pos ht.1]
  have hint_neg : IntervalIntegrable (fun t : ℝ ↦ limitG |t|) volume (-Real.pi) 0 := by
    have hcomp : IntervalIntegrable (fun t : ℝ ↦ limitG (-t)) volume (-Real.pi) 0 := by
      rw [IntervalIntegrable.iff_comp_neg]
      simpa using integrable_limitG.intervalIntegrable (a := Real.pi) (b := (0 : ℝ))
    exact hcomp.congr fun t ht ↦ by
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at ht; rw [abs_of_nonpos ht.2]
  exact hint_neg.trans hint_pos

/-- Haar integrability of `Papers.arxiv_2608_30575.belinskyComplexFun` on
`AddCircle (2 * Real.pi)`. -/
theorem integrable_belinskyComplexFun : Integrable belinskyComplexFun AddCircle.haarAddCircle := by
  rw [show belinskyComplexFun =
      AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun t ↦ (limitG |t| : ℂ)) from funext fun _ ↦ rfl]
  exact memLp_one_iff_integrable.mp
    (memLp_one_iff_integrable.mpr integrableOn_limitG_abs_Ioc.ofReal).memLp_liftIoc.haarAddCircle

/-- Haar integrability of `Papers.arxiv_2608_30575.belinskyFun` on `AddCircle (2 * Real.pi)`. -/
theorem integrable_belinskyFun : Integrable belinskyFun AddCircle.haarAddCircle := by
  rw [show belinskyFun = fun x ↦ (belinskyComplexFun x).re from funext fun _ ↦ by simp]
  exact integrable_belinskyComplexFun.re

end Papers.arxiv_2608_30575

end
