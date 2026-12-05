module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalambos D. Charalambous, Stelios Louka,
   Photios A. Stavrou, "Information-Theoretic Meta Dynamic Programming for Signalling and
   Control of POMDPs", arXiv:2606.17743 (v1), https://arxiv.org/abs/2606.17743. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2606_17743.Capacity
public import Papers.arxiv_2606_17743.InformationStates
import TauCeti.Probability.ProbabilityMassFunction.Finite
/-!
# Meta Dynamic Programming for Signalling and Control of POMDPs
This module formalizes Section III, Step #4 of arXiv:2606.17743v1 under standard Lean axioms:
- **Definition 3.5 (`\label{def:hlvp}`, Eqs. (III.22)–(III.23))**: stage Lagrangian information,
  cost, and payoff functionals (`metaStageInfo`, `metaStageCost`, `metaStagePayoff`), tail
  Lagrangian payoff-to-go (`tailLagrangianPayoff`, `tailPayoffFromMetaBelief`), and the Meta Value
  Process (`metaValueProcess`).
- **Theorem 3.6 (`\label{thm:eqv-dp1}`, Eqs. (III.24)–(III.28))**: Meta DP Bellman recursions
  (`metaValueProcess_last`, `metaValueProcess_step`), separation of the value process
  (`metaValueProcess_eq_separatedMetaValueFn`), and verification / optimality
  (`verification_metaDP_bound`, `verification_metaDP_optimal`).
- **Theorem 3.7 (`\label{thm:eqv-dp2}`, Eqs. (III.29)–(III.32))**: separated strategies
  `SeparatedStrategy`, separated value function `separatedMetaValueFn`, separated Meta DP Bellman
  equations, and verification / optimality (`verification_separatedMetaDP_bound`,
  `verification_separatedMetaDP_optimal`, `separatedMetaValueFn_zero_eq_sSup_lagrangian`).
- **Remark 3.8**: finite-horizon cost-rate function `costRateFinite`
  ($\kappa_n(C)$), classical deterministic optimal control cost `detOptimalControlCost`
  ($J_n^{SC}$), $I^e(A^n \to Y^n) = 0$, $\kappa_n(0) = J_n^{SC}$, and collapse of the meta-belief.
- **Errata Counterexamples & Intended-Domain Non-Vacuity Benchmark**: compiled counterexamples for
  the $\inf$ vs. $\sup$ typo in Eq. (III.22) and the reversed inequality in
  Eqs. (III.28) and (III.32), plus `IsInfoCostStable` and
  $C^{FB}(0) = C_{FB}(0) = \log 2 > 0$ on `counterexamplePOMDP`.
-/
@[expose] public section
noncomputable section
open scoped ENNReal NNReal
namespace Papers.arxiv_2606_17743
/-! ## Section III, Step #4: Stage Lagrangian Payoff Functionals -/
section StagePayoff
variable {X A Y : Type*}
/-- Stage-$t$ conditional directed-information payoff functional on the meta-belief state
$\widehat{\xi}_t \in \mathcal{M}(\mathcal{M}(\mathbb{X}_t))$ under stage decision rule $K_t :
\mathrm{PMF}\,X \to \mathrm{PMF}\,A$. -/
def metaStageInfo [Fintype A] [Fintype Y] (M : POMDP X A Y) (t : ℕ) (K : PMF X → PMF A) (ξ_hat :
    PMF (PMF X)) : ℝ :=
  ∑' ξ : PMF X, (ξ_hat ξ).toReal * ∑ y_t : Y, ∑ a_t : A,
      Real.log ((beliefObsPMF M t a_t ξ y_t).toReal / (metaObsPMF M t K ξ_hat y_t).toReal) *
        (beliefObsPMF M t a_t ξ y_t).toReal * (K ξ a_t).toReal
lemma metaStageInfo_def [Fintype A] [Fintype Y] (M : POMDP X A Y) (t : ℕ) (K : PMF X → PMF A)
    (ξ_hat : PMF (PMF X)) : metaStageInfo M t K ξ_hat = ∑' ξ : PMF X, (ξ_hat ξ).toReal *
        ∑ y_t : Y, ∑ a_t : A,
          Real.log ((beliefObsPMF M t a_t ξ y_t).toReal / (metaObsPMF M t K ξ_hat y_t).toReal) *
            (beliefObsPMF M t a_t ξ y_t).toReal * (K ξ a_t).toReal := rfl
/-- Stage-$t$ expected control cost functional on the meta-belief state $\widehat{\xi}_t$. -/
def metaStageCost [Fintype X] [Fintype A] (M : POMDP X A Y) (t : ℕ) (K : PMF X → PMF A) (ξ_hat :
    PMF (PMF X)) : ℝ :=
  ∑' ξ : PMF X, (ξ_hat ξ).toReal *
    ∑ x_t : X, ∑ a_t : A, M.stageCost t x_t a_t * (K ξ a_t).toReal * (ξ x_t).toReal
lemma metaStageCost_def [Fintype X] [Fintype A] (M : POMDP X A Y) (t : ℕ) (K : PMF X → PMF A)
    (ξ_hat : PMF (PMF X)) : metaStageCost M t K ξ_hat = ∑' ξ : PMF X, (ξ_hat ξ).toReal *
        ∑ x_t : X, ∑ a_t : A, M.stageCost t x_t a_t * (K ξ a_t).toReal * (ξ x_t).toReal := rfl
/-- Stage-$t$ Lagrangian payoff functional $\mathrm{metaStageInfo}\,M\,t\,K\,\widehat{\xi}_t -
\lambda \cdot \mathrm{metaStageCost}\,M\,t\,K\,\widehat{\xi}_t$. -/
def metaStagePayoff [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (lam : ℝ) (t : ℕ) (K :
    PMF X → PMF A) (ξ_hat : PMF (PMF X)) : ℝ :=
  metaStageInfo M t K ξ_hat - lam * metaStageCost M t K ξ_hat
lemma metaStagePayoff_def [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (lam : ℝ) (t : ℕ)
    (K : PMF X → PMF A) (ξ_hat : PMF (PMF X)) : metaStagePayoff M lam t K ξ_hat =
      metaStageInfo M t K ξ_hat - lam * metaStageCost M t K ξ_hat := rfl
private lemma pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) : (∑ a : α, (p a).toReal) = 1 := by
  have h : (∑ a : α, p a) = 1 := by rw [← p.tsum_coe, tsum_fintype]
  rw [← ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _, h, ENNReal.toReal_one]
private lemma real_log_le_self {x : ℝ} (hx0 : 0 ≤ x) : Real.log x ≤ x := by
  by_cases hx : 0 < x
  · exact (Real.log_le_sub_one_of_pos hx).trans (sub_le_self x zero_le_one)
  · have h0 : x = 0 := le_antisymm (not_lt.1 hx) hx0
    subst h0; simp
private lemma real_log_div_mul_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) :
    Real.log (p / q) * p ≤ p / q := by
  have hdiv : 0 ≤ p / q := div_nonneg hp0 hq0
  by_cases hpos : 0 ≤ Real.log (p / q)
  · exact ((mul_le_mul_of_nonneg_left hp1 hpos).trans_eq (mul_one _)).trans (real_log_le_self hdiv)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 hpos)) hp0).trans hdiv
private lemma neg_one_le_real_log_div_mul {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    -1 ≤ Real.log (p / q) * p := by
  by_cases hp : p = 0; · subst hp; norm_num
  by_cases hq : q = 0; · subst hq; norm_num
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
  have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
  have hlog_mono : Real.log p ≤ Real.log (p / q) :=
    Real.log_le_log hp_pos (by simpa using div_le_div_of_nonneg_left hp_pos.le hq_pos hq1)
  have hinv : Real.log p⁻¹ ≤ p⁻¹ := real_log_le_self (inv_nonneg.2 hp_pos.le)
  rw [Real.log_inv] at hinv
  have hmul := mul_le_mul_of_nonneg_right ((neg_le.1 hinv).trans hlog_mono) hp_pos.le
  rwa [neg_mul, inv_mul_cancel₀ hp] at hmul
private lemma summable_metaStageInfo_term (M : POMDP X A Y) (t : ℕ) (K : PMF X → PMF A) (ξ_hat :
    PMF (PMF X)) (y_t : Y) (a_t : A) : Summable fun ξ : PMF X ↦ (ξ_hat ξ).toReal *
      (Real.log ((beliefObsPMF M t a_t ξ y_t).toReal / (metaObsPMF M t K ξ_hat y_t).toReal) *
        (beliefObsPMF M t a_t ξ y_t).toReal * (K ξ a_t).toReal) := by
  have hbase : Summable fun ξ : PMF X ↦ (ξ_hat ξ).toReal :=
    ENNReal.summable_toReal (by simp [PMF.tsum_coe])
  let q := (metaObsPMF M t K ξ_hat y_t).toReal
  refine Summable.of_norm_bounded (g := fun ξ : PMF X ↦ (ξ_hat ξ).toReal * (1 + 1 / q))
    (hbase.mul_right (1 + 1 / q)) fun ξ ↦ ?_
  let p := (beliefObsPMF M t a_t ξ y_t).toReal; let k := (K ξ a_t).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((beliefObsPMF M t a_t ξ).coe_le_one y_t)
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((metaObsPMF M t K ξ_hat).coe_le_one y_t)
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  have hk1 : k ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((K ξ).coe_le_one a_t)
  have hupper : Real.log (p / q) * p ≤ 1 / q :=
    (real_log_div_mul_le hp0 hp1 hq0).trans (div_le_div_of_nonneg_right hp1 hq0)
  have hlower : -1 ≤ Real.log (p / q) * p := neg_one_le_real_log_div_mul hp0 hq0 hq1
  have habs_lp : |Real.log (p / q) * p| ≤ 1 + 1 / q :=
    abs_le.2 ⟨by linarith [div_nonneg zero_le_one hq0], by linarith⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg hk0]
  calc (ξ_hat ξ).toReal * (|Real.log (p / q) * p| * k) ≤ (ξ_hat ξ).toReal * ((1 + 1 / q) * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul habs_lp hk1 hk0 (by linarith [div_nonneg zero_le_one hq0]))
          ENNReal.toReal_nonneg
    _ = (ξ_hat ξ).toReal * (1 + 1 / q) := by ring
/-- `metaStageCost` is always non-negative. -/
theorem metaStageCost_nonneg [Fintype X] [Fintype A] (M : POMDP X A Y) (t : ℕ) (K : PMF X → PMF A)
    (ξ_hat : PMF (PMF X)) : 0 ≤ metaStageCost M t K ξ_hat :=
  tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun x_t _ ↦ Finset.sum_nonneg fun a_t _ ↦
      mul_nonneg (mul_nonneg (M.stageCost_nonneg t x_t a_t) ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg)
/-- Uniform upper bound on `metaStageCost`: $\mathrm{metaStageCost}\,M\,t\,K\,\widehat{\xi}_t \le
\sum_{x_t, a_t} \gamma_t(x_t, a_t)$. -/
theorem metaStageCost_le_sum_stageCost [Fintype X] [Fintype A] (M : POMDP X A Y) (t : ℕ) (K : PMF X
    → PMF A) (ξ_hat : PMF (PMF X)) : metaStageCost M t K ξ_hat ≤ ∑ x_t : X, ∑ a_t : A, M.stageCost
    t x_t a_t := by
  let C := ∑ x_t : X, ∑ a_t : A, M.stageCost t x_t a_t
  have hbase : Summable fun ξ : PMF X ↦ (ξ_hat ξ).toReal :=
    ENNReal.summable_toReal (by simp [PMF.tsum_coe])
  have hterm : ∀ ξ : PMF X,
      (∑ x_t : X, ∑ a_t : A, M.stageCost t x_t a_t * (K ξ a_t).toReal * (ξ x_t).toReal) ≤ C :=
    fun ξ ↦ Finset.sum_le_sum fun x_t _ ↦ Finset.sum_le_sum fun a_t _ ↦ by
      have hk1 : (K ξ a_t).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((K ξ).coe_le_one a_t)
      have hξ1 : (ξ x_t).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ξ.coe_le_one x_t)
      have hprod : (K ξ a_t).toReal * (ξ x_t).toReal ≤ 1 := by
        nlinarith [ENNReal.toReal_nonneg (a := K ξ a_t), ENNReal.toReal_nonneg (a := ξ x_t)]
      calc M.stageCost t x_t a_t * (K ξ a_t).toReal * (ξ x_t).toReal
          = M.stageCost t x_t a_t * ((K ξ a_t).toReal * (ξ x_t).toReal) := by ring
        _ ≤ M.stageCost t x_t a_t * 1 :=
            mul_le_mul_of_nonneg_left hprod (M.stageCost_nonneg t x_t a_t)
        _ = M.stageCost t x_t a_t := mul_one _
  calc metaStageCost M t K ξ_hat ≤ ∑' ξ : PMF X, (ξ_hat ξ).toReal * C :=
        Summable.tsum_le_tsum (fun ξ ↦ mul_le_mul_of_nonneg_left (hterm ξ) ENNReal.toReal_nonneg)
          (Summable.of_nonneg_of_le (fun ξ ↦ mul_nonneg ENNReal.toReal_nonneg
              (Finset.sum_nonneg fun x_t _ ↦ Finset.sum_nonneg fun a_t _ ↦
                mul_nonneg (mul_nonneg (M.stageCost_nonneg t x_t a_t) ENNReal.toReal_nonneg)
                  ENNReal.toReal_nonneg))
            (fun ξ ↦ mul_le_mul_of_nonneg_left (hterm ξ) ENNReal.toReal_nonneg)
            (hbase.mul_right C))
          (hbase.mul_right C)
    _ = C := by
        rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _),
          ξ_hat.tsum_coe, ENNReal.toReal_one, one_mul]
/-- Uniform upper bound on `metaStageInfo`: $\mathrm{metaStageInfo}\,M\,t\,K\,\widehat{\xi}_t \le
|Y|$. -/
theorem metaStageInfo_le_card_obs [Fintype A] [Fintype Y] (M : POMDP X A Y) (t : ℕ) (K : PMF X →
    PMF A) (ξ_hat : PMF (PMF X)) : metaStageInfo M t K ξ_hat ≤ (Fintype.card Y : ℝ) := by
  have hbase : Summable fun ξ : PMF X ↦ (ξ_hat ξ).toReal :=
    ENNReal.summable_toReal (by simp [PMF.tsum_coe])
  have hupper_term : ∀ (ξ : PMF X) (y_t : Y) (a_t : A), (ξ_hat ξ).toReal *
        (Real.log ((beliefObsPMF M t a_t ξ y_t).toReal / (metaObsPMF M t K ξ_hat y_t).toReal) *
          (beliefObsPMF M t a_t ξ y_t).toReal * (K ξ a_t).toReal) ≤
      (ξ_hat ξ).toReal * ((K ξ a_t).toReal * (beliefObsPMF M t a_t ξ y_t).toReal) /
        (metaObsPMF M t K ξ_hat y_t).toReal := fun ξ y_t a_t ↦ by
    have hp0 : 0 ≤ (beliefObsPMF M t a_t ξ y_t).toReal := ENNReal.toReal_nonneg
    have hp1 : (beliefObsPMF M t a_t ξ y_t).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((beliefObsPMF M t a_t ξ).coe_le_one y_t)
    have hq0 : 0 ≤ (metaObsPMF M t K ξ_hat y_t).toReal := ENNReal.toReal_nonneg
    have h1 := real_log_div_mul_le hp0 hp1 hq0
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h1 (ENNReal.toReal_nonneg (a := K ξ a_t)))
      (ENNReal.toReal_nonneg (a := ξ_hat ξ))
    calc (ξ_hat ξ).toReal *
          (Real.log ((beliefObsPMF M t a_t ξ y_t).toReal / (metaObsPMF M t K ξ_hat y_t).toReal) *
            (beliefObsPMF M t a_t ξ y_t).toReal * (K ξ a_t).toReal)
        ≤ (ξ_hat ξ).toReal *
          ((beliefObsPMF M t a_t ξ y_t).toReal / (metaObsPMF M t K ξ_hat y_t).toReal *
            (K ξ a_t).toReal) := h2
      _ = (ξ_hat ξ).toReal * ((K ξ a_t).toReal * (beliefObsPMF M t a_t ξ y_t).toReal) /
            (metaObsPMF M t K ξ_hat y_t).toReal := by ring
  have hsum_y : ∀ (ξ : PMF X) (y_t : Y),
      (∑ a_t : A, (K ξ a_t).toReal * (beliefObsPMF M t a_t ξ y_t).toReal) ≤ 1 := fun ξ y_t ↦ by
    calc (∑ a_t : A, (K ξ a_t).toReal * (beliefObsPMF M t a_t ξ y_t).toReal)
        ≤ ∑ a_t : A, (K ξ a_t).toReal * 1 := Finset.sum_le_sum fun a_t _ ↦ by
          have h1 : (beliefObsPMF M t a_t ξ y_t).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top
              ((beliefObsPMF M t a_t ξ).coe_le_one y_t)
          exact mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
      _ = 1 := by simp
  have hsumm_rhs : ∀ y_t : Y, Summable fun ξ : PMF X ↦ (ξ_hat ξ).toReal *
        (∑ a_t : A, (K ξ a_t).toReal * (beliefObsPMF M t a_t ξ y_t).toReal) /
        (metaObsPMF M t K ξ_hat y_t).toReal := fun y_t ↦ by
    refine (Summable.of_nonneg_of_le (f := fun ξ : PMF X ↦ (ξ_hat ξ).toReal)
      (fun ξ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun a_t _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      (fun ξ ↦ by
        calc (ξ_hat ξ).toReal * ∑ a_t : A, (K ξ a_t).toReal * (beliefObsPMF M t a_t ξ y_t).toReal
            ≤ (ξ_hat ξ).toReal * 1 := mul_le_mul_of_nonneg_left (hsum_y ξ y_t) ENNReal.toReal_nonneg
          _ = (ξ_hat ξ).toReal := mul_one _)
      hbase).div_const _
  have hsumm_lhs : ∀ y_t : Y, Summable fun ξ : PMF X ↦ (ξ_hat ξ).toReal * ∑ a_t : A,
        Real.log ((beliefObsPMF M t a_t ξ y_t).toReal / (metaObsPMF M t K ξ_hat y_t).toReal) *
          (beliefObsPMF M t a_t ξ y_t).toReal * (K ξ a_t).toReal := fun y_t ↦ by
    simpa [Finset.mul_sum] using
      summable_sum fun a_t (_ : a_t ∈ Finset.univ) ↦ summable_metaStageInfo_term M t K ξ_hat y_t a_t
  calc metaStageInfo M t K ξ_hat = ∑ y_t : Y, ∑' ξ : PMF X, (ξ_hat ξ).toReal * ∑ a_t : A,
            Real.log ((beliefObsPMF M t a_t ξ y_t).toReal / (metaObsPMF M t K ξ_hat y_t).toReal) *
              (beliefObsPMF M t a_t ξ y_t).toReal * (K ξ a_t).toReal := by
        rw [metaStageInfo]
        have hdist : (fun ξ : PMF X ↦ (ξ_hat ξ).toReal * ∑ y_t : Y, ∑ a_t : A,
            Real.log ((beliefObsPMF M t a_t ξ y_t).toReal / (metaObsPMF M t K ξ_hat y_t).toReal) *
              (beliefObsPMF M t a_t ξ y_t).toReal * (K ξ a_t).toReal) =
          fun ξ : PMF X ↦ ∑ y_t : Y, (ξ_hat ξ).toReal * ∑ a_t : A,
            Real.log ((beliefObsPMF M t a_t ξ y_t).toReal / (metaObsPMF M t K ξ_hat y_t).toReal) *
              (beliefObsPMF M t a_t ξ y_t).toReal * (K ξ a_t).toReal :=
          funext fun ξ ↦ Finset.mul_sum _ _ _
        rw [hdist]; exact Summable.tsum_finsetSum fun y_t _ ↦ hsumm_lhs y_t
    _ ≤ ∑ y_t : Y, ∑' ξ : PMF X, (ξ_hat ξ).toReal *
            (∑ a_t : A, (K ξ a_t).toReal * (beliefObsPMF M t a_t ξ y_t).toReal) /
            (metaObsPMF M t K ξ_hat y_t).toReal :=
        Finset.sum_le_sum fun y_t _ ↦ Summable.tsum_le_tsum (fun ξ ↦ by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
            exact Finset.sum_le_sum fun a_t _ ↦ hupper_term ξ y_t a_t)
          (hsumm_lhs y_t) (hsumm_rhs y_t)
    _ ≤ ∑ _y_t : Y, (1 : ℝ) := Finset.sum_le_sum fun y_t _ ↦ by
        simp_rw [div_eq_mul_inv]; rw [tsum_mul_right]
        have hmeta : (∑' ξ : PMF X, (ξ_hat ξ).toReal *
              ∑ a_t : A, (K ξ a_t).toReal * (beliefObsPMF M t a_t ξ y_t).toReal) =
            (metaObsPMF M t K ξ_hat y_t).toReal := by
          rw [metaObsPMF_apply,
            ENNReal.tsum_toReal_eq (fun ξ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
              (ENNReal.sum_ne_top.2 fun a_t _ ↦
                ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)))]
          refine tsum_congr fun ξ ↦ ?_
          rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun a_t _ ↦
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
          exact congrArg ((ξ_hat ξ).toReal * ·)
            (Finset.sum_congr rfl fun a_t _ ↦ ENNReal.toReal_mul.symm)
        rw [hmeta]
        by_cases h0 : (metaObsPMF M t K ξ_hat y_t).toReal = 0
        · simp [h0]
        · rw [mul_inv_cancel₀ h0]
    _ = (Fintype.card Y : ℝ) := by simp
/-- Uniform upper bound on `metaStagePayoff`:
$\mathrm{metaStagePayoff}\,M\,\lambda\,t\,K\,\widehat{\xi}_t \le |Y| + |\lambda| \sum_{x_t, a_t}
\gamma_t(x_t, a_t)$. -/
theorem metaStagePayoff_le_bound [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (lam : ℝ) (t
    : ℕ) (K : PMF X → PMF A) (ξ_hat : PMF (PMF X)) : metaStagePayoff M lam t K ξ_hat ≤
      (Fintype.card Y : ℝ) + |lam| * ∑ x_t : X, ∑ a_t : A, M.stageCost t x_t a_t := by
  have hinfo := metaStageInfo_le_card_obs M t K ξ_hat
  have hcost0 := metaStageCost_nonneg M t K ξ_hat
  have hcost := metaStageCost_le_sum_stageCost M t K ξ_hat
  have hlam : -lam * metaStageCost M t K ξ_hat ≤ |lam| * metaStageCost M t K ξ_hat :=
    mul_le_mul_of_nonneg_right (neg_le_abs lam) hcost0
  have hlam2 : |lam| * metaStageCost M t K ξ_hat ≤
      |lam| * ∑ x_t : X, ∑ a_t : A, M.stageCost t x_t a_t :=
    mul_le_mul_of_nonneg_left hcost (abs_nonneg lam)
  rw [metaStagePayoff]; linarith
/-- When $\lambda \ge 0$, $\mathrm{metaStagePayoff}\,M\,\lambda\,t\,K\,\widehat{\xi}_t \le |Y|$. -/
theorem metaStagePayoff_le_card_obs [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) {lam : ℝ}
    (hlam : 0 ≤ lam) (t : ℕ) (K : PMF X → PMF A) (ξ_hat : PMF (PMF X)) : metaStagePayoff M lam t K
    ξ_hat ≤ (Fintype.card Y : ℝ) := by
  have hinfo := metaStageInfo_le_card_obs M t K ξ_hat
  have hcost0 := mul_nonneg hlam (metaStageCost_nonneg M t K ξ_hat)
  rw [metaStagePayoff]; linarith
/-- The product $\mathrm{metaObsLikelihood}\,M\,k\,\pi\,y_{\mathrm{bf}} \cdot
\widehat{\xi}_k^\pi[y_{\mathrm{bf}}](\xi)$ vanishes outside `ReachableBelief M k`. -/
theorem metaObsLikelihood_mul_metaBeliefState_eq_zero_of_not_mem_range [Fintype X] [Fintype A] (M :
    POMDP X A Y) (k : ℕ) (π : BeliefObsStrategy X A Y k) (y_bf : Fin k → Y) {ξ : PMF X} (hξ : ξ ∉
    Set.range (fun p : (Fin k → A) × (Fin k → Y) ↦ beliefState M k p.1 p.2)) : metaObsLikelihood M
    k π y_bf * metaBeliefState M k π y_bf ξ = 0 := by
  have h := trajPMF_map_beliefState_takePrefix_of_consistent
    (isConsistentBeliefObs_toRandStrategy M π) k le_rfl ξ y_bf
  rw [prefixBeliefObsStrategy_self] at h; rw [← h, PMF.map_apply, tsum_eq_zero_iff]; intro ω
  have hne : (ξ, y_bf) ≠ (beliefState M k (takePrefix k le_rfl ω.2.1) (takePrefix k le_rfl ω.2.2),
        takePrefix k le_rfl ω.2.2) := fun heq ↦
    hξ ⟨(takePrefix k le_rfl ω.2.1, takePrefix k le_rfl ω.2.2), (Prod.ext_iff.1 heq).1.symm⟩
  exact ite_eq_right hne
/-- Any series weighted by
$(\mathrm{metaObsLikelihood}\,M\,k\,\pi\,y_{\mathrm{bf}}).\mathrm{toReal} \cdot
(\widehat{\xi}_k^\pi[y_{\mathrm{bf}}](\xi)).\mathrm{toReal}$ reduces to a finite sum over
`ReachableBelief M k`. -/
theorem tsum_metaObsLikelihood_mul_metaBeliefState_eq_sum_reachableBelief [Fintype X] [Fintype A]
    [Fintype Y] (M : POMDP X A Y) (k : ℕ) (π : BeliefObsStrategy X A Y k) (y_bf : Fin k → Y) (f :
    PMF X → ℝ) : (∑' ξ : PMF X, (metaObsLikelihood M k π y_bf).toReal *
      (metaBeliefState M k π y_bf ξ).toReal * f ξ) =
    ∑ ξ_sub : ReachableBelief M k, (metaObsLikelihood M k π y_bf).toReal *
      (metaBeliefState M k π y_bf ξ_sub.1).toReal * f ξ_sub.1 := by
  have hsupp : Function.support (fun ξ : PMF X ↦ (metaObsLikelihood M k π y_bf).toReal *
      (metaBeliefState M k π y_bf ξ).toReal * f ξ) ⊆
      Set.range (fun p : (Fin k → A) × (Fin k → Y) ↦ beliefState M k p.1 p.2) := by
    intro ξ hξ; by_contra hnot
    have h0 := metaObsLikelihood_mul_metaBeliefState_eq_zero_of_not_mem_range M k π y_bf hnot
    have hreal : (metaObsLikelihood M k π y_bf).toReal *
        (metaBeliefState M k π y_bf ξ).toReal = 0 := by
      rw [← ENNReal.toReal_mul, h0, ENNReal.toReal_zero]
    exact hξ (by dsimp only; rw [hreal, zero_mul])
  rw [← tsum_subtype_eq_of_support_subset hsupp, tsum_fintype]
/-- **Step-$t$ directed information via `metaStageInfo`** for any consistent pair $(P, \Pi)$:
$I^P(A^t; Y_t \mid Y^{t-1}) = \sum_{y^{t-1}} \mathbf{P}^\Pi(Y^{t-1} = y^{t-1}) \cdot
\mathrm{metaStageInfo}\,M\,t.1\,(\pi_t(\cdot \mid \cdot,
y^{t-1}))\,(\widehat{\xi}_t^\pi[y^{t-1}])$. -/
theorem directedInfoStep_eq_sum_metaStageInfo_of_consistent [Fintype X] [Fintype A] [Fintype Y] {M
    : POMDP X A Y} {n : ℕ} {P : RandStrategy A Y n} {π : BeliefObsStrategy X A Y n} (hPπ :
    IsConsistentBeliefObs M n P π) (t : Fin n) : directedInfoStep M n P t = ∑ y_bf : Fin t.1 → Y,
        (metaObsLikelihood M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf).toReal *
          metaStageInfo M t.1 (fun ξ ↦ π t ξ y_bf)
            (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf) := by
  rw [directedInfoStep_eq_sum_log_ratio_of_consistent hPπ t, Fintype.sum_prod_type]
  have h1 : (∑ a_t : A, ∑ ξ_sub : ReachableBelief M t.1, ∑ y_t : Y, ∑ y_bf : Fin t.1 → Y,
      ((trajPMF M n P).map (fun ω ↦ (((ω.2.1 t,
          reachableBeliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2)),
          ω.2.2 t), histBefore t ω.2.2)) (((a_t, ξ_sub), y_t), y_bf)).toReal *
        Real.log ((beliefObsPMF M t.1 a_t ξ_sub.1 y_t).toReal /
          (metaObsPMF M t.1 (fun ξ ↦ π t ξ y_bf)
            (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf) y_t).toReal)) =
      ∑ y_bf : Fin t.1 → Y, ∑ ξ_sub : ReachableBelief M t.1,
        (metaObsLikelihood M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf).toReal *
          (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf ξ_sub.1).toReal *
          ∑ y_t : Y, ∑ a_t : A, Real.log ((beliefObsPMF M t.1 a_t ξ_sub.1 y_t).toReal /
              (metaObsPMF M t.1 (fun ξ ↦ π t ξ y_bf)
                (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf) y_t).toReal) *
              (beliefObsPMF M t.1 a_t ξ_sub.1 y_t).toReal * (π t ξ_sub.1 y_bf a_t).toReal := by
    have hprob : ∀ (a_t : A) (ξ_sub : ReachableBelief M t.1) (y_t : Y) (y_bf : Fin t.1 → Y),
        ((trajPMF M n P).map (fun ω ↦ (((ω.2.1 t,
            reachableBeliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2)),
            ω.2.2 t), histBefore t ω.2.2)) (((a_t, ξ_sub), y_t), y_bf)).toReal =
        (metaObsLikelihood M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf).toReal *
          (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf ξ_sub.1).toReal *
          (π t ξ_sub.1 y_bf a_t).toReal * (beliefObsPMF M t.1 a_t ξ_sub.1 y_t).toReal :=
      fun a_t ξ_sub y_t y_bf ↦ by
        have hp_eq : (trajPMF M n P).map (fun ω ↦ (((ω.2.1 t,
              reachableBeliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2)),
              ω.2.2 t), histBefore t ω.2.2)) (((a_t, ξ_sub), y_t), y_bf) =
          ∑ x_t : X, (trajPMF M n P).map (fun ω ↦ (ω.1 t, ω.2.1 t, ω.2.2 t,
              beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
              histBefore t ω.2.2)) (x_t, a_t, y_t, ξ_sub.1, y_bf) := by
          have hcomp : (trajPMF M n P).map (fun ω ↦ (ω.2.1 t, ω.2.2 t,
                beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
                histBefore t ω.2.2)) (a_t, y_t, ξ_sub.1, y_bf) =
            ∑ x_t : X, (trajPMF M n P).map (fun ω ↦ (ω.1 t, ω.2.1 t, ω.2.2 t,
                beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
                histBefore t ω.2.2)) (x_t, a_t, y_t, ξ_sub.1, y_bf) := by
            have hm : (trajPMF M n P).map (fun ω ↦ (ω.2.1 t, ω.2.2 t,
                  beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
                  histBefore t ω.2.2)) =
              ((trajPMF M n P).map (fun ω ↦ (ω.1 t, ω.2.1 t, ω.2.2 t,
                  beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
                  histBefore t ω.2.2))).map Prod.snd := by rw [PMF.map_comp]; rfl
            rw [hm, PMF.map_apply, tsum_prod', tsum_fintype]
            refine Finset.sum_congr rfl fun x_t _ ↦ ?_
            rw [tsum_eq_single (a_t, y_t, ξ_sub.1, y_bf)]
            · simp
            · intro q hq; exact ite_eq_right (Ne.symm hq)
          rw [← hcomp, PMF.map_apply, PMF.map_apply]; refine tsum_congr fun ω ↦ ?_
          have hpe : ((((a_t, ξ_sub), y_t), y_bf) =
              (((ω.2.1 t, reachableBeliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2)),
                ω.2.2 t), histBefore t ω.2.2)) =
            ((a_t, y_t, ξ_sub.1, y_bf) =
              (ω.2.1 t, ω.2.2 t, beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
                histBefore t ω.2.2)) :=
            propext (by simp only [Prod.mk.injEq, Subtype.ext_iff, coe_reachableBeliefState]; tauto)
          rw [hpe]
        simp_rw [hp_eq, trajPMF_map_step_meta_full_of_consistent hPπ]
        have hsum_x : (∑ x_t : X, metaObsLikelihood M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf *
              metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf ξ_sub.1 *
              π t ξ_sub.1 y_bf a_t * ξ_sub.1 x_t * M.obsKernel t.1 x_t a_t y_t) =
          metaObsLikelihood M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf *
            metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf ξ_sub.1 *
            π t ξ_sub.1 y_bf a_t * beliefObsPMF M t.1 a_t ξ_sub.1 y_t := by
          rw [beliefObsPMF_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun x_t _ ↦ by ring
        rw [hsum_x, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp_rw [hprob, Finset.mul_sum]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun ξ_sub _ ↦ ((Finset.sum_congr rfl fun a_t _ ↦
      Finset.sum_comm).trans Finset.sum_comm).trans
        (Finset.sum_congr rfl fun y_bf _ ↦ Finset.sum_comm)).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y_bf _ ↦ Finset.sum_congr rfl fun ξ_sub _ ↦
      Finset.sum_congr rfl fun y_t _ ↦ Finset.sum_congr rfl fun a_t _ ↦ by ring
  rw [h1]; refine Finset.sum_congr rfl fun y_bf _ ↦ ?_
  rw [metaStageInfo, ← tsum_mul_left]
  have htsum := (tsum_metaObsLikelihood_mul_metaBeliefState_eq_sum_reachableBelief M t.1
    (prefixBeliefObsStrategy t.2.le π) y_bf (fun ξ : PMF X ↦ ∑ y_t : Y, ∑ a_t : A,
      Real.log ((beliefObsPMF M t.1 a_t ξ y_t).toReal / (metaObsPMF M t.1 (fun ξ ↦ π t ξ y_bf)
          (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf) y_t).toReal) *
        (beliefObsPMF M t.1 a_t ξ y_t).toReal * (π t ξ y_bf a_t).toReal)).symm
  exact htsum.trans (tsum_congr fun ξ ↦ by ring)
/-- **Expected total cost via `metaStageCost`** for any consistent pair $(P, \Pi)$. -/
theorem expectedTotalCost_eq_sum_metaStageCost_of_consistent [Fintype X] [Fintype A] [Fintype Y] {M
    : POMDP X A Y} {n : ℕ} {P : RandStrategy A Y n} {π : BeliefObsStrategy X A Y n} (hPπ :
    IsConsistentBeliefObs M n P π) : expectedTotalCost M n P = ∑ t : Fin n, ∑ y_bf : Fin t.1 → Y,
        (metaObsLikelihood M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf).toReal *
          metaStageCost M t.1 (fun ξ ↦ π t ξ y_bf)
            (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf) := by
  rw [expectedTotalCost_eq_metaBeliefState_of_consistent hPπ]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun y_bf _ ↦ ?_
  have hobs : (trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf =
      metaObsLikelihood M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf :=
    trajPMF_map_takePrefix_obs_of_consistent hPπ t.1 t.2.le y_bf
  rw [hobs, metaStageCost, ← tsum_mul_left]; exact tsum_congr fun ξ ↦ by ring
/-- **Total Lagrangian Payoff Decomposition** for any belief-observation strategy $\Pi$: $I^\Pi(A^n
\to Y^n) - \lambda \mathbf{E}^\Pi\{c_n(X^n, A^n)\} = \sum_{t=1}^n \sum_{y^{t-1}}
\mathbf{P}^\Pi(Y^{t-1} = y^{t-1}) \cdot \mathrm{metaStagePayoff}\,M\,\lambda\,t\,(\pi_t(\cdot \mid
\cdot, y^{t-1}))\,(\widehat{\xi}_t^\pi[y^{t-1}])$. -/
theorem directedInfo_sub_cost_eq_sum_metaStagePayoff [Fintype X] [Fintype A] [Fintype Y] (M : POMDP
    X A Y) (n : ℕ) (lam : ℝ) (π : BeliefObsStrategy X A Y n) : directedInfo M n
    (BeliefObsStrategy.toRandStrategy M π) -
      lam * expectedTotalCost M n (BeliefObsStrategy.toRandStrategy M π) =
    ∑ t : Fin n, ∑ y_bf : Fin t.1 → Y,
      (metaObsLikelihood M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf).toReal *
        metaStagePayoff M lam t.1 (fun ξ ↦ π t ξ y_bf)
          (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf) := by
  have hcons := isConsistentBeliefObs_toRandStrategy M π
  rw [directedInfo_def, expectedTotalCost_eq_sum_metaStageCost_of_consistent hcons]
  simp_rw [directedInfoStep_eq_sum_metaStageInfo_of_consistent hcons, Finset.mul_sum,
    ← Finset.sum_sub_distrib, metaStagePayoff]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun y_bf _ ↦ by ring
end StagePayoff
/-! ## Section III, Step #4: Meta Value Process and Meta Dynamic Programming -/
section MetaDP
variable {X A Y : Type*}
/-- Fully separated horizon-$n$ control strategy $\Pi^{\mathrm{sep}} = \{\Pi_t^{\mathrm{sep}}(\cdot
\mid \xi_t, \widehat{\xi}_t)\}_{t=1}^n$. -/
abbrev SeparatedStrategy (X A : Type*) (n : ℕ) : Type _ :=
  ∀ _t : Fin n, PMF X → PMF (PMF X) → PMF A
/-- Restrict a horizon-$n$ separated strategy to its prefix of length $k \le n$. -/
def prefixSeparatedStrategy {k n : ℕ} (hk : k ≤ n) (π_sep : SeparatedStrategy X A n) :
    SeparatedStrategy X A k := fun t ξ ξ_hat ↦ π_sep ⟨t.1, t.2.trans_le hk⟩ ξ ξ_hat
/-- Restrict a horizon-$(n+1)$ separated strategy to the first $n$ steps. -/
def initSeparatedStrategy {n : ℕ} (π_sep : SeparatedStrategy X A (n + 1)) :
    SeparatedStrategy X A n := fun t ξ ξ_hat ↦ π_sep t.castSucc ξ ξ_hat
@[simp] lemma prefixSeparatedStrategy_self {n : ℕ} (π_sep : SeparatedStrategy X A n) :
    prefixSeparatedStrategy le_rfl π_sep = π_sep := rfl
@[simp] lemma prefixSeparatedStrategy_initSeparatedStrategy {k n : ℕ} (hk : k ≤ n) (π_sep :
    SeparatedStrategy X A (n + 1)) : prefixSeparatedStrategy hk (initSeparatedStrategy π_sep) =
      prefixSeparatedStrategy (Nat.le_succ_of_le hk) π_sep := rfl
/-- Recursive meta-belief state $\widehat{\xi}_t^{\Pi^{\mathrm{sep}}}[y^{t-1}]$ under a separated
strategy $\Pi^{\mathrm{sep}}$. -/
def separatedMetaBeliefState [Fintype X] [Fintype A] (M : POMDP X A Y) : ∀ (k : ℕ),
    SeparatedStrategy X A k → (Fin k → Y) → PMF (PMF X)
  | 0, _, _ => PMF.pure M.initLaw
  | k + 1, π_sep, y =>
      let prev := separatedMetaBeliefState M k (initSeparatedStrategy π_sep) (Fin.init y)
      metaBeliefUpdateOp M k (y (Fin.last k)) (fun ξ ↦ π_sep (Fin.last k) ξ prev) prev
@[simp] theorem separatedMetaBeliefState_zero [Fintype X] [Fintype A] (M : POMDP X A Y) (π_sep :
    SeparatedStrategy X A 0) (y : Fin 0 → Y) : separatedMetaBeliefState M 0 π_sep y = PMF.pure
    M.initLaw := rfl
@[simp] theorem separatedMetaBeliefState_succ [Fintype X] [Fintype A] (M : POMDP X A Y) (k : ℕ)
    (π_sep : SeparatedStrategy X A (k + 1)) (y : Fin (k + 1) → Y) : separatedMetaBeliefState M (k +
    1) π_sep y = metaBeliefUpdateOp M k (y (Fin.last k)) (fun ξ ↦ π_sep (Fin.last k) ξ
          (separatedMetaBeliefState M k (initSeparatedStrategy π_sep) (Fin.init y)))
        (separatedMetaBeliefState M k (initSeparatedStrategy π_sep) (Fin.init y)) := rfl
/-- Induced belief-observation strategy $\Pi_t(\cdot \mid \xi_t, y^{t-1}) =
\Pi_t^{\mathrm{sep}}(\cdot \mid \xi_t, \widehat{\xi}_t^{\Pi^{\mathrm{sep}}}[y^{t-1}])$. -/
def SeparatedStrategy.toBeliefObsStrategy [Fintype X] [Fintype A] (M : POMDP X A Y) {n : ℕ} (π_sep
    : SeparatedStrategy X A n) : BeliefObsStrategy X A Y n :=
  fun t ξ y_bf ↦ π_sep t ξ
    (separatedMetaBeliefState M t.1 (prefixSeparatedStrategy t.2.le π_sep) y_bf)
@[simp] lemma prefixBeliefObsStrategy_toBeliefObsStrategy [Fintype X] [Fintype A] (M : POMDP X A Y)
    {k n : ℕ} (hk : k ≤ n) (π_sep : SeparatedStrategy X A n) : prefixBeliefObsStrategy hk
    (SeparatedStrategy.toBeliefObsStrategy M π_sep) =
      SeparatedStrategy.toBeliefObsStrategy M (prefixSeparatedStrategy hk π_sep) := rfl
/-- The meta-belief trajectory of `SeparatedStrategy.toBeliefObsStrategy M π_sep` coincides with
`separatedMetaBeliefState M k π_sep`. -/
@[simp] theorem metaBeliefState_toBeliefObsStrategy [Fintype X] [Fintype A] (M : POMDP X A Y) {k :
    ℕ} (π_sep : SeparatedStrategy X A k) (y_bf : Fin k → Y) : metaBeliefState M k
    (SeparatedStrategy.toBeliefObsStrategy M π_sep) y_bf =
      separatedMetaBeliefState M k π_sep y_bf := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [metaBeliefState_succ, separatedMetaBeliefState_succ]
    have hinit : initBeliefObsStrategy (SeparatedStrategy.toBeliefObsStrategy M π_sep) =
        SeparatedStrategy.toBeliefObsStrategy M (initSeparatedStrategy π_sep) := rfl
    rw [hinit, ih (initSeparatedStrategy π_sep) (Fin.init y_bf)]; rfl
/-- Meta-belief evolution under a separated strategy $\Pi^{\mathrm{sep}}$ initialized at step $k_0$
with meta-belief $\widehat{\xi}_{k_0}$. -/
def separatedMetaBeliefFrom [Fintype X] [Fintype A] (M : POMDP X A Y) {n : ℕ} (π_sep :
    SeparatedStrategy X A n) (k₀ : ℕ) (ξ_hat₀ : PMF (PMF X)) : ∀ (j : ℕ), j ≤ n → (Fin j → Y) → PMF
    (PMF X)
  | 0, _, _ => ξ_hat₀
  | m + 1, hm, y =>
      if m + 1 ≤ k₀ then ξ_hat₀ else
        let prev := separatedMetaBeliefFrom M π_sep k₀ ξ_hat₀ m (Nat.le_of_succ_le hm) (Fin.init y)
        metaBeliefUpdateOp M m (y (Fin.last m)) (fun ξ ↦ π_sep ⟨m, hm⟩ ξ prev) prev
theorem separatedMetaBeliefFrom_of_le [Fintype X] [Fintype A] (M : POMDP X A Y) {n : ℕ} (π_sep :
    SeparatedStrategy X A n) (k₀ : ℕ) (ξ_hat₀ : PMF (PMF X)) {j : ℕ} (hj : j ≤ n) (hjk₀ : j ≤ k₀)
    (y : Fin j → Y) : separatedMetaBeliefFrom M π_sep k₀ ξ_hat₀ j hj y = ξ_hat₀ := by
  cases j with | zero => rfl | succ m => simp [separatedMetaBeliefFrom, hjk₀]
theorem separatedMetaBeliefFrom_succ_of_le [Fintype X] [Fintype A] (M : POMDP X A Y) {n : ℕ} (π_sep
    : SeparatedStrategy X A n) (k₀ : ℕ) (ξ_hat₀ : PMF (PMF X)) {m : ℕ} (hm : m + 1 ≤ n) (hk₀m : k₀
    ≤ m) (y : Fin (m + 1) → Y) : separatedMetaBeliefFrom M π_sep k₀ ξ_hat₀ (m + 1) hm y =
      metaBeliefUpdateOp M m (y (Fin.last m)) (fun ξ ↦ π_sep ⟨m, hm⟩ ξ
          (separatedMetaBeliefFrom M π_sep k₀ ξ_hat₀ m (Nat.le_of_succ_le hm) (Fin.init y)))
        (separatedMetaBeliefFrom M π_sep k₀ ξ_hat₀ m (Nat.le_of_succ_le hm) (Fin.init y)) := by
  have hnot : ¬ (m + 1 ≤ k₀) := by omega
  simp [separatedMetaBeliefFrom, hnot]
/-- Belief-observation strategy induced by a separated strategy $\Pi^{\mathrm{sep}}$ starting from
meta-belief $\widehat{\xi}_{k_0}$ at step $k_0$. -/
def SeparatedStrategy.toBeliefObsStrategyFrom [Fintype X] [Fintype A] (M : POMDP X A Y) {n : ℕ}
    (π_sep : SeparatedStrategy X A n) (k₀ : ℕ) (ξ_hat₀ : PMF (PMF X)) : BeliefObsStrategy X A Y n :=
  fun t ξ y_bf ↦ π_sep t ξ (separatedMetaBeliefFrom M π_sep k₀ ξ_hat₀ t.1 t.2.le y_bf)
/-- Tail Lagrangian payoff-to-go $J_{k,n}^{\Pi,\lambda}(y^{k-1}, \widehat{\xi}_k)$ from step $k \le
n$ (Definition 3.5, Eq. (III.23)). -/
noncomputable def tailPayoffFromMetaBelief [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n
    : ℕ) (lam : ℝ) (π : BeliefObsStrategy X A Y n) (k : ℕ) (_hk : k ≤ n) (y_bf : Fin k → Y) (ξ_hat
    : PMF (PMF X)) : ℝ :=
  if hk' : k < n then
    let K : PMF X → PMF A := fun ξ ↦ π ⟨k, hk'⟩ ξ y_bf
    metaStagePayoff M lam k K ξ_hat + ∑ y_k : Y, (metaObsPMF M k K ξ_hat y_k).toReal *
        tailPayoffFromMetaBelief M n lam π (k + 1) hk' (Fin.snoc y_bf y_k)
          (metaBeliefUpdateOp M k y_k K ξ_hat)
  else 0
termination_by n - k
@[simp] theorem tailPayoffFromMetaBelief_self [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y)
    (n : ℕ) (lam : ℝ) (π : BeliefObsStrategy X A Y n) (y_bf : Fin n → Y) (ξ_hat : PMF (PMF X)) :
    tailPayoffFromMetaBelief M n lam π n le_rfl y_bf ξ_hat = 0 := by
  rw [tailPayoffFromMetaBelief, dite_eq_right (Nat.lt_irrefl n)]
theorem tailPayoffFromMetaBelief_of_lt [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n :
    ℕ) (lam : ℝ) (π : BeliefObsStrategy X A Y n) {k : ℕ} (hk : k < n) (y_bf : Fin k → Y) (ξ_hat :
    PMF (PMF X)) : tailPayoffFromMetaBelief M n lam π k (le_of_lt hk) y_bf ξ_hat =
      metaStagePayoff M lam k (fun ξ ↦ π ⟨k, hk⟩ ξ y_bf) ξ_hat +
        ∑ y_k : Y, (metaObsPMF M k (fun ξ ↦ π ⟨k, hk⟩ ξ y_bf) ξ_hat y_k).toReal *
          tailPayoffFromMetaBelief M n lam π (k + 1) hk (Fin.snoc y_bf y_k)
            (metaBeliefUpdateOp M k y_k (fun ξ ↦ π ⟨k, hk⟩ ξ y_bf) ξ_hat) := by
  rw [tailPayoffFromMetaBelief, dite_eq_left hk]
/-- Tail Lagrangian payoff-to-go $J_{k,n}^{\Pi,\lambda}(y^{k-1})$ of Definition 3.5 (Eq. (III.23))
evaluated at the strategy-induced meta-belief $\widehat{\xi}_k^\pi[y^{k-1}]$. -/
noncomputable def tailLagrangianPayoff [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n :
    ℕ) (lam : ℝ) (π : BeliefObsStrategy X A Y n) (k : ℕ) (hk : k ≤ n) (y_bf : Fin k → Y) : ℝ :=
  tailPayoffFromMetaBelief M n lam π k hk y_bf
    (metaBeliefState M k (prefixBeliefObsStrategy hk π) y_bf)
/-- Definitional unfolding of `tailLagrangianPayoff`. -/
lemma tailLagrangianPayoff_def [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ) (lam :
    ℝ) (π : BeliefObsStrategy X A Y n) (k : ℕ) (hk : k ≤ n) (y_bf : Fin k → Y) :
    tailLagrangianPayoff M n lam π k hk y_bf = tailPayoffFromMetaBelief M n lam π k hk y_bf
        (metaBeliefState M k (prefixBeliefObsStrategy hk π) y_bf) := rfl
@[simp] theorem tailLagrangianPayoff_self [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n
    : ℕ) (lam : ℝ) (π : BeliefObsStrategy X A Y n) (y_bf : Fin n → Y) : tailLagrangianPayoff M n
    lam π n le_rfl y_bf = 0 := by simp [tailLagrangianPayoff]
/-- **One-step conditional expectation recursion for `tailLagrangianPayoff`**. -/
theorem tailLagrangianPayoff_of_lt [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ)
    (lam : ℝ) (π : BeliefObsStrategy X A Y n) {k : ℕ} (hk : k < n) (y_bf : Fin k → Y) :
    tailLagrangianPayoff M n lam π k (le_of_lt hk) y_bf =
      metaStagePayoff M lam k (fun ξ ↦ π ⟨k, hk⟩ ξ y_bf)
        (metaBeliefState M k (prefixBeliefObsStrategy (le_of_lt hk) π) y_bf) +
      ∑ y_k : Y, (metaObsPMF M k (fun ξ ↦ π ⟨k, hk⟩ ξ y_bf)
          (metaBeliefState M k (prefixBeliefObsStrategy (le_of_lt hk) π) y_bf) y_k).toReal *
        tailLagrangianPayoff M n lam π (k + 1) hk (Fin.snoc y_bf y_k) := by
  rw [tailLagrangianPayoff, tailPayoffFromMetaBelief_of_lt]; refine congrArg (fun z : ℝ ↦ _ + z)
    (Finset.sum_congr rfl fun y_k _ ↦ congrArg (fun z : ℝ ↦ _ * z) ?_)
  rw [tailLagrangianPayoff]
  have hmb : metaBeliefState M (k + 1) (prefixBeliefObsStrategy hk π) (Fin.snoc y_bf y_k) =
      metaBeliefUpdateOp M k y_k (fun ξ ↦ π ⟨k, hk⟩ ξ y_bf)
        (metaBeliefState M k (prefixBeliefObsStrategy (le_of_lt hk) π) y_bf) := by
    rw [metaBeliefState_succ, Fin.snoc_last, Fin.init_snoc]; rfl
  rw [hmb]
/-- **Unrolled expectation identity for `tailLagrangianPayoff`**. -/
theorem sum_metaObsLikelihood_mul_tailLagrangianPayoff [Fintype X] [Fintype A] [Fintype Y] (M :
    POMDP X A Y) (n : ℕ) (lam : ℝ) (π : BeliefObsStrategy X A Y n) : ∀ (k : ℕ) (hk : k ≤ n),
      (∑ y_bf : Fin k → Y, (metaObsLikelihood M k (prefixBeliefObsStrategy hk π) y_bf).toReal *
          tailLagrangianPayoff M n lam π k hk y_bf) =
      ∑ j : Fin n with k ≤ j.1, ∑ y_bf : Fin j.1 → Y,
        (metaObsLikelihood M j.1 (prefixBeliefObsStrategy j.2.le π) y_bf).toReal *
          metaStagePayoff M lam j.1 (fun ξ ↦ π j ξ y_bf)
            (metaBeliefState M j.1 (prefixBeliefObsStrategy j.2.le π) y_bf) := by
  intro k hk; induction hdiff : n - k generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst hkn
    have hempty : ({j : Fin k | k ≤ j.1} : Finset (Fin k)) = ∅ := by
      ext j; simp [Nat.not_le_of_lt j.2]
    simp [hempty]
  | succ d ih =>
    have hk' : k < n := by omega
    simp_rw [tailLagrangianPayoff_of_lt M n lam π hk', mul_add, Finset.sum_add_distrib]
    have hstep : (∑ y_bf : Fin k → Y,
        (metaObsLikelihood M k (prefixBeliefObsStrategy (le_of_lt hk') π) y_bf).toReal *
          ∑ y_k : Y, (metaObsPMF M k (fun ξ ↦ π ⟨k, hk'⟩ ξ y_bf)
              (metaBeliefState M k (prefixBeliefObsStrategy (le_of_lt hk') π) y_bf) y_k).toReal *
            tailLagrangianPayoff M n lam π (k + 1) hk' (Fin.snoc y_bf y_k)) =
        ∑ y' : Fin (k + 1) → Y,
          (metaObsLikelihood M (k + 1) (prefixBeliefObsStrategy hk' π) y').toReal *
            tailLagrangianPayoff M n lam π (k + 1) hk' y' := by
      simp_rw [Finset.mul_sum, ← mul_assoc]; let e : ((Fin k → Y) × Y) ≃ (Fin (k + 1) → Y) :=
        { toFun := fun p ↦ Fin.snoc p.1 p.2, invFun := fun y ↦ (Fin.init y, y (Fin.last k)),
          left_inv := fun ⟨y_bf, y_k⟩ ↦ by ext <;> simp,
          right_inv := fun y ↦ Fin.snoc_init_self y }
      refine (Finset.sum_congr rfl fun y_bf _ ↦ Finset.sum_congr rfl fun y_k _ ↦ ?_).trans
        ((Fintype.sum_prod_type fun i : (Fin k → Y) × Y ↦
          (metaObsLikelihood M (k + 1) (prefixBeliefObsStrategy hk' π) (e i)).toReal *
            tailLagrangianPayoff M n lam π (k + 1) hk' (e i)).symm.trans
          (Equiv.sum_comp e fun y' ↦
            (metaObsLikelihood M (k + 1) (prefixBeliefObsStrategy hk' π) y').toReal *
              tailLagrangianPayoff M n lam π (k + 1) hk' y'))
      dsimp [e]; rw [← ENNReal.toReal_mul, Fin.snoc_last, Fin.init_snoc]; rfl
    rw [hstep, ih (k + 1) hk' (by omega)]
    have hfilter : ({j : Fin n | k ≤ j.1} : Finset (Fin n)) =
        insert ⟨k, hk'⟩ ({j : Fin n | k + 1 ≤ j.1} : Finset (Fin n)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : (⟨k, hk'⟩ : Fin n) ∉ ({j : Fin n | k + 1 ≤ j.1} : Finset (Fin n)) := by simp
    rw [hfilter, Finset.sum_insert hnot]
/-- At the initial stage $k = 0$, $J_{0,n}^{\Pi,\lambda} = I^\Pi(A^n \to Y^n) - \lambda
\mathbf{E}^\Pi\{c_n(X^n, A^n)\}$. -/
theorem tailLagrangianPayoff_zero_eq_directedInfo_sub_cost [Fintype X] [Fintype A] [Fintype Y] (M :
    POMDP X A Y) (n : ℕ) (lam : ℝ) (π : BeliefObsStrategy X A Y n) : tailLagrangianPayoff M n lam π
    0 (Nat.zero_le n) Fin.elim0 = directedInfo M n (BeliefObsStrategy.toRandStrategy M π) -
        lam * expectedTotalCost M n (BeliefObsStrategy.toRandStrategy M π) := by
  have hsum := sum_metaObsLikelihood_mul_tailLagrangianPayoff M n lam π 0 (Nat.zero_le n)
  have hunique : (∑ y_bf : Fin 0 → Y,
      (metaObsLikelihood M 0 (prefixBeliefObsStrategy (Nat.zero_le n) π) y_bf).toReal *
        tailLagrangianPayoff M n lam π 0 (Nat.zero_le n) y_bf) =
      tailLagrangianPayoff M n lam π 0 (Nat.zero_le n) Fin.elim0 := by
    rw [Fintype.sum_subsingleton _ Fin.elim0, metaObsLikelihood_zero, ENNReal.toReal_one, one_mul]
  have hfilter : ({j : Fin n | 0 ≤ j.1} : Finset (Fin n)) = Finset.univ := by ext j; simp
  rw [← hunique, hsum, hfilter, directedInfo_sub_cost_eq_sum_metaStagePayoff]
/-- Tail Lagrangian payoff-to-go under a fully separated strategy $\Pi^{\mathrm{sep}}$ starting
from meta-belief $\widehat{\xi}_k$ at step $k \le n$. -/
def tailPayoffSeparated [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ) (lam : ℝ)
    (π_sep : SeparatedStrategy X A n) (k : ℕ) (_hk : k ≤ n) (ξ_hat : PMF (PMF X)) : ℝ :=
  if hk' : k < n then
    let K : PMF X → PMF A := fun ξ ↦ π_sep ⟨k, hk'⟩ ξ ξ_hat
    metaStagePayoff M lam k K ξ_hat + ∑ y_k : Y, (metaObsPMF M k K ξ_hat y_k).toReal *
        tailPayoffSeparated M n lam π_sep (k + 1) hk' (metaBeliefUpdateOp M k y_k K ξ_hat)
  else 0
termination_by n - k
@[simp] theorem tailPayoffSeparated_self [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n :
    ℕ) (lam : ℝ) (π_sep : SeparatedStrategy X A n) (ξ_hat : PMF (PMF X)) : tailPayoffSeparated M n
    lam π_sep n le_rfl ξ_hat = 0 := by
  rw [tailPayoffSeparated, dite_eq_right (Nat.lt_irrefl n)]
theorem tailPayoffSeparated_of_lt [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ)
    (lam : ℝ) (π_sep : SeparatedStrategy X A n) {k : ℕ} (hk : k < n) (ξ_hat : PMF (PMF X)) :
    tailPayoffSeparated M n lam π_sep k (le_of_lt hk) ξ_hat =
      metaStagePayoff M lam k (fun ξ ↦ π_sep ⟨k, hk⟩ ξ ξ_hat) ξ_hat +
        ∑ y_k : Y, (metaObsPMF M k (fun ξ ↦ π_sep ⟨k, hk⟩ ξ ξ_hat) ξ_hat y_k).toReal *
          tailPayoffSeparated M n lam π_sep (k + 1) hk
            (metaBeliefUpdateOp M k y_k (fun ξ ↦ π_sep ⟨k, hk⟩ ξ ξ_hat) ξ_hat) := by
  rw [tailPayoffSeparated, dite_eq_left hk]
/-- For any separated strategy $\Pi^{\mathrm{sep}}$, the induced belief-observation strategy
`SeparatedStrategy.toBeliefObsStrategyFrom M π_sep k₀ ξ_hat₀` has the exact same tail payoff from
$(k_0, y_{\mathrm{bf}}, \widehat{\xi}_{k_0})$ as `tailPayoffSeparated M n lam π_sep k₀ hk₀ ξ_hat₀`.
-/
theorem tailPayoffFromMetaBelief_toBeliefObsStrategyFrom [Fintype X] [Fintype A] [Fintype Y] (M :
    POMDP X A Y) (n : ℕ) (lam : ℝ) (π_sep : SeparatedStrategy X A n) (k₀ : ℕ) (ξ_hat₀ : PMF (PMF
    X)) : ∀ (m : ℕ) (hm : m ≤ n) (_hkm : k₀ ≤ m) (y_bf : Fin m → Y),
      tailPayoffFromMetaBelief M n lam
        (SeparatedStrategy.toBeliefObsStrategyFrom M π_sep k₀ ξ_hat₀) m hm y_bf
        (separatedMetaBeliefFrom M π_sep k₀ ξ_hat₀ m hm y_bf) =
      tailPayoffSeparated M n lam π_sep m hm
        (separatedMetaBeliefFrom M π_sep k₀ ξ_hat₀ m hm y_bf) := by
  intro m hm hkm y_bf; induction hdiff : n - m generalizing m with
  | zero => have hmn : m = n := by omega
            subst hmn; simp
  | succ d ih =>
    have hm' : m < n := by omega
    rw [tailPayoffFromMetaBelief_of_lt M n lam _ hm', tailPayoffSeparated_of_lt M n lam _ hm']
    have hK :
        (fun ξ ↦ SeparatedStrategy.toBeliefObsStrategyFrom M π_sep k₀ ξ_hat₀ ⟨m, hm'⟩ ξ y_bf) =
        fun ξ ↦ π_sep ⟨m, hm'⟩ ξ
          (separatedMetaBeliefFrom M π_sep k₀ ξ_hat₀ m (le_of_lt hm') y_bf) := rfl
    rw [hK]; refine congrArg (fun z : ℝ ↦ _ + z)
      (Finset.sum_congr rfl fun y_m _ ↦ congrArg (fun z : ℝ ↦ _ * z) ?_)
    have hnext : metaBeliefUpdateOp M m y_m (fun ξ ↦ π_sep ⟨m, hm'⟩ ξ
            (separatedMetaBeliefFrom M π_sep k₀ ξ_hat₀ m (le_of_lt hm') y_bf))
          (separatedMetaBeliefFrom M π_sep k₀ ξ_hat₀ m (le_of_lt hm') y_bf) =
        separatedMetaBeliefFrom M π_sep k₀ ξ_hat₀ (m + 1) hm' (Fin.snoc y_bf y_m) := by
      rw [separatedMetaBeliefFrom_succ_of_le M π_sep k₀ ξ_hat₀ hm' hkm, Fin.snoc_last,
        Fin.init_snoc]
    rw [hnext, ih (m + 1) hm' (Nat.le_succ_of_le hkm) (Fin.snoc y_bf y_m) (by omega)]
/-- Immediate corollary at $m = k_0$. -/
theorem tailPayoffFromMetaBelief_toBeliefObsStrategyFrom_self [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (lam : ℝ) (π_sep : SeparatedStrategy X A n) (k₀ : ℕ) (hk₀ : k₀ ≤ n)
    (y_bf : Fin k₀ → Y) (ξ_hat₀ : PMF (PMF X)) : tailPayoffFromMetaBelief M n lam
      (SeparatedStrategy.toBeliefObsStrategyFrom M π_sep k₀ ξ_hat₀) k₀ hk₀ y_bf ξ_hat₀ =
    tailPayoffSeparated M n lam π_sep k₀ hk₀ ξ_hat₀ := by
  have h := tailPayoffFromMetaBelief_toBeliefObsStrategyFrom M n lam π_sep k₀ ξ_hat₀ k₀ hk₀
    le_rfl y_bf
  rwa [separatedMetaBeliefFrom_of_le M π_sep k₀ ξ_hat₀ hk₀ le_rfl y_bf] at h
/-- For `SeparatedStrategy.toBeliefObsStrategy M π_sep`, `tailLagrangianPayoff` equals
`tailPayoffSeparated` evaluated at `separatedMetaBeliefState`. -/
theorem tailLagrangianPayoff_toBeliefObsStrategy [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A
    Y) (n : ℕ) (lam : ℝ) (π_sep : SeparatedStrategy X A n) (k : ℕ) (hk : k ≤ n) (y_bf : Fin k → Y)
    : tailLagrangianPayoff M n lam (SeparatedStrategy.toBeliefObsStrategy M π_sep) k hk y_bf =
      tailPayoffSeparated M n lam π_sep k hk
        (separatedMetaBeliefState M k (prefixSeparatedStrategy hk π_sep) y_bf) := by
  induction hdiff : n - k generalizing k with
  | zero => have hkn : k = n := by omega
            subst hkn; simp
  | succ d ih =>
    have hk' : k < n := by omega
    rw [tailLagrangianPayoff_of_lt M n lam _ hk', tailPayoffSeparated_of_lt M n lam _ hk',
      prefixBeliefObsStrategy_toBeliefObsStrategy, metaBeliefState_toBeliefObsStrategy]
    have hK : (fun ξ ↦ SeparatedStrategy.toBeliefObsStrategy M π_sep ⟨k, hk'⟩ ξ y_bf) =
        fun ξ ↦ π_sep ⟨k, hk'⟩ ξ
          (separatedMetaBeliefState M k (prefixSeparatedStrategy (le_of_lt hk') π_sep) y_bf) := rfl
    rw [hK]; refine congrArg (fun z : ℝ ↦ _ + z)
      (Finset.sum_congr rfl fun y_k _ ↦ congrArg (fun z : ℝ ↦ _ * z) ?_)
    rw [ih (k + 1) hk' (Fin.snoc y_bf y_k) (by omega), separatedMetaBeliefState_succ,
      Fin.snoc_last, Fin.init_snoc]; rfl
/-- **Meta Value Process** $\mathcal{V}_t^\lambda(y^{t-1}, \widehat{\xi}_t)$ (repaired Definition
3.5 Eq. (III.22) `\label{opt-ctg-g}` & Theorem 3.6(1) Eq. (III.25) `\label{v-pbp}`). -/
noncomputable def metaValueProcess [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ)
    (lam : ℝ) (k : ℕ) (hk : k ≤ n) (y_bf : Fin k → Y) (ξ_hat : PMF (PMF X)) : ℝ :=
  sSup (Set.range fun π : BeliefObsStrategy X A Y n ↦
    tailPayoffFromMetaBelief M n lam π k hk y_bf ξ_hat)
/-- Supremum of the tail Lagrangian payoff-to-go over all fully separated strategies
$\Pi^{\mathrm{sep}} \in \mathrm{SeparatedStrategy}\,X\,A\,n$. -/
noncomputable def separatedMetaValueSup [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n :
    ℕ) (lam : ℝ) (k : ℕ) (hk : k ≤ n) (ξ_hat : PMF (PMF X)) : ℝ :=
  sSup (Set.range fun π_sep : SeparatedStrategy X A n ↦
    tailPayoffSeparated M n lam π_sep k hk ξ_hat)
/-- **Separated Meta DP Value Function** $V_t^\lambda(\widehat{\xi}_t)$ defined recursively by the
Meta DP Bellman equation (Theorem 3.6(2.1) & Theorem 3.7(1), Eqs. (III.30)–(III.31)). -/
noncomputable def separatedMetaValueFn [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n :
    ℕ) (lam : ℝ) (k : ℕ) (_hk : k ≤ n) (ξ_hat : PMF (PMF X)) : ℝ :=
  if hk' : k < n then sSup (Set.range fun K : PMF X → PMF A ↦
      metaStagePayoff M lam k K ξ_hat + ∑ y_k : Y, (metaObsPMF M k K ξ_hat y_k).toReal *
          separatedMetaValueFn M n lam (k + 1) hk' (metaBeliefUpdateOp M k y_k K ξ_hat))
  else 0
termination_by n - k
@[simp] theorem separatedMetaValueFn_self [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n
    : ℕ) (lam : ℝ) (ξ_hat : PMF (PMF X)) : separatedMetaValueFn M n lam n le_rfl ξ_hat = 0 := by
  rw [separatedMetaValueFn, dite_eq_right (Nat.lt_irrefl n)]
/-- **Separated Meta DP Bellman Equation** for $V_k^\lambda(\widehat{\xi}_k)$ at step $k < n$
(Theorem 3.7(1), Eq. (III.31)). -/
theorem separatedMetaValueFn_of_lt [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ)
    (lam : ℝ) {k : ℕ} (hk : k < n) (ξ_hat : PMF (PMF X)) : separatedMetaValueFn M n lam k (le_of_lt
    hk) ξ_hat = sSup (Set.range fun K : PMF X → PMF A ↦
        metaStagePayoff M lam k K ξ_hat + ∑ y_k : Y, (metaObsPMF M k K ξ_hat y_k).toReal *
            separatedMetaValueFn M n lam (k + 1) hk (metaBeliefUpdateOp M k y_k K ξ_hat)) := by
  rw [separatedMetaValueFn, dite_eq_left hk]
/-- **Terminal active stage ($t = n$) Meta DP equation** for `separatedMetaValueFn` (Theorem 3.7(1),
Eq. (III.30)). -/
theorem separatedMetaValueFn_last [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ)
    (lam : ℝ) (ξ_hat : PMF (PMF X)) : separatedMetaValueFn M (n + 1) lam n (Nat.le_succ n) ξ_hat =
      sSup (Set.range fun K : PMF X → PMF A ↦ metaStagePayoff M lam n K ξ_hat) := by
  rw [separatedMetaValueFn_of_lt M (n + 1) lam (Nat.lt_succ_self n)]; simp
private noncomputable def stagePayoffUpperBound [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (lam : ℝ) (k : ℕ) : ℝ :=
  (Fintype.card Y : ℝ) + |lam| * ∑ x_t : X, ∑ a_t : A, M.stageCost k x_t a_t
private noncomputable def tailUpperBound [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico k n, stagePayoffUpperBound M lam j
private lemma separatedMetaValueFn_le_tailUpperBound [Fintype X] [Fintype A] [Nonempty A] [Fintype
    Y] (M : POMDP X A Y) (n : ℕ) (lam : ℝ) : ∀ (k : ℕ) (hk : k ≤ n) (ξ_hat : PMF (PMF X)),
      separatedMetaValueFn M n lam k hk ξ_hat ≤ tailUpperBound M n lam k := by
  intro k hk ξ_hat; induction hdiff : n - k generalizing k ξ_hat with
  | zero => have hkn : k = n := by omega
            subst hkn; simp [tailUpperBound]
  | succ d ih =>
    have hk' : k < n := by omega
    have hsum_ico : tailUpperBound M n lam k =
        stagePayoffUpperBound M lam k + tailUpperBound M n lam (k + 1) := by
      dsimp [tailUpperBound]; rw [← Finset.sum_eq_sum_Ico_succ_bot hk']
    rw [separatedMetaValueFn_of_lt M n lam hk', hsum_ico]
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨K, rfl⟩
    refine add_le_add (metaStagePayoff_le_bound M lam k K ξ_hat) ?_
    calc (∑ y_k : Y, (metaObsPMF M k K ξ_hat y_k).toReal *
          separatedMetaValueFn M n lam (k + 1) hk' (metaBeliefUpdateOp M k y_k K ξ_hat))
        ≤ ∑ y_k : Y, (metaObsPMF M k K ξ_hat y_k).toReal * tailUpperBound M n lam (k + 1) :=
          Finset.sum_le_sum fun y_k _ ↦ mul_le_mul_of_nonneg_left
            (ih (k + 1) hk' _ (by omega)) ENNReal.toReal_nonneg
      _ = tailUpperBound M n lam (k + 1) := by rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]
private lemma bddAbove_separatedMetaValueFn_step [Fintype X] [Fintype A] [Nonempty A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (lam : ℝ) {k : ℕ} (hk : k < n) (ξ_hat : PMF (PMF X)) : BddAbove
    (Set.range fun K : PMF X → PMF A ↦ metaStagePayoff M lam k K ξ_hat +
        ∑ y_k : Y, (metaObsPMF M k K ξ_hat y_k).toReal *
          separatedMetaValueFn M n lam (k + 1) hk (metaBeliefUpdateOp M k y_k K ξ_hat)) := by
  refine ⟨stagePayoffUpperBound M lam k + tailUpperBound M n lam (k + 1), ?_⟩
  rintro _ ⟨K, rfl⟩; refine add_le_add (metaStagePayoff_le_bound M lam k K ξ_hat) ?_
  calc (∑ y_k : Y, (metaObsPMF M k K ξ_hat y_k).toReal *
        separatedMetaValueFn M n lam (k + 1) hk (metaBeliefUpdateOp M k y_k K ξ_hat))
      ≤ ∑ y_k : Y, (metaObsPMF M k K ξ_hat y_k).toReal * tailUpperBound M n lam (k + 1) :=
        Finset.sum_le_sum fun y_k _ ↦ mul_le_mul_of_nonneg_left
          (separatedMetaValueFn_le_tailUpperBound M n lam (k + 1) hk _) ENNReal.toReal_nonneg
    _ = tailUpperBound M n lam (k + 1) := by rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]
/-- **Verification Upper Bound**: $J_{k,n}^{\Pi,\lambda}(y^{k-1}, \widehat{\xi}_k) \le
V_k^\lambda(\widehat{\xi}_k)$ for every belief-observation strategy $\Pi$. -/
theorem tailPayoffFromMetaBelief_le_separatedMetaValueFn [Fintype X] [Fintype A] [Nonempty A]
    [Fintype Y] (M : POMDP X A Y) (n : ℕ) (lam : ℝ) (π : BeliefObsStrategy X A Y n) : ∀ (k : ℕ) (hk
    : k ≤ n) (y_bf : Fin k → Y) (ξ_hat : PMF (PMF X)),
      tailPayoffFromMetaBelief M n lam π k hk y_bf ξ_hat ≤
        separatedMetaValueFn M n lam k hk ξ_hat := by
  intro k hk y_bf ξ_hat; induction hdiff : n - k generalizing k ξ_hat with
  | zero => have hkn : k = n := by omega
            subst hkn; simp
  | succ d ih =>
    have hk' : k < n := by omega
    rw [tailPayoffFromMetaBelief_of_lt M n lam π hk', separatedMetaValueFn_of_lt M n lam hk']
    let K : PMF X → PMF A := fun ξ ↦ π ⟨k, hk'⟩ ξ y_bf
    exact (add_le_add le_rfl (Finset.sum_le_sum fun y_k _ ↦ mul_le_mul_of_nonneg_left
      (ih (k + 1) hk' (Fin.snoc y_bf y_k) _ (by omega)) ENNReal.toReal_nonneg)).trans
      (le_csSup (bddAbove_separatedMetaValueFn_step M n lam hk' ξ_hat) ⟨K, rfl⟩)
/-- Corollary for `tailLagrangianPayoff`: $J_{k,n}^{\Pi,\lambda}(y^{k-1}) \le
V_k^\lambda(\widehat{\xi}_k^\Pi[y^{k-1}])$. -/
theorem tailLagrangianPayoff_le_separatedMetaValueFn [Fintype X] [Fintype A] [Nonempty A] [Fintype
    Y] (M : POMDP X A Y) (n : ℕ) (lam : ℝ) (π : BeliefObsStrategy X A Y n) (k : ℕ) (hk : k ≤ n)
    (y_bf : Fin k → Y) : tailLagrangianPayoff M n lam π k hk y_bf ≤
      separatedMetaValueFn M n lam k hk
        (metaBeliefState M k (prefixBeliefObsStrategy hk π) y_bf) :=
  tailPayoffFromMetaBelief_le_separatedMetaValueFn M n lam π k hk y_bf _
/-- Corollary for `tailPayoffSeparated`: for every separated strategy $\Pi^{\mathrm{sep}}$,
$\mathrm{tailPayoffSeparated}\,M\,n\,\lambda\,\Pi^{\mathrm{sep}}\,k\,hk\,\widehat{\xi}_k \le
V_k^\lambda(\widehat{\xi}_k)$. -/
theorem tailPayoffSeparated_le_separatedMetaValueFn [Fintype X] [Fintype A] [Nonempty A] [Fintype
    Y] (M : POMDP X A Y) (n : ℕ) (lam : ℝ) (π_sep : SeparatedStrategy X A n) : ∀ (k : ℕ) (hk : k ≤
    n) (ξ_hat : PMF (PMF X)), tailPayoffSeparated M n lam π_sep k hk ξ_hat ≤
        separatedMetaValueFn M n lam k hk ξ_hat := by
  intro k hk ξ_hat; induction hdiff : n - k generalizing k ξ_hat with
  | zero => have hkn : k = n := by omega
            subst hkn; simp
  | succ d ih =>
    have hk' : k < n := by omega
    rw [tailPayoffSeparated_of_lt M n lam π_sep hk', separatedMetaValueFn_of_lt M n lam hk']
    let K : PMF X → PMF A := fun ξ ↦ π_sep ⟨k, hk'⟩ ξ ξ_hat
    exact (add_le_add le_rfl (Finset.sum_le_sum fun y_k _ ↦ mul_le_mul_of_nonneg_left
      (ih (k + 1) hk' _ (by omega)) ENNReal.toReal_nonneg)).trans
      (le_csSup (bddAbove_separatedMetaValueFn_step M n lam hk' ξ_hat) ⟨K, rfl⟩)
private lemma bddAbove_metaValueProcess [Fintype X] [Fintype A] [Nonempty A] [Fintype Y] (M : POMDP
    X A Y) (n : ℕ) (lam : ℝ) (k : ℕ) (hk : k ≤ n) (y_bf : Fin k → Y) (ξ_hat : PMF (PMF X)) :
    BddAbove (Set.range fun π : BeliefObsStrategy X A Y n ↦
      tailPayoffFromMetaBelief M n lam π k hk y_bf ξ_hat) :=
  ⟨separatedMetaValueFn M n lam k hk ξ_hat, by
    rintro _ ⟨π, rfl⟩; exact tailPayoffFromMetaBelief_le_separatedMetaValueFn M n lam π k hk y_bf _⟩
private lemma bddAbove_separatedMetaValueSup [Fintype X] [Fintype A] [Nonempty A] [Fintype Y] (M :
    POMDP X A Y) (n : ℕ) (lam : ℝ) (k : ℕ) (hk : k ≤ n) (ξ_hat : PMF (PMF X)) : BddAbove (Set.range
    fun π_sep : SeparatedStrategy X A n ↦ tailPayoffSeparated M n lam π_sep k hk ξ_hat) :=
  ⟨separatedMetaValueFn M n lam k hk ξ_hat, by
    rintro _ ⟨π_sep, rfl⟩; exact tailPayoffSeparated_le_separatedMetaValueFn M n lam π_sep k hk _⟩
/-- `separatedMetaValueSup` is bounded above by `metaValueProcess`. -/
theorem separatedMetaValueSup_le_metaValueProcess [Fintype X] [Fintype A] [Nonempty A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (lam : ℝ) (k : ℕ) (hk : k ≤ n) (y_bf : Fin k → Y) (ξ_hat : PMF (PMF
    X)) : separatedMetaValueSup M n lam k hk ξ_hat ≤ metaValueProcess M n lam k hk y_bf ξ_hat := by
  have : Nonempty (SeparatedStrategy X A n) := ⟨fun _ _ _ ↦ PMF.uniformFintype A⟩
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨π_sep, rfl⟩; dsimp only
  rw [← tailPayoffFromMetaBelief_toBeliefObsStrategyFrom_self M n lam π_sep k hk y_bf ξ_hat]
  exact le_csSup (bddAbove_metaValueProcess M n lam k hk y_bf ξ_hat)
    ⟨SeparatedStrategy.toBeliefObsStrategyFrom M π_sep k ξ_hat, rfl⟩
/-- `metaValueProcess` is bounded above by `separatedMetaValueFn`. -/
theorem metaValueProcess_le_separatedMetaValueFn [Fintype X] [Fintype A] [Nonempty A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (lam : ℝ) (k : ℕ) (hk : k ≤ n) (y_bf : Fin k → Y) (ξ_hat : PMF (PMF
    X)) : metaValueProcess M n lam k hk y_bf ξ_hat ≤ separatedMetaValueFn M n lam k hk ξ_hat := by
  have : Nonempty (BeliefObsStrategy X A Y n) := ⟨fun _ _ _ ↦ PMF.uniformFintype A⟩
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨π, rfl⟩
  exact tailPayoffFromMetaBelief_le_separatedMetaValueFn M n lam π k hk y_bf ξ_hat
/-- For every $\delta > 0$, there exists a separated strategy $\Pi^{\mathrm{sep}} \in
\mathrm{SeparatedStrategy}\,X\,A\,n$ that is $((n - k)\delta)$-optimal for `separatedMetaValueFn`
simultaneously at all stages $k \le n$ and meta-beliefs $\widehat{\xi}_k$. -/
theorem exists_separatedStrategy_near_optimal [Fintype X] [Fintype A] [Nonempty A] [Fintype Y] (M :
    POMDP X A Y) (n : ℕ) (lam : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ π_sep : SeparatedStrategy X A n, ∀ (k :
    ℕ) (hk : k ≤ n) (ξ_hat : PMF (PMF X)),
      separatedMetaValueFn M n lam k hk ξ_hat - ((n - k : ℕ) : ℝ) * δ ≤
        tailPayoffSeparated M n lam π_sep k hk ξ_hat := by
  have hex : ∀ (t : Fin n) (ξ_hat : PMF (PMF X)), ∃ K : PMF X → PMF A,
      separatedMetaValueFn M n lam t.1 t.2.le ξ_hat - δ < metaStagePayoff M lam t.1 K ξ_hat +
          ∑ y_t : Y, (metaObsPMF M t.1 K ξ_hat y_t).toReal *
            separatedMetaValueFn M n lam (t.1 + 1) t.2
              (metaBeliefUpdateOp M t.1 y_t K ξ_hat) := fun t ξ_hat ↦ by
    have hlt : separatedMetaValueFn M n lam t.1 t.2.le ξ_hat - δ <
        separatedMetaValueFn M n lam t.1 t.2.le ξ_hat := by linarith
    rw [separatedMetaValueFn_of_lt M n lam t.2] at hlt
    obtain ⟨_, ⟨K, rfl⟩, hK⟩ := (lt_csSup_iff (bddAbove_separatedMetaValueFn_step M n lam t.2 ξ_hat)
      (Set.range_nonempty _)).1 hlt
    dsimp only at hK; rw [← separatedMetaValueFn_of_lt M n lam t.2] at hK; exact ⟨K, hK⟩
  choose K_opt hK_opt using hex
  let π_sep : SeparatedStrategy X A n := fun t ξ ξ_hat ↦ K_opt t ξ_hat ξ
  refine ⟨π_sep, fun k hk ξ_hat ↦ ?_⟩; induction hdiff : n - k generalizing k ξ_hat with
  | zero => have hkn : k = n := by omega
            subst hkn; simp
  | succ d ih =>
    have hk' : k < n := by omega
    let t : Fin n := ⟨k, hk'⟩; rw [tailPayoffSeparated_of_lt M n lam π_sep hk']
    have hK_eq : (fun ξ ↦ π_sep t ξ ξ_hat) = K_opt t ξ_hat := rfl
    have hstep := le_of_lt (hK_opt t ξ_hat)
    have hcont : (∑ y_k : Y, (metaObsPMF M k (K_opt t ξ_hat) ξ_hat y_k).toReal *
          (separatedMetaValueFn M n lam (k + 1) hk'
            (metaBeliefUpdateOp M k y_k (K_opt t ξ_hat) ξ_hat) - (d : ℝ) * δ)) ≤
        ∑ y_k : Y, (metaObsPMF M k (K_opt t ξ_hat) ξ_hat y_k).toReal *
          tailPayoffSeparated M n lam π_sep (k + 1) hk'
            (metaBeliefUpdateOp M k y_k (K_opt t ξ_hat) ξ_hat) :=
      Finset.sum_le_sum fun y_k _ ↦ mul_le_mul_of_nonneg_left
        (ih (k + 1) hk' (metaBeliefUpdateOp M k y_k (K_opt t ξ_hat) ξ_hat) (by omega))
        ENNReal.toReal_nonneg
    have hsum_sub : (∑ y_k : Y, (metaObsPMF M k (K_opt t ξ_hat) ξ_hat y_k).toReal *
          (separatedMetaValueFn M n lam (k + 1) hk'
            (metaBeliefUpdateOp M k y_k (K_opt t ξ_hat) ξ_hat) - (d : ℝ) * δ)) =
        (∑ y_k : Y, (metaObsPMF M k (K_opt t ξ_hat) ξ_hat y_k).toReal *
          separatedMetaValueFn M n lam (k + 1) hk'
            (metaBeliefUpdateOp M k y_k (K_opt t ξ_hat) ξ_hat)) - (d : ℝ) * δ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pmf_sum_toReal, one_mul]
    rw [hsum_sub] at hcont; dsimp [t] at hK_eq hstep; rw [hK_eq, Nat.cast_succ]; linarith
/-- `separatedMetaValueFn` is bounded above by `separatedMetaValueSup`. -/
theorem separatedMetaValueFn_le_separatedMetaValueSup [Fintype X] [Fintype A] [Nonempty A] [Fintype
    Y] (M : POMDP X A Y) (n : ℕ) (lam : ℝ) (k : ℕ) (hk : k ≤ n) (ξ_hat : PMF (PMF X)) :
    separatedMetaValueFn M n lam k hk ξ_hat ≤ separatedMetaValueSup M n lam k hk ξ_hat := by
  by_contra hlt; replace hlt := not_le.1 hlt
  let ε := separatedMetaValueFn M n lam k hk ξ_hat - separatedMetaValueSup M n lam k hk ξ_hat
  have hε : 0 < ε := by dsimp [ε]; linarith
  let δ := ε / ((n - k : ℕ) + 1 : ℝ)
  have hdenom : 0 < ((n - k : ℕ) + 1 : ℝ) := by positivity
  obtain ⟨π_sep, hπ_sep⟩ := exists_separatedStrategy_near_optimal M n lam (div_pos hε hdenom)
  have h1 := hπ_sep k hk ξ_hat
  have h2 : tailPayoffSeparated M n lam π_sep k hk ξ_hat ≤
      separatedMetaValueSup M n lam k hk ξ_hat :=
    le_csSup (bddAbove_separatedMetaValueSup M n lam k hk ξ_hat) ⟨π_sep, rfl⟩
  have h3 : ((n - k : ℕ) : ℝ) * δ < ε := by
    dsimp [δ]; rw [← mul_div_assoc, div_lt_iff₀ hdenom]; linarith
  dsimp [ε] at h3; linarith
/-- **Separation of the Meta Value Process (Theorem 3.6(2.2) & Theorem 3.7(1))**:
$\mathcal{V}_k^\lambda(y^{k-1}, \widehat{\xi}_k) = V_k^\lambda(\widehat{\xi}_k)$. -/
theorem metaValueProcess_eq_separatedMetaValueFn [Fintype X] [Fintype A] [Nonempty A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (lam : ℝ) (k : ℕ) (hk : k ≤ n) (y_bf : Fin k → Y) (ξ_hat : PMF (PMF
    X)) : metaValueProcess M n lam k hk y_bf ξ_hat = separatedMetaValueFn M n lam k hk ξ_hat :=
  le_antisymm (metaValueProcess_le_separatedMetaValueFn M n lam k hk y_bf ξ_hat)
    ((separatedMetaValueFn_le_separatedMetaValueSup M n lam k hk ξ_hat).trans
      (separatedMetaValueSup_le_metaValueProcess M n lam k hk y_bf ξ_hat))
/-- **Equivalence of Full and Separated Meta Value Processes (Theorem 3.6(2.2) & Theorem 3.7(1))**:
optimizing over all belief-observation strategies $\Pi$ yields the exact same optimal value as
optimizing over fully separated strategies $\Pi^{\mathrm{sep}}$. -/
theorem separatedMetaValueSup_eq_separatedMetaValueFn [Fintype X] [Fintype A] [Nonempty A] [Fintype
    Y] (M : POMDP X A Y) (n : ℕ) (lam : ℝ) (k : ℕ) (hk : k ≤ n) (ξ_hat : PMF (PMF X)) :
    separatedMetaValueSup M n lam k hk ξ_hat = separatedMetaValueFn M n lam k hk ξ_hat :=
  le_antisymm (by
      have : Nonempty (SeparatedStrategy X A n) := ⟨fun _ _ _ ↦ PMF.uniformFintype A⟩
      refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨π_sep, rfl⟩
      exact tailPayoffSeparated_le_separatedMetaValueFn M n lam π_sep k hk ξ_hat)
    (separatedMetaValueFn_le_separatedMetaValueSup M n lam k hk ξ_hat)
/-- **Meta DP Bellman Equation at the Final Active Stage $t = n$ (Theorem 3.6(1) & (2.1), Eqs.
(III.24)/(III.26), `\label{v-pbp-a}`/`\label{dp_1_nnn_1}`)**. -/
theorem metaValueProcess_last [Fintype X] [Fintype A] [Nonempty A] [Fintype Y] (M : POMDP X A Y) (n
    : ℕ) (lam : ℝ) (y_bf : Fin n → Y) (ξ_hat : PMF (PMF X)) : metaValueProcess M (n + 1) lam n
    (Nat.le_succ n) y_bf ξ_hat =
      sSup (Set.range fun K : PMF X → PMF A ↦ metaStagePayoff M lam n K ξ_hat) := by
  rw [metaValueProcess_eq_separatedMetaValueFn, separatedMetaValueFn_last]
/-- **Meta DP Bellman Equation at Stage $k < n$ (Theorem 3.6(2.1), Eq. (III.27))**. -/
theorem metaValueProcess_step [Fintype X] [Fintype A] [Nonempty A] [Fintype Y] (M : POMDP X A Y) (n
    : ℕ) (lam : ℝ) {k : ℕ} (hk : k < n) (y_bf : Fin k → Y) (ξ_hat : PMF (PMF X)) : metaValueProcess
    M n lam k (le_of_lt hk) y_bf ξ_hat = sSup (Set.range fun K : PMF X → PMF A ↦
        metaStagePayoff M lam k K ξ_hat + ∑ y_k : Y, (metaObsPMF M k K ξ_hat y_k).toReal *
            metaValueProcess M n lam (k + 1) hk (Fin.snoc y_bf y_k)
              (metaBeliefUpdateOp M k y_k K ξ_hat)) := by
  simp_rw [metaValueProcess_eq_separatedMetaValueFn]
  exact separatedMetaValueFn_of_lt M n lam hk ξ_hat
/-- Predicate stating that a candidate value process $\mathcal{W}_k(y^{k-1}, \widehat{\xi}_k)$
satisfies the Meta DP Bellman equations of Theorem 3.6(2.1) (Eqs. (III.26)–(III.27)). -/
def IsMetaDPSolution [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ) (lam : ℝ) (W : ∀
    (k : ℕ), k ≤ n → (Fin k → Y) → PMF (PMF X) → ℝ) : Prop :=
  (∀ (y_bf : Fin n → Y) (ξ_hat : PMF (PMF X)), W n le_rfl y_bf ξ_hat = 0) ∧
  ∀ (k : ℕ) (hk : k < n) (y_bf : Fin k → Y) (ξ_hat : PMF (PMF X)), W k (le_of_lt hk) y_bf ξ_hat =
      sSup (Set.range fun K : PMF X → PMF A ↦ metaStagePayoff M lam k K ξ_hat +
          ∑ y_k : Y, (metaObsPMF M k K ξ_hat y_k).toReal *
            W (k + 1) hk (Fin.snoc y_bf y_k) (metaBeliefUpdateOp M k y_k K ξ_hat))
/-- Predicate stating that a candidate separated value function $V_k(\widehat{\xi}_k)$ satisfies
the separated Meta DP Bellman equations of Theorem 3.7(1) (Eqs. (III.30)–(III.31)). -/
def IsSeparatedMetaDPSolution [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ) (lam :
    ℝ) (V : ∀ (k : ℕ), k ≤ n → PMF (PMF X) → ℝ) : Prop :=
  (∀ ξ_hat : PMF (PMF X), V n le_rfl ξ_hat = 0) ∧
  ∀ (k : ℕ) (hk : k < n) (ξ_hat : PMF (PMF X)), V k (le_of_lt hk) ξ_hat =
      sSup (Set.range fun K : PMF X → PMF A ↦ metaStagePayoff M lam k K ξ_hat +
          ∑ y_k : Y, (metaObsPMF M k K ξ_hat y_k).toReal *
            V (k + 1) hk (metaBeliefUpdateOp M k y_k K ξ_hat))
/-- `metaValueProcess` is a solution to the Meta DP Bellman equations (`IsMetaDPSolution`). -/
theorem isMetaDPSolution_metaValueProcess [Fintype X] [Fintype A] [Nonempty A] [Fintype Y] (M :
    POMDP X A Y) (n : ℕ) (lam : ℝ) : IsMetaDPSolution M n lam (metaValueProcess M n lam) := by
  refine ⟨fun y_bf ξ_hat ↦ ?_, fun k hk y_bf ξ_hat ↦ metaValueProcess_step M n lam hk y_bf ξ_hat⟩
  rw [metaValueProcess_eq_separatedMetaValueFn, separatedMetaValueFn_self]
/-- `separatedMetaValueFn` is a solution to the separated Meta DP Bellman equations
(`IsSeparatedMetaDPSolution`). -/
theorem isSeparatedMetaDPSolution_separatedMetaValueFn [Fintype X] [Fintype A] [Fintype Y] (M :
    POMDP X A Y) (n : ℕ) (lam : ℝ) : IsSeparatedMetaDPSolution M n lam (separatedMetaValueFn M n
    lam) :=
  ⟨separatedMetaValueFn_self M n lam, fun _ hk ξ_hat ↦ separatedMetaValueFn_of_lt M n lam hk ξ_hat⟩
/-- **Uniqueness & Verification Theorem for Meta DP (Theorem 3.6(3.1), repaired Eq. (III.28))**. -/
theorem verification_metaDP_bound [Fintype X] [Fintype A] [Nonempty A] [Fintype Y] {M : POMDP X A
    Y} {n : ℕ} {lam : ℝ} {W : ∀ (k : ℕ), k ≤ n → (Fin k → Y) → PMF (PMF X) → ℝ} (hW :
    IsMetaDPSolution M n lam W) (k : ℕ) (hk : k ≤ n) (y_bf : Fin k → Y) (ξ_hat : PMF (PMF X)) : W k
    hk y_bf ξ_hat = separatedMetaValueFn M n lam k hk ξ_hat ∧ ∀ π : BeliefObsStrategy X A Y n,
      tailPayoffFromMetaBelief M n lam π k hk y_bf ξ_hat ≤ W k hk y_bf ξ_hat := by
  have heq : ∀ (m : ℕ) (hm : m ≤ n) (y_m : Fin m → Y) (ξ_m : PMF (PMF X)),
      W m hm y_m ξ_m = separatedMetaValueFn M n lam m hm ξ_m := by
    intro m hm y_m ξ_m; induction hdiff : n - m generalizing m ξ_m with
    | zero => have hmn : m = n := by omega
              subst hmn; rw [hW.1, separatedMetaValueFn_self]
    | succ d ih =>
      have hm' : m < n := by omega
      rw [hW.2 m hm' y_m ξ_m, separatedMetaValueFn_of_lt M n lam hm']
      exact congrArg (fun f : (PMF X → PMF A) → ℝ ↦ sSup (Set.range f)) (funext fun K ↦
        congrArg (metaStagePayoff M lam m K ξ_m + ·) (Finset.sum_congr rfl fun y_k _ ↦
          congrArg ((metaObsPMF M m K ξ_m y_k).toReal * ·)
            (ih (m + 1) hm' (Fin.snoc y_m y_k) _ (by omega))))
  refine ⟨heq k hk y_bf ξ_hat, fun π ↦ ?_⟩; rw [heq k hk y_bf ξ_hat]
  exact tailPayoffFromMetaBelief_le_separatedMetaValueFn M n lam π k hk y_bf ξ_hat
/-- **Sufficient Condition for Optimality in Meta DP (Theorem 3.6(3.2))**. -/
theorem verification_metaDP_optimal [Fintype X] [Fintype A] [Nonempty A] [Fintype Y] {M : POMDP X A
    Y} {n : ℕ} {lam : ℝ} {W : ∀ (k : ℕ), k ≤ n → (Fin k → Y) → PMF (PMF X) → ℝ} (hW :
    IsMetaDPSolution M n lam W) (π_opt : BeliefObsStrategy X A Y n) (h_attain : ∀ (k : ℕ) (hk : k <
    n) (y_bf : Fin k → Y) (ξ_hat : PMF (PMF X)), W k (le_of_lt hk) y_bf ξ_hat =
        metaStagePayoff M lam k (fun ξ ↦ π_opt ⟨k, hk⟩ ξ y_bf) ξ_hat +
          ∑ y_k : Y, (metaObsPMF M k (fun ξ ↦ π_opt ⟨k, hk⟩ ξ y_bf) ξ_hat y_k).toReal *
            W (k + 1) hk (Fin.snoc y_bf y_k)
              (metaBeliefUpdateOp M k y_k (fun ξ ↦ π_opt ⟨k, hk⟩ ξ y_bf) ξ_hat)) :
    ∀ (k : ℕ) (hk : k ≤ n) (y_bf : Fin k → Y) (ξ_hat : PMF (PMF X)),
      tailPayoffFromMetaBelief M n lam π_opt k hk y_bf ξ_hat = W k hk y_bf ξ_hat ∧
      tailPayoffFromMetaBelief M n lam π_opt k hk y_bf ξ_hat =
        metaValueProcess M n lam k hk y_bf ξ_hat ∧
      ∀ π : BeliefObsStrategy X A Y n, tailPayoffFromMetaBelief M n lam π k hk y_bf ξ_hat ≤
          tailPayoffFromMetaBelief M n lam π_opt k hk y_bf ξ_hat := by
  intro k hk y_bf ξ_hat
  have heq : tailPayoffFromMetaBelief M n lam π_opt k hk y_bf ξ_hat = W k hk y_bf ξ_hat := by
    induction hdiff : n - k generalizing k ξ_hat with
    | zero => have hkn : k = n := by omega
              subst hkn; rw [tailPayoffFromMetaBelief_self, hW.1]
    | succ d ih =>
      have hk' : k < n := by omega
      rw [tailPayoffFromMetaBelief_of_lt M n lam π_opt hk', h_attain k hk' y_bf ξ_hat]
      exact congrArg (fun z : ℝ ↦ _ + z) (Finset.sum_congr rfl fun y_k _ ↦
        congrArg (fun z : ℝ ↦ _ * z) (ih (k + 1) hk' (Fin.snoc y_bf y_k) _ (by omega)))
  have hver := verification_metaDP_bound hW k hk y_bf ξ_hat
  refine ⟨heq, ?_, fun π ↦ heq.symm ▸ hver.2 π⟩
  rw [heq, hver.1, metaValueProcess_eq_separatedMetaValueFn]
/-- **Verification Theorem for Separated Meta DP (Theorem 3.7(2.1), repaired Eq. (III.32))**. -/
theorem verification_separatedMetaDP_bound [Fintype X] [Fintype A] [Nonempty A] [Fintype Y] {M :
    POMDP X A Y} {n : ℕ} {lam : ℝ} {V : ∀ (k : ℕ), k ≤ n → PMF (PMF X) → ℝ} (hV :
    IsSeparatedMetaDPSolution M n lam V) (k : ℕ) (hk : k ≤ n) (y_bf : Fin k → Y) (ξ_hat : PMF (PMF
    X)) : V k hk ξ_hat = separatedMetaValueFn M n lam k hk ξ_hat ∧ (∀ π : BeliefObsStrategy X A Y
    n, tailPayoffFromMetaBelief M n lam π k hk y_bf ξ_hat ≤ V k hk ξ_hat) ∧
    (∀ π_sep : SeparatedStrategy X A n,
      tailPayoffSeparated M n lam π_sep k hk ξ_hat ≤ V k hk ξ_hat) := by
  have heq : ∀ (m : ℕ) (hm : m ≤ n) (ξ_m : PMF (PMF X)),
      V m hm ξ_m = separatedMetaValueFn M n lam m hm ξ_m := by
    intro m hm ξ_m; induction hdiff : n - m generalizing m ξ_m with
    | zero => have hmn : m = n := by omega
              subst hmn; rw [hV.1, separatedMetaValueFn_self]
    | succ d ih =>
      have hm' : m < n := by omega
      rw [hV.2 m hm' ξ_m, separatedMetaValueFn_of_lt M n lam hm']
      exact congrArg (fun f : (PMF X → PMF A) → ℝ ↦ sSup (Set.range f)) (funext fun K ↦
        congrArg (metaStagePayoff M lam m K ξ_m + ·) (Finset.sum_congr rfl fun y_k _ ↦
          congrArg ((metaObsPMF M m K ξ_m y_k).toReal * ·) (ih (m + 1) hm' _ (by omega))))
  refine ⟨heq k hk ξ_hat, fun π ↦ ?_, fun π_sep ↦ ?_⟩ <;> rw [heq k hk ξ_hat]
  · exact tailPayoffFromMetaBelief_le_separatedMetaValueFn M n lam π k hk y_bf ξ_hat
  · exact tailPayoffSeparated_le_separatedMetaValueFn M n lam π_sep k hk ξ_hat
/-- **Sufficient Condition for Optimality in Separated Meta DP (Theorem 3.7(2.2))**. -/
theorem verification_separatedMetaDP_optimal [Fintype X] [Fintype A] [Nonempty A] [Fintype Y] {M :
    POMDP X A Y} {n : ℕ} {lam : ℝ} {V : ∀ (k : ℕ), k ≤ n → PMF (PMF X) → ℝ} (hV :
    IsSeparatedMetaDPSolution M n lam V) (π_sep_opt : SeparatedStrategy X A n) (h_attain : ∀ (k :
    ℕ) (hk : k < n) (ξ_hat : PMF (PMF X)), V k (le_of_lt hk) ξ_hat =
        metaStagePayoff M lam k (fun ξ ↦ π_sep_opt ⟨k, hk⟩ ξ ξ_hat) ξ_hat +
          ∑ y_k : Y, (metaObsPMF M k (fun ξ ↦ π_sep_opt ⟨k, hk⟩ ξ ξ_hat) ξ_hat y_k).toReal *
            V (k + 1) hk (metaBeliefUpdateOp M k y_k (fun ξ ↦ π_sep_opt ⟨k, hk⟩ ξ ξ_hat) ξ_hat)) :
    ∀ (k : ℕ) (hk : k ≤ n) (y_bf : Fin k → Y),
      let ξ_hat := separatedMetaBeliefState M k (prefixSeparatedStrategy hk π_sep_opt) y_bf
      tailLagrangianPayoff M n lam (SeparatedStrategy.toBeliefObsStrategy M π_sep_opt) k hk y_bf =
        V k hk ξ_hat ∧
      tailLagrangianPayoff M n lam (SeparatedStrategy.toBeliefObsStrategy M π_sep_opt) k hk y_bf =
        metaValueProcess M n lam k hk y_bf ξ_hat ∧
      ∀ π : BeliefObsStrategy X A Y n, tailPayoffFromMetaBelief M n lam π k hk y_bf ξ_hat ≤
          tailLagrangianPayoff M n lam
            (SeparatedStrategy.toBeliefObsStrategy M π_sep_opt) k hk y_bf := by
  have heq : ∀ (m : ℕ) (hm : m ≤ n) (ξ_m : PMF (PMF X)),
      tailPayoffSeparated M n lam π_sep_opt m hm ξ_m = V m hm ξ_m := by
    intro m hm ξ_m; induction hdiff : n - m generalizing m ξ_m with
    | zero => have hmn : m = n := by omega
              subst hmn; rw [tailPayoffSeparated_self, hV.1]
    | succ d ih =>
      have hm' : m < n := by omega
      rw [tailPayoffSeparated_of_lt M n lam π_sep_opt hm', h_attain m hm' ξ_m]
      exact congrArg (fun z : ℝ ↦ _ + z) (Finset.sum_congr rfl fun y_k _ ↦
        congrArg (fun z : ℝ ↦ _ * z) (ih (m + 1) hm' _ (by omega)))
  intro k hk y_bf; dsimp only
  set ξ_hat := separatedMetaBeliefState M k (prefixSeparatedStrategy hk π_sep_opt) y_bf
  have hlag : tailLagrangianPayoff M n lam
      (SeparatedStrategy.toBeliefObsStrategy M π_sep_opt) k hk y_bf = V k hk ξ_hat := by
    rw [tailLagrangianPayoff_toBeliefObsStrategy, heq]
  have hver := verification_separatedMetaDP_bound hV k hk y_bf ξ_hat
  refine ⟨hlag, ?_, fun π ↦ hlag.symm ▸ hver.2.1 π⟩
  rw [hlag, hver.1, metaValueProcess_eq_separatedMetaValueFn]
/-- **Initial Separated Meta Value Function Equals POMDP Lagrangian Supremum (Theorem 3.7(1))**. -/
theorem separatedMetaValueFn_zero_eq_sSup_lagrangian [Fintype X] [Fintype A] [Nonempty A] [Fintype
    Y] (M : POMDP X A Y) (n : ℕ) (lam : ℝ) : separatedMetaValueFn M n lam 0 (Nat.zero_le n)
    (PMF.pure M.initLaw) = sSup (Set.range fun P : RandStrategy A Y n ↦
        directedInfo M n P - lam * expectedTotalCost M n P) := by
  rw [← metaValueProcess_eq_separatedMetaValueFn M n lam 0 (Nat.zero_le n) Fin.elim0,
    metaValueProcess]
  refine congrArg sSup (Set.ext fun v ↦ ⟨?_, ?_⟩)
  · rintro ⟨π, rfl⟩
    exact ⟨BeliefObsStrategy.toRandStrategy M π,
      (tailLagrangianPayoff_zero_eq_directedInfo_sub_cost M n lam π).symm⟩
  · rintro ⟨P, rfl⟩
    refine ⟨RandStrategy.toBeliefObsStrategy M P, ?_⟩
    change tailLagrangianPayoff M n lam (RandStrategy.toBeliefObsStrategy M P) 0
      (Nat.zero_le n) Fin.elim0 = _
    rw [tailLagrangianPayoff_zero_eq_directedInfo_sub_cost,
      directedInfo_toRandStrategy_toBeliefObsStrategy,
      expectedTotalCost_toRandStrategy_toBeliefObsStrategy]
end MetaDP
/-! ## Section 3: Cost-Rate Function and Reduction to Classical POMDP Optimal Control (Remark 3.8)
-/
section CostRateAndOptimalControl
variable {X A Y : Type*}
/-- **Rate-constrained randomized strategy set** (Remark 3.8). -/
def rateConstrainedStrategies [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ) (C : ℝ) : Set
    (RandStrategy A Y n) := {P : RandStrategy A Y n | C * (n : ℝ) ≤ directedInfo M n P}
@[simp] theorem mem_rateConstrainedStrategies_iff [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ)
    (C : ℝ) (P : RandStrategy A Y n) : P ∈ rateConstrainedStrategies M n C ↔ C * (n : ℝ) ≤
    directedInfo M n P := Iff.rfl
/-- At zero rate $C = 0$, every randomized control strategy is rate-admissible. -/
@[simp] theorem rateConstrainedStrategies_zero [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ) :
    rateConstrainedStrategies M n 0 = Set.univ := by ext P; simp [directedInfo_nonneg]
/-- **Converse Cost-Rate Function** $\frac{1}{n}\kappa_n(C)$ (Remark 3.8). -/
noncomputable def costRateFinite [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ) (C :
    ℝ) : ℝ := (1 / (n : ℝ)) * sInf (expectedTotalCost M n '' rateConstrainedStrategies M n C)
/-- **Classical POMDP Optimal Control Cost** $\frac{1}{n}J_n^{SC}(e^*)$ (Remark 3.8). -/
noncomputable def detOptimalControlCost [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n :
    ℕ) : ℝ := (1 / (n : ℝ)) * sInf (Set.range fun e : DetStrategy A Y n ↦
    expectedTotalCost M n (detToRandStrategy e))
/-- Monotonicity of $\frac{1}{n}\kappa_n(C)$ with respect to $C_1 \le C_2$. -/
theorem costRateFinite_mono [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ) {C₁ C₂ :
    ℝ} (hC : C₁ ≤ C₂) (hne : (rateConstrainedStrategies M n C₂).Nonempty) : costRateFinite M n C₁ ≤
    costRateFinite M n C₂ := by
  refine mul_le_mul_of_nonneg_left (csInf_le_csInf ⟨0, ?_⟩ (hne.image _) ?_) (by positivity)
  · rintro _ ⟨P, -, rfl⟩; exact expectedTotalCost_nonneg M n P
  · exact Set.image_mono fun P hP ↦ (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)).trans hP
/-- **Zero Directed Information of Deterministic Control Strategies (Remark 3.8)**: $I^e(A^n \to
Y^n) = 0$ for every $e \in \mathcal{E}_n^D$. -/
theorem directedInfo_detToRandStrategy_eq_zero [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ) (e
    : DetStrategy A Y n) : directedInfo M n (detToRandStrategy e) = 0 := by
  let g : EncoderStrategy 1 A Y n := fun _ ↦ e
  let C : OperationalCode 1 A Y n := ⟨g, fun _ ↦ 0⟩
  have htraj : trajPMF M n (detToRandStrategy e) = trajPMF M n (codeInducedStrategy g) := by
    rw [← codeJointPMF_map_snd M n g, codeJointPMF_def, PMF.map_bind]; ext ω
    rw [PMF.bind_apply, tsum_fintype, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_one, inv_one,
      one_mul, PMF.map_comp]
    change _ = (trajPMF M n (detToRandStrategy e)).map id ω; rw [PMF.map_id]
  have hdir : directedInfo M n (detToRandStrategy e) =
      directedInfo M n (codeInducedStrategy g) := by
    simp only [directedInfo_def, directedInfoStep_def, htraj]
  have hlog := log_card_eq_condEntropy_add_codeMutualInfo M n C
  rw [Nat.cast_one, Real.log_one] at hlog
  have h0 : 0 ≤ rvCondEntropy (codeJointPMF M n C.encoder) Prod.fst (fun ω ↦ ω.2.2.2) :=
    rvCondEntropy_nonneg _ _ _
  have h1 : 0 ≤ codeMutualInfo M n C.encoder := codeMutualInfo_nonneg M n C.encoder
  have hmi : codeMutualInfo M n g = 0 := by change codeMutualInfo M n C.encoder = 0; linarith
  rw [hdir, ← codeMutualInfo_eq_directedInfo M n g, hmi]
/-- Step-$t$ directed information of any deterministic control strategy vanishes. -/
theorem directedInfoStep_detToRandStrategy_eq_zero [Fintype A] [Fintype Y] (M : POMDP X A Y) (n :
    ℕ) (e : DetStrategy A Y n) (t : Fin n) : directedInfoStep M n (detToRandStrategy e) t = 0 := by
  have h := directedInfo_detToRandStrategy_eq_zero M n e
  rw [directedInfo_def,
    Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ directedInfoStep_nonneg M n _ s] at h
  exact h t (Finset.mem_univ t)
/-- **Zero-Rate Cost-Rate Equals Classical POMDP Optimal Control Cost (Remark 3.8)**:
$\frac{1}{n}\kappa_n(0) = \frac{1}{n}J_n^{SC}(e^*)$. -/
theorem costRateFinite_zero_eq_detOptimalControlCost [Fintype X] [Fintype A] [Nonempty A] [Fintype
    Y] (M : POMDP X A Y) (n : ℕ) : costRateFinite M n 0 = detOptimalControlCost M n := by
  let _ : DecidableEq A := Classical.decEq A; let _ : DecidableEq Y := Classical.decEq Y
  rw [costRateFinite, detOptimalControlCost, rateConstrainedStrategies_zero, Set.image_univ]
  have : Nonempty (RandStrategy A Y n) := ⟨fun _ _ _ ↦ PMF.uniformFintype A⟩
  have : Nonempty (DetStrategy A Y n) := ⟨fun _ _ _ ↦ Classical.arbitrary A⟩
  refine congrArg ((1 / (n : ℝ)) * ·) (le_antisymm ?_ ?_)
  · refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨e, rfl⟩
    exact csInf_le ⟨0, by rintro _ ⟨P, rfl⟩; exact expectedTotalCost_nonneg M n P⟩
      ⟨detToRandStrategy e, rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨P, rfl⟩
    rw [← sum_randomDetStrategyPMF_expectedTotalCost M n P]
    let c₀ := sInf (Set.range fun e : DetStrategy A Y n ↦
      expectedTotalCost M n (detToRandStrategy e))
    calc c₀ = ∑ e : DetStrategy A Y n, (randomDetStrategyPMF P e).toReal * c₀ := by
          rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]
      _ ≤ ∑ e : DetStrategy A Y n,
            (randomDetStrategyPMF P e).toReal * expectedTotalCost M n (detToRandStrategy e) :=
          Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
            (csInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact expectedTotalCost_nonneg M n _⟩ ⟨e, rfl⟩)
            ENNReal.toReal_nonneg
/-- **Collapse of Meta-Observation Distribution on Point-Mass Meta-Beliefs (Remark 3.8)**. -/
theorem metaObsPMF_pure_of_apply_eq_pure [Finite A] (M : POMDP X A Y) (t : ℕ) (K : PMF X → PMF A)
    (ξ₀ : PMF X) (a₀ : A) (hK : K ξ₀ = PMF.pure a₀) : metaObsPMF M t K (PMF.pure ξ₀) = beliefObsPMF
    M t a₀ ξ₀ := by
  let _ := Fintype.ofFinite A; ext y_t; rw [metaObsPMF_apply, tsum_eq_single ξ₀]
  · rw [PMF.pure_apply_self, one_mul, hK, Finset.sum_eq_single a₀]
    · rw [PMF.pure_apply_self, one_mul]
    · intro a _ ha; rw [PMF.pure_apply_of_ne _ _ ha, zero_mul]
    · intro h; exact (h (Finset.mem_univ a₀)).elim
  · intro ξ hξ; rw [PMF.pure_apply_of_ne _ _ hξ, zero_mul]
/-- **Vanishing of Stage Information Payoff Under Deterministic Control on Point-Mass Meta-Beliefs
(Remark 3.8)**. -/
theorem metaStageInfo_pure_of_apply_eq_pure [Fintype A] [Fintype Y] (M : POMDP X A Y) (t : ℕ) (K :
    PMF X → PMF A) (ξ₀ : PMF X) (a₀ : A) (hK : K ξ₀ = PMF.pure a₀) : metaStageInfo M t K (PMF.pure
    ξ₀) = 0 := by
  rw [metaStageInfo, metaObsPMF_pure_of_apply_eq_pure M t K ξ₀ a₀ hK, tsum_eq_single ξ₀]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hK]
    refine Finset.sum_eq_zero fun y_t _ ↦ ?_; rw [Finset.sum_eq_single a₀]
    · by_cases h0 : (beliefObsPMF M t a₀ ξ₀ y_t).toReal = 0 <;> simp [h0]
    · intro a _ ha; rw [PMF.pure_apply_of_ne _ _ ha, ENNReal.toReal_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ a₀)).elim
  · intro ξ hξ; rw [PMF.pure_apply_of_ne _ _ hξ, ENNReal.toReal_zero, zero_mul]
/-- **Reduction of Meta Stage Cost to Classical POMDP Belief Stage Cost (Remark 3.8)**. -/
theorem metaStageCost_pure_of_apply_eq_pure [Fintype X] [Fintype A] (M : POMDP X A Y) (t : ℕ) (K :
    PMF X → PMF A) (ξ₀ : PMF X) (a₀ : A) (hK : K ξ₀ = PMF.pure a₀) : metaStageCost M t K (PMF.pure
    ξ₀) = ∑ x_t : X, M.stageCost t x_t a₀ * (ξ₀ x_t).toReal := by
  rw [metaStageCost, tsum_eq_single ξ₀]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hK]
    refine Finset.sum_congr rfl fun x_t _ ↦ ?_; rw [Finset.sum_eq_single a₀]
    · rw [PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
    · intro a _ ha; rw [PMF.pure_apply_of_ne _ _ ha, ENNReal.toReal_zero, mul_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ a₀)).elim
  · intro ξ hξ; rw [PMF.pure_apply_of_ne _ _ hξ, ENNReal.toReal_zero, zero_mul]
/-- **Collapse of Meta-Belief Update to Classical Bayes Belief Update (Remark 3.8)**. -/
theorem metaBeliefUpdateOp_pure_of_apply_eq_pure [Fintype X] [Fintype A] (M : POMDP X A Y) (t : ℕ)
    (y_t : Y) (K : PMF X → PMF A) (ξ₀ : PMF X) (a₀ : A) (hK : K ξ₀ = PMF.pure a₀) (h_pos :
    beliefObsPMF M t a₀ ξ₀ y_t ≠ 0) : metaBeliefUpdateOp M t y_t K (PMF.pure ξ₀) =
      PMF.pure (beliefUpdateOp M t y_t a₀ ξ₀) := by
  ext ξ'; have hmul := metaObsPMF_mul_metaBeliefUpdateOp M t y_t K (PMF.pure ξ₀) ξ'
  rw [unnormMetaBeliefOp_def, tsum_eq_single ξ₀] at hmul
  · rw [PMF.pure_apply_self, one_mul, hK, Finset.sum_eq_single a₀] at hmul
    · have hpe : (beliefUpdateOp M t y_t a₀ ξ₀ = ξ') = (ξ' = beliefUpdateOp M t y_t a₀ ξ₀) :=
        propext eq_comm
      rw [PMF.pure_apply_self, mul_one, metaObsPMF_pure_of_apply_eq_pure M t K ξ₀ a₀ hK,
        hpe, ← PMF.pure_apply, mul_comm] at hmul
      exact (ENNReal.mul_left_inj h_pos (PMF.apply_ne_top _ _)).1 hmul
    · intro a _ ha; rw [PMF.pure_apply_of_ne _ _ ha, mul_zero]
    · intro h; exact (h (Finset.mem_univ a₀)).elim
  · intro ξ hξ; rw [PMF.pure_apply_of_ne _ _ hξ, zero_mul]
end CostRateAndOptimalControl
/-! ## Section 4: Errata Counterexamples (Eqs. (III.22), (III.28), (III.32)) and Benchmark -/
section ErrataAndBenchmark
variable {X A Y : Type*}
/-- Literal Eq. (III.22) infimum value process
$\inf_{\Pi} J_{k,n}^{\Pi,\lambda}(y^{k-1}, \widehat{\xi}_k)$ from Definition 3.5 of
`arXiv:2606.17743v1`. -/
noncomputable def metaValueProcessInf [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ)
    (lam : ℝ) (k : ℕ) (hk : k ≤ n) (y_bf : Fin k → Y) (ξ_hat : PMF (PMF X)) : ℝ :=
  sInf (Set.range fun π : BeliefObsStrategy X A Y n ↦
    tailPayoffFromMetaBelief M n lam π k hk y_bf ξ_hat)
/-- On `counterexamplePOMDP` at horizon $n = 1$ and $\lambda = 0$, the separated Meta DP value
function and Meta Value Process at the initial meta-belief equal $\log 2 > 0$. -/
theorem separatedMetaValueFn_counterexamplePOMDP : separatedMetaValueFn counterexamplePOMDP 1 0 0
    (Nat.zero_le 1) (PMF.pure counterexamplePOMDP.initLaw) = Real.log 2 := by
  rw [separatedMetaValueFn_zero_eq_sSup_lagrangian]; simp only [zero_mul, sub_zero]
  refine le_antisymm ?_ ?_
  · have : Nonempty (RandStrategy Bool Bool 1) := ⟨fun _ _ _ ↦ PMF.uniformFintype Bool⟩
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨P, rfl⟩
    simpa using directedInfo_le_mul_log_card counterexamplePOMDP 1 P
  · refine le_csSup ⟨Real.log 2, ?_⟩
      ⟨codeInducedStrategy counterexampleEncoder, directedInfo_counterexamplePOMDP.1⟩
    rintro _ ⟨P, rfl⟩; simpa using directedInfo_le_mul_log_card counterexamplePOMDP 1 P
/-- On `counterexamplePOMDP` at horizon $n = 1$ and $\lambda = 0$, the literal Eq. (III.22)
infimum value process `metaValueProcessInf` evaluates to $0$. -/
theorem metaValueProcessInf_counterexamplePOMDP : metaValueProcessInf counterexamplePOMDP 1 0 0
    (Nat.zero_le 1) Fin.elim0 (PMF.pure counterexamplePOMDP.initLaw) = 0 := by
  rw [metaValueProcessInf]; let e₀ : DetStrategy Bool Bool 1 := fun _ _ _ ↦ false
  let π₀ : BeliefObsStrategy Bool Bool Bool 1 :=
    RandStrategy.toBeliefObsStrategy counterexamplePOMDP (detToRandStrategy e₀)
  have hπ₀ : tailPayoffFromMetaBelief counterexamplePOMDP 1 0 π₀ 0 (Nat.zero_le 1) Fin.elim0
      (PMF.pure counterexamplePOMDP.initLaw) = 0 := by
    change tailLagrangianPayoff counterexamplePOMDP 1 0 π₀ 0 (Nat.zero_le 1) Fin.elim0 = 0
    rw [tailLagrangianPayoff_zero_eq_directedInfo_sub_cost, zero_mul, sub_zero,
      directedInfo_toRandStrategy_toBeliefObsStrategy, directedInfo_detToRandStrategy_eq_zero]
  have hnonneg : ∀ x ∈ Set.range fun π : BeliefObsStrategy Bool Bool Bool 1 ↦
      tailPayoffFromMetaBelief counterexamplePOMDP 1 0 π 0 (Nat.zero_le 1) Fin.elim0
        (PMF.pure counterexamplePOMDP.initLaw), 0 ≤ x := by
    rintro _ ⟨π, rfl⟩
    change 0 ≤ tailLagrangianPayoff counterexamplePOMDP 1 0 π 0 (Nat.zero_le 1) Fin.elim0
    rw [tailLagrangianPayoff_zero_eq_directedInfo_sub_cost, zero_mul, sub_zero]
    exact directedInfo_nonneg _ _ _
  have : Nonempty (BeliefObsStrategy Bool Bool Bool 1) := ⟨π₀⟩
  exact le_antisymm (csInf_le ⟨0, hnonneg⟩ ⟨π₀, hπ₀⟩) (le_csInf (Set.range_nonempty _) hnonneg)
/-- **Compiled Errata Counterexample for Eqs. (III.22), (III.28), and (III.32)**: On the genuine
non-degenerate POMDP
`counterexamplePOMDP` at horizon $n = 1$ and $\lambda = 0$: 1. The literal Eq. (III.22) infimum
process `metaValueProcessInf` is $0 < \log 2 = \mathcal{V}_0^0(\widehat{\xi}_0)$, and does not
satisfy the Meta DP Bellman equation (`¬ IsMetaDPSolution`). 2. There exists a strategy $\Pi$ for
which $J_{0,1}^{\Pi,0} = 0 < \log 2 = V_0^0(\widehat{\xi}_0) = \mathcal{V}_0^0(\widehat{\xi}_0)$,
refuting the reversed inequality $\mathcal{V}_t^\lambda \le J_{t,n}^{\Pi,\lambda}$ printed in Eqs.
(III.28) and (III.32). -/
theorem exists_counterexample_literal_eq_III_26_and_32 : metaValueProcessInf counterexamplePOMDP 1
    0 0 (Nat.zero_le 1) Fin.elim0 (PMF.pure counterexamplePOMDP.initLaw) <
      metaValueProcess counterexamplePOMDP 1 0 0 (Nat.zero_le 1) Fin.elim0
        (PMF.pure counterexamplePOMDP.initLaw) ∧
    ¬ IsMetaDPSolution counterexamplePOMDP 1 0 (metaValueProcessInf counterexamplePOMDP 1 0) ∧
    ∃ π : BeliefObsStrategy Bool Bool Bool 1,
      ¬ (separatedMetaValueFn counterexamplePOMDP 1 0 0 (Nat.zero_le 1)
          (PMF.pure counterexamplePOMDP.initLaw) ≤
        tailLagrangianPayoff counterexamplePOMDP 1 0 π 0 (Nat.zero_le 1) Fin.elim0) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hsup : metaValueProcess counterexamplePOMDP 1 0 0 (Nat.zero_le 1) Fin.elim0
      (PMF.pure counterexamplePOMDP.initLaw) = Real.log 2 := by
    rw [metaValueProcess_eq_separatedMetaValueFn, separatedMetaValueFn_counterexamplePOMDP]
  have hinf := metaValueProcessInf_counterexamplePOMDP
  refine ⟨by linarith, fun hsol ↦ ?_, ?_⟩
  · have hbound := (verification_metaDP_bound hsol 0 (Nat.zero_le 1) Fin.elim0
      (PMF.pure counterexamplePOMDP.initLaw)).1
    rw [hinf, separatedMetaValueFn_counterexamplePOMDP] at hbound; linarith
  · let e₀ : DetStrategy Bool Bool 1 := fun _ _ _ ↦ false
    refine ⟨RandStrategy.toBeliefObsStrategy counterexamplePOMDP (detToRandStrategy e₀), ?_⟩
    rw [separatedMetaValueFn_counterexamplePOMDP,
      tailLagrangianPayoff_zero_eq_directedInfo_sub_cost, zero_mul, sub_zero,
      directedInfo_toRandStrategy_toBeliefObsStrategy, directedInfo_detToRandStrategy_eq_zero]
    linarith
@[simp] lemma beliefObsPMF_counterexamplePOMDP (t : ℕ) (a_t : Bool) (ξ : PMF Bool) :
    beliefObsPMF counterexamplePOMDP t a_t ξ = PMF.pure a_t := by
  ext y_t; rw [beliefObsPMF_apply]
  have h : (∑ x_t : Bool, ξ x_t) = 1 := by rw [← ξ.tsum_coe, tsum_fintype]
  simp_rw [counterexamplePOMDP_obsKernel, ← Finset.sum_mul, h, one_mul]
private lemma metaObsPMF_counterexamplePOMDP_unif (t : ℕ) (ξ_hat : PMF (PMF Bool)) (y_t : Bool) :
    metaObsPMF counterexamplePOMDP t (fun _ ↦ PMF.uniformFintype Bool) ξ_hat y_t = 2⁻¹ := by
  rw [metaObsPMF_apply]
  have hsum : ∀ ξ : PMF Bool, (∑ a_t : Bool, PMF.uniformFintype Bool a_t *
      beliefObsPMF counterexamplePOMDP t a_t ξ y_t) = 2⁻¹ := fun _ ↦ by
    cases y_t <;> simp [beliefObsPMF_counterexamplePOMDP, PMF.uniformFintype_apply, PMF.pure_apply]
  simp_rw [hsum, ENNReal.tsum_mul_right, ξ_hat.tsum_coe, one_mul]
private lemma metaStageInfo_counterexamplePOMDP_unif (t : ℕ) (ξ_hat : PMF (PMF Bool)) :
    metaStageInfo counterexamplePOMDP t (fun _ ↦ PMF.uniformFintype Bool) ξ_hat = Real.log 2 := by
  rw [metaStageInfo]
  have hinner : ∀ ξ : PMF Bool, (∑ y_t : Bool, ∑ a_t : Bool,
      Real.log ((beliefObsPMF counterexamplePOMDP t a_t ξ y_t).toReal /
          (metaObsPMF counterexamplePOMDP t (fun _ ↦ PMF.uniformFintype Bool) ξ_hat y_t).toReal) *
        (beliefObsPMF counterexamplePOMDP t a_t ξ y_t).toReal *
        (PMF.uniformFintype Bool a_t).toReal) = Real.log 2 := fun _ ↦ by
    simp only [beliefObsPMF_counterexamplePOMDP, metaObsPMF_counterexamplePOMDP_unif,
      PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, Fintype.sum_bool, PMF.pure_apply]
    norm_num; ring
  simp_rw [hinner, tsum_mul_right,
    ← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), ξ_hat.tsum_coe,
    ENNReal.toReal_one, one_mul]
private lemma tailPayoffSeparated_counterexamplePOMDP_unif (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (ξ_hat : PMF (PMF Bool)),
      tailPayoffSeparated counterexamplePOMDP n 0 (fun _ _ _ ↦ PMF.uniformFintype Bool)
        k hk ξ_hat = ((n - k : ℕ) : ℝ) * Real.log 2 := by
  intro k hk ξ_hat; induction hdiff : n - k generalizing k ξ_hat with
  | zero => have hkn : k = n := by omega
            subst hkn; simp
  | succ d ih =>
    have hk' : k < n := by omega
    rw [tailPayoffSeparated_of_lt _ _ _ _ hk']
    have hstage : metaStagePayoff counterexamplePOMDP 0 k
        (fun _ ↦ PMF.uniformFintype Bool) ξ_hat = Real.log 2 := by
      rw [metaStagePayoff, zero_mul, sub_zero, metaStageInfo_counterexamplePOMDP_unif]
    have hcont : ∀ y_k : Bool, tailPayoffSeparated counterexamplePOMDP n 0
        (fun _ _ _ ↦ PMF.uniformFintype Bool) (k + 1) hk'
        (metaBeliefUpdateOp counterexamplePOMDP k y_k (fun _ ↦ PMF.uniformFintype Bool) ξ_hat) =
          (d : ℝ) * Real.log 2 := fun y_k ↦ ih (k + 1) hk' _ (by omega)
    simp_rw [hstage, hcont, ← Finset.sum_mul, pmf_sum_toReal, one_mul, Nat.cast_succ]; ring
/-- On `counterexamplePOMDP` at any horizon $n$, the i.i.d. uniform control strategy achieves
directed information $n \log 2$. -/
theorem directedInfo_counterexamplePOMDP_unif (n : ℕ) :
    directedInfo counterexamplePOMDP n (fun _ _ _ ↦ PMF.uniformFintype Bool) =
      (n : ℝ) * Real.log 2 := by
  let π_sep : SeparatedStrategy Bool Bool n := fun _ _ _ ↦ PMF.uniformFintype Bool
  have h := tailLagrangianPayoff_toBeliefObsStrategy counterexamplePOMDP n 0 π_sep 0
    (Nat.zero_le n) Fin.elim0
  rw [tailLagrangianPayoff_zero_eq_directedInfo_sub_cost, zero_mul, sub_zero,
    tailPayoffSeparated_counterexamplePOMDP_unif, Nat.sub_zero] at h
  exact h
@[simp] lemma expectedTotalCost_counterexamplePOMDP (n : ℕ) (P : RandStrategy Bool Bool n) :
    expectedTotalCost counterexamplePOMDP n P = 0 := by
  simp [expectedTotalCost_def, POMDP.totalCost_def]
@[simp] lemma expectedAvgCost_counterexamplePOMDP (n : ℕ) (P : RandStrategy Bool Bool n) :
    expectedAvgCost counterexamplePOMDP n P = 0 := by simp [expectedAvgCost_def]
@[simp] lemma codeExpectedAvgCost_counterexamplePOMDP (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card Bool Bool n) :
    codeExpectedAvgCost counterexamplePOMDP n g = 0 := by
  simp [codeExpectedAvgCost_def, codeExpectedTotalCost_def, POMDP.totalCost_def]
/-- On `counterexamplePOMDP`, $C_{FB,n}(0) = n \log 2$ for every horizon $n \in \mathbb{N}$. -/
theorem infoCCCapacityFinite_counterexamplePOMDP (n : ℕ) :
    infoCCCapacityFinite counterexamplePOMDP n 0 = (n : ℝ) * Real.log 2 := by
  rw [infoCCCapacityFinite_def]; refine le_antisymm ?_ ?_
  · refine csSup_le ⟨(n : ℝ) * Real.log 2, fun _ _ _ ↦ PMF.uniformFintype Bool,
      by simp [mem_admissibleStrategies_iff], directedInfo_counterexamplePOMDP_unif n⟩ ?_
    rintro _ ⟨P, -, rfl⟩; simpa using directedInfo_le_mul_log_card counterexamplePOMDP n P
  · exact le_csSup (bddAbove_directedInfo_admissibleStrategies counterexamplePOMDP n 0)
      ⟨fun _ _ _ ↦ PMF.uniformFintype Bool, by simp [mem_admissibleStrategies_iff],
        directedInfo_counterexamplePOMDP_unif n⟩
/-- On `counterexamplePOMDP`, the information-theoretic capacity is $C_{FB}(0) = \log 2 > 0$. -/
theorem infoCCCapacity_counterexamplePOMDP :
    infoCCCapacity counterexamplePOMDP 0 = Real.log 2 := by
  rw [infoCCCapacity_def]
  have ht : Filter.Tendsto
      (fun n : ℕ ↦ infoCCCapacityFinite counterexamplePOMDP n 0 / (n : ℝ))
      Filter.atTop (nhds (Real.log 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [infoCCCapacityFinite_counterexamplePOMDP, mul_div_cancel_left₀ _ hn0]
  exact ht.liminf_eq
private lemma envObsLikelihood_counterexamplePOMDP (k : ℕ) (a y : Fin k → Bool) :
    envObsLikelihood counterexamplePOMDP k a y = if y = a then 1 else 0 := by
  induction k with
  | zero => simp [Subsingleton.elim y a]
  | succ m ih =>
    rw [envObsLikelihood_succ, ih, beliefObsPMF_counterexamplePOMDP, PMF.pure_apply]
    have hiff : y = a ↔ Fin.init y = Fin.init a ∧ y (Fin.last m) = a (Fin.last m) :=
      ⟨fun h ↦ ⟨h ▸ rfl, h ▸ rfl⟩, fun ⟨h1, h2⟩ ↦ by
        rw [← Fin.snoc_init_self y, ← Fin.snoc_init_self a, h1, h2]⟩
    by_cases h1 : Fin.init y = Fin.init a <;>
      by_cases h2 : y (Fin.last m) = a (Fin.last m) <;> simp [hiff, h1, h2]
private lemma strategyWeight_unif_bool (n : ℕ) (a y : Fin n → Bool) :
    (strategyWeight (fun (_ : Fin n) _ _ ↦ PMF.uniformFintype Bool) a y).toReal =
      (2⁻¹ : ℝ) ^ n := by
  rw [strategyWeight_def]; simp [PMF.uniformFintype_apply, ENNReal.toReal_pow]
private lemma actObsPMF_counterexamplePOMDP_unif (n : ℕ) (a y : Fin n → Bool) :
    (actObsPMF counterexamplePOMDP n (fun _ _ _ ↦ PMF.uniformFintype Bool) (a, y)).toReal =
      if y = a then (2⁻¹ : ℝ) ^ n else 0 := by
  rw [actObsPMF_def, trajPMF_map_snd_apply, ENNReal.toReal_mul, strategyWeight_unif_bool,
    envObsLikelihood_counterexamplePOMDP]
  split_ifs <;> simp
private lemma obsMargPMF_counterexamplePOMDP_unif (n : ℕ) (y : Fin n → Bool) :
    (obsMargPMF counterexamplePOMDP n (fun _ _ _ ↦ PMF.uniformFintype Bool) y).toReal =
      (2⁻¹ : ℝ) ^ n := by
  have hmap : obsMargPMF counterexamplePOMDP n (fun _ _ _ ↦ PMF.uniformFintype Bool) =
      (actObsPMF counterexamplePOMDP n (fun _ _ _ ↦ PMF.uniformFintype Bool)).map Prod.snd := by
    rw [obsMargPMF_def, actObsPMF_def, PMF.map_comp]; rfl
  rw [hmap, PMF.map_snd_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top _ (a, y)]
  simp_rw [actObsPMF_counterexamplePOMDP_unif]; simp
/-- **Non-Vacuity of `IsInfoCostStable` on `counterexamplePOMDP`**: `counterexamplePOMDP` at cost
budget $\kappa = 0$ satisfies Ihara information and cost stability (`IsInfoCostStable`). -/
theorem isInfoCostStable_counterexamplePOMDP : IsInfoCostStable counterexamplePOMDP 0 := by
  classical
  rw [isInfoCostStable_def]
  refine ⟨fun n ↦ ⟨fun _ _ _ ↦ false, by simp [mem_admissibleStrategies_iff]⟩,
    fun R γ _ _ hγ ↦ ⟨fun n _ _ _ ↦ PMF.uniformFintype Bool, ?_, fun M_card _ ↦ ?_⟩⟩
  · rw [infoCCCapacity_counterexamplePOMDP] at hγ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    refine (Finset.sum_eq_zero fun z _ ↦ ?_).symm
    by_cases hza : z.2 = z.1
    · have hmem : z ∈ directedThresholdSet counterexamplePOMDP n
          (fun _ _ _ ↦ PMF.uniformFintype Bool) ((n : ℝ) * γ) := by
        rw [mem_directedThresholdSet_iff, strategyWeight_unif_bool,
          obsMargPMF_counterexamplePOMDP_unif, actObsPMF_counterexamplePOMDP_unif, ite_eq_left hza]
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hexp : Real.exp ((n : ℝ) * γ) < (2 : ℝ) ^ n := by
          have h1 : Real.exp ((n : ℝ) * γ) < Real.exp ((n : ℝ) * Real.log 2) :=
            Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hγ hn_pos)
          have h2 : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          exact h1.trans_eq h2
        have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ n := by positivity
        calc Real.exp ((n : ℝ) * γ) * (2⁻¹ : ℝ) ^ n * (2⁻¹ : ℝ) ^ n
            < (2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n * (2⁻¹ : ℝ) ^ n :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hexp hpos) hpos
          _ = (2⁻¹ : ℝ) ^ n := by
              rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem) _
    · rw [Set.indicator_apply, actObsPMF_counterexamplePOMDP_unif, ite_eq_right hza, ite_self]
  · have h0 : ∀ n, (∑ g : EncoderStrategy (M_card n) Bool Bool n,
        {g | 0 < codeExpectedAvgCost counterexamplePOMDP n g}.indicator
          (fun g ↦ (randomEncoderPMF (M_card n)
            (fun _ _ _ ↦ PMF.uniformFintype Bool) g).toReal) g) = 0 := fun _ ↦ by simp
    simp_rw [h0]; exact tendsto_const_nhds
/-- **Joint Intended-Domain Non-Vacuity of Theorem 2.2 on `counterexamplePOMDP`**:
$C^{FB}(0) = C_{FB}(0) = \log 2 > 0$. -/
theorem operationalCCCapacity_counterexamplePOMDP :
    operationalCCCapacity counterexamplePOMDP 0 = Real.log 2 ∧
    infoCCCapacity counterexamplePOMDP 0 = Real.log 2 :=
  ⟨(operationalCCCapacity_eq_infoCCCapacity isInfoCostStable_counterexamplePOMDP).trans
    infoCCCapacity_counterexamplePOMDP, infoCCCapacity_counterexamplePOMDP⟩
end ErrataAndBenchmark
end Papers.arxiv_2606_17743
end
