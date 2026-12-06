module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Miller and Rémi A. Chou,
"Secret Sharing with Additive Access Structures from Correlated Random Variables",
arXiv:2601.09640 (v1), https://arxiv.org/abs/2601.09640. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_09640.RateQuantization
public import Papers.arxiv_2601_09640.VariationalDistance

import Papers.arxiv_2601_09640.TypicalityAndBinning
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.LiminfLimsup

/-!
# Achievability Proof for Additive Access Structures (Theorem 1)

Formalization of the achievability proof (Theorem 1 and Section IV-C–D) of Miller and Chou,
"Secret Sharing with Additive Access Structures from Correlated Random Variables"
(arXiv:2601.09640v1):

- Topological closure of `IsAchievableAASRateTuple` under uniform rate approximation
  (`isAchievableAASRateTuple_of_forall_pos_exists`).
- Achievability of any nonnegative rate tuple strictly inside the conditional entropy gap via
  random binning and joint-typicality decoding (`isAchievableAASRateTuple_of_strict_gap`).
- Unconditional achievability of the truncated positive gap
  `fun t ↦ max 0 (achievableAASRate p aas hU t)`
  (`isAchievableAASRateTuple_max_zero_achievableAASRate`) and Theorem 1
  (`isAchievableAASRateTuple_achievableAASRate`).
-/

public section
noncomputable section

namespace Papers.arxiv_2601_09640

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

section AchievabilityProof
variable {L : Type*} {T : ℕ} {Y : Type*} {X : L → Type*}

private instance AASStrategy.instNeZero_keyCard {n : ℕ} (strat : AASStrategy L T Y X n)
    (t : Fin T) : NeZero (strat.keyCard t) :=
  ⟨(strat.keyCard_pos t).ne'⟩

private instance AASStrategy.instNeZero_msgCard {n : ℕ} (strat : AASStrategy L T Y X n)
    (t : Fin T) : NeZero (strat.msgCard t) :=
  ⟨(strat.msgCard_pos t).ne'⟩

/-- Joint variational distance
$\mathbb{V}(p_{M^t S_t X_U^n}, p_{M^t S_t}^{\mathrm{unif}} p_{X_U^n})$
measuring both secrecy and secret uniformity at time step $t$. -/
def jointUniformDist [DecidableEq L] [∀ l, Fintype (X l)] {n : ℕ}
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (strat : AASStrategy L T Y X n) (t : Fin T) (U : Finset L) : ℝ :=
  pmfVariationalDist ((dmsBlockPMF p n).map fun ω ↦
      ((strat.msgHistoryRV aas t ω, strat.secretRV aas t ω), dmsBlockCoalitionRV n U ω))
    ((@PMF.uniformFintype
        ((∀ i : {i : Fin T // i ≤ t}, Fin (strat.msgCard i.1)) × Fin (strat.keyCard t))
        inferInstance
        ⟨(fun i ↦ ⟨0, strat.msgCard_pos i.1⟩, ⟨0, strat.keyCard_pos t⟩)⟩).prod
      ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U)))

/-- Definitional unfolding of `jointUniformDist`. -/
lemma jointUniformDist_def [DecidableEq L] [∀ l, Fintype (X l)] {n : ℕ}
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (strat : AASStrategy L T Y X n) (t : Fin T) (U : Finset L) :
    jointUniformDist p aas strat t U =
      pmfVariationalDist ((dmsBlockPMF p n).map fun ω ↦
          ((strat.msgHistoryRV aas t ω, strat.secretRV aas t ω), dmsBlockCoalitionRV n U ω))
        ((@PMF.uniformFintype
            ((∀ i : {i : Fin T // i ≤ t}, Fin (strat.msgCard i.1)) × Fin (strat.keyCard t))
            inferInstance
            ⟨(fun i ↦ ⟨0, strat.msgCard_pos i.1⟩, ⟨0, strat.keyCard_pos t⟩)⟩).prod
          ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U))) := by rfl

private lemma jointUniformDist_nonneg [DecidableEq L] [∀ l, Fintype (X l)] {n : ℕ}
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (strat : AASStrategy L T Y X n) (t : Fin T) (U : Finset L) :
    0 ≤ jointUniformDist p aas strat t U :=
  pmfVariationalDist_nonneg _ _

private lemma tendsto_finset_sum_zero {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hfi : 0 ≤ f i := hf i (Finset.mem_insert_self i s)
    have hgi : 0 ≤ g i := hfi.trans (hfg i (Finset.mem_insert_self i s))
    have hfs : ∀ j ∈ s, 0 ≤ f j := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih hfs fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj))
      (Finset.prod_nonneg hfs) hgi

/-- Trivial 1-key, 1-message strategy at blocklength $n$ witnessing nonemptiness of
`AASStrategy L T Y X n`. -/
private def trivialAASStrategy (L : Type*) (T : ℕ) (Y : Type*) (X : L → Type*) (n : ℕ) :
    AASStrategy L T Y X n :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ _ _ _ _ _ ↦ ⟨0, zero_lt_one⟩, fun _ _ _ _ _ _ ↦ ⟨0, zero_lt_one⟩,
    fun _ _ _ _ ↦ some ⟨0, zero_lt_one⟩⟩

/-- Combined non-negative performance defect of a blocklength-$n$ strategy `s` relative to target
rate tuple `R`. -/
private def aasDefect [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (R : Fin T → ℝ) (n : ℕ) (s : AASStrategy L T Y X n) : ℝ :=
  ∑ t : Fin T, (|s.secretRate t - R t| + uniformityDeficit p s aas t +
    (∑ A ∈ aas.auth t, decodingErrorProb p s aas t A) +
    (∑ U ∈ aas.unauth t, secrecyLeakage p s aas t U))

private lemma aasDefect_term_nonneg [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (R : Fin T → ℝ) (n : ℕ) (s : AASStrategy L T Y X n) (t : Fin T) :
    0 ≤ |s.secretRate t - R t| + uniformityDeficit p s aas t +
      (∑ A ∈ aas.auth t, decodingErrorProb p s aas t A) +
      (∑ U ∈ aas.unauth t, secrecyLeakage p s aas t U) :=
  add_nonneg
    (add_nonneg (add_nonneg (abs_nonneg _) (uniformityDeficit_nonneg p s aas t))
      (Finset.sum_nonneg fun A _ ↦ decodingErrorProb_nonneg p s aas t A))
    (Finset.sum_nonneg fun U _ ↦ secrecyLeakage_nonneg p s aas t U)

private lemma aasDefect_nonneg [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (R : Fin T → ℝ) (n : ℕ) (s : AASStrategy L T Y X n) :
    0 ≤ aasDefect p aas R n s :=
  Finset.sum_nonneg fun t _ ↦ aasDefect_term_nonneg p aas R n s t

private lemma aasDefect_step_le [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (R : Fin T → ℝ) (n : ℕ) (s : AASStrategy L T Y X n) (t : Fin T) :
    |s.secretRate t - R t| + uniformityDeficit p s aas t +
      (∑ A ∈ aas.auth t, decodingErrorProb p s aas t A) +
      (∑ U ∈ aas.unauth t, secrecyLeakage p s aas t U) ≤ aasDefect p aas R n s :=
  Finset.single_le_sum (fun t' _ ↦ aasDefect_term_nonneg p aas R n s t') (Finset.mem_univ t)

private lemma aasDefect_le_add_of_rate_approx [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    {R R' : Fin T → ℝ} {η : ℝ} (hR : ∀ t : Fin T, |R' t - R t| ≤ η)
    (n : ℕ) (s : AASStrategy L T Y X n) :
    aasDefect p aas R n s ≤ aasDefect p aas R' n s + (T : ℝ) * η := by
  have hsum : aasDefect p aas R n s ≤ aasDefect p aas R' n s + ∑ _t : Fin T, η := by
    rw [aasDefect, aasDefect, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have htri : |s.secretRate t - R t| ≤ |s.secretRate t - R' t| + |R' t - R t| := by
      simpa using abs_sub_le (s.secretRate t) (R' t) (R t)
    linarith [hR t]
  simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum

private lemma tendsto_aasDefect_zero_of_achievable [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    {p : PMF (Y × (∀ l : L, X l))} {aas : AdditiveAccessStructure L T} {R : Fin T → ℝ}
    {strat : ∀ n : ℕ, AASStrategy L T Y X n}
    (hstrat : ∀ t : Fin T,
      Filter.Tendsto (fun n ↦ (strat n).secretRate t) Filter.atTop (nhds (R t)) ∧
      (∀ A ∈ aas.auth t,
        Filter.Tendsto (fun n ↦ decodingErrorProb p (strat n) aas t A) Filter.atTop (nhds 0)) ∧
      (∀ U ∈ aas.unauth t,
        Filter.Tendsto (fun n ↦ secrecyLeakage p (strat n) aas t U) Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun n ↦ uniformityDeficit p (strat n) aas t) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ aasDefect p aas R n (strat n)) Filter.atTop (nhds 0) := by
  unfold aasDefect
  refine tendsto_finset_sum_zero Finset.univ fun t _ ↦ ?_
  obtain ⟨hRate, hErr, hSec, hUnif⟩ := hstrat t
  have hAbs : Filter.Tendsto (fun n ↦ |(strat n).secretRate t - R t|)
      Filter.atTop (nhds 0) := tendsto_iff_norm_sub_tendsto_zero.mp hRate
  have hErrSum := tendsto_finset_sum_zero (aas.auth t) fun A hA ↦ hErr A hA
  have hSecSum := tendsto_finset_sum_zero (aas.unauth t) fun U hU ↦ hSec U hU
  simpa using ((hAbs.add hUnif).add hErrSum).add hSecSum

private lemma isAchievableAASRateTuple_of_tendsto_aasDefect_zero
    [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    {p : PMF (Y × (∀ l : L, X l))} {aas : AdditiveAccessStructure L T} {R : Fin T → ℝ}
    (strat : ∀ n : ℕ, AASStrategy L T Y X n)
    (hd : Filter.Tendsto (fun n ↦ aasDefect p aas R n (strat n)) Filter.atTop (nhds 0)) :
    IsAchievableAASRateTuple p aas R := by
  rw [isAchievableAASRateTuple_iff]
  refine ⟨strat, fun t ↦ ?_⟩
  have hstep := fun n ↦ aasDefect_step_le p aas R n (strat n) t
  have hErr_nn := fun n ↦ Finset.sum_nonneg fun A (_ : A ∈ aas.auth t) ↦
    decodingErrorProb_nonneg p (strat n) aas t A
  have hSec_nn := fun n ↦ Finset.sum_nonneg fun U (_ : U ∈ aas.unauth t) ↦
    secrecyLeakage_nonneg p (strat n) aas t U
  have hUnif_nn := fun n ↦ uniformityDeficit_nonneg p (strat n) aas t
  have hAbs_nn := fun n ↦ abs_nonneg ((strat n).secretRate t - R t)
  have hRate : Filter.Tendsto (fun n ↦ (strat n).secretRate t) Filter.atTop (nhds (R t)) := by
    have hAbs : Filter.Tendsto (fun n ↦ |(strat n).secretRate t - R t|)
        Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd hAbs_nn
        (fun n ↦ by linarith [hstep n, hErr_nn n, hSec_nn n, hUnif_nn n])
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mpr hAbs)
  have hUnif : Filter.Tendsto (fun n ↦ uniformityDeficit p (strat n) aas t)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd hUnif_nn
      (fun n ↦ by linarith [hstep n, hErr_nn n, hSec_nn n, hAbs_nn n])
  have hErr : ∀ A ∈ aas.auth t,
      Filter.Tendsto (fun n ↦ decodingErrorProb p (strat n) aas t A) Filter.atTop (nhds 0) := by
    intro A hA
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun n ↦ decodingErrorProb_nonneg p (strat n) aas t A) (fun n ↦ ?_)
    have hA_le := Finset.single_le_sum
      (fun A' _ ↦ decodingErrorProb_nonneg p (strat n) aas t A') hA
    linarith [hstep n, hA_le, hSec_nn n, hUnif_nn n, hAbs_nn n]
  have hSec : ∀ U ∈ aas.unauth t,
      Filter.Tendsto (fun n ↦ secrecyLeakage p (strat n) aas t U) Filter.atTop (nhds 0) := by
    intro U hU
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun n ↦ secrecyLeakage_nonneg p (strat n) aas t U) (fun n ↦ ?_)
    have hU_le := Finset.single_le_sum
      (fun U' _ ↦ secrecyLeakage_nonneg p (strat n) aas t U') hU
    linarith [hstep n, hU_le, hErr_nn n, hUnif_nn n, hAbs_nn n]
  exact ⟨hRate, hErr, hSec, hUnif⟩

/-- **Topological closure of achievable AAS rate tuples**: if a rate tuple $R$ can be uniformly
approximated to within any tolerance $\eta > 0$ by achievable rate tuples $R'$, then $R$ itself is
achievable. -/
theorem isAchievableAASRateTuple_of_forall_pos_exists
    [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T) (R : Fin T → ℝ)
    (happrox : ∀ η > 0, ∃ R' : Fin T → ℝ,
      IsAchievableAASRateTuple p aas R' ∧ ∀ t : Fin T, |R' t - R t| ≤ η) :
    IsAchievableAASRateTuple p aas R := by
  let I (n : ℕ) : ℝ := sInf (Set.range (aasDefect p aas R n))
  have hne (n : ℕ) : (Set.range (aasDefect p aas R n)).Nonempty :=
    ⟨aasDefect p aas R n (trivialAASStrategy L T Y X n),
      trivialAASStrategy L T Y X n, rfl⟩
  have hbdd (n : ℕ) : BddBelow (Set.range (aasDefect p aas R n)) :=
    ⟨0, fun _ ⟨s, hs⟩ ↦ hs ▸ aasDefect_nonneg p aas R n s⟩
  have hex (n : ℕ) : ∃ s : AASStrategy L T Y X n,
      aasDefect p aas R n s < I n + 1 / ((n : ℝ) + 1) := by
    have h1n_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_lt_of_csInf_lt (hne n)
      (lt_add_of_pos_right (I n) h1n_pos)
    exact ⟨s, hs⟩
  choose strat hstrat using hex
  refine isAchievableAASRateTuple_of_tendsto_aasDefect_zero strat ?_
  rw [Metric.tendsto_atTop]
  intro γ hγ
  let η : ℝ := γ / (2 * ((T : ℝ) + 1))
  have hη : 0 < η := div_pos hγ (by positivity)
  obtain ⟨R', hR'_ach, hR'⟩ := happrox η hη
  rw [isAchievableAASRateTuple_iff] at hR'_ach
  obtain ⟨strat', hstrat'⟩ := hR'_ach
  have hd' := tendsto_aasDefect_zero_of_achievable hstrat'
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Metric.tendsto_atTop] at hd' hinv
  obtain ⟨N₁, hN₁⟩ := hd' (γ / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hinv (γ / 4) (by linarith)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n ((le_max_left N₁ N₂).trans hn)
  have h2 := hN₂ n ((le_max_right N₁ N₂).trans hn)
  have h1n_nn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (aasDefect_nonneg p aas R' n (strat' n))] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h1n_nn] at h2
  have hI_le : I n ≤ aasDefect p aas R' n (strat' n) + (T : ℝ) * η :=
    (csInf_le (hbdd n) ⟨strat' n, rfl⟩).trans
      (aasDefect_le_add_of_rate_approx p aas hR' n (strat' n))
  have hTη : (T : ℝ) * η < γ / 2 := by
    dsimp only [η]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((T : ℝ) + 1))]
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (aasDefect_nonneg p aas R n (strat n))]
  linarith [hstrat n, hI_le, h1, h2, hTη]

/-- A strategy with key cardinality `1` at step `t` has zero secret uniformity deficit. -/
theorem uniformityDeficit_eq_zero_of_keyCard_eq_one
    [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    {n : ℕ} (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (hcard : strat.keyCard t = 1) :
    uniformityDeficit p strat aas t = 0 := by
  refine le_antisymm ?_ (uniformityDeficit_nonneg p strat aas t)
  have hlog : Real.log (strat.keyCard t : ℝ) = 0 := by rw [hcard, Nat.cast_one, Real.log_one]
  have hent : 0 ≤ shannonEntropyRVReal (strat.secretRV aas t) (dmsBlockPMF p n).toMeasure := by
    rw [shannonEntropyRVReal_def]; exact shannonEntropyReal_nonneg _
  rw [uniformityDeficit_def, hlog]
  linarith

/-- A strategy with key cardinality `1` at step `t` has zero secrecy leakage to any coalition
`U`. -/
theorem secrecyLeakage_eq_zero_of_keyCard_eq_one
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Finite (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    {n : ℕ} (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (U : Finset L)
    (hcard : strat.keyCard t = 1) :
    secrecyLeakage p strat aas t U = 0 := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : ∀ l, Fintype (X l) := fun l ↦ Fintype.ofFinite (X l)
  refine le_antisymm ?_ (secrecyLeakage_nonneg p strat aas t U)
  have hS := (strat.measurable_secretRV aas t).aemeasurable (μ := (dmsBlockPMF p n).toMeasure)
  have hMU := ((strat.measurable_msgHistoryRV aas t).prodMk
    (measurable_dmsBlockCoalitionRV n U)).aemeasurable (μ := (dmsBlockPMF p n).toMeasure)
  rw [secrecyLeakage_def, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hS hMU]
  have hcond : 0 ≤ condEntropyRVReal (strat.secretRV aas t)
      (fun ω ↦ (strat.msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω))
      (dmsBlockPMF p n).toMeasure :=
    condEntropyRVReal_nonneg _ _ _
  have hlog : Real.log (Fintype.card (Fin (strat.keyCard t)) : ℝ) = 0 := by
    rw [Fintype.card_fin, hcard, Nat.cast_one, Real.log_one]
  have hent : shannonEntropyRVReal (strat.secretRV aas t) (dmsBlockPMF p n).toMeasure ≤ 0 := by
    rw [shannonEntropyRVReal_def, ← hlog]
    exact shannonEntropyReal_le_log_card _
  linarith

private def cardOfExp (x : ℝ) : ℕ := max 1 ⌈Real.exp x⌉₊

private instance instNeZero_cardOfExp (x : ℝ) : NeZero (cardOfExp x) :=
  ⟨Nat.ne_of_gt (Nat.le_max_left 1 ⌈Real.exp x⌉₊)⟩

private lemma cardOfExp_pos (x : ℝ) : 0 < cardOfExp x := Nat.le_max_left 1 ⌈Real.exp x⌉₊

@[simp] private lemma cardOfExp_zero : cardOfExp 0 = 1 := by simp [cardOfExp]

private lemma exp_le_cardOfExp {x : ℝ} : Real.exp x ≤ (cardOfExp x : ℝ) :=
  (Nat.le_ceil (Real.exp x)).trans (Nat.cast_le.mpr (Nat.le_max_right 1 ⌈Real.exp x⌉₊))

private lemma cardOfExp_le_two_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    (cardOfExp x : ℝ) ≤ 2 * Real.exp x := by
  have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have hceil : 1 ≤ ⌈Real.exp x⌉₊ :=
    Nat.one_le_cast.mp (h1.trans (Nat.le_ceil (Real.exp x)))
  rw [cardOfExp, max_eq_right hceil]
  linarith [(Nat.ceil_lt_add_one (Real.exp_nonneg x)).le]

private lemma log_cardOfExp_le {x : ℝ} (hx : 0 ≤ x) :
    Real.log (cardOfExp x : ℝ) ≤ Real.log 2 + x := by
  have hpos : (0 : ℝ) < (cardOfExp x : ℝ) := Nat.cast_pos.mpr (cardOfExp_pos x)
  calc Real.log (cardOfExp x : ℝ)
      ≤ Real.log (2 * Real.exp x) := Real.log_le_log hpos (cardOfExp_le_two_mul_exp hx)
    _ = Real.log 2 + x := by rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne', Real.log_exp]

private lemma tendsto_log_cardOfExp_div {a : ℝ} (ha : 0 ≤ a) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (cardOfExp ((n : ℝ) * a) : ℝ) / (n : ℝ))
      Filter.atTop (nhds a) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hhigh : Filter.Tendsto (fun n : ℕ ↦ a + Real.log 2 * ((n : ℝ))⁻¹)
      Filter.atTop (nhds a) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog : (n : ℝ) * a ≤ Real.log (cardOfExp ((n : ℝ) * a) : ℝ) := by
      simpa using Real.log_le_log (Real.exp_pos ((n : ℝ) * a))
        (exp_le_cardOfExp (x := (n : ℝ) * a))
    exact (le_div_iff₀' hn_pos).mpr hlog
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog := log_cardOfExp_le (mul_nonneg hn_pos.le ha)
    calc Real.log (cardOfExp ((n : ℝ) * a) : ℝ) / (n : ℝ)
        ≤ (Real.log 2 + (n : ℝ) * a) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog hn_pos.le
      _ = a + Real.log 2 * ((n : ℝ))⁻¹ := by
          have := hn_pos.ne'; field_simp; ring

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) Filter.atTop (nhds 0) := by
  have hinv0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun n : ℕ ↦ c⁻¹ * ((n : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hinv0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcn_pos : 0 < c * (n : ℝ) := mul_pos hc hn_pos
  have hexp : c * (n : ℝ) ≤ Real.exp (c * (n : ℝ)) := by
    linarith [Real.add_one_le_exp (c * (n : ℝ))]
  rw [neg_mul, Real.exp_neg, ← mul_inv]
  exact inv_anti₀ hcn_pos hexp

private lemma tendsto_mul_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c * (n : ℝ))) Filter.atTop (nhds 0) := by
  have hinv0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (4 / c ^ 2) * ((n : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hinv0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Filter.Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have half_nn : 0 ≤ c * (n : ℝ) / 2 := by positivity
  have half_le : c * (n : ℝ) / 2 ≤ Real.exp (c * (n : ℝ) / 2) := by
    linarith [Real.add_one_le_exp (c * (n : ℝ) / 2)]
  have hsq : (c * (n : ℝ) / 2) ^ 2 ≤ Real.exp (c * (n : ℝ)) := by
    calc (c * (n : ℝ) / 2) ^ 2
        ≤ (Real.exp (c * (n : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ half_nn half_le 2
      _ = Real.exp (c * (n : ℝ)) := by rw [sq, ← Real.exp_add, add_halves]
  have hsq_pos : 0 < (c * (n : ℝ) / 2) ^ 2 := by positivity
  calc (n : ℝ) * Real.exp (-c * (n : ℝ))
      = (n : ℝ) * (Real.exp (c * (n : ℝ)))⁻¹ := by rw [neg_mul, Real.exp_neg]
    _ ≤ (n : ℝ) * ((c * (n : ℝ) / 2) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hsq_pos hsq) hn_pos.le
    _ = (4 / c ^ 2) * ((n : ℝ))⁻¹ := by
        have := hc.ne'; have := hn_pos.ne'; field_simp; ring

private lemma sum_telescoping_fin (f : Fin T → ℝ) (t : Fin T) :
    (∑ i : {i : Fin T // i ≤ t},
      (if _ : i.1.val = 0 then f i.1 else f i.1 - f ⟨i.1.val - 1, by omega⟩)) = f t := by
  let mInc (i : Fin T) : ℝ :=
    if _ : i.val = 0 then f i else f i - f ⟨i.val - 1, by omega⟩
  have hsub : (∑ i : {i : Fin T // i ≤ t}, mInc i.1) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.val ≤ t.val), mInc i :=
    (Finset.sum_subtype (Finset.univ.filter (fun i : Fin T ↦ i.val ≤ t.val))
      (fun _ ↦ by simp) mInc).symm
  rw [hsub]
  have hrec : ∀ (k : ℕ) (hk : k < T),
      (∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.val ≤ k), mInc i) = f ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hset : Finset.univ.filter (fun i : Fin T ↦ i.val ≤ 0) = {⟨0, hk⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [hset, Finset.sum_singleton]
      dsimp only [mInc]
      rw [dite_eq_left rfl]
    | succ k ih =>
      intro hk1
      have hk : k < T := Nat.lt_of_succ_lt hk1
      have hset : Finset.univ.filter (fun i : Fin T ↦ i.val ≤ k + 1) =
          insert (⟨k + 1, hk1⟩ : Fin T)
            (Finset.univ.filter (fun i : Fin T ↦ i.val ≤ k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨k + 1, hk1⟩ : Fin T) ∉
          Finset.univ.filter (fun i : Fin T ↦ i.val ≤ k) := by simp
      rw [hset, Finset.sum_insert hnot, ih hk]
      dsimp only [mInc]
      rw [dite_eq_right (Nat.succ_ne_zero k)]
      simp
  exact hrec t.val t.isLt

private lemma exists_typicalityDelta_linear_bound [DecidableEq L] [Fintype Y]
    [∀ l, Fintype (X l)] (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T) :
    ∃ M_H : ℝ, 0 ≤ M_H ∧
      (∀ (t : Fin T) {A : Finset L}, A ∈ aas.auth t → ∀ {ε : ℝ}, 0 ≤ ε →
        typicalityDelta (dmsCoalitionDealerPMF p A) ε ≤ M_H * ε) ∧
      (∀ (t : Fin T) {U : Finset L}, U ∈ aas.unauth t → ∀ {ε : ℝ}, 0 ≤ ε →
        typicalityDelta (dmsCoalitionDealerPMF p U) ε ≤ M_H * ε) := by
  let cSlack (S : Finset L) : ℝ :=
    pmfShannonEntropyReal (dmsCoalitionDealerPMF p S) +
      pmfShannonEntropyReal ((dmsCoalitionDealerPMF p S).map Prod.fst)
  have hcSlack_nn (S : Finset L) : 0 ≤ cSlack S :=
    add_nonneg (pmfShannonEntropyReal_nonneg _) (pmfShannonEntropyReal_nonneg _)
  let M_H : ℝ :=
    ∑ t : Fin T, ((∑ A ∈ aas.auth t, cSlack A) + (∑ U ∈ aas.unauth t, cSlack U))
  have hstep_le_MH (t : Fin T) :
      (∑ A ∈ aas.auth t, cSlack A) + (∑ U ∈ aas.unauth t, cSlack U) ≤ M_H :=
    Finset.single_le_sum (fun t' _ ↦ add_nonneg
      (Finset.sum_nonneg fun A' _ ↦ hcSlack_nn A')
      (Finset.sum_nonneg fun U' _ ↦ hcSlack_nn U')) (Finset.mem_univ t)
  refine ⟨M_H, Finset.sum_nonneg fun t _ ↦ add_nonneg
    (Finset.sum_nonneg fun A _ ↦ hcSlack_nn A)
    (Finset.sum_nonneg fun U _ ↦ hcSlack_nn U), fun t {A} hA {ε} hε ↦ ?_,
    fun t {U} hUt {ε} hε ↦ ?_⟩
  · rw [typicalityDelta_def, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hε
    have h1 := Finset.single_le_sum (fun A' _ ↦ hcSlack_nn A') hA
    have h2 := hstep_le_MH t
    have h3 := Finset.sum_nonneg fun U' (_ : U' ∈ aas.unauth t) ↦ hcSlack_nn U'
    linarith
  · rw [typicalityDelta_def, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hε
    have h1 := Finset.single_le_sum (fun U' _ ↦ hcSlack_nn U') hUt
    have h2 := hstep_le_MH t
    have h3 := Finset.sum_nonneg fun A' (_ : A' ∈ aas.auth t) ↦ hcSlack_nn A'
    linarith

private lemma avg_fst_eq' {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂] [Nonempty α₂] (f : α₁ → ℝ) :
    ((Fintype.card (α₁ × α₂) : ℝ)⁻¹) * ∑ p : α₁ × α₂, f p.1 =
      ((Fintype.card α₁ : ℝ)⁻¹) * ∑ a : α₁, f a := by
  have h2 : (Fintype.card α₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ h2]

private lemma avg_stepEncodings_eq' [Fintype Y] [DecidableEq Y]
    {n : ℕ} (keyCard msgCard : Fin T → ℕ) [∀ t, NeZero (keyCard t)] [∀ t, NeZero (msgCard t)]
    (t : Fin T) (Ψ : ((Fin n → Y) → ∀ i : {i : Fin T // i ≤ t}, Fin (msgCard i.1)) →
      ((Fin n → Y) → Fin (keyCard t)) → ℝ) :
    ((Fintype.card ((∀ i : Fin T, (Fin n → Y) → Fin (msgCard i)) ×
        (∀ i : Fin T, (Fin n → Y) → Fin (keyCard i))) : ℝ)⁻¹) *
      ∑ gh : (∀ i : Fin T, (Fin n → Y) → Fin (msgCard i)) ×
          (∀ i : Fin T, (Fin n → Y) → Fin (keyCard i)),
        Ψ (fun y (i : {i : Fin T // i ≤ t}) ↦ gh.1 i.1 y) (gh.2 t) =
    ((Fintype.card (((Fin n → Y) → ∀ i : {i : Fin T // i ≤ t}, Fin (msgCard i.1)) ×
        ((Fin n → Y) → Fin (keyCard t))) : ℝ)⁻¹) *
      ∑ gh' : ((Fin n → Y) → ∀ i : {i : Fin T // i ≤ t}, Fin (msgCard i.1)) ×
          ((Fin n → Y) → Fin (keyCard t)), Ψ gh'.1 gh'.2 := by
  let eG := (Equiv.piEquivPiSubtypeProd (fun i : Fin T ↦ i ≤ t)
    (fun i ↦ (Fin n → Y) → Fin (msgCard i))).trans
    (Equiv.prodCongrLeft fun _ ↦ Equiv.piComm
      (fun (i : {x : Fin T // x ≤ t}) (_ : Fin n → Y) ↦ Fin (msgCard i.1)))
  let eH := Equiv.piSplitAt t (fun i : Fin T ↦ (Fin n → Y) → Fin (keyCard i))
  let e := (Equiv.prodCongr eG eH).trans (Equiv.prodProdProdComm _ _ _ _)
  have hsum : (∑ gh : (∀ i : Fin T, (Fin n → Y) → Fin (msgCard i)) ×
      (∀ i : Fin T, (Fin n → Y) → Fin (keyCard i)),
      Ψ (fun y (i : {i : Fin T // i ≤ t}) ↦ gh.1 i.1 y) (gh.2 t)) = _ :=
    e.sum_comp (fun p ↦ Function.uncurry Ψ p.1)
  rw [Fintype.card_congr e, hsum, avg_fst_eq' (Function.uncurry Ψ)]; rfl

private lemma exists_le_of_avg_le' {Ω : Type*} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ} {B : ℝ}
    (h : ((Fintype.card Ω : ℝ)⁻¹) * ∑ ω : Ω, f ω ≤ B) : ∃ ω : Ω, f ω ≤ B := by
  by_contra! hgt
  have hpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (Fintype.card Ω : ℝ) * B < ∑ ω : Ω, f ω := by
    calc (Fintype.card Ω : ℝ) * B
        = ∑ _ω : Ω, B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < ∑ ω : Ω, f ω := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ ↦ hgt ω
  linarith [(inv_mul_le_iff₀ hpos).mp h]

private lemma exists_good_strategyOfEncodings_filtered [DecidableEq L]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    {n : ℕ} (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (activeUnauth : Fin T → Finset (Finset L)) (ε : ℝ)
    (keyCard msgCard : Fin T → ℕ) [∀ t, NeZero (keyCard t)] [∀ t, NeZero (msgCard t)] :
    ∃ (g : ∀ t : Fin T, (Fin n → Y) → Fin (msgCard t))
      (h : ∀ t : Fin T, (Fin n → Y) → Fin (keyCard t)),
      (∑ t : Fin T, ((∑ A ∈ aas.auth t,
          decodingErrorProb p (strategyOfEncodings p ε keyCard msgCard g h) aas t A) +
        (∑ U ∈ activeUnauth t,
          jointUniformDist p aas (strategyOfEncodings p ε keyCard msgCard g h) t U))) ≤
      ∑ t : Fin T, ((∑ A ∈ aas.auth t, (atypicalProb (dmsCoalitionDealerPMF p A) n ε +
        ((∏ i : {i : Fin T // i ≤ t}, (msgCard i.1 : ℝ)))⁻¹ * Real.exp ((n : ℝ) *
          (dmsCondEntropy p A + typicalityDelta (dmsCoalitionDealerPMF p A) ε)))) +
        (∑ U ∈ activeUnauth t, (Real.sqrt ((∏ i : {i : Fin T // i ≤ t}, (msgCard i.1 : ℝ)) *
          (keyCard t : ℝ) * Real.exp (-(n : ℝ) * (dmsCondEntropy p U -
            3 * typicalityDelta (dmsCoalitionDealerPMF p U) ε))) +
          2 * atypicalProb (dmsCoalitionDealerPMF p U) n ε))) := by
  have ⟨⟨g, h⟩, hgh⟩ : ∃ gh : (∀ t : Fin T, (Fin n → Y) → Fin (msgCard t)) ×
      (∀ t : Fin T, (Fin n → Y) → Fin (keyCard t)),
      (∑ t : Fin T, ((∑ A ∈ aas.auth t,
          seqDecodingErrorProb p n ε A (fun y (i : {i : Fin T // i ≤ t}) ↦ gh.1 i.1 y)) +
        (∑ U ∈ activeUnauth t,
          pmfVariationalDist
            (jointMSU p n U (fun y (i : {i : Fin T // i ≤ t}) ↦ gh.1 i.1 y) (gh.2 t))
            ((PMF.uniformFintype
                ((∀ i : {i : Fin T // i ≤ t}, Fin (msgCard i.1)) × Fin (keyCard t))).prod
              ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U)))))) ≤
      ∑ t : Fin T, ((∑ A ∈ aas.auth t, (atypicalProb (dmsCoalitionDealerPMF p A) n ε +
        ((∏ i : {i : Fin T // i ≤ t}, (msgCard i.1 : ℝ)))⁻¹ * Real.exp ((n : ℝ) *
          (dmsCondEntropy p A + typicalityDelta (dmsCoalitionDealerPMF p A) ε)))) +
        (∑ U ∈ activeUnauth t, (Real.sqrt ((∏ i : {i : Fin T // i ≤ t}, (msgCard i.1 : ℝ)) *
          (keyCard t : ℝ) * Real.exp (-(n : ℝ) * (dmsCondEntropy p U -
            3 * typicalityDelta (dmsCoalitionDealerPMF p U) ε))) +
          2 * atypicalProb (dmsCoalitionDealerPMF p U) n ε))) := by
    refine exists_le_of_avg_le' ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [Finset.sum_add_distrib, mul_add, Finset.sum_comm, Finset.mul_sum,
      Finset.sum_comm (s := Finset.univ) (t := activeUnauth t), Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun A _ ↦ ?_) (Finset.sum_le_sum fun U _ ↦ ?_)
    · rw [avg_stepEncodings_eq' keyCard msgCard t (fun G _ ↦ seqDecodingErrorProb p n ε A G),
        avg_fst_eq']
      simpa [Fintype.card_pi, Fintype.card_fin] using
        avg_seqDecodingErrorProb_le (M := ∀ i : {i : Fin T // i ≤ t}, Fin (msgCard i.1)) p n ε A
    · rw [avg_stepEncodings_eq' keyCard msgCard t (fun G H ↦ pmfVariationalDist (jointMSU p n U G H)
        ((PMF.uniformFintype
            ((∀ i : {i : Fin T // i ≤ t}, Fin (msgCard i.1)) × Fin (keyCard t))).prod
          ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U))))]
      simpa [Fintype.card_pi, Fintype.card_fin] using
        avg_pmfVariationalDist_jointMSU_le (M := ∀ i : {i : Fin T // i ≤ t}, Fin (msgCard i.1))
          (S := Fin (keyCard t)) p n ε U
  refine ⟨g, h, (Finset.sum_le_sum fun t _ ↦ add_le_add
    (Finset.sum_le_sum fun A _ ↦
      decodingErrorProb_strategyOfEncodings_le p ε keyCard msgCard g h aas t A)
    (le_of_eq (Finset.sum_congr rfl fun U _ ↦ ?_))).trans hgh⟩
  simp only [jointUniformDist, strategyOfEncodings_msgHistoryRV, strategyOfEncodings_secretRV,
    jointMSU_def]; rfl

/-- Vanishing of `n * jointUniformDist` implies vanishing of `secrecyLeakage` (Section IV-C,
Eq. (25)). -/
theorem tendsto_secrecyLeakage_zero_of_variationalDist [DecidableEq L]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (strat : ∀ n : ℕ, AASStrategy L T Y X n) (t : Fin T) (U : Finset L)
    {C₀ C₁ : ℝ}
    (hlog : ∀ n : ℕ,
      Real.log (Fintype.card
        (Fin ((strat n).keyCard t) ×
          ((∀ i : {i : Fin T // i ≤ t}, Fin ((strat n).msgCard i.1)) ×
            (Fin n → ∀ l : U, X l.1))) : ℝ) ≤ C₀ + C₁ * (n : ℝ))
    (hV_zero : Filter.Tendsto (fun n : ℕ ↦ jointUniformDist p aas (strat n) t U)
      Filter.atTop (nhds 0))
    (hnV_zero : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * jointUniformDist p aas (strat n) t U)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ secrecyLeakage p (strat n) aas t U) Filter.atTop (nhds 0) := by
  obtain ⟨ω₀, _⟩ := p.support_nonempty
  have hne : Nonempty (∀ l : U, X l.1) := ⟨dmsCoalitionRV U ω₀⟩
  let dReord (n : ℕ) : ℝ :=
    pmfVariationalDist
      ((dmsBlockPMF p n).map fun ω ↦
        ((strat n).secretRV aas t ω,
          ((strat n).msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω)))
      (((dmsBlockPMF p n).map ((strat n).secretRV aas t)).prod
        ((dmsBlockPMF p n).map fun ω ↦
          ((strat n).msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω)))
  have hdReord_le (n : ℕ) : dReord n ≤ 3 * jointUniformDist p aas (strat n) t U := by
    let p_MSU := (dmsBlockPMF p n).map fun ω ↦
      (((strat n).msgHistoryRV aas t ω, (strat n).secretRV aas t ω),
        dmsBlockCoalitionRV n U ω)
    have h1 : p_MSU.map (fun x ↦ (x.1.2, (x.1.1, x.2))) =
        (dmsBlockPMF p n).map fun ω ↦
          ((strat n).secretRV aas t ω,
            ((strat n).msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω)) := by
      rw [PMF.map_comp]; rfl
    have h2 : p_MSU.map (fun x ↦ x.1.2) =
        (dmsBlockPMF p n).map ((strat n).secretRV aas t) := by rw [PMF.map_comp]; rfl
    have h3 : p_MSU.map (fun x ↦ (x.1.1, x.2)) =
        (dmsBlockPMF p n).map fun ω ↦
          ((strat n).msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω) := by
      rw [PMF.map_comp]; rfl
    have h4 : p_MSU.map Prod.snd =
        (dmsBlockPMF p n).map (dmsBlockCoalitionRV n U) := by rw [PMF.map_comp]; rfl
    have hbound := pmfVariationalDist_reordered_le_three_mul p_MSU
    rwa [h1, h2, h3, h4] at hbound
  have h3V_zero : Filter.Tendsto (fun n : ℕ ↦ 3 * jointUniformDist p aas (strat n) t U)
      Filter.atTop (nhds 0) := by
    rw [← mul_zero (3 : ℝ)]
    exact (tendsto_const_nhds (x := (3 : ℝ))).mul hV_zero
  have hdReord_zero : Filter.Tendsto dReord Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3V_zero
      (fun _ ↦ pmfVariationalDist_nonneg _ _) hdReord_le
  have h3nV_zero : Filter.Tendsto
      (fun n : ℕ ↦ 3 * ((n : ℝ) * jointUniformDist p aas (strat n) t U))
      Filter.atTop (nhds 0) := by
    rw [← mul_zero (3 : ℝ)]
    exact (tendsto_const_nhds (x := (3 : ℝ))).mul hnV_zero
  have hndReord_zero : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * dReord n)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3nV_zero
      (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (pmfVariationalDist_nonneg _ _))
      (fun n ↦ by
        calc (n : ℝ) * dReord n ≤ (n : ℝ) * (3 * jointUniformDist p aas (strat n) t U) :=
              mul_le_mul_of_nonneg_left (hdReord_le n) (Nat.cast_nonneg n)
          _ = 3 * ((n : ℝ) * jointUniformDist p aas (strat n) t U) := by ring)
  have hneg_zero : Filter.Tendsto (fun n : ℕ ↦ Real.negMulLog (dReord n))
      Filter.atTop (nhds 0) := by
    rw [← Real.negMulLog_zero]
    exact (Real.continuous_negMulLog.tendsto 0).comp hdReord_zero
  have hupper_zero : Filter.Tendsto
      (fun n : ℕ ↦ (C₀ + 1) * dReord n + C₁ * ((n : ℝ) * dReord n) +
        Real.negMulLog (dReord n))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (C₀ + 1) * dReord n) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hdReord_zero
    have h2 : Filter.Tendsto (fun n : ℕ ↦ C₁ * ((n : ℝ) * dReord n))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hndReord_zero
    simpa using (h1.add h2).add hneg_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_zero
    (fun n ↦ secrecyLeakage_nonneg p (strat n) aas t U) (fun n ↦ ?_)
  have hmi : secrecyLeakage p (strat n) aas t U ≤
      dReord n * Real.log (Fintype.card
        (Fin ((strat n).keyCard t) ×
          ((∀ i : {i : Fin T // i ≤ t}, Fin ((strat n).msgCard i.1)) ×
            (Fin n → ∀ l : U, X l.1))) : ℝ) +
        Real.negMulLog (dReord n) + dReord n := by
    rw [secrecyLeakage_def]
    exact toReal_mutualInfoRV_le_of_pmfVariationalDist (dmsBlockPMF p n)
      ((strat n).measurable_secretRV aas t)
      (((strat n).measurable_msgHistoryRV aas t).prodMk (measurable_dmsBlockCoalitionRV n U))
  have hmul : dReord n * Real.log (Fintype.card
      (Fin ((strat n).keyCard t) ×
        ((∀ i : {i : Fin T // i ≤ t}, Fin ((strat n).msgCard i.1)) ×
          (Fin n → ∀ l : U, X l.1))) : ℝ) ≤ dReord n * (C₀ + C₁ * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (hlog n) (pmfVariationalDist_nonneg _ _)
  linarith [hmi, hmul]

/-- Vanishing of `n * jointUniformDist` implies vanishing of `uniformityDeficit` (Section IV-C,
line 964). -/
theorem tendsto_uniformityDeficit_zero_of_variationalDist [DecidableEq L]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (strat : ∀ n : ℕ, AASStrategy L T Y X n) (t : Fin T) (U₀ : Finset L)
    {C₀ C₁ : ℝ}
    (hlog : ∀ n : ℕ, Real.log ((strat n).keyCard t : ℝ) ≤ C₀ + C₁ * (n : ℝ))
    (hV_zero : Filter.Tendsto (fun n : ℕ ↦ jointUniformDist p aas (strat n) t U₀)
      Filter.atTop (nhds 0))
    (hnV_zero : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * jointUniformDist p aas (strat n) t U₀)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ uniformityDeficit p (strat n) aas t) Filter.atTop (nhds 0) := by
  let dS (n : ℕ) : ℝ :=
    pmfVariationalDist ((dmsBlockPMF p n).map ((strat n).secretRV aas t))
      (PMF.uniformFintype (Fin ((strat n).keyCard t)))
  have hdS_le (n : ℕ) : dS n ≤ jointUniformDist p aas (strat n) t U₀ := by
    let p_MSU := (dmsBlockPMF p n).map fun ω ↦
      (((strat n).msgHistoryRV aas t ω, (strat n).secretRV aas t ω),
        dmsBlockCoalitionRV n U₀ ω)
    have h1 : p_MSU.map (fun x ↦ x.1.2) =
        (dmsBlockPMF p n).map ((strat n).secretRV aas t) := by rw [PMF.map_comp]; rfl
    have h2 : p_MSU.map Prod.snd =
        (dmsBlockPMF p n).map (dmsBlockCoalitionRV n U₀) := by rw [PMF.map_comp]; rfl
    have hbound := pmfVariationalDist_marginal_snd_fst_le p_MSU
    rwa [h1, h2] at hbound
  have hdS_zero : Filter.Tendsto dS Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hV_zero
      (fun _ ↦ pmfVariationalDist_nonneg _ _) hdS_le
  have hndS_zero : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * dS n) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnV_zero
      (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (pmfVariationalDist_nonneg _ _))
      (fun n ↦ mul_le_mul_of_nonneg_left (hdS_le n) (Nat.cast_nonneg n))
  have hneg_zero : Filter.Tendsto (fun n : ℕ ↦ Real.negMulLog (dS n))
      Filter.atTop (nhds 0) := by
    rw [← Real.negMulLog_zero]
    exact (Real.continuous_negMulLog.tendsto 0).comp hdS_zero
  have hupper_zero : Filter.Tendsto
      (fun n : ℕ ↦ (C₀ + 1) * dS n + C₁ * ((n : ℝ) * dS n) + Real.negMulLog (dS n))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (C₀ + 1) * dS n) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hdS_zero
    have h2 : Filter.Tendsto (fun n : ℕ ↦ C₁ * ((n : ℝ) * dS n)) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hndS_zero
    simpa using (h1.add h2).add hneg_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_zero
    (fun n ↦ uniformityDeficit_nonneg p (strat n) aas t) (fun n ↦ ?_)
  have hent : shannonEntropyRVReal ((strat n).secretRV aas t) (dmsBlockPMF p n).toMeasure =
      pmfShannonEntropyReal ((dmsBlockPMF p n).map ((strat n).secretRV aas t)) := by
    rw [shannonEntropyRVReal_def,
      PMF.toMeasure_map _ _ ((strat n).measurable_secretRV aas t),
      shannonEntropyReal_toMeasure]
  have hdef_le : uniformityDeficit p (strat n) aas t ≤
      dS n * Real.log ((strat n).keyCard t : ℝ) + Real.negMulLog (dS n) + dS n := by
    rw [uniformityDeficit_def, hent]
    simpa [Fintype.card_fin] using
      log_card_sub_pmfShannonEntropyReal_le ((dmsBlockPMF p n).map ((strat n).secretRV aas t))
  have hmul : dS n * Real.log ((strat n).keyCard t : ℝ) ≤ dS n * (C₀ + C₁ * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (hlog n) (pmfVariationalDist_nonneg _ _)
  linarith [hdef_le, hmul]

/-- **Achievability of any rate tuple strictly inside the positive conditional entropy gap**:
if every time-step rate $r_t$ satisfies either $r_t = 0$ or
$0 < r_t < \mathrm{achievableAASRateAt}(p, \mathrm{aas}, t, h_{U_t})$ for a witness
$h_{U_t} : (\mathrm{aas.unauth}\;t).\mathrm{Nonempty}$, then $r$ is achievable. -/
theorem isAchievableAASRateTuple_of_strict_gap
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (r : Fin T → ℝ)
    (hr : ∀ t : Fin T, r t = 0 ∨
      ∃ hUt : (aas.unauth t).Nonempty, 0 < r t ∧ r t < achievableAASRateAt p aas t hUt) :
    IsAchievableAASRateTuple p aas r := by
  classical
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · rw [isAchievableAASRateTuple_iff]
    exact ⟨fun n ↦ trivialAASStrategy L 0 Y X n, fun t ↦ Fin.elim0 t⟩
  have hr_nonneg (t : Fin T) : 0 ≤ r t := by
    rcases hr t with h0 | ⟨_, hpos, _⟩
    · exact h0.symm.le
    · exact hpos.le
  have hr_eq_zero_of_not_pos {t : Fin T} (ht : ¬ 0 < r t) : r t = 0 :=
    le_antisymm (not_lt.mp ht) (hr_nonneg t)
  have hEx_of_pos {t : Fin T} (ht : 0 < r t) :
      ∃ hUt : (aas.unauth t).Nonempty, 0 < r t ∧ r t < achievableAASRateAt p aas t hUt :=
    (hr t).resolve_left ht.ne'
  obtain ⟨M_H, hMH_nn, hdelta_auth, hdelta_unauth⟩ :=
    exists_typicalityDelta_linear_bound p aas
  let gap (t : Fin T) : ℝ :=
    if ht : 0 < r t then achievableAASRateAt p aas t (Classical.choose (hEx_of_pos ht)) - r t
    else 1
  have hgap_pos (t : Fin T) : 0 < gap t := by
    dsimp only [gap]; split_ifs with ht
    · exact sub_pos.mpr (Classical.choose_spec (hEx_of_pos ht)).2
    · exact zero_lt_one
  have huniv_ne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT_pos⟩, Finset.mem_univ _⟩
  let minGap : ℝ := Finset.univ.inf' huniv_ne gap
  have hminGap_pos : 0 < minGap := (Finset.lt_inf'_iff huniv_ne).mpr fun t _ ↦ hgap_pos t
  have hminGap_le (t : Fin T) : minGap ≤ gap t := Finset.inf'_le gap (Finset.mem_univ t)
  let ε : ℝ := minGap / (2 * (4 * M_H + 1))
  have hε_pos : 0 < ε := div_pos hminGap_pos (by positivity)
  have hε_eq : (4 * M_H + 1) * ε = minGap / 2 := by
    dsimp only [ε]; have : 4 * M_H + 1 ≠ 0 := by positivity
    field_simp
  let f (t : Fin T) : ℝ := maxAuthCondEntropy p aas t + (M_H + 1) * ε
  have hf_mono : Monotone f :=
    fun s t hst ↦ add_le_add (monotone_maxAuthCondEntropy p aas hst) le_rfl
  have hf_nn (t : Fin T) : 0 ≤ f t :=
    add_nonneg (maxAuthCondEntropy_nonneg p aas t) (by positivity)
  let mInc (i : Fin T) : ℝ :=
    if _ : i.val = 0 then f i else f i - f ⟨i.val - 1, by omega⟩
  have hmInc_nn (i : Fin T) : 0 ≤ mInc i := by
    dsimp only [mInc]; split_ifs with h0
    · exact hf_nn i
    · exact sub_nonneg.mpr (hf_mono (Fin.mk_le_mk.mpr (Nat.sub_le i.val 1)))
  have hmInc_sum (t : Fin T) : (∑ i : {i : Fin T // i ≤ t}, mInc i.1) = f t :=
    sum_telescoping_fin f t
  let activeUnauth (t : Fin T) : Finset (Finset L) :=
    if 0 < r t then aas.unauth t else ∅
  let msgCard (n : ℕ) (i : Fin T) : ℕ := cardOfExp ((n : ℝ) * mInc i)
  let keyCard (n : ℕ) (t : Fin T) : ℕ := cardOfExp ((n : ℝ) * r t)
  have hprod_ge (n : ℕ) (t : Fin T) :
      Real.exp ((n : ℝ) * f t) ≤ ∏ i : {i : Fin T // i ≤ t}, (msgCard n i.1 : ℝ) := by
    rw [← hmInc_sum t, Finset.mul_sum, Real.exp_sum]
    exact prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ (Real.exp_pos _).le)
      (fun _ _ ↦ exp_le_cardOfExp)
  have hprod_le (n : ℕ) (t : Fin T) :
      (∏ i : {i : Fin T // i ≤ t}, (msgCard n i.1 : ℝ)) ≤
        (2 : ℝ) ^ T * Real.exp ((n : ℝ) * f t) := by
    calc (∏ i : {i : Fin T // i ≤ t}, (msgCard n i.1 : ℝ))
        ≤ ∏ i : {i : Fin T // i ≤ t}, (2 * Real.exp ((n : ℝ) * mInc i.1)) :=
          prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ Nat.cast_nonneg _)
            (fun i _ ↦ cardOfExp_le_two_mul_exp (mul_nonneg (Nat.cast_nonneg n) (hmInc_nn i.1)))
      _ = (2 : ℝ) ^ Fintype.card {i : Fin T // i ≤ t} * Real.exp ((n : ℝ) * f t) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            ← Real.exp_sum, ← Finset.mul_sum, hmInc_sum t]
      _ ≤ (2 : ℝ) ^ T * Real.exp ((n : ℝ) * f t) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact pow_le_pow_right₀ one_le_two
            ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin T))
  let B (n : ℕ) : ℝ :=
    ∑ t : Fin T,
      ((∑ A ∈ aas.auth t,
          (atypicalProb (dmsCoalitionDealerPMF p A) n ε + Real.exp (-ε * (n : ℝ)))) +
        (∑ U ∈ activeUnauth t,
          (Real.sqrt ((2 : ℝ) ^ (T + 1)) * Real.exp (-(minGap / 4) * (n : ℝ)) +
            2 * atypicalProb (dmsCoalitionDealerPMF p U) n ε)))
  have hex_strat (n : ℕ) :
      ∃ s : AASStrategy L T Y X n,
        s.keyCard = keyCard n ∧ s.msgCard = msgCard n ∧
        (∑ t : Fin T, ((∑ A ∈ aas.auth t, decodingErrorProb p s aas t A) +
          (∑ U ∈ activeUnauth t, jointUniformDist p aas s t U))) ≤ B n := by
    obtain ⟨g, h, hgh⟩ :=
      exists_good_strategyOfEncodings_filtered p aas activeUnauth ε (keyCard n) (msgCard n)
    refine ⟨strategyOfEncodings p ε (keyCard n) (msgCard n) g h, rfl, rfl,
      hgh.trans (Finset.sum_le_sum fun t _ ↦ add_le_add
        (Finset.sum_le_sum fun A hA ↦ add_le_add le_rfl ?_)
        (Finset.sum_le_sum fun U hUt' ↦ add_le_add ?_ le_rfl))⟩
    · have hinv_le : ((∏ i : {i : Fin T // i ≤ t}, (msgCard n i.1 : ℝ)))⁻¹ ≤
          Real.exp (-(n : ℝ) * f t) := by
        rw [neg_mul, Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (hprod_ge n t)
      have hH_le : dmsCondEntropy p A + typicalityDelta (dmsCoalitionDealerPMF p A) ε ≤
          maxAuthCondEntropy p aas t + M_H * ε :=
        add_le_add (le_maxAuthCondEntropy p aas t hA) (hdelta_auth t hA hε_pos.le)
      calc ((∏ i : {i : Fin T // i ≤ t}, (msgCard n i.1 : ℝ)))⁻¹ *
            Real.exp ((n : ℝ) * (dmsCondEntropy p A +
              typicalityDelta (dmsCoalitionDealerPMF p A) ε))
          ≤ Real.exp (-(n : ℝ) * f t) *
              Real.exp ((n : ℝ) * (maxAuthCondEntropy p aas t + M_H * ε)) :=
            mul_le_mul hinv_le
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH_le (Nat.cast_nonneg n)))
              (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-ε * (n : ℝ)) := by
            rw [← Real.exp_add]; congr 1; dsimp only [f]; ring
    · have ht_pos : 0 < r t := by
        by_contra hle
        have : activeUnauth t = ∅ := ite_eq_right hle
        rw [this] at hUt'; exact Finset.notMem_empty U hUt'
      have hUt : U ∈ aas.unauth t := by
        have : activeUnauth t = aas.unauth t := ite_eq_left ht_pos
        rwa [← this]
      have hUt_ne : (aas.unauth t).Nonempty := ⟨U, hUt⟩
      have hkey_le : (keyCard n t : ℝ) ≤ 2 * Real.exp ((n : ℝ) * r t) :=
        cardOfExp_le_two_mul_exp (mul_nonneg (Nat.cast_nonneg n) (hr_nonneg t))
      have hH_ge : minUnauthCondEntropyAt p aas t hUt_ne - 3 * (M_H * ε) ≤
          dmsCondEntropy p U - 3 * typicalityDelta (dmsCoalitionDealerPMF p U) ε :=
        sub_le_sub (minUnauthCondEntropyAt_le p aas t hUt_ne hUt)
          (mul_le_mul_of_nonneg_left (hdelta_unauth t hUt hε_pos.le) (by norm_num))
      have hexp_le : f t + r t - (minUnauthCondEntropyAt p aas t hUt_ne - 3 * (M_H * ε)) ≤
          -(minGap / 2) := by
        have hgap_t : minGap ≤ achievableAASRateAt p aas t hUt_ne - r t := by
          have := hminGap_le t; dsimp only [gap] at this; rwa [dite_eq_left ht_pos] at this
        have hid : f t + r t - (minUnauthCondEntropyAt p aas t hUt_ne - 3 * (M_H * ε)) =
            (4 * M_H + 1) * ε - (achievableAASRateAt p aas t hUt_ne - r t) := by
          rw [achievableAASRateAt_def]; dsimp only [f]; ring
        linarith [hε_eq, hgap_t]
      have hprod_inside :
          (∏ i : {i : Fin T // i ≤ t}, (msgCard n i.1 : ℝ)) * (keyCard n t : ℝ) *
            Real.exp (-(n : ℝ) * (dmsCondEntropy p U -
              3 * typicalityDelta (dmsCoalitionDealerPMF p U) ε)) ≤
          (2 : ℝ) ^ (T + 1) * Real.exp (-(n : ℝ) * (minGap / 2)) := by
        calc (∏ i : {i : Fin T // i ≤ t}, (msgCard n i.1 : ℝ)) * (keyCard n t : ℝ) *
              Real.exp (-(n : ℝ) * (dmsCondEntropy p U -
                3 * typicalityDelta (dmsCoalitionDealerPMF p U) ε))
            ≤ ((2 : ℝ) ^ T * Real.exp ((n : ℝ) * f t)) * (2 * Real.exp ((n : ℝ) * r t)) *
                Real.exp (-(n : ℝ) * (minUnauthCondEntropyAt p aas t hUt_ne - 3 * (M_H * ε))) := by
              refine mul_le_mul
                (mul_le_mul (hprod_le n t) hkey_le (Nat.cast_nonneg _) (by positivity))
                (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
              nlinarith [Nat.cast_nonneg (α := ℝ) n, hH_ge]
          _ = (2 : ℝ) ^ (T + 1) *
                Real.exp ((n : ℝ) * (f t + r t -
                  (minUnauthCondEntropyAt p aas t hUt_ne - 3 * (M_H * ε)))) := by
              rw [pow_succ]
              have hexp_add : Real.exp ((n : ℝ) * f t) * Real.exp ((n : ℝ) * r t) *
                  Real.exp (-(n : ℝ) * (minUnauthCondEntropyAt p aas t hUt_ne - 3 * (M_H * ε))) =
                  Real.exp ((n : ℝ) * (f t + r t -
                    (minUnauthCondEntropyAt p aas t hUt_ne - 3 * (M_H * ε)))) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              linear_combination ((2 : ℝ) ^ T * 2) * hexp_add
          _ ≤ (2 : ℝ) ^ (T + 1) * Real.exp (-(n : ℝ) * (minGap / 2)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              nlinarith [Nat.cast_nonneg (α := ℝ) n, hexp_le]
      calc Real.sqrt ((∏ i : {i : Fin T // i ≤ t}, (msgCard n i.1 : ℝ)) * (keyCard n t : ℝ) *
            Real.exp (-(n : ℝ) * (dmsCondEntropy p U -
              3 * typicalityDelta (dmsCoalitionDealerPMF p U) ε)))
          ≤ Real.sqrt ((2 : ℝ) ^ (T + 1) * Real.exp (-(n : ℝ) * (minGap / 2))) :=
            Real.sqrt_le_sqrt hprod_inside
        _ = Real.sqrt ((2 : ℝ) ^ (T + 1)) * Real.exp (-(minGap / 4) * (n : ℝ)) := by
            rw [Real.sqrt_mul (by positivity)]
            congr 1
            have hsq : Real.exp (-(n : ℝ) * (minGap / 2)) =
                (Real.exp (-(minGap / 4) * (n : ℝ))) ^ 2 := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
  choose strat hstrat_key hstrat_msg hg_le using hex_strat
  have hB_zero : Filter.Tendsto B Filter.atTop (nhds 0) := by
    unfold B
    refine tendsto_finset_sum_zero Finset.univ fun t _ ↦ ?_
    have h1 := tendsto_finset_sum_zero (aas.auth t) fun A _ ↦ by
      simpa using (tendsto_atypicalProb_zero (dmsCoalitionDealerPMF p A) hε_pos).add
        (tendsto_exp_neg_mul_atTop hε_pos)
    have h2 := tendsto_finset_sum_zero (activeUnauth t) fun U _ ↦ by
      have hexp := (tendsto_const_nhds (x := Real.sqrt ((2 : ℝ) ^ (T + 1)))).mul
        (tendsto_exp_neg_mul_atTop (by positivity : 0 < minGap / 4))
      have hatyp := (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_atypicalProb_zero (dmsCoalitionDealerPMF p U) hε_pos)
      simpa using hexp.add hatyp
    simpa using h1.add h2
  have hnB_zero : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * B n) Filter.atTop (nhds 0) := by
    have hcongr : (fun n : ℕ ↦ (n : ℝ) * B n) = fun n : ℕ ↦
        ∑ t : Fin T,
          ((∑ A ∈ aas.auth t,
              ((n : ℝ) * atypicalProb (dmsCoalitionDealerPMF p A) n ε +
                (n : ℝ) * Real.exp (-ε * (n : ℝ)))) +
            (∑ U ∈ activeUnauth t,
              (Real.sqrt ((2 : ℝ) ^ (T + 1)) * ((n : ℝ) * Real.exp (-(minGap / 4) * (n : ℝ))) +
                2 * ((n : ℝ) * atypicalProb (dmsCoalitionDealerPMF p U) n ε)))) := by
      funext n; dsimp only [B]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun A _ ↦ by ring)
        (Finset.sum_congr rfl fun U _ ↦ by ring)
    rw [hcongr]
    refine tendsto_finset_sum_zero Finset.univ fun t _ ↦ ?_
    have h1 := tendsto_finset_sum_zero (aas.auth t) fun A _ ↦ by
      simpa using (tendsto_mul_atypicalProb_zero (dmsCoalitionDealerPMF p A) hε_pos).add
        (tendsto_mul_exp_neg_mul_atTop hε_pos)
    have h2 := tendsto_finset_sum_zero (activeUnauth t) fun U _ ↦ by
      have hexp := (tendsto_const_nhds (x := Real.sqrt ((2 : ℝ) ^ (T + 1)))).mul
        (tendsto_mul_exp_neg_mul_atTop (by positivity : 0 < minGap / 4))
      have hatyp := (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_mul_atypicalProb_zero (dmsCoalitionDealerPMF p U) hε_pos)
      simpa using hexp.add hatyp
    simpa using h1.add h2
  rw [isAchievableAASRateTuple_iff]
  refine ⟨strat, fun t ↦ ?_⟩
  have hstep_le (n : ℕ) :
      (∑ A ∈ aas.auth t, decodingErrorProb p (strat n) aas t A) +
      (∑ U ∈ activeUnauth t, jointUniformDist p aas (strat n) t U) ≤ B n :=
    (Finset.single_le_sum (fun t' _ ↦ add_nonneg
      (Finset.sum_nonneg fun A _ ↦ decodingErrorProb_nonneg p (strat n) aas t' A)
      (Finset.sum_nonneg fun U _ ↦ jointUniformDist_nonneg p aas (strat n) t' U))
      (Finset.mem_univ t)).trans (hg_le n)
  have hRate : Filter.Tendsto (fun n ↦ (strat n).secretRate t) Filter.atTop (nhds (r t)) := by
    simp_rw [AASStrategy.secretRate_def, hstrat_key]
    exact tendsto_log_cardOfExp_div (hr_nonneg t)
  have hErr : ∀ A ∈ aas.auth t,
      Filter.Tendsto (fun n ↦ decodingErrorProb p (strat n) aas t A) Filter.atTop (nhds 0) := by
    intro A hA
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_zero
      (fun n ↦ decodingErrorProb_nonneg p (strat n) aas t A) (fun n ↦ ?_)
    have hA_le := Finset.single_le_sum
      (fun A' _ ↦ decodingErrorProb_nonneg p (strat n) aas t A') hA
    have hV_nn := Finset.sum_nonneg fun U (_ : U ∈ activeUnauth t) ↦
      jointUniformDist_nonneg p aas (strat n) t U
    linarith [hA_le, hV_nn, hstep_le n]
  by_cases ht_pos : 0 < r t
  · have hunauth_eq : activeUnauth t = aas.unauth t := ite_eq_left ht_pos
    have hV_le_B {U : Finset L} (hUt : U ∈ aas.unauth t) (n : ℕ) :
        jointUniformDist p aas (strat n) t U ≤ B n := by
      have hUt' : U ∈ activeUnauth t := hunauth_eq.symm ▸ hUt
      have h1 := Finset.single_le_sum (f := fun U' ↦ jointUniformDist p aas (strat n) t U')
        (fun U' _ ↦ jointUniformDist_nonneg p aas (strat n) t U') hUt'
      have h2 := Finset.sum_nonneg fun A (_ : A ∈ aas.auth t) ↦
        decodingErrorProb_nonneg p (strat n) aas t A
      exact h1.trans ((le_add_of_nonneg_left h2).trans (hstep_le n))
    have hV_zero {U : Finset L} (hUt : U ∈ aas.unauth t) :
        Filter.Tendsto (fun n ↦ jointUniformDist p aas (strat n) t U) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_zero
        (fun n ↦ jointUniformDist_nonneg p aas (strat n) t U) (hV_le_B hUt)
    have hnV_zero {U : Finset L} (hUt : U ∈ aas.unauth t) :
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * jointUniformDist p aas (strat n) t U)
          Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnB_zero
        (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (jointUniformDist_nonneg p aas (strat n) t U))
        (fun n ↦ mul_le_mul_of_nonneg_left (hV_le_B hUt n) (Nat.cast_nonneg n))
    have hSec : ∀ U ∈ aas.unauth t,
        Filter.Tendsto (fun n ↦ secrecyLeakage p (strat n) aas t U) Filter.atTop (nhds 0) := by
      intro U hUt
      obtain ⟨ω₀, _⟩ := p.support_nonempty
      have hne : Nonempty (∀ l : U, X l.1) := ⟨dmsCoalitionRV U ω₀⟩
      refine tendsto_secrecyLeakage_zero_of_variationalDist p aas strat t U
        (C₀ := ((T : ℝ) + 1) * Real.log 2)
        (C₁ := r t + f t + Real.log (Fintype.card (∀ l : U, X l.1) : ℝ))
        (fun n ↦ ?_) (hV_zero hUt) (hnV_zero hUt)
      have hK : Real.log (keyCard n t : ℝ) ≤ Real.log 2 + (n : ℝ) * r t :=
        log_cardOfExp_le (mul_nonneg (Nat.cast_nonneg n) (hr_nonneg t))
      have hM : Real.log (∏ i : {i : Fin T // i ≤ t}, (msgCard n i.1 : ℝ)) ≤
          (T : ℝ) * Real.log 2 + (n : ℝ) * f t := by
        have hpos : 0 < ∏ i : {i : Fin T // i ≤ t}, (msgCard n i.1 : ℝ) :=
          Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (cardOfExp_pos _)
        calc Real.log (∏ i : {i : Fin T // i ≤ t}, (msgCard n i.1 : ℝ))
            ≤ Real.log ((2 : ℝ) ^ T * Real.exp ((n : ℝ) * f t)) :=
              Real.log_le_log hpos (hprod_le n t)
          _ = (T : ℝ) * Real.log 2 + (n : ℝ) * f t := by
              rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
                Real.log_pow, Real.log_exp]
      have hX_pos : (0 : ℝ) < ∏ l : U, (Fintype.card (X l.1) : ℝ) :=
        Finset.prod_pos fun l _ ↦ by
          have hne_l : Nonempty (X l.1) := ⟨ω₀.2 l.1⟩
          exact Nat.cast_pos.mpr Fintype.card_pos
      have hK_ne : (keyCard n t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (cardOfExp_pos _)).ne'
      have hM_ne : (∏ i : {i : Fin T // i ≤ t}, (msgCard n i.1 : ℝ)) ≠ 0 :=
        (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (cardOfExp_pos _)).ne'
      have hXn_ne : ((∏ l : U, (Fintype.card (X l.1) : ℝ)) ^ n) ≠ 0 :=
        pow_ne_zero n hX_pos.ne'
      simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow,
        hstrat_key, hstrat_msg]
      rw [Real.log_mul hK_ne (mul_ne_zero hM_ne hXn_ne),
        Real.log_mul hM_ne hXn_ne, Real.log_pow]
      linarith
    have hUnif : Filter.Tendsto (fun n ↦ uniformityDeficit p (strat n) aas t)
        Filter.atTop (nhds 0) := by
      obtain ⟨hUt_ne, _, _⟩ := hEx_of_pos ht_pos
      obtain ⟨U₀, hU₀⟩ := hUt_ne
      refine tendsto_uniformityDeficit_zero_of_variationalDist p aas strat t U₀
        (C₀ := Real.log 2) (C₁ := r t)
        (fun n ↦ ?_) (hV_zero hU₀) (hnV_zero hU₀)
      rw [hstrat_key]
      simpa [mul_comm (r t)] using
        log_cardOfExp_le (mul_nonneg (Nat.cast_nonneg n) (hr_nonneg t))
    exact ⟨hRate, hErr, hSec, hUnif⟩
  · have hrt0 : r t = 0 := hr_eq_zero_of_not_pos ht_pos
    have hkey1 (n : ℕ) : (strat n).keyCard t = 1 := by
      rw [hstrat_key]; change cardOfExp ((n : ℝ) * r t) = 1; rw [hrt0, mul_zero, cardOfExp_zero]
    have hSec : ∀ U ∈ aas.unauth t,
        Filter.Tendsto (fun n ↦ secrecyLeakage p (strat n) aas t U) Filter.atTop (nhds 0) := by
      intro U _
      simp_rw [secrecyLeakage_eq_zero_of_keyCard_eq_one p (strat _) aas t U (hkey1 _)]
      exact tendsto_const_nhds
    have hUnif : Filter.Tendsto (fun n ↦ uniformityDeficit p (strat n) aas t)
        Filter.atTop (nhds 0) := by
      simp_rw [uniformityDeficit_eq_zero_of_keyCard_eq_one p (strat _) aas t (hkey1 _)]
      exact tendsto_const_nhds
    exact ⟨hRate, hErr, hSec, hUnif⟩

/-- **Unconditional achievability of the nonnegative conditional entropy gap without global
nonemptiness of $\mathbb{U}_t$**: for any discrete memoryless source $p_{Y X_{\mathcal{L}}}$ and
Additive Access Structure `aas`, the rate tuple `posAchievableAASRate p aas` (which equals
$\max(0, R_t)$ whenever $\mathbb{U}_t \ne \emptyset$ and $0$ when $\mathbb{U}_t = \emptyset$) is
achievable. -/
theorem isAchievableAASRateTuple_posAchievableAASRate
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T) :
    IsAchievableAASRateTuple p aas (posAchievableAASRate p aas) := by
  classical
  refine isAchievableAASRateTuple_of_forall_pos_exists p aas (posAchievableAASRate p aas) ?_
  intro η hη
  let r (t : Fin T) : ℝ :=
    if hUt : (aas.unauth t).Nonempty then
      if achievableAASRateAt p aas t hUt ≤ 0 then 0
      else max (achievableAASRateAt p aas t hUt / 2) (achievableAASRateAt p aas t hUt - η)
    else 0
  refine ⟨r, isAchievableAASRateTuple_of_strict_gap p aas r fun t ↦ ?_, fun t ↦ ?_⟩
  · dsimp only [r]
    split_ifs with hUt h0
    · exact Or.inl rfl
    · have hpos : 0 < achievableAASRateAt p aas t hUt := lt_of_not_ge h0
      exact Or.inr ⟨hUt, lt_of_lt_of_le (half_pos hpos) (le_max_left _ _),
        max_lt (half_lt_self hpos) (sub_lt_self _ hη)⟩
    · exact Or.inl rfl
  · dsimp only [r]
    split_ifs with hUt h0
    · rw [posAchievableAASRate_eq_max_zero_of_nonempty p aas t hUt,
        max_eq_left h0, sub_self, abs_zero]
      exact hη.le
    · have hpos : 0 < achievableAASRateAt p aas t hUt := lt_of_not_ge h0
      rw [posAchievableAASRate_eq_max_zero_of_nonempty p aas t hUt, max_eq_right hpos.le]
      have h1 : achievableAASRateAt p aas t hUt - η ≤
          max (achievableAASRateAt p aas t hUt / 2) (achievableAASRateAt p aas t hUt - η) :=
        le_max_right _ _
      have h2 : max (achievableAASRateAt p aas t hUt / 2) (achievableAASRateAt p aas t hUt - η) ≤
          achievableAASRateAt p aas t hUt :=
        max_le (half_le_self hpos.le) (sub_le_self _ hη.le)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [posAchievableAASRate_eq_zero_of_not_nonempty p aas t hUt, sub_self, abs_zero]
      exact hη.le

/-- **Unconditional achievability of the nonnegative conditional entropy gap**:
for any discrete memoryless source $p_{Y X_{\mathcal{L}}}$ and Additive Access Structure `aas` with
nonempty unauthorized families $\mathbb{U}_t \ne \emptyset$, the rate tuple
$R_t^+ = \max\!\big(0, \min_{\mathcal{U} \in \mathbb{U}_t} H(Y \mid X_{\mathcal{U}}) -
\max_{\mathcal{A} \in \mathbb{A}_t} H(Y \mid X_{\mathcal{A}})\big)$ is achievable. -/
theorem isAchievableAASRateTuple_max_zero_achievableAASRate
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hU : ∀ t : Fin T, (aas.unauth t).Nonempty) :
    IsAchievableAASRateTuple p aas (fun t ↦ max 0 (achievableAASRate p aas hU t)) := by
  have heq : posAchievableAASRate p aas = fun t ↦ max 0 (achievableAASRate p aas hU t) :=
    funext fun t ↦ posAchievableAASRate_eq_max_zero p aas hU t
  exact heq ▸ isAchievableAASRateTuple_posAchievableAASRate p aas

/-- **Theorem 1** of Miller–Chou, arXiv:2601.09640v1:
for any discrete memoryless source $p_{Y X_{\mathcal{L}}}$ and Additive Access Structure `aas` with
nonempty unauthorized families $\mathbb{U}_t \ne \emptyset$ and nonnegative conditional entropy gap
$R_t = \min_{\mathcal{U} \in \mathbb{U}_t} H(Y \mid X_{\mathcal{U}}) -
\max_{\mathcal{A} \in \mathbb{A}_t} H(Y \mid X_{\mathcal{A}}) \ge 0$, the secret rate tuple
$(R_t)_{t \in \mathrm{Fin}\,T}$ is achievable. -/
theorem isAchievableAASRateTuple_achievableAASRate
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hU : ∀ t : Fin T, (aas.unauth t).Nonempty)
    (hgap : ∀ t : Fin T, 0 ≤ achievableAASRate p aas hU t) :
    IsAchievableAASRateTuple p aas (achievableAASRate p aas hU) := by
  have heq : (fun t ↦ max 0 (achievableAASRate p aas hU t)) = achievableAASRate p aas hU :=
    funext fun t ↦ max_eq_right (hgap t)
  exact heq ▸ isAchievableAASRateTuple_max_zero_achievableAASRate p aas hU

/-! ### Negative-Gap Counterexample to Un-Truncated Theorem 1 -/

/-- Two-participant (`Fin 2`), single-step (`T = 1`) discrete memoryless source with
$Y \sim \mathrm{Uniform}(\mathrm{Bool})$, $X_0 = \mathrm{false}$ (constant), and $X_1 = Y$
(exact copy of $Y$), used to refute literal un-truncated Theorem 1 (lines 168–175 of
Miller–Chou, arXiv:2601.09640v1) when
$\min_{\mathcal{U} \in \mathbb{U}_t} H(Y \mid X_{\mathcal{U}}) <
\max_{\mathcal{A} \in \mathbb{A}_t} H(Y \mid X_{\mathcal{A}})$. -/
def counterexampleNegativeGapDMS : PMF (Bool × (∀ _ : Fin 2, Bool)) :=
  (PMF.uniformFintype Bool).map fun y ↦ (y, fun l ↦ if l = 0 then false else y)

/-- Two-participant (`Fin 2`), single-step (`T = 1`) Additive Access Structure with
$\mathbb{A}_0 = \{\{0\}, \{0, 1\}\}$ (upward-closed) and $\mathbb{U}_0 = \{\emptyset, \{1\}\}$
(downward-closed, nonempty, disjoint from $\mathbb{A}_0$). -/
def counterexampleNegativeGapAAS : AdditiveAccessStructure (Fin 2) 1 where
  auth := fun _ ↦ {{(0 : Fin 2)}, {(0 : Fin 2), 1}}
  unauth := fun _ ↦ {∅, {(1 : Fin 2)}}
  auth_strictMono := fun _ _ hst ↦ absurd hst (by omega)
  auth_nonempty := fun _ ↦ ⟨{(0 : Fin 2)}, by simp⟩
  unauth_antitone := fun s t hst ↦ by
    have : s = t := Fin.ext (by omega)
    subst this; exact Subset.rfl
  auth_upward := fun t A hA B hAB ↦ by
    fin_cases t; revert A B hA hAB; decide
  disjoint := fun _ ↦ by decide

/-- Every unauthorized family in `counterexampleNegativeGapAAS` is nonempty. -/
theorem counterexampleNegativeGapAAS_unauth_nonempty :
    ∀ t : Fin 1, (counterexampleNegativeGapAAS.unauth t).Nonempty :=
  fun _ ↦ ⟨{(1 : Fin 2)}, by simp [counterexampleNegativeGapAAS]⟩

private lemma dmsCondEntropy_counterexample_eq (S : Finset (Fin 2))
    [Fintype (∀ _ : S, Bool)] :
    dmsCondEntropy counterexampleNegativeGapDMS S =
      condEntropyRVReal dmsDealerRV (dmsCoalitionRV S) counterexampleNegativeGapDMS.toMeasure := by
  rw [dmsCondEntropy_def]
  congr!

private lemma dmsCondEntropy_counterexampleNegativeGapDMS_of_one_notMem
    {S : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ S) :
    dmsCondEntropy counterexampleNegativeGapDMS S = Real.log 2 := by
  classical
  let f : Bool → Bool × (∀ _ : Fin 2, Bool) := fun y ↦ (y, fun l ↦ if l = 0 then false else y)
  have hf_meas : Measurable f := Measurable.of_discrete
  have hcoal : ∀ y : Bool, dmsCoalitionRV S (f y) = fun _ : S ↦ false := by
    intro y
    ext ⟨v, hv⟩
    have hv0 : v = 0 := by
      fin_cases v
      · rfl
      · exact False.elim (h1 hv)
    simp [dmsCoalitionRV_apply, f, hv0]
  rw [dmsCondEntropy_counterexample_eq]
  have hmap_eq : ((counterexampleNegativeGapDMS.toMeasure).map
      (fun ω ↦ (dmsDealerRV ω, dmsCoalitionRV S ω))) =
      ((PMF.uniformFintype Bool).toMeasure.map (fun y ↦ (y, (fun _ : S ↦ false)))) := by
    rw [counterexampleNegativeGapDMS, ← PMF.toMeasure_map f (PMF.uniformFintype Bool) hf_meas,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    exact Measure.map_congr (Filter.Eventually.of_forall fun y ↦
      Prod.ext (dmsDealerRV_apply _) (hcoal y))
  rw [condEntropyRVReal_def, hmap_eq]
  have hconst := condEntropyRVReal_const_right (U := id) (P := (PMF.uniformFintype Bool).toMeasure)
    (fun _ : S ↦ false) measurable_id.aemeasurable
  rw [condEntropyRVReal_def, shannonEntropyRVReal_def, Measure.map_id,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_uniformFintype, Fintype.card_bool] at hconst
  norm_num at hconst
  exact hconst

private lemma dmsCondEntropy_counterexampleNegativeGapDMS_of_one_mem
    {S : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ S) :
    dmsCondEntropy counterexampleNegativeGapDMS S = 0 := by
  classical
  let f : Bool → Bool × (∀ _ : Fin 2, Bool) := fun y ↦ (y, fun l ↦ if l = 0 then false else y)
  have hf_meas : Measurable f := Measurable.of_discrete
  let g : (∀ l : S, Bool) → Bool := fun x ↦ x ⟨1, h1⟩
  have hcomp : ∀ y : Bool, dmsDealerRV (f y) = g (dmsCoalitionRV S (f y)) := by
    intro y
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp [dmsDealerRV_apply, dmsCoalitionRV_apply, f, g, hne]
  rw [dmsCondEntropy_counterexample_eq]
  have hmap_eq : ((counterexampleNegativeGapDMS.toMeasure).map
      (fun ω ↦ (dmsDealerRV ω, dmsCoalitionRV S ω))) =
      ((PMF.uniformFintype Bool).toMeasure.map
        (fun y ↦ ((g ∘ (dmsCoalitionRV S ∘ f)) y, (dmsCoalitionRV S ∘ f) y))) := by
    rw [counterexampleNegativeGapDMS, ← PMF.toMeasure_map f (PMF.uniformFintype Bool) hf_meas,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    exact Measure.map_congr (Filter.Eventually.of_forall fun y ↦ Prod.ext (hcomp y) rfl)
  rw [condEntropyRVReal_def, hmap_eq]
  have hzero := @condEntropyRVReal_comp_self (Ω := Bool) (X := Bool)
    (Y := ∀ l : S, Bool) _ _ _ _ _ _ _ g (dmsCoalitionRV S ∘ f)
    (PMF.uniformFintype Bool).toMeasure _
    Measurable.of_discrete Measurable.of_discrete.aemeasurable
  rw [condEntropyRVReal_def] at hzero
  convert hzero

/-- Exact evaluation of the un-truncated Theorem 1 rate on `counterexampleNegativeGapDMS` and
`counterexampleNegativeGapAAS`: $R_0 = -\log 2 < 0$. -/
theorem achievableAASRate_counterexampleNegativeGap :
    achievableAASRate counterexampleNegativeGapDMS counterexampleNegativeGapAAS
      counterexampleNegativeGapAAS_unauth_nonempty 0 = -Real.log 2 := by
  have hmax : maxAuthCondEntropy counterexampleNegativeGapDMS counterexampleNegativeGapAAS 0 =
      Real.log 2 := by
    refine le_antisymm ?_ ?_
    · rw [maxAuthCondEntropy_def]
      refine Finset.sup'_le _ _ fun A hA ↦ ?_
      change A ∈ ({ {(0 : Fin 2)}, {(0 : Fin 2), 1} } : Finset (Finset (Fin 2))) at hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · rw [dmsCondEntropy_counterexampleNegativeGapDMS_of_one_notMem (by decide)]
      · rw [dmsCondEntropy_counterexampleNegativeGapDMS_of_one_mem (by decide)]
        exact Real.log_nonneg one_le_two
    · have h0 : ({0} : Finset (Fin 2)) ∈ counterexampleNegativeGapAAS.auth 0 := by
        simp [counterexampleNegativeGapAAS]
      calc Real.log 2
          = dmsCondEntropy counterexampleNegativeGapDMS {0} :=
            (dmsCondEntropy_counterexampleNegativeGapDMS_of_one_notMem (by decide)).symm
        _ ≤ maxAuthCondEntropy counterexampleNegativeGapDMS counterexampleNegativeGapAAS 0 :=
            le_maxAuthCondEntropy counterexampleNegativeGapDMS counterexampleNegativeGapAAS 0 h0
  have hmin : minUnauthCondEntropy counterexampleNegativeGapDMS counterexampleNegativeGapAAS
      counterexampleNegativeGapAAS_unauth_nonempty 0 = 0 := by
    refine le_antisymm ?_
      (minUnauthCondEntropy_nonneg counterexampleNegativeGapDMS counterexampleNegativeGapAAS
        counterexampleNegativeGapAAS_unauth_nonempty 0)
    have h1 : ({1} : Finset (Fin 2)) ∈ counterexampleNegativeGapAAS.unauth 0 := by
      simp [counterexampleNegativeGapAAS]
    calc minUnauthCondEntropy counterexampleNegativeGapDMS counterexampleNegativeGapAAS
          counterexampleNegativeGapAAS_unauth_nonempty 0
        ≤ dmsCondEntropy counterexampleNegativeGapDMS {1} :=
          minUnauthCondEntropy_le counterexampleNegativeGapDMS counterexampleNegativeGapAAS
            counterexampleNegativeGapAAS_unauth_nonempty 0 h1
      _ = 0 := dmsCondEntropy_counterexampleNegativeGapDMS_of_one_mem (by decide)
  rw [achievableAASRate_def, hmin, hmax, zero_sub]

/-- **Negative-Gap Counterexample to Un-Truncated Theorem 1**:
on `counterexampleNegativeGapDMS` and `counterexampleNegativeGapAAS`, the un-truncated Theorem 1
tuple $R_t = \min_{\mathcal{U} \in \mathbb{U}_t} H(Y \mid X_{\mathcal{U}}) -
\max_{\mathcal{A} \in \mathbb{A}_t} H(Y \mid X_{\mathcal{A}})$ is NOT achievable. -/
theorem not_isAchievableAASRateTuple_counterexampleNegativeGap :
    ¬ IsAchievableAASRateTuple counterexampleNegativeGapDMS counterexampleNegativeGapAAS
      (achievableAASRate counterexampleNegativeGapDMS counterexampleNegativeGapAAS
        counterexampleNegativeGapAAS_unauth_nonempty) := by
  intro hach
  have hnonneg : 0 ≤ achievableAASRate counterexampleNegativeGapDMS counterexampleNegativeGapAAS
      counterexampleNegativeGapAAS_unauth_nonempty 0 := hach.nonneg 0
  rw [achievableAASRate_counterexampleNegativeGap] at hnonneg
  have hlog_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  linarith

/-- The truncated positive rate tuple $R_t^+ = \max(0, R_t)$ IS achievable on the negative-gap
counterexample `(counterexampleNegativeGapDMS, counterexampleNegativeGapAAS)`. -/
theorem isAchievableAASRateTuple_max_zero_counterexampleNegativeGap :
    IsAchievableAASRateTuple counterexampleNegativeGapDMS counterexampleNegativeGapAAS
      (fun t ↦ max 0 (achievableAASRate counterexampleNegativeGapDMS counterexampleNegativeGapAAS
        counterexampleNegativeGapAAS_unauth_nonempty t)) :=
  isAchievableAASRateTuple_max_zero_achievableAASRate counterexampleNegativeGapDMS
    counterexampleNegativeGapAAS counterexampleNegativeGapAAS_unauth_nonempty

/-- **Existence of an upward/downward-closed AAS counterexample to un-truncated Theorem 1**:
there exist a valid DMS `p` and monotone AAS `aas` with nonempty unauthorized families such that
`achievableAASRate p aas hU 0 < 0` and
`¬ IsAchievableAASRateTuple p aas (achievableAASRate p aas hU)`, while the nonnegative-part
truncation `fun t ↦ max 0 (achievableAASRate p aas hU t)` is achievable. -/
theorem exists_counterexample_literal_theorem1 :
    ∃ (p : PMF (Bool × (∀ _ : Fin 2, Bool))) (aas : AdditiveAccessStructure (Fin 2) 1)
      (hU : ∀ t : Fin 1, (aas.unauth t).Nonempty),
      (∀ t A B, A ∈ aas.auth t → A ⊆ B → B ∈ aas.auth t) ∧
      (∀ t U V, U ∈ aas.unauth t → V ⊆ U → V ∈ aas.unauth t) ∧
      achievableAASRate p aas hU 0 < 0 ∧
      ¬ IsAchievableAASRateTuple p aas (achievableAASRate p aas hU) ∧
      IsAchievableAASRateTuple p aas (fun t ↦ max 0 (achievableAASRate p aas hU t)) := by
  refine ⟨counterexampleNegativeGapDMS, counterexampleNegativeGapAAS,
    counterexampleNegativeGapAAS_unauth_nonempty, ?_, ?_, ?_,
    not_isAchievableAASRateTuple_counterexampleNegativeGap,
    isAchievableAASRateTuple_max_zero_counterexampleNegativeGap⟩
  · intro t A B hA hAB
    fin_cases t
    revert A B hA hAB
    decide
  · intro t U V hU_mem hVU
    fin_cases t
    revert U V hU_mem hVU
    decide
  · rw [achievableAASRate_counterexampleNegativeGap]
    exact neg_lt_zero.mpr (Real.log_pos one_lt_two)

end AchievabilityProof
end Papers.arxiv_2601_09640
end
