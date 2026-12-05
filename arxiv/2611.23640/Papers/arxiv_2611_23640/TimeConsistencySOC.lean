module

/- Source paper attribution (adapted work):
Authors: Alexander Shapiro and Yan Li.
Title: Statistical robustness and time consistency in risk averse optimization.
Source: arXiv:2611.23640 (v1), https://arxiv.org/abs/2611.23640.
Copyright © 2026 Alexander Shapiro and Yan Li.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode); provided without
  warranties per the CC BY 4.0 disclaimer of warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import Papers.arxiv_2611_23640.LawInvarianceAndSpectral

/-!
# Time Consistency in Stochastic Optimal Control

This module formalizes Section 3.2 (and the history-dependent SOC remark in Section 3.1) of
Shapiro and Li (`arXiv:2611.23640v1`), constructing policy-dependent conditional risk measures
under which a policy with no uniformly better competitor is time consistent in finite-horizon
stochastic optimal control (SOC).

## Main declarations

* `Papers.arxiv_2611_23640.socProductMeasure`, `Papers.arxiv_2611_23640.SOCMarkovPolicy`,
  `Papers.arxiv_2611_23640.SOCHistoryState`, `Papers.arxiv_2611_23640.SOCHistoryPolicy`,
  `Papers.arxiv_2611_23640.socRiskAverseDPValue`: canonical Euclidean SOC carriers, product
  disturbance measure, Markov and history-dependent policies, and risk-averse dynamic programming
  value functions.
* `Papers.arxiv_2611_23640.SOCNoUniformlyBetter`, `Papers.arxiv_2611_23640.socCondMeasure`,
  `Papers.arxiv_2611_23640.socTailRisk`, `Papers.arxiv_2611_23640.socValueFunction`: Assumption
  3.2, conditioned disturbance probability measures, Eq. `(3.3)` tail risk functionals, and
  Eq. `(3.4)` nested policy value functions.
* `Papers.arxiv_2611_23640.soc_time_consistency_bounded`,
  `Papers.arxiv_2611_23640.soc_time_consistency`,
  `Papers.arxiv_2611_23640.soc_history_time_consistency_bounded`: Proposition 3.2 (bounded and
  general `(A1)`–`(A3)` formulations) and its history-dependent extension.
* `Papers.arxiv_2611_23640.socWitness_timeConsistent`: non-degenerate two-stage Euclidean SOC
  witness with `VaR_{1/2}` demonstrating `SOCNoUniformlyBetter`, `V^{\bar{\pi}}_0 = 0`,
  `0 ≤ V^π_0`, and strictly positive value `0 < V^π_0` for a competing policy.

## Source correspondence

All references are to `Non-convex-Nov16.tex` (`arXiv:2611.23640v1`):

* Section 3.2 SOC problem setup and DP recursion (lines 772–796):
  `Papers.arxiv_2611_23640.socProductMeasure`,
  `Papers.arxiv_2611_23640.isProbabilityMeasure_socProductMeasure`,
  `Papers.arxiv_2611_23640.SOCMarkovPolicy`, `Papers.arxiv_2611_23640.SOCHistoryState`,
  `Papers.arxiv_2611_23640.SOCHistoryPolicy`, `Papers.arxiv_2611_23640.socRiskAverseDPValue`.
* Assumption 3.2 (lines 800–809):
  `Papers.arxiv_2611_23640.SOCNoUniformlyBetter`,
  `Papers.arxiv_2611_23640.socNoUniformlyBetter_iff_forall_control`,
  `Papers.arxiv_2611_23640.socWitnessSet`, `Papers.arxiv_2611_23640.socCondMeasure`,
  `Papers.arxiv_2611_23640.isProbabilityMeasure_socCondMeasure`.
* Eq. `(3.3)` (lines 811–818) and Eq. `(3.4)` (lines 819–826):
  `Papers.arxiv_2611_23640.socTailRisk`, `Papers.arxiv_2611_23640.socTailRisk_bar_eq_zero`,
  `Papers.arxiv_2611_23640.socValueFunction`, `Papers.arxiv_2611_23640.socValueFunction_last`,
  `Papers.arxiv_2611_23640.socValueFunction_castSucc`.
* Proposition 3.2 (lines 828–861) and Section 3.1 history-dependent SOC remark (line 767):
  `Papers.arxiv_2611_23640.soc_time_consistency_bounded`,
  `Papers.arxiv_2611_23640.soc_time_consistency`,
  `Papers.arxiv_2611_23640.soc_history_time_consistency_bounded`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2611_23640

/-! ### Canonical Euclidean SOC carriers and product disturbance measure -/

section SOCCarriers

/-- Product probability measure `P_1 × ⋯ × P_T` of the stagewise disturbance distributions on
`∏ t, ↥(Xi t)`. -/
@[expose]
noncomputable def socProductMeasure {T : ℕ} {d : Fin T → ℕ}
    {Xi : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (d t)))}
    (P : (t : Fin T) → Measure ↥(Xi t)) :
    Measure ((t : Fin T) → ↥(Xi t)) :=
  Measure.pi P

/-- Definitional equality for `Papers.arxiv_2611_23640.socProductMeasure`. -/
lemma socProductMeasure_def {T : ℕ} {d : Fin T → ℕ}
    {Xi : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (d t)))}
    (P : (t : Fin T) → Measure ↥(Xi t)) :
    socProductMeasure P = Measure.pi P := rfl

/-- The product disturbance measure `socProductMeasure P` is a probability measure when each
marginal `P t` is a probability measure. -/
instance isProbabilityMeasure_socProductMeasure {T : ℕ} {d : Fin T → ℕ}
    {Xi : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (d t)))}
    (P : (t : Fin T) → Measure ↥(Xi t)) [∀ t, IsProbabilityMeasure (P t)] :
    IsProbabilityMeasure (socProductMeasure P) := by
  rw [socProductMeasure_def]
  infer_instance


/-- Measurability of the stagewise cost `ξ ↦ c t x u ξ` from joint continuity. -/
theorem measurable_socCost_apply {T : ℕ} {n : Fin (T + 1) → ℕ} {m d : Fin T → ℕ}
    {X : (k : Fin (T + 1)) → Set (EuclideanSpace ℝ (Fin (n k)))}
    {U : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (m t)))}
    {Xi : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (d t)))}
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (hc_cont : ∀ t, Continuous
      (fun p : ↥(X t.castSucc) × ↥(U t) × ↥(Xi t) ↦ c t p.1 p.2.1 p.2.2))
    (t : Fin T) (x : ↥(X t.castSucc)) (u : ↥(U t)) :
    Measurable (fun ξ : ↥(Xi t) ↦ c t x u ξ) :=
  ((hc_cont t).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable

/-- Measurability of the stagewise transition `ξ ↦ Φ t x u ξ` from joint continuity. -/
theorem measurable_socTransition_apply {T : ℕ} {n : Fin (T + 1) → ℕ} {m d : Fin T → ℕ}
    {X : (k : Fin (T + 1)) → Set (EuclideanSpace ℝ (Fin (n k)))}
    {U : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (m t)))}
    {Xi : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (d t)))}
    (Φ : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ↥(X t.succ))
    (hΦ_cont : ∀ t, Continuous
      (fun p : ↥(X t.castSucc) × ↥(U t) × ↥(Xi t) ↦ Φ t p.1 p.2.1 p.2.2))
    (t : Fin T) (x : ↥(X t.castSucc)) (u : ↥(U t)) :
    Measurable (fun ξ : ↥(Xi t) ↦ Φ t x u ξ) :=
  ((hΦ_cont t).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable

/-- Markovian policies `π_t : X_t → U_t` for `t : Fin T`. -/
abbrev SOCMarkovPolicy {T : ℕ} {n : Fin (T + 1) → ℕ} {m : Fin T → ℕ}
    (X : (k : Fin (T + 1)) → Set (EuclideanSpace ℝ (Fin (n k))))
    (U : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (m t)))) :=
  (t : Fin T) → ↥(X t.castSucc) → ↥(U t)

/-- State history `h_t = (x_0, …, x_t)` up to stage `t : Fin T`. -/
abbrev SOCHistoryState {T : ℕ} {n : Fin (T + 1) → ℕ}
    (X : (k : Fin (T + 1)) → Set (EuclideanSpace ℝ (Fin (n k)))) (t : Fin T) :=
  (k : Fin (t.1 + 1)) →
    ↥(X ⟨k.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt t.isLt))⟩)

/-- History-dependent policies `π_t : SOCHistoryState X t → U_t` for `t : Fin T`. -/
abbrev SOCHistoryPolicy {T : ℕ} {n : Fin (T + 1) → ℕ} {m : Fin T → ℕ}
    (X : (k : Fin (T + 1)) → Set (EuclideanSpace ℝ (Fin (n k))))
    (U : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (m t)))) :=
  (t : Fin T) → SOCHistoryState X t → ↥(U t)

/-- Risk-averse dynamic programming value function `V_k(x)` defined by backward recursion with
`V_T ≡ 0` and
`V_t(x) = inf_{u ∈ U_t} R^{P_t}(c_t(x, u, ·) + V_{t+1}(Φ_t(x, u, ·)))`. -/
@[expose]
noncomputable def socRiskAverseDPValue {T : ℕ} {n : Fin (T + 1) → ℕ} {m d : Fin T → ℕ}
    {X : (k : Fin (T + 1)) → Set (EuclideanSpace ℝ (Fin (n k)))}
    {U : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (m t)))}
    {Xi : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (d t)))}
    (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (Φ : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ↥(X t.succ))
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ) :
    (k : Fin (T + 1)) → ↥(X k) → ℝ :=
  Fin.reverseInduction (fun _ ↦ 0) fun t Vnext x ↦
    sInf (Set.range fun u : ↥(U t) ↦
      R t (P t) (fun ξ ↦ c t x u ξ + Vnext (Φ t x u ξ)))

/-- Terminal condition `V_T(x) = 0` for `socRiskAverseDPValue`. -/
@[simp, grind =]
lemma socRiskAverseDPValue_last {T : ℕ} {n : Fin (T + 1) → ℕ} {m d : Fin T → ℕ}
    {X : (k : Fin (T + 1)) → Set (EuclideanSpace ℝ (Fin (n k)))}
    {U : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (m t)))}
    {Xi : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (d t)))}
    (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (Φ : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ↥(X t.succ))
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (x : ↥(X (Fin.last T))) :
    socRiskAverseDPValue P c Φ R (Fin.last T) x = 0 := by
  simp [socRiskAverseDPValue]

/-- Bellman recursion step for `socRiskAverseDPValue`. -/
@[simp, grind =]
lemma socRiskAverseDPValue_castSucc {T : ℕ} {n : Fin (T + 1) → ℕ} {m d : Fin T → ℕ}
    {X : (k : Fin (T + 1)) → Set (EuclideanSpace ℝ (Fin (n k)))}
    {U : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (m t)))}
    {Xi : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (d t)))}
    (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (Φ : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ↥(X t.succ))
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (t : Fin T) (x : ↥(X t.castSucc)) :
    socRiskAverseDPValue P c Φ R t.castSucc x =
      sInf (Set.range fun u : ↥(U t) ↦
        R t (P t)
          (fun ξ ↦ c t x u ξ + socRiskAverseDPValue P c Φ R t.succ (Φ t x u ξ))) := by
  simp [socRiskAverseDPValue]

end SOCCarriers

/-! ### Assumption 3.2, tail risk measures (Eq. 3.3), and value functions (Eq. 3.4) -/

section TailRiskAndValueFunction

variable {T : ℕ} {n : Fin (T + 1) → ℕ} {m d : Fin T → ℕ}
  {X : (k : Fin (T + 1)) → Set (EuclideanSpace ℝ (Fin (n k)))}
  {U : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (m t)))}
  {Xi : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (d t)))}

/-- **Assumption 3.2** (`\label{ass_tail_soc}`): no Markov policy is uniformly better than
`πbar`, i.e. for every stage `t`, competing policy `π`, and state `x ∈ X_t`, there exists a
measurable set `C ⊆ Xi_t` with `P_t(C) > 0` on which
`c_t(x, πbar_t(x), ·) ≤ c_t(x, π_t(x), ·)` `P_t`-a.e. -/
@[expose]
def SOCNoUniformlyBetter (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCMarkovPolicy X U) : Prop :=
  ∀ (t : Fin T) (π : SOCMarkovPolicy X U) (x : ↥(X t.castSucc)),
    ∃ C : Set ↥(Xi t), MeasurableSet C ∧ 0 < P t C ∧
      ∀ᵐ ξ ∂((P t).restrict C), c t x (πbar t x) ξ ≤ c t x (π t x) ξ

/-- Definitional equality for `Papers.arxiv_2611_23640.SOCNoUniformlyBetter`. -/
lemma socNoUniformlyBetter_def (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCMarkovPolicy X U) :
    SOCNoUniformlyBetter P c πbar =
      (∀ (t : Fin T) (π : SOCMarkovPolicy X U) (x : ↥(X t.castSucc)),
        ∃ C : Set ↥(Xi t), MeasurableSet C ∧ 0 < P t C ∧
          ∀ᵐ ξ ∂((P t).restrict C), c t x (πbar t x) ξ ≤ c t x (π t x) ξ) := rfl

/-- Equivalence characterization of `Papers.arxiv_2611_23640.SOCNoUniformlyBetter`. -/
@[simp, grind =]
lemma socNoUniformlyBetter_iff {P : (t : Fin T) → Measure ↥(Xi t)}
    {c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ}
    {πbar : SOCMarkovPolicy X U} :
    SOCNoUniformlyBetter P c πbar ↔
      ∀ (t : Fin T) (π : SOCMarkovPolicy X U) (x : ↥(X t.castSucc)),
        ∃ C : Set ↥(Xi t), MeasurableSet C ∧ 0 < P t C ∧
          ∀ᵐ ξ ∂((P t).restrict C), c t x (πbar t x) ξ ≤ c t x (π t x) ξ := Iff.rfl

/-- `SOCNoUniformlyBetter` is equivalent to quantifying directly over stagewise controls
`u : ↥(U t)` at each `(t, x)`. -/
theorem socNoUniformlyBetter_iff_forall_control
    {P : (t : Fin T) → Measure ↥(Xi t)}
    {c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ}
    {πbar : SOCMarkovPolicy X U} :
    SOCNoUniformlyBetter P c πbar ↔
      ∀ (t : Fin T) (x : ↥(X t.castSucc)) (u : ↥(U t)),
        ∃ C : Set ↥(Xi t), MeasurableSet C ∧ 0 < P t C ∧
          ∀ᵐ ξ ∂((P t).restrict C), c t x (πbar t x) ξ ≤ c t x u ξ := by
  classical
  refine ⟨fun h t x u ↦ ?_, fun h t π x ↦ h t x (π t x)⟩
  let π : SOCMarkovPolicy X U := fun t' x' ↦
    if ht : t' = t then ht ▸ u else πbar t' x'
  have hπ : π t x = u := by simp [π]
  simpa only [hπ] using h t π x

/-- Measurable positive-measure witness set `C_t(u, x) ⊆ Xi_t` extracted from Assumption 3.2
for stage `t`, state `x`, and control `u`. -/
@[expose]
noncomputable def socWitnessSet (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (t : Fin T) (x : ↥(X t.castSucc)) (u : ↥(U t)) : Set ↥(Xi t) :=
  (socNoUniformlyBetter_iff_forall_control.mp h t x u).choose

lemma measurableSet_socWitnessSet (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (t : Fin T) (x : ↥(X t.castSucc)) (u : ↥(U t)) :
    MeasurableSet (socWitnessSet P c πbar h t x u) :=
  (socNoUniformlyBetter_iff_forall_control.mp h t x u).choose_spec.1

lemma pos_measure_socWitnessSet (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (t : Fin T) (x : ↥(X t.castSucc)) (u : ↥(U t)) :
    0 < P t (socWitnessSet P c πbar h t x u) :=
  (socNoUniformlyBetter_iff_forall_control.mp h t x u).choose_spec.2.1

lemma ae_le_restrict_socWitnessSet (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (t : Fin T) (x : ↥(X t.castSucc)) (u : ↥(U t)) :
    ∀ᵐ ξ ∂((P t).restrict (socWitnessSet P c πbar h t x u)),
      c t x (πbar t x) ξ ≤ c t x u ξ :=
  (socNoUniformlyBetter_iff_forall_control.mp h t x u).choose_spec.2.2

/-- Conditional disturbance probability measure `P_t[|C_t(u, x)]` induced by `P_t` on the
witness set `socWitnessSet P c πbar h t x u`. -/
@[expose]
noncomputable def socCondMeasure (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (t : Fin T) (x : ↥(X t.castSucc)) (u : ↥(U t)) : Measure ↥(Xi t) :=
  (P t)[|socWitnessSet P c πbar h t x u]

/-- Definitional equality for `Papers.arxiv_2611_23640.socCondMeasure`. -/
lemma socCondMeasure_def (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (t : Fin T) (x : ↥(X t.castSucc)) (u : ↥(U t)) :
    socCondMeasure P c πbar h t x u = (P t)[|socWitnessSet P c πbar h t x u] := rfl

/-- `socCondMeasure` is a probability measure whenever `P t` is a finite measure. -/
instance isProbabilityMeasure_socCondMeasure (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (t : Fin T) (x : ↥(X t.castSucc)) (u : ↥(U t)) [IsFiniteMeasure (P t)] :
    IsProbabilityMeasure (socCondMeasure P c πbar h t x u) :=
  cond_isProbabilityMeasure_of_finite (pos_measure_socWitnessSet P c πbar h t x u).ne'
    (measure_ne_top (P t) _)

/-- `socCondMeasure` is absolutely continuous with respect to `P t`. -/
lemma socCondMeasure_absolutelyContinuous (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (t : Fin T) (x : ↥(X t.castSucc)) (u : ↥(U t)) :
    socCondMeasure P c πbar h t x u ≪ P t := by
  rw [socCondMeasure_def, ProbabilityTheory.cond]
  exact Measure.restrict_le_self.absolutelyContinuous.smul_left _

/-- Under `socCondMeasure`, `c t x (πbar t x) ξ ≤ c t x u ξ` holds almost everywhere. -/
lemma ae_le_socCondMeasure (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (t : Fin T) (x : ↥(X t.castSucc)) (u : ↥(U t)) [IsFiniteMeasure (P t)] :
    ∀ᵐ ξ ∂(socCondMeasure P c πbar h t x u), c t x (πbar t x) ξ ≤ c t x u ξ := by
  rw [socCondMeasure_def, ProbabilityTheory.cond, ae_iff, smul_apply, smul_eq_mul,
    mul_eq_zero, or_iff_right (ENNReal.inv_ne_zero.mpr (measure_ne_top (P t) _)), ← ae_iff]
  exact ae_le_restrict_socWitnessSet P c πbar h t x u

/-- **Tail risk functional** `\widetilde{R}_t^{x_t}(Z)` of Eq. `(3.3)` (`\label{tail_risk_soc}`):
`sup_{π ∈ Π} R_t^{P_{C_t(π_t, x)}}(Z - c_t(x, πbar_t(x), ·))`. -/
@[expose]
noncomputable def socTailRisk (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (t : Fin T) (x : ↥(X t.castSucc)) (Z : ↥(Xi t) → ℝ) : ℝ :=
  sSup (Set.range fun π : SOCMarkovPolicy X U ↦
    R t (socCondMeasure P c πbar h t x (π t x)) (fun ξ ↦ Z ξ - c t x (πbar t x) ξ))

/-- Definitional equality for `Papers.arxiv_2611_23640.socTailRisk`. -/
lemma socTailRisk_def (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (t : Fin T) (x : ↥(X t.castSucc)) (Z : ↥(Xi t) → ℝ) :
    socTailRisk P c R πbar h t x Z =
      sSup (Set.range fun π : SOCMarkovPolicy X U ↦
        R t (socCondMeasure P c πbar h t x (π t x))
          (fun ξ ↦ Z ξ - c t x (πbar t x) ξ)) := rfl

/-- `socTailRisk` reduces to the supremum over stagewise controls `u : ↥(U t)`. -/
theorem socTailRisk_eq_sSup_control (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (t : Fin T) (x : ↥(X t.castSucc)) (Z : ↥(Xi t) → ℝ) :
    socTailRisk P c R πbar h t x Z =
      sSup (Set.range fun u : ↥(U t) ↦
        R t (socCondMeasure P c πbar h t x u) (fun ξ ↦ Z ξ - c t x (πbar t x) ξ)) := by
  classical
  rw [socTailRisk_def]
  congr 1
  ext y
  simp only [Set.mem_range]
  refine ⟨fun ⟨π, hπ⟩ ↦ ⟨π t x, hπ⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  let π : SOCMarkovPolicy X U := fun t' x' ↦
    if ht : t' = t then ht ▸ u else πbar t' x'
  have hπ : π t x = u := by simp [π]
  exact ⟨π, by simpa only [hπ] using hu⟩

/-- Evaluating `socTailRisk` at the reference stage cost `c_t(x, πbar_t(x), ·)` yields `0`
whenever `R t Q 0 = 0` for conditioned measures `Q`. -/
theorem socTailRisk_bar_eq_zero (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (t : Fin T) (x : ↥(X t.castSucc)) [IsFiniteMeasure (P t)]
    (hR0 : ∀ Q : Measure ↥(Xi t), [IsProbabilityMeasure Q] → Q ≪ P t → R t Q 0 = 0) :
    socTailRisk P c R πbar h t x (fun ξ ↦ c t x (πbar t x) ξ) = 0 := by
  rw [socTailRisk_def]
  have hrange : (Set.range fun π : SOCMarkovPolicy X U ↦
      R t (socCondMeasure P c πbar h t x (π t x))
        (fun ξ ↦ c t x (πbar t x) ξ - c t x (πbar t x) ξ)) = {0} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff, sub_self]
    refine ⟨?_, fun hy ↦ ⟨πbar, ?_⟩⟩
    · rintro ⟨π, rfl⟩
      exact hR0 (socCondMeasure P c πbar h t x (π t x))
        (socCondMeasure_absolutelyContinuous P c πbar h t x (π t x))
    · rw [hy]
      exact hR0 (socCondMeasure P c πbar h t x (πbar t x))
        (socCondMeasure_absolutelyContinuous P c πbar h t x (πbar t x))
  rw [hrange, csSup_singleton]

/-- **Nested value function** `V^π_k(x)` of Eq. `(3.4)` (`\label{value_pi_soc}`), defined by
backward recursion with `V^π_T ≡ 0` and
`V^π_t(x) = \widetilde{R}_t^x(c_t(x, π_t(x), ·) + V^π_{t+1}(Φ_t(x, π_t(x), ·)))`. -/
@[expose]
noncomputable def socValueFunction (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (Φ : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ↥(X t.succ))
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (π : SOCMarkovPolicy X U) : (k : Fin (T + 1)) → ↥(X k) → ℝ :=
  Fin.reverseInduction (fun _ ↦ 0) fun t Vnext x ↦
    socTailRisk P c R πbar h t x (fun ξ ↦ c t x (π t x) ξ + Vnext (Φ t x (π t x) ξ))

/-- Terminal condition `V^π_T(x) = 0` for `socValueFunction`. -/
@[simp, grind =]
lemma socValueFunction_last (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (Φ : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ↥(X t.succ))
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (π : SOCMarkovPolicy X U) (x : ↥(X (Fin.last T))) :
    socValueFunction P c Φ R πbar h π (Fin.last T) x = 0 := by
  simp [socValueFunction]

/-- Backward recursion step for `socValueFunction`. -/
@[simp, grind =]
lemma socValueFunction_castSucc (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (Φ : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ↥(X t.succ))
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (π : SOCMarkovPolicy X U) (t : Fin T) (x : ↥(X t.castSucc)) :
    socValueFunction P c Φ R πbar h π t.castSucc x =
      socTailRisk P c R πbar h t x
        (fun ξ ↦ c t x (π t x) ξ +
          socValueFunction P c Φ R πbar h π t.succ (Φ t x (π t x) ξ)) := by
  simp [socValueFunction]

end TailRiskAndValueFunction

/-! ### Proposition 3.2: Time consistency in SOC -/

section TimeConsistency

/-- Under axioms `(A1)`–`(A3)` on a risk space `Z`, any `f ∈ Z` bounded in absolute value by `M`
satisfies `|R f| ≤ M`. -/
theorem abs_le_of_isRiskMeasureOn_of_isPosHomOn {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)} {R : (Ω → ℝ) → ℝ}
    (hZ : IsRiskSpace Z) (hR : IsRiskMeasureOn Q Z R) (hpos : IsPosHomOn Z R)
    {f : Ω → ℝ} (hf : f ∈ Z) {M : ℝ} (hM : ∀ ω, |f ω| ≤ M) :
    |R f| ≤ M := by
  have hle : R f ≤ M := by
    calc R f ≤ R (fun _ ↦ M) :=
          hR.isMonotoneOn _ (hZ.const_mem M) f hf (ae_of_all Q fun ω ↦ (abs_le.mp (hM ω)).2)
      _ = M := hR.map_const_of_posHom hpos M
  have hge : -M ≤ R f := by
    calc -M = R (fun _ ↦ -M) := (hR.map_const_of_posHom hpos (-M)).symm
      _ ≤ R f :=
          hR.isMonotoneOn f hf _ (hZ.const_mem (-M)) (ae_of_all Q fun ω ↦ (abs_le.mp (hM ω)).1)
  exact abs_le.mpr ⟨hge, hle⟩

variable {T : ℕ} {n : Fin (T + 1) → ℕ} {m d : Fin T → ℕ}
  {X : (k : Fin (T + 1)) → Set (EuclideanSpace ℝ (Fin (n k)))}
  {U : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (m t)))}
  {Xi : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (d t)))}

/-- For the reference policy `πbar`, the nested value function `V^{πbar}_k` vanishes identically
whenever `R_t^Q(0) = 0` on conditioned measures `Q ≪ P_t`. -/
theorem socValueFunction_bar_eq_zero
    (P : (t : Fin T) → Measure ↥(Xi t)) [∀ t, IsFiniteMeasure (P t)]
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (Φ : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ↥(X t.succ))
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (hR0 : ∀ (t : Fin T) (Q : Measure ↥(Xi t)),
      [IsProbabilityMeasure Q] → Q ≪ P t → R t Q 0 = 0)
    (k : Fin (T + 1)) (x : ↥(X k)) :
    socValueFunction P c Φ R πbar h πbar k x = 0 := by
  induction k using Fin.reverseInduction with
  | last => simp
  | cast t ih =>
    rw [socValueFunction_castSucc]
    have hfun : (fun ξ ↦ c t x (πbar t x) ξ +
        socValueFunction P c Φ R πbar h πbar t.succ (Φ t x (πbar t x) ξ)) =
        fun ξ ↦ c t x (πbar t x) ξ := by
      ext ξ; simp [ih]
    rw [hfun]
    exact socTailRisk_bar_eq_zero P c R πbar h t x (hR0 t)

private lemma abs_cost_sub_le {α : Type*} (f g : α → ℝ) {B : ℝ}
    (hf : ∀ ξ, |f ξ| ≤ B) (hg : ∀ ξ, |g ξ| ≤ B) (ξ : α) :
    |f ξ - g ξ| ≤ 2 * B := by
  calc |f ξ - g ξ| ≤ |f ξ| + |g ξ| := abs_sub _ _
    _ ≤ B + B := add_le_add (hf ξ) (hg ξ)
    _ = 2 * B := by ring

/-- **Proposition 3.2 (bounded formulation, `\label{prop_tc_soc}`)**: when stagewise costs are
uniformly bounded and `R_t^Q` is monotone on bounded functions, vanishes at `0`, and satisfies the
`(A1)`–`(A3)` bound `|R_t^Q(f)| ≤ M` for `|f| ≤ M` on conditioned measures `Q ≪ P_t`, no
`BddAbove` or `V^π` measurability assumption is needed: `V^{πbar}_k(x) = 0 ≤ V^π_k(x)` for all
policies `π`, stages `k`, and states `x`. -/
theorem soc_time_consistency_bounded
    (P : (t : Fin T) → Measure ↥(Xi t)) [∀ t, IsFiniteMeasure (P t)]
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (Φ : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ↥(X t.succ))
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (hR_mono : ∀ (t : Fin T) (Q : Measure ↥(Xi t)) [IsProbabilityMeasure Q], Q ≪ P t →
      ∀ (f g : ↥(Xi t) → ℝ),
        (∃ M, ∀ ξ, |f ξ| ≤ M) → (∃ M, ∀ ξ, |g ξ| ≤ M) →
          g ≤ᵐ[Q] f → R t Q g ≤ R t Q f)
    (hR_zero : ∀ (t : Fin T) (Q : Measure ↥(Xi t)) [IsProbabilityMeasure Q],
      Q ≪ P t → R t Q 0 = 0)
    (hR_bdd : ∀ (t : Fin T) (Q : Measure ↥(Xi t)) [IsProbabilityMeasure Q], Q ≪ P t →
      ∀ (f : ↥(Xi t) → ℝ) (M : ℝ), (∀ ξ, |f ξ| ≤ M) → |R t Q f| ≤ M)
    {B : ℝ} (hc_bdd : ∀ (t : Fin T) (x : ↥(X t.castSucc)) (u : ↥(U t)) (ξ : ↥(Xi t)),
      |c t x u ξ| ≤ B)
    (π : SOCMarkovPolicy X U) (k : Fin (T + 1)) (x : ↥(X k)) :
    socValueFunction P c Φ R πbar h πbar k x = 0 ∧
      socValueFunction P c Φ R πbar h πbar k x ≤ socValueFunction P c Φ R πbar h π k x := by
  have hbar : socValueFunction P c Φ R πbar h πbar k x = 0 :=
    socValueFunction_bar_eq_zero P c Φ R πbar h hR_zero k x
  have hmain : ∀ k' : Fin (T + 1),
      (∃ M : ℝ, ∀ x' : ↥(X k'), |socValueFunction P c Φ R πbar h π k' x'| ≤ M) ∧
        ∀ x' : ↥(X k'), 0 ≤ socValueFunction P c Φ R πbar h π k' x' := by
    intro k'
    induction k' using Fin.reverseInduction with
    | last =>
      refine ⟨⟨0, fun x' ↦ by simp⟩, fun x' ↦ by simp⟩
    | cast t ih =>
      obtain ⟨⟨Mnext, hMnext⟩, hnonneg⟩ := ih
      let M : ℝ := 2 * B + Mnext
      have hdiff_bdd : ∀ (x' : ↥(X t.castSucc)) (ξ : ↥(Xi t)),
          |(c t x' (π t x') ξ +
            socValueFunction P c Φ R πbar h π t.succ (Φ t x' (π t x') ξ)) -
              c t x' (πbar t x') ξ| ≤ M := by
        intro x' ξ
        calc |(c t x' (π t x') ξ +
                socValueFunction P c Φ R πbar h π t.succ (Φ t x' (π t x') ξ)) -
                  c t x' (πbar t x') ξ|
            ≤ |c t x' (π t x') ξ +
                socValueFunction P c Φ R πbar h π t.succ (Φ t x' (π t x') ξ)| +
                |c t x' (πbar t x') ξ| := abs_sub _ _
          _ ≤ (|c t x' (π t x') ξ| +
                |socValueFunction P c Φ R πbar h π t.succ (Φ t x' (π t x') ξ)|) +
                |c t x' (πbar t x') ξ| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ ≤ (B + Mnext) + B :=
              add_le_add (add_le_add (hc_bdd t x' (π t x') ξ) (hMnext _))
                (hc_bdd t x' (πbar t x') ξ)
          _ = M := by simp only [M]; ring
      have hBdd_above : ∀ x' : ↥(X t.castSucc),
          BddAbove (Set.range fun π' : SOCMarkovPolicy X U ↦
            R t (socCondMeasure P c πbar h t x' (π' t x'))
              (fun ξ ↦ (c t x' (π t x') ξ +
                socValueFunction P c Φ R πbar h π t.succ (Φ t x' (π t x') ξ)) -
                  c t x' (πbar t x') ξ)) := by
        intro x'
        refine ⟨M, ?_⟩
        rintro _ ⟨π', rfl⟩
        exact (abs_le.mp (hR_bdd t (socCondMeasure P c πbar h t x' (π' t x'))
          (socCondMeasure_absolutelyContinuous P c πbar h t x' (π' t x'))
          _ M (hdiff_bdd x'))).2
      refine ⟨⟨M, fun x' ↦ ?_⟩, fun x' ↦ ?_⟩
      · rw [socValueFunction_castSucc, socTailRisk_def, abs_le]
        have hne : (Set.range fun π' : SOCMarkovPolicy X U ↦
            R t (socCondMeasure P c πbar h t x' (π' t x'))
              (fun ξ ↦ (c t x' (π t x') ξ +
                socValueFunction P c Φ R πbar h π t.succ (Φ t x' (π t x') ξ)) -
                  c t x' (πbar t x') ξ)).Nonempty := ⟨_, πbar, rfl⟩
        refine ⟨le_csSup_of_le (hBdd_above x') ⟨πbar, rfl⟩ ?_, csSup_le hne ?_⟩
        · exact (abs_le.mp (hR_bdd t (socCondMeasure P c πbar h t x' (πbar t x'))
            (socCondMeasure_absolutelyContinuous P c πbar h t x' (πbar t x'))
            _ M (hdiff_bdd x'))).1
        · rintro _ ⟨π', rfl⟩
          exact (abs_le.mp (hR_bdd t (socCondMeasure P c πbar h t x' (π' t x'))
            (socCondMeasure_absolutelyContinuous P c πbar h t x' (π' t x'))
            _ M (hdiff_bdd x'))).2
      · rw [socValueFunction_castSucc, socTailRisk_def]
        let Q := socCondMeasure P c πbar h t x' (π t x')
        have hQ_ac : Q ≪ P t := socCondMeasure_absolutelyContinuous P c πbar h t x' (π t x')
        have h0_le_step :
            0 ≤ R t Q (fun ξ ↦ c t x' (π t x') ξ - c t x' (πbar t x') ξ) := by
          rw [← hR_zero t Q hQ_ac]
          exact hR_mono t Q hQ_ac _ 0
            ⟨2 * B, abs_cost_sub_le (c t x' (π t x')) (c t x' (πbar t x'))
              (hc_bdd t x' (π t x')) (hc_bdd t x' (πbar t x'))⟩
            ⟨0, fun _ ↦ by simp⟩
            (by filter_upwards [ae_le_socCondMeasure P c πbar h t x' (π t x')] with ξ hξ
                exact sub_nonneg.mpr hξ)
        have hstep_le_next : R t Q (fun ξ ↦ c t x' (π t x') ξ - c t x' (πbar t x') ξ) ≤
            R t Q (fun ξ ↦ (c t x' (π t x') ξ +
              socValueFunction P c Φ R πbar h π t.succ (Φ t x' (π t x') ξ)) -
                c t x' (πbar t x') ξ) := by
          refine hR_mono t Q hQ_ac _ _ ⟨M, hdiff_bdd x'⟩
            ⟨2 * B, abs_cost_sub_le (c t x' (π t x')) (c t x' (πbar t x'))
              (hc_bdd t x' (π t x')) (hc_bdd t x' (πbar t x'))⟩ ?_
          exact ae_of_all Q fun ξ ↦ by
            have hnn := hnonneg (Φ t x' (π t x') ξ)
            linarith
        exact h0_le_step.trans (hstep_le_next.trans (le_csSup (hBdd_above x') ⟨π, rfl⟩))
  exact ⟨hbar, hbar.symm ▸ (hmain k).2 x⟩

/-- **Proposition 3.2 (general `(A1)`–`(A3)` formulation, `\label{prop_tc_soc}`)**: for risk
spaces `Z_t` and functionals `R_t^Q` satisfying `(A1)`–`(A3)` on `Z_t`, assuming stage costs,
continuation values, and tail-risk suprema lie in `Z_t` and remain bounded above,
`V^{πbar}_k(x) = 0 ≤ V^π_k(x)` for all `π`, `k`, and `x`. -/
theorem soc_time_consistency
    (P : (t : Fin T) → Measure ↥(Xi t)) [∀ t, IsFiniteMeasure (P t)]
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (Φ : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ↥(X t.succ))
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (Z : (t : Fin T) → Submodule ℝ (↥(Xi t) → ℝ))
    (hR_risk : ∀ (t : Fin T) (Q : Measure ↥(Xi t)) [IsProbabilityMeasure Q],
      IsRiskMeasureOn Q (Z t) (R t Q))
    (hR_pos : ∀ (t : Fin T) (Q : Measure ↥(Xi t)) [IsProbabilityMeasure Q],
      IsPosHomOn (Z t) (R t Q))
    (πbar : SOCMarkovPolicy X U) (h : SOCNoUniformlyBetter P c πbar)
    (π : SOCMarkovPolicy X U)
    (hZ_cost : ∀ (t : Fin T) (x : ↥(X t.castSucc)) (u : ↥(U t)),
      (fun ξ ↦ c t x u ξ) ∈ Z t)
    (hZ_val : ∀ (t : Fin T) (x : ↥(X t.castSucc)),
      (fun ξ ↦ socValueFunction P c Φ R πbar h π t.succ (Φ t x (π t x) ξ)) ∈ Z t)
    (h_bdd : ∀ (t : Fin T) (x : ↥(X t.castSucc)),
      BddAbove (Set.range fun π' : SOCMarkovPolicy X U ↦
        R t (socCondMeasure P c πbar h t x (π' t x))
          (fun ξ ↦ (c t x (π t x) ξ +
            socValueFunction P c Φ R πbar h π t.succ (Φ t x (π t x) ξ)) -
              c t x (πbar t x) ξ)))
    (k : Fin (T + 1)) (x : ↥(X k)) :
    socValueFunction P c Φ R πbar h πbar k x = 0 ∧
      socValueFunction P c Φ R πbar h πbar k x ≤ socValueFunction P c Φ R πbar h π k x := by
  have hR0 : ∀ (t : Fin T) (Q : Measure ↥(Xi t)),
      [IsProbabilityMeasure Q] → Q ≪ P t → R t Q 0 = 0 :=
    fun t Q _ _ ↦ (hR_pos t Q).map_zero
  have hbar : socValueFunction P c Φ R πbar h πbar k x = 0 :=
    socValueFunction_bar_eq_zero P c Φ R πbar h hR0 k x
  have hnonneg : ∀ k' : Fin (T + 1), ∀ x' : ↥(X k'),
      0 ≤ socValueFunction P c Φ R πbar h π k' x' := by
    intro k'
    induction k' using Fin.reverseInduction with
    | last => intro x'; simp
    | cast t ih =>
      intro x'
      rw [socValueFunction_castSucc, socTailRisk_def]
      let Q := socCondMeasure P c πbar h t x' (π t x')
      have hZ_diff : (fun ξ ↦ c t x' (π t x') ξ - c t x' (πbar t x') ξ) ∈ Z t :=
        (Z t).sub_mem (hZ_cost t x' (π t x')) (hZ_cost t x' (πbar t x'))
      have hZ_full : (fun ξ ↦ (c t x' (π t x') ξ +
          socValueFunction P c Φ R πbar h π t.succ (Φ t x' (π t x') ξ)) -
            c t x' (πbar t x') ξ) ∈ Z t := by
        have heq : (fun ξ ↦ (c t x' (π t x') ξ +
            socValueFunction P c Φ R πbar h π t.succ (Φ t x' (π t x') ξ)) -
              c t x' (πbar t x') ξ) =
            (fun ξ ↦ c t x' (π t x') ξ - c t x' (πbar t x') ξ) +
              (fun ξ ↦ socValueFunction P c Φ R πbar h π t.succ (Φ t x' (π t x') ξ)) := by
          ext ξ; simp only [Pi.add_apply]; ring
        rw [heq]
        exact (Z t).add_mem hZ_diff (hZ_val t x')
      have h0_le_step : 0 ≤ R t Q (fun ξ ↦ c t x' (π t x') ξ - c t x' (πbar t x') ξ) := by
        rw [← (hR_pos t Q).map_zero]
        refine (hR_risk t Q).isMonotoneOn _ hZ_diff 0 (Z t).zero_mem ?_
        filter_upwards [ae_le_socCondMeasure P c πbar h t x' (π t x')] with ξ hξ
        exact sub_nonneg.mpr hξ
      have hstep_le_next : R t Q (fun ξ ↦ c t x' (π t x') ξ - c t x' (πbar t x') ξ) ≤
          R t Q (fun ξ ↦ (c t x' (π t x') ξ +
            socValueFunction P c Φ R πbar h π t.succ (Φ t x' (π t x') ξ)) -
              c t x' (πbar t x') ξ) := by
        refine (hR_risk t Q).isMonotoneOn _ hZ_full _ hZ_diff (ae_of_all Q fun ξ ↦ ?_)
        have hnn := ih (Φ t x' (π t x') ξ)
        linarith
      exact h0_le_step.trans (hstep_le_next.trans (le_csSup (h_bdd t x') ⟨π, rfl⟩))
  exact ⟨hbar, hbar.symm ▸ hnonneg k x⟩

end TimeConsistency

/-! ### History-dependent SOC extension (Section 3.1, line 767) -/

section HistoryDependent

variable {T : ℕ} {n : Fin (T + 1) → ℕ} {m d : Fin T → ℕ}
  {X : (k : Fin (T + 1)) → Set (EuclideanSpace ℝ (Fin (n k)))}
  {U : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (m t)))}
  {Xi : (t : Fin T) → Set (EuclideanSpace ℝ (Fin (d t)))}

/-- State history `(x_0, …, x_k)` up to stage `k : Fin (T + 1)` (at `k = t.castSucc` this is
definitionally `SOCHistoryState X t`). -/
abbrev SOCHistoryPrefix
    (X : (k : Fin (T + 1)) → Set (EuclideanSpace ℝ (Fin (n k)))) (k : Fin (T + 1)) :=
  (j : Fin (k.1 + 1)) → ↥(X ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt)⟩)

/-- Current state `x_t ∈ X_t` extracted from a state history `h : SOCHistoryState X t`. -/
@[expose]
def socHistoryCurrent {t : Fin T} (h : SOCHistoryState X t) : ↥(X t.castSucc) :=
  h ⟨t.1, Nat.lt_succ_self t.1⟩

/-- Extend a stage-`t` history `h : SOCHistoryState X t` by the next state `xnext : ↥(X t.succ)`
to obtain a stage-`t.succ` history prefix. -/
@[expose]
def socHistoryStep {t : Fin T} (h : SOCHistoryState X t) (xnext : ↥(X t.succ)) :
    SOCHistoryPrefix X t.succ :=
  fun j ↦ if hj : j.1 < t.1 + 1
    then h ⟨j.1, hj⟩
    else cast (congrArg (fun idx ↦ ↥(X idx)) (Fin.ext (by
      have hj_eq : j.1 = t.1 + 1 := by
        have hlt := j.isLt
        change j.1 < t.1 + 1 + 1 at hlt
        omega
      exact hj_eq.symm))) xnext

/-- History-dependent analogue of Assumption 3.2 (Section 3.1, line 767). -/
@[expose]
def SOCHistoryNoUniformlyBetter (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCHistoryPolicy X U) : Prop :=
  ∀ (t : Fin T) (π : SOCHistoryPolicy X U) (h : SOCHistoryState X t),
    ∃ C : Set ↥(Xi t), MeasurableSet C ∧ 0 < P t C ∧
      ∀ᵐ ξ ∂((P t).restrict C),
        c t (socHistoryCurrent h) (πbar t h) ξ ≤ c t (socHistoryCurrent h) (π t h) ξ

/-- Definitional equality for `Papers.arxiv_2611_23640.SOCHistoryNoUniformlyBetter`. -/
lemma socHistoryNoUniformlyBetter_def (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCHistoryPolicy X U) :
    SOCHistoryNoUniformlyBetter P c πbar =
      (∀ (t : Fin T) (π : SOCHistoryPolicy X U) (h : SOCHistoryState X t),
        ∃ C : Set ↥(Xi t), MeasurableSet C ∧ 0 < P t C ∧
          ∀ᵐ ξ ∂((P t).restrict C),
            c t (socHistoryCurrent h) (πbar t h) ξ ≤
              c t (socHistoryCurrent h) (π t h) ξ) := rfl

/-- Equivalence characterization of `Papers.arxiv_2611_23640.SOCHistoryNoUniformlyBetter`. -/
@[simp, grind =]
lemma socHistoryNoUniformlyBetter_iff {P : (t : Fin T) → Measure ↥(Xi t)}
    {c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ}
    {πbar : SOCHistoryPolicy X U} :
    SOCHistoryNoUniformlyBetter P c πbar ↔
      ∀ (t : Fin T) (π : SOCHistoryPolicy X U) (h : SOCHistoryState X t),
        ∃ C : Set ↥(Xi t), MeasurableSet C ∧ 0 < P t C ∧
          ∀ᵐ ξ ∂((P t).restrict C),
            c t (socHistoryCurrent h) (πbar t h) ξ ≤
              c t (socHistoryCurrent h) (π t h) ξ := Iff.rfl

/-- `SOCHistoryNoUniformlyBetter` is equivalent to quantifying directly over controls
`u : ↥(U t)` at each `(t, h)`. -/
theorem socHistoryNoUniformlyBetter_iff_forall_control
    {P : (t : Fin T) → Measure ↥(Xi t)}
    {c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ}
    {πbar : SOCHistoryPolicy X U} :
    SOCHistoryNoUniformlyBetter P c πbar ↔
      ∀ (t : Fin T) (h : SOCHistoryState X t) (u : ↥(U t)),
        ∃ C : Set ↥(Xi t), MeasurableSet C ∧ 0 < P t C ∧
          ∀ᵐ ξ ∂((P t).restrict C),
            c t (socHistoryCurrent h) (πbar t h) ξ ≤ c t (socHistoryCurrent h) u ξ := by
  classical
  refine ⟨fun hnb t h u ↦ ?_, fun hnb t π h ↦ hnb t h (π t h)⟩
  let π : SOCHistoryPolicy X U := fun t' h' ↦
    if ht : t' = t then ht ▸ u else πbar t' h'
  have hπ : π t h = u := by simp [π]
  simpa only [hπ] using hnb t π h

/-- Measurable positive-measure witness set for history-dependent policies. -/
@[expose]
noncomputable def socHistoryWitnessSet (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCHistoryPolicy X U) (hnb : SOCHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : SOCHistoryState X t) (u : ↥(U t)) : Set ↥(Xi t) :=
  (socHistoryNoUniformlyBetter_iff_forall_control.mp hnb t h u).choose

lemma pos_measure_socHistoryWitnessSet (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCHistoryPolicy X U) (hnb : SOCHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : SOCHistoryState X t) (u : ↥(U t)) :
    0 < P t (socHistoryWitnessSet P c πbar hnb t h u) :=
  (socHistoryNoUniformlyBetter_iff_forall_control.mp hnb t h u).choose_spec.2.1

lemma ae_le_restrict_socHistoryWitnessSet (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCHistoryPolicy X U) (hnb : SOCHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : SOCHistoryState X t) (u : ↥(U t)) :
    ∀ᵐ ξ ∂((P t).restrict (socHistoryWitnessSet P c πbar hnb t h u)),
      c t (socHistoryCurrent h) (πbar t h) ξ ≤ c t (socHistoryCurrent h) u ξ :=
  (socHistoryNoUniformlyBetter_iff_forall_control.mp hnb t h u).choose_spec.2.2

/-- Conditional disturbance probability measure for history-dependent policies. -/
@[expose]
noncomputable def socHistoryCondMeasure (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCHistoryPolicy X U) (hnb : SOCHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : SOCHistoryState X t) (u : ↥(U t)) : Measure ↥(Xi t) :=
  (P t)[|socHistoryWitnessSet P c πbar hnb t h u]

instance isProbabilityMeasure_socHistoryCondMeasure (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCHistoryPolicy X U) (hnb : SOCHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : SOCHistoryState X t) (u : ↥(U t)) [IsFiniteMeasure (P t)] :
    IsProbabilityMeasure (socHistoryCondMeasure P c πbar hnb t h u) :=
  cond_isProbabilityMeasure_of_finite
    (pos_measure_socHistoryWitnessSet P c πbar hnb t h u).ne'
    (measure_ne_top (P t) _)

lemma socHistoryCondMeasure_absolutelyContinuous (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCHistoryPolicy X U) (hnb : SOCHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : SOCHistoryState X t) (u : ↥(U t)) :
    socHistoryCondMeasure P c πbar hnb t h u ≪ P t := by
  rw [socHistoryCondMeasure, ProbabilityTheory.cond]
  exact Measure.restrict_le_self.absolutelyContinuous.smul_left _

lemma ae_le_socHistoryCondMeasure (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (πbar : SOCHistoryPolicy X U) (hnb : SOCHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : SOCHistoryState X t) (u : ↥(U t)) [IsFiniteMeasure (P t)] :
    ∀ᵐ ξ ∂(socHistoryCondMeasure P c πbar hnb t h u),
      c t (socHistoryCurrent h) (πbar t h) ξ ≤ c t (socHistoryCurrent h) u ξ := by
  rw [socHistoryCondMeasure, ProbabilityTheory.cond, ae_iff, smul_apply, smul_eq_mul,
    mul_eq_zero, or_iff_right (ENNReal.inv_ne_zero.mpr (measure_ne_top (P t) _)), ← ae_iff]
  exact ae_le_restrict_socHistoryWitnessSet P c πbar hnb t h u

/-- Tail risk functional `\widetilde{R}_t^{h_t}(Z)` for history-dependent SOC policies. -/
@[expose]
noncomputable def socHistoryTailRisk (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (πbar : SOCHistoryPolicy X U) (hnb : SOCHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : SOCHistoryState X t) (Z : ↥(Xi t) → ℝ) : ℝ :=
  sSup (Set.range fun π : SOCHistoryPolicy X U ↦
    R t (socHistoryCondMeasure P c πbar hnb t h (π t h))
      (fun ξ ↦ Z ξ - c t (socHistoryCurrent h) (πbar t h) ξ))

/-- Nested value function `V^π_k(h_k)` for history-dependent SOC policies. -/
@[expose]
noncomputable def socHistoryValueFunction (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (Φ : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ↥(X t.succ))
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (πbar : SOCHistoryPolicy X U) (hnb : SOCHistoryNoUniformlyBetter P c πbar)
    (π : SOCHistoryPolicy X U) : (k : Fin (T + 1)) → SOCHistoryPrefix X k → ℝ :=
  Fin.reverseInduction (fun _ ↦ 0) fun t Vnext h ↦
    socHistoryTailRisk P c R πbar hnb t h
      (fun ξ ↦ c t (socHistoryCurrent h) (π t h) ξ +
        Vnext (socHistoryStep h (Φ t (socHistoryCurrent h) (π t h) ξ)))

@[simp, grind =]
lemma socHistoryValueFunction_last (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (Φ : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ↥(X t.succ))
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (πbar : SOCHistoryPolicy X U) (hnb : SOCHistoryNoUniformlyBetter P c πbar)
    (π : SOCHistoryPolicy X U) (h : SOCHistoryPrefix X (Fin.last T)) :
    socHistoryValueFunction P c Φ R πbar hnb π (Fin.last T) h = 0 := by
  simp [socHistoryValueFunction]

@[simp, grind =]
lemma socHistoryValueFunction_castSucc (P : (t : Fin T) → Measure ↥(Xi t))
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (Φ : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ↥(X t.succ))
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (πbar : SOCHistoryPolicy X U) (hnb : SOCHistoryNoUniformlyBetter P c πbar)
    (π : SOCHistoryPolicy X U) (t : Fin T) (h : SOCHistoryState X t) :
    socHistoryValueFunction P c Φ R πbar hnb π t.castSucc h =
      socHistoryTailRisk P c R πbar hnb t h
        (fun ξ ↦ c t (socHistoryCurrent h) (π t h) ξ +
          socHistoryValueFunction P c Φ R πbar hnb π t.succ
            (socHistoryStep h (Φ t (socHistoryCurrent h) (π t h) ξ))) := by
  simp [socHistoryValueFunction]

/-- **History-dependent SOC time consistency (line 767, bounded formulation)**: under bounded
stage costs and monotonicity, normalization, and `(A1)`–`(A3)` boundedness on conditioned
measures `Q ≪ P_t`, `V^{πbar}_k(h) = 0 ≤ V^π_k(h)` for every history-dependent policy `π`,
stage `k`, and state history `h`. -/
theorem soc_history_time_consistency_bounded
    (P : (t : Fin T) → Measure ↥(Xi t)) [∀ t, IsFiniteMeasure (P t)]
    (c : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ℝ)
    (Φ : (t : Fin T) → ↥(X t.castSucc) → ↥(U t) → ↥(Xi t) → ↥(X t.succ))
    (R : (t : Fin T) → Measure ↥(Xi t) → (↥(Xi t) → ℝ) → ℝ)
    (πbar : SOCHistoryPolicy X U) (hnb : SOCHistoryNoUniformlyBetter P c πbar)
    (hR_mono : ∀ (t : Fin T) (Q : Measure ↥(Xi t)) [IsProbabilityMeasure Q], Q ≪ P t →
      ∀ (f g : ↥(Xi t) → ℝ),
        (∃ M, ∀ ξ, |f ξ| ≤ M) → (∃ M, ∀ ξ, |g ξ| ≤ M) →
          g ≤ᵐ[Q] f → R t Q g ≤ R t Q f)
    (hR_zero : ∀ (t : Fin T) (Q : Measure ↥(Xi t)) [IsProbabilityMeasure Q],
      Q ≪ P t → R t Q 0 = 0)
    (hR_bdd : ∀ (t : Fin T) (Q : Measure ↥(Xi t)) [IsProbabilityMeasure Q], Q ≪ P t →
      ∀ (f : ↥(Xi t) → ℝ) (M : ℝ), (∀ ξ, |f ξ| ≤ M) → |R t Q f| ≤ M)
    {B : ℝ} (hc_bdd : ∀ (t : Fin T) (x : ↥(X t.castSucc)) (u : ↥(U t)) (ξ : ↥(Xi t)),
      |c t x u ξ| ≤ B)
    (π : SOCHistoryPolicy X U) (k : Fin (T + 1)) (h : SOCHistoryPrefix X k) :
    socHistoryValueFunction P c Φ R πbar hnb πbar k h = 0 ∧
      socHistoryValueFunction P c Φ R πbar hnb πbar k h ≤
        socHistoryValueFunction P c Φ R πbar hnb π k h := by
  have hbar : ∀ k' : Fin (T + 1), ∀ h' : SOCHistoryPrefix X k',
      socHistoryValueFunction P c Φ R πbar hnb πbar k' h' = 0 := by
    intro k'
    induction k' using Fin.reverseInduction with
    | last => intro _; simp
    | cast t ih =>
      intro h'
      rw [socHistoryValueFunction_castSucc, socHistoryTailRisk]
      have hrange : (Set.range fun π' : SOCHistoryPolicy X U ↦
          R t (socHistoryCondMeasure P c πbar hnb t h' (π' t h'))
            (fun ξ ↦ (c t (socHistoryCurrent h') (πbar t h') ξ +
              socHistoryValueFunction P c Φ R πbar hnb πbar t.succ
                (socHistoryStep h' (Φ t (socHistoryCurrent h') (πbar t h') ξ))) -
                  c t (socHistoryCurrent h') (πbar t h') ξ)) = {0} := by
        ext y
        simp only [Set.mem_range, Set.mem_singleton_iff]
        have hfun : ∀ ξ, (c t (socHistoryCurrent h') (πbar t h') ξ +
            socHistoryValueFunction P c Φ R πbar hnb πbar t.succ
              (socHistoryStep h' (Φ t (socHistoryCurrent h') (πbar t h') ξ))) -
                c t (socHistoryCurrent h') (πbar t h') ξ = 0 := by
          intro ξ; rw [ih]; ring
        simp_rw [funext hfun]
        refine ⟨?_, fun hy ↦ ⟨πbar, ?_⟩⟩
        · rintro ⟨π', rfl⟩
          exact hR_zero t (socHistoryCondMeasure P c πbar hnb t h' (π' t h'))
            (socHistoryCondMeasure_absolutelyContinuous P c πbar hnb t h' (π' t h'))
        · rw [hy]
          exact hR_zero t (socHistoryCondMeasure P c πbar hnb t h' (πbar t h'))
            (socHistoryCondMeasure_absolutelyContinuous P c πbar hnb t h' (πbar t h'))
      rw [hrange, csSup_singleton]
  have hmain : ∀ k' : Fin (T + 1),
      (∃ M : ℝ, ∀ h' : SOCHistoryPrefix X k',
        |socHistoryValueFunction P c Φ R πbar hnb π k' h'| ≤ M) ∧
        ∀ h' : SOCHistoryPrefix X k',
          0 ≤ socHistoryValueFunction P c Φ R πbar hnb π k' h' := by
    intro k'
    induction k' using Fin.reverseInduction with
    | last =>
      refine ⟨⟨0, fun _ ↦ by simp⟩, fun _ ↦ by simp⟩
    | cast t ih =>
      obtain ⟨⟨Mnext, hMnext⟩, hnonneg⟩ := ih
      let M : ℝ := 2 * B + Mnext
      have hdiff_bdd : ∀ (h' : SOCHistoryState X t) (ξ : ↥(Xi t)),
          |(c t (socHistoryCurrent h') (π t h') ξ +
            socHistoryValueFunction P c Φ R πbar hnb π t.succ
              (socHistoryStep h' (Φ t (socHistoryCurrent h') (π t h') ξ))) -
                c t (socHistoryCurrent h') (πbar t h') ξ| ≤ M := by
        intro h' ξ
        calc |(c t (socHistoryCurrent h') (π t h') ξ +
                socHistoryValueFunction P c Φ R πbar hnb π t.succ
                  (socHistoryStep h' (Φ t (socHistoryCurrent h') (π t h') ξ))) -
                    c t (socHistoryCurrent h') (πbar t h') ξ|
            ≤ |c t (socHistoryCurrent h') (π t h') ξ +
                socHistoryValueFunction P c Φ R πbar hnb π t.succ
                  (socHistoryStep h' (Φ t (socHistoryCurrent h') (π t h') ξ))| +
                |c t (socHistoryCurrent h') (πbar t h') ξ| := abs_sub _ _
          _ ≤ (|c t (socHistoryCurrent h') (π t h') ξ| +
                |socHistoryValueFunction P c Φ R πbar hnb π t.succ
                  (socHistoryStep h' (Φ t (socHistoryCurrent h') (π t h') ξ))|) +
                |c t (socHistoryCurrent h') (πbar t h') ξ| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ ≤ (B + Mnext) + B :=
              add_le_add (add_le_add (hc_bdd t _ (π t h') ξ) (hMnext _))
                (hc_bdd t _ (πbar t h') ξ)
          _ = M := by simp only [M]; ring
      have hBdd_above : ∀ h' : SOCHistoryState X t,
          BddAbove (Set.range fun π' : SOCHistoryPolicy X U ↦
            R t (socHistoryCondMeasure P c πbar hnb t h' (π' t h'))
              (fun ξ ↦ (c t (socHistoryCurrent h') (π t h') ξ +
                socHistoryValueFunction P c Φ R πbar hnb π t.succ
                  (socHistoryStep h' (Φ t (socHistoryCurrent h') (π t h') ξ))) -
                    c t (socHistoryCurrent h') (πbar t h') ξ)) := by
        intro h'
        refine ⟨M, ?_⟩
        rintro _ ⟨π', rfl⟩
        exact (abs_le.mp (hR_bdd t (socHistoryCondMeasure P c πbar hnb t h' (π' t h'))
          (socHistoryCondMeasure_absolutelyContinuous P c πbar hnb t h' (π' t h'))
          _ M (hdiff_bdd h'))).2
      refine ⟨⟨M, fun h' ↦ ?_⟩, fun h' ↦ ?_⟩
      · rw [socHistoryValueFunction_castSucc, socHistoryTailRisk, abs_le]
        have hne : (Set.range fun π' : SOCHistoryPolicy X U ↦
            R t (socHistoryCondMeasure P c πbar hnb t h' (π' t h'))
              (fun ξ ↦ (c t (socHistoryCurrent h') (π t h') ξ +
                socHistoryValueFunction P c Φ R πbar hnb π t.succ
                  (socHistoryStep h' (Φ t (socHistoryCurrent h') (π t h') ξ))) -
                    c t (socHistoryCurrent h') (πbar t h') ξ)).Nonempty := ⟨_, πbar, rfl⟩
        refine ⟨le_csSup_of_le (hBdd_above h') ⟨πbar, rfl⟩ ?_, csSup_le hne ?_⟩
        · exact (abs_le.mp (hR_bdd t (socHistoryCondMeasure P c πbar hnb t h' (πbar t h'))
            (socHistoryCondMeasure_absolutelyContinuous P c πbar hnb t h' (πbar t h'))
            _ M (hdiff_bdd h'))).1
        · rintro _ ⟨π', rfl⟩
          exact (abs_le.mp (hR_bdd t (socHistoryCondMeasure P c πbar hnb t h' (π' t h'))
            (socHistoryCondMeasure_absolutelyContinuous P c πbar hnb t h' (π' t h'))
            _ M (hdiff_bdd h'))).2
      · rw [socHistoryValueFunction_castSucc, socHistoryTailRisk]
        let Q := socHistoryCondMeasure P c πbar hnb t h' (π t h')
        have hQ_ac : Q ≪ P t :=
          socHistoryCondMeasure_absolutelyContinuous P c πbar hnb t h' (π t h')
        have h0_le_step : 0 ≤ R t Q
            (fun ξ ↦ c t (socHistoryCurrent h') (π t h') ξ -
              c t (socHistoryCurrent h') (πbar t h') ξ) := by
          rw [← hR_zero t Q hQ_ac]
          exact hR_mono t Q hQ_ac _ 0
            ⟨2 * B, abs_cost_sub_le (c t _ (π t h')) (c t _ (πbar t h'))
              (hc_bdd t _ (π t h')) (hc_bdd t _ (πbar t h'))⟩
            ⟨0, fun _ ↦ by simp⟩
            (by
              filter_upwards [ae_le_socHistoryCondMeasure P c πbar hnb t h' (π t h')] with ξ hξ
              exact sub_nonneg.mpr hξ)
        have hstep_le_next : R t Q
            (fun ξ ↦ c t (socHistoryCurrent h') (π t h') ξ -
              c t (socHistoryCurrent h') (πbar t h') ξ) ≤
            R t Q (fun ξ ↦ (c t (socHistoryCurrent h') (π t h') ξ +
              socHistoryValueFunction P c Φ R πbar hnb π t.succ
                (socHistoryStep h' (Φ t (socHistoryCurrent h') (π t h') ξ))) -
                  c t (socHistoryCurrent h') (πbar t h') ξ) := by
          refine hR_mono t Q hQ_ac _ _ ⟨M, hdiff_bdd h'⟩
            ⟨2 * B, abs_cost_sub_le (c t _ (π t h')) (c t _ (πbar t h'))
              (hc_bdd t _ (π t h')) (hc_bdd t _ (πbar t h'))⟩ ?_
          exact ae_of_all Q fun ξ ↦ by
            have hnn := hnonneg (socHistoryStep h' (Φ t (socHistoryCurrent h') (π t h') ξ))
            linarith
        exact h0_le_step.trans (hstep_le_next.trans (le_csSup (hBdd_above h') ⟨π, rfl⟩))
  exact ⟨hbar k h, (hbar k h).symm ▸ (hmain k).2 h⟩

end HistoryDependent

/-! ### Non-degenerate two-stage Euclidean witness with Value-at-Risk -/

section ConcreteWitness

/-- Unconstrained state space `ℝ¹` for the two-stage Euclidean witness. -/
@[expose]
def socWitnessX : Fin 3 → Set (EuclideanSpace ℝ (Fin 1)) :=
  Function.const _ Set.univ

/-- Closed unit ball control constraint set `{u ∈ ℝ¹ | ‖u‖ ≤ 1}` for the witness. -/
@[expose]
def socWitnessU : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
  Function.const _ {u | ‖u‖ ≤ 1}

/-- Closed unit ball disturbance set `{ξ ∈ ℝ¹ | ‖ξ‖ ≤ 1}` for the witness. -/
@[expose]
def socWitnessXi : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
  Function.const _ {ξ | ‖ξ‖ ≤ 1}

lemma socWitnessX_closed (k : Fin 3) : IsClosed (socWitnessX k) := isClosed_univ

lemma socWitnessU_closed (t : Fin 2) : IsClosed (socWitnessU t) :=
  isClosed_le continuous_norm continuous_const

lemma socWitnessXi_closed (t : Fin 2) : IsClosed (socWitnessXi t) :=
  isClosed_le continuous_norm continuous_const

private lemma norm_toLp_const_fin1 (a : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ a) : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  rw [PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- Negative disturbance atom `-1` in `↥(socWitnessXi t)`. -/
@[expose]
def socWitnessNeg (t : Fin 2) : ↥(socWitnessXi t) :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)), by simp [socWitnessXi, norm_toLp_const_fin1]⟩

/-- Positive disturbance atom `+1` in `↥(socWitnessXi t)`. -/
@[expose]
def socWitnessPos (t : Fin 2) : ↥(socWitnessXi t) :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), by simp [socWitnessXi, norm_toLp_const_fin1]⟩

private lemma socWitnessNeg_ne_pos (t : Fin 2) : socWitnessNeg t ≠ socWitnessPos t := by
  intro h
  have h0 := congrArg (fun ξ : ↥(socWitnessXi t) ↦ (ξ.1 : EuclideanSpace ℝ (Fin 1)) 0) h
  norm_num [socWitnessNeg, socWitnessPos] at h0

/-- Symmetric two-point Borel probability measure `(1/2) δ_{-1} + (1/2) δ_{+1}` on
`↥(socWitnessXi t)`. -/
@[expose]
noncomputable def socWitnessMeasure : (t : Fin 2) → Measure ↥(socWitnessXi t) :=
  fun t ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac (socWitnessNeg t) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (socWitnessPos t)

instance isProbabilityMeasure_socWitnessMeasure (t : Fin 2) :
    IsProbabilityMeasure (socWitnessMeasure t) := by
  refine ⟨?_⟩
  simp only [socWitnessMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  exact ENNReal.add_halves 1

/-- Bilinear stage cost `c_t(x, u, ξ) = u₀ ξ₀` on the two-stage Euclidean witness. -/
@[expose]
def socWitnessCost :
    (t : Fin 2) →
      ↥(socWitnessX t.castSucc) → ↥(socWitnessU t) → ↥(socWitnessXi t) → ℝ :=
  fun _ _ u ξ ↦ u.1 0 * ξ.1 0

/-- Continuous state transition `Φ_t(x, u, ξ) = x + u + ξ`. -/
@[expose]
def socWitnessTransition :
    (t : Fin 2) → ↥(socWitnessX t.castSucc) → ↥(socWitnessU t) → ↥(socWitnessXi t) →
      ↥(socWitnessX t.succ) :=
  fun _ x u ξ ↦ ⟨x.1 + u.1 + ξ.1, Set.mem_univ _⟩

lemma continuous_socWitnessCost (t : Fin 2) :
    Continuous (fun p : ↥(socWitnessX t.castSucc) × ↥(socWitnessU t) × ↥(socWitnessXi t) ↦
      socWitnessCost t p.1 p.2.1 p.2.2) := by
  have h1 : Continuous
      (fun p : ↥(socWitnessX t.castSucc) × ↥(socWitnessU t) × ↥(socWitnessXi t) ↦
        (p.2.1.1 : EuclideanSpace ℝ (Fin 1)) 0) :=
    (PiLp.continuous_apply 2 _ 0).comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have h2 : Continuous
      (fun p : ↥(socWitnessX t.castSucc) × ↥(socWitnessU t) × ↥(socWitnessXi t) ↦
        (p.2.2.1 : EuclideanSpace ℝ (Fin 1)) 0) :=
    (PiLp.continuous_apply 2 _ 0).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  exact h1.mul h2

lemma continuous_socWitnessTransition (t : Fin 2) :
    Continuous (fun p : ↥(socWitnessX t.castSucc) × ↥(socWitnessU t) × ↥(socWitnessXi t) ↦
      socWitnessTransition t p.1 p.2.1 p.2.2) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous
      (fun p : ↥(socWitnessX t.castSucc) × ↥(socWitnessU t) × ↥(socWitnessXi t) ↦
        (p.1.1 : EuclideanSpace ℝ (Fin 1))) := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous
      (fun p : ↥(socWitnessX t.castSucc) × ↥(socWitnessU t) × ↥(socWitnessXi t) ↦
        (p.2.1.1 : EuclideanSpace ℝ (Fin 1))) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have h3 : Continuous
      (fun p : ↥(socWitnessX t.castSucc) × ↥(socWitnessU t) × ↥(socWitnessXi t) ↦
        (p.2.2.1 : EuclideanSpace ℝ (Fin 1))) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact (h1.add h2).add h3

/-- Reference zero policy `πbar_t(x) = 0`. -/
@[expose]
def socWitnessBarPolicy : SOCMarkovPolicy socWitnessX socWitnessU :=
  fun _ _ ↦ ⟨0, by simp [socWitnessU]⟩

/-- Competing policy `π₁_t(x) = +1`. -/
@[expose]
def socWitnessAltPolicy : SOCMarkovPolicy socWitnessX socWitnessU :=
  fun _ _ ↦ ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), by
    simp [socWitnessU, norm_toLp_const_fin1]⟩

/-- Value-at-Risk risk functional `VaR_{1/2}` used in the concrete witness. -/
@[expose]
noncomputable def socWitnessRisk :
    (t : Fin 2) → Measure ↥(socWitnessXi t) → (↥(socWitnessXi t) → ℝ) → ℝ :=
  fun _ Q f ↦ rvValueAtRisk Q (1 - (1 / 2 : ℝ)) f

/-- `socWitnessBarPolicy` satisfies Assumption 3.2 (`SOCNoUniformlyBetter`). -/
theorem socWitness_noUniformlyBetter :
    SOCNoUniformlyBetter socWitnessMeasure socWitnessCost socWitnessBarPolicy := by
  rw [socNoUniformlyBetter_iff_forall_control]
  intro t x u
  by_cases hu : 0 ≤ u.1 0
  · refine ⟨{socWitnessPos t}, measurableSet_singleton _, ?_, ?_⟩
    · simp [socWitnessMeasure, socWitnessNeg_ne_pos t]
    · filter_upwards [ae_restrict_mem (measurableSet_singleton (socWitnessPos t))] with ξ hξ
      rw [Set.mem_singleton_iff.mp hξ]
      simpa [socWitnessCost, socWitnessBarPolicy, socWitnessPos] using hu
  · push Not at hu
    refine ⟨{socWitnessNeg t}, measurableSet_singleton _, ?_, ?_⟩
    · simp [socWitnessMeasure, (socWitnessNeg_ne_pos t).symm]
    · filter_upwards [ae_restrict_mem (measurableSet_singleton (socWitnessNeg t))] with ξ hξ
      rw [Set.mem_singleton_iff.mp hξ]
      have hnonneg : 0 ≤ -(u.1 0) := by linarith
      simpa [socWitnessCost, socWitnessBarPolicy, socWitnessNeg] using hnonneg

private lemma socWitness_coord_abs_le_one {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ‖ξ‖ ≤ 1) :
    |ξ 0| ≤ 1 := by
  calc |ξ 0| = ‖ξ 0‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ 0
    _ ≤ 1 := hξ

private lemma socWitness_cost_abs_le_one (t : Fin 2) (x : ↥(socWitnessX t.castSucc))
    (u : ↥(socWitnessU t)) (ξ : ↥(socWitnessXi t)) :
    |socWitnessCost t x u ξ| ≤ 1 := by
  rw [socWitnessCost, abs_mul]
  calc |u.1 0| * |ξ.1 0|
      ≤ 1 * 1 := mul_le_mul (socWitness_coord_abs_le_one u.2)
          (socWitness_coord_abs_le_one ξ.2) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma socWitness_ae_measurable_of_ac (t : Fin 2) (Q : Measure ↥(socWitnessXi t))
    (hQ : Q ≪ socWitnessMeasure t) (f : ↥(socWitnessXi t) → ℝ) :
    ∃ f₀ : ↥(socWitnessXi t) → ℝ, Measurable f₀ ∧ f =ᵐ[Q] f₀ ∧
      ∀ M : ℝ, 0 ≤ M → (∀ ξ, |f ξ| ≤ M) → ∀ ξ, |f₀ ξ| ≤ M := by
  classical
  let f₀ : ↥(socWitnessXi t) → ℝ := fun ξ ↦
    if ξ = socWitnessNeg t then f (socWitnessNeg t)
    else if ξ = socWitnessPos t then f (socWitnessPos t) else 0
  have hf₀_meas : Measurable f₀ := by
    refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
    exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  have hcompl_zero : socWitnessMeasure t ({socWitnessNeg t, socWitnessPos t}ᶜ) = 0 := by
    simp [socWitnessMeasure]
  have hQ_compl : Q ({socWitnessNeg t, socWitnessPos t}ᶜ) = 0 := hQ hcompl_zero
  have hae : f =ᵐ[Q] f₀ := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null
      (fun ξ (hξ : ¬f ξ = f₀ ξ) ↦ by_contra fun hmem ↦ hξ ?_) hQ_compl
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hmem
    rcases hmem with rfl | rfl
    · simp [f₀]
    · simp [f₀, (socWitnessNeg_ne_pos t).symm]
  refine ⟨f₀, hf₀_meas, hae, fun M hM0 hM ξ ↦ ?_⟩
  by_cases h1 : ξ = socWitnessNeg t
  · simp [f₀, h1, hM]
  · by_cases h2 : ξ = socWitnessPos t
    · simp [f₀, h2, (socWitnessNeg_ne_pos t).symm, hM]
    · simpa [f₀, h1, h2] using hM0

private lemma socWitness_cond_dirac
    (t : Fin 2) (x' : ↥(socWitnessX t.castSucc)) :
    socCondMeasure socWitnessMeasure socWitnessCost socWitnessBarPolicy
        socWitness_noUniformlyBetter t x' (socWitnessAltPolicy t x') =
      Measure.dirac (socWitnessPos t) := by
  let C := socWitnessSet socWitnessMeasure socWitnessCost socWitnessBarPolicy
    socWitness_noUniformlyBetter t x' (socWitnessAltPolicy t x')
  have hC_pos : 0 < socWitnessMeasure t C := pos_measure_socWitnessSet _ _ _ _ t x' _
  have hC_ae := ae_le_restrict_socWitnessSet socWitnessMeasure socWitnessCost
    socWitnessBarPolicy socWitness_noUniformlyBetter t x' (socWitnessAltPolicy t x')
  have hneg_not_mem : socWitnessNeg t ∉ C := by
    intro hmem
    have hpt : (socWitnessMeasure t).restrict C {socWitnessNeg t} ≠ 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton _), Set.singleton_inter_of_mem hmem]
      simp [socWitnessMeasure, socWitnessNeg_ne_pos t]
    have h_ev : ∀ᵐ ξ ∂((socWitnessMeasure t).restrict C), ξ ≠ socWitnessNeg t := by
      filter_upwards [hC_ae] with ξ hξ h_eq
      subst h_eq
      norm_num [socWitnessCost, socWitnessBarPolicy, socWitnessAltPolicy, socWitnessNeg] at hξ
    exact hpt (measure_mono_null (fun ξ hξ ↦ by simpa using hξ) (ae_iff.mp h_ev))
  have hpos_mem : socWitnessPos t ∈ C := by
    by_contra hnot
    exact hC_pos.ne' (by simp [socWitnessMeasure, hneg_not_mem, hnot])
  ext s hs
  rw [socCondMeasure_def, ProbabilityTheory.cond, smul_apply, Measure.restrict_apply hs,
    smul_eq_mul, Measure.dirac_apply' _ hs]
  have hmeasC : socWitnessMeasure t C = 1 / 2 := by
    simp [socWitnessMeasure, hneg_not_mem, hpos_mem]
  have hinter : socWitnessMeasure t (s ∩ C) =
      s.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) (socWitnessPos t) := by
    by_cases hmem_s : socWitnessPos t ∈ s <;>
      simp [socWitnessMeasure, hneg_not_mem, hpos_mem, hmem_s]
  rw [hmeasC, hinter]
  by_cases hmem_s : socWitnessPos t ∈ s
  · simp only [hmem_s, Set.indicator_of_mem]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · simp [hmem_s]

private lemma socWitness_risk_mono
    (t : Fin 2) (Q : Measure ↥(socWitnessXi t)) [IsProbabilityMeasure Q]
    (hQ : Q ≪ socWitnessMeasure t) (f g : ↥(socWitnessXi t) → ℝ)
    (_ : ∃ M, ∀ ξ, |f ξ| ≤ M) (_ : ∃ M, ∀ ξ, |g ξ| ≤ M) (hle : g ≤ᵐ[Q] f) :
    socWitnessRisk t Q g ≤ socWitnessRisk t Q f := by
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨f₀, hf₀_m, hf_ae, _⟩ := socWitness_ae_measurable_of_ac t Q hQ f
  obtain ⟨g₀, hg₀_m, hg_ae, _⟩ := socWitness_ae_measurable_of_ac t Q hQ g
  have hle₀ : g₀ ≤ᵐ[Q] f₀ := by
    filter_upwards [hg_ae, hle, hf_ae] with ξ h1 h2 h3; linarith
  change rvValueAtRisk Q (1 - 1 / 2) g ≤ rvValueAtRisk Q (1 - 1 / 2) f
  rw [rvValueAtRisk_eq_quantile, rvValueAtRisk_eq_quantile,
    Measure.map_congr hg_ae, Measure.map_congr hf_ae,
    ← rvValueAtRisk_eq_quantile, ← rvValueAtRisk_eq_quantile]
  exact isMonotoneOn_rvValueAtRisk Q hα f₀ hf₀_m g₀ hg₀_m hle₀

private lemma socWitness_risk_zero
    (t : Fin 2) (Q : Measure ↥(socWitnessXi t)) [IsProbabilityMeasure Q]
    (_ : Q ≪ socWitnessMeasure t) : socWitnessRisk t Q 0 = 0 :=
  (isPosHomOn_rvValueAtRisk Q (α := 1 / 2) ⟨by norm_num, by norm_num⟩).map_zero

private lemma socWitness_risk_bdd
    (t : Fin 2) (Q : Measure ↥(socWitnessXi t)) [IsProbabilityMeasure Q]
    (hQ : Q ≪ socWitnessMeasure t) (f : ↥(socWitnessXi t) → ℝ) (M : ℝ)
    (hM : ∀ ξ, |f ξ| ≤ M) : |socWitnessRisk t Q f| ≤ M := by
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (socWitnessPos t))
  obtain ⟨f₀, hf₀_m, hf_ae, hf₀_bdd⟩ := socWitness_ae_measurable_of_ac t Q hQ f
  change |rvValueAtRisk Q (1 - 1 / 2) f| ≤ M
  rw [rvValueAtRisk_eq_quantile, Measure.map_congr hf_ae, ← rvValueAtRisk_eq_quantile]
  exact abs_le_of_isRiskMeasureOn_of_isPosHomOn
    (isRiskSpace_measurableRiskSpace ↥(socWitnessXi t))
    (isRiskMeasureOn_rvValueAtRisk Q hα) (isPosHomOn_rvValueAtRisk Q hα)
    hf₀_m (hf₀_bdd M hM0 hM)

private lemma socWitness_alt_abs_le_two (x₁ : ↥(socWitnessX (1 : Fin 2).castSucc)) :
    |socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition socWitnessRisk
      socWitnessBarPolicy socWitness_noUniformlyBetter socWitnessAltPolicy
      (1 : Fin 2).castSucc x₁| ≤ 2 := by
  rw [socValueFunction_castSucc, socTailRisk_def, abs_le]
  have hB2 : ∀ π' : SOCMarkovPolicy socWitnessX socWitnessU,
      |socWitnessRisk 1 (socCondMeasure socWitnessMeasure socWitnessCost socWitnessBarPolicy
        socWitness_noUniformlyBetter 1 x₁ (π' 1 x₁))
        (fun ξ ↦ (socWitnessCost 1 x₁ (socWitnessAltPolicy 1 x₁) ξ +
          socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
            socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter
            socWitnessAltPolicy (1 : Fin 2).succ
            (socWitnessTransition 1 x₁ (socWitnessAltPolicy 1 x₁) ξ)) -
            socWitnessCost 1 x₁ (socWitnessBarPolicy 1 x₁) ξ)| ≤ 2 := by
    intro π'
    have hlast : (1 : Fin 2).succ = Fin.last 2 := rfl
    have hfun : (fun ξ ↦ (socWitnessCost 1 x₁ (socWitnessAltPolicy 1 x₁) ξ +
          socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
            socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter
            socWitnessAltPolicy (1 : Fin 2).succ
            (socWitnessTransition 1 x₁ (socWitnessAltPolicy 1 x₁) ξ)) -
            socWitnessCost 1 x₁ (socWitnessBarPolicy 1 x₁) ξ) =
        fun ξ ↦ socWitnessCost 1 x₁ (socWitnessAltPolicy 1 x₁) ξ -
          socWitnessCost 1 x₁ (socWitnessBarPolicy 1 x₁) ξ := by
      ext ξ
      rw [hlast, socValueFunction_last, add_zero]
    rw [hfun]
    exact socWitness_risk_bdd 1
      (socCondMeasure socWitnessMeasure socWitnessCost socWitnessBarPolicy
        socWitness_noUniformlyBetter 1 x₁ (π' 1 x₁))
      (socCondMeasure_absolutelyContinuous socWitnessMeasure socWitnessCost socWitnessBarPolicy
        socWitness_noUniformlyBetter 1 x₁ (π' 1 x₁))
      _ 2 (fun ξ ↦ (abs_cost_sub_le (socWitnessCost 1 x₁ (socWitnessAltPolicy 1 x₁))
        (socWitnessCost 1 x₁ (socWitnessBarPolicy 1 x₁))
        (socWitness_cost_abs_le_one 1 x₁ _) (socWitness_cost_abs_le_one 1 x₁ _) ξ).trans_eq
        (by norm_num))
  refine ⟨le_csSup_of_le ⟨2, by rintro _ ⟨π', rfl⟩; exact (abs_le.mp (hB2 π')).2⟩
      ⟨socWitnessBarPolicy, rfl⟩ (abs_le.mp (hB2 socWitnessBarPolicy)).1,
    csSup_le ⟨_, socWitnessBarPolicy, rfl⟩
      (by rintro _ ⟨π', rfl⟩; exact (abs_le.mp (hB2 π')).2)⟩

/-- **Non-degenerate two-stage Euclidean SOC witness** with `VaR_{1/2}`:
`socWitnessBarPolicy` satisfies `SOCNoUniformlyBetter`, achieves `V^{πbar}_0(x) = 0 ≤ V^π_0(x)`
for every policy `π`, and satisfies `0 < V^{π₁}_0(x)` for `socWitnessAltPolicy`. -/
theorem socWitness_timeConsistent (x : ↥(socWitnessX 0)) :
    socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition socWitnessRisk
        socWitnessBarPolicy socWitness_noUniformlyBetter socWitnessBarPolicy 0 x = 0 ∧
      (∀ π : SOCMarkovPolicy socWitnessX socWitnessU,
        0 ≤ socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
          socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter π 0 x) ∧
      0 < socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
        socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter
        socWitnessAltPolicy 0 x := by
  have hbar : socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
      socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter
      socWitnessBarPolicy 0 x = 0 :=
    socValueFunction_bar_eq_zero socWitnessMeasure socWitnessCost socWitnessTransition
      socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter socWitness_risk_zero 0 x
  have hnonneg : ∀ π : SOCMarkovPolicy socWitnessX socWitnessU,
      0 ≤ socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
        socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter π 0 x := by
    intro π
    have htc := soc_time_consistency_bounded socWitnessMeasure socWitnessCost socWitnessTransition
      socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter
      socWitness_risk_mono socWitness_risk_zero socWitness_risk_bdd
      socWitness_cost_abs_le_one π 0 x
    linarith [htc.1, htc.2]
  have halt_pos : 0 < socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
      socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter socWitnessAltPolicy 0 x := by
    let x₀ : ↥(socWitnessX (0 : Fin 2).castSucc) := x
    change 0 < socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
      socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter
      socWitnessAltPolicy (0 : Fin 2).castSucc x₀
    rw [socValueFunction_castSucc, socTailRisk_def]
    have hV1_nonneg : ∀ x₁ : ↥(socWitnessX (0 : Fin 2).succ),
        0 ≤ socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
          socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter
          socWitnessAltPolicy (0 : Fin 2).succ x₁ := by
      intro x₁
      have htc := soc_time_consistency_bounded socWitnessMeasure socWitnessCost socWitnessTransition
        socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter
        socWitness_risk_mono socWitness_risk_zero socWitness_risk_bdd
        socWitness_cost_abs_le_one socWitnessAltPolicy (0 : Fin 2).succ x₁
      linarith [htc.1, htc.2]
    have hbdd_at_0 : BddAbove (Set.range fun π' : SOCMarkovPolicy socWitnessX socWitnessU ↦
        socWitnessRisk 0 (socCondMeasure socWitnessMeasure socWitnessCost socWitnessBarPolicy
          socWitness_noUniformlyBetter 0 x₀ (π' 0 x₀))
          (fun ξ ↦ (socWitnessCost 0 x₀ (socWitnessAltPolicy 0 x₀) ξ +
            socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
              socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter
              socWitnessAltPolicy (0 : Fin 2).succ
              (socWitnessTransition 0 x₀ (socWitnessAltPolicy 0 x₀) ξ)) -
              socWitnessCost 0 x₀ (socWitnessBarPolicy 0 x₀) ξ)) := by
      refine ⟨4, ?_⟩
      rintro _ ⟨π', rfl⟩
      have hQ := socCondMeasure_absolutelyContinuous socWitnessMeasure socWitnessCost
        socWitnessBarPolicy socWitness_noUniformlyBetter 0 x₀ (π' 0 x₀)
      refine (abs_le.mp (socWitness_risk_bdd 0
        (socCondMeasure socWitnessMeasure socWitnessCost socWitnessBarPolicy
          socWitness_noUniformlyBetter 0 x₀ (π' 0 x₀)) hQ _ 4 fun ξ ↦ ?_)).2
      have h01 : (0 : Fin 2).succ = (1 : Fin 2).castSucc := rfl
      have hV1_le := h01 ▸ socWitness_alt_abs_le_two
        (socWitnessTransition 0 x₀ (socWitnessAltPolicy 0 x₀) ξ)
      calc |(socWitnessCost 0 x₀ (socWitnessAltPolicy 0 x₀) ξ +
              socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
                socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter
                socWitnessAltPolicy (0 : Fin 2).succ
                (socWitnessTransition 0 x₀ (socWitnessAltPolicy 0 x₀) ξ)) -
                socWitnessCost 0 x₀ (socWitnessBarPolicy 0 x₀) ξ|
          ≤ (|socWitnessCost 0 x₀ (socWitnessAltPolicy 0 x₀) ξ| +
              |socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
                socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter
                socWitnessAltPolicy (0 : Fin 2).succ
                (socWitnessTransition 0 x₀ (socWitnessAltPolicy 0 x₀) ξ)|) +
              |socWitnessCost 0 x₀ (socWitnessBarPolicy 0 x₀) ξ| :=
            (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (1 + 2) + 1 := add_le_add (add_le_add (socWitness_cost_abs_le_one 0 x₀ _ ξ)
            hV1_le) (socWitness_cost_abs_le_one 0 x₀ _ ξ)
        _ = 4 := by norm_num
    refine lt_of_lt_of_le ?_ (le_csSup hbdd_at_0 ⟨socWitnessAltPolicy, rfl⟩)
    dsimp only
    rw [socWitness_cond_dirac 0 x₀, socWitnessRisk]
    have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hdirac_ac : Measure.dirac (socWitnessPos 0) ≪ socWitnessMeasure 0 := by
      intro s hs
      by_contra hne
      have hpos_mem : socWitnessPos 0 ∈ s := by
        by_contra hnot
        exact hne (by simp [hnot])
      have hne0 : socWitnessMeasure 0 s ≠ 0 := by
        simp [socWitnessMeasure, hpos_mem]
      exact hne0 hs
    obtain ⟨f₀, hf₀_m, hf_ae, _⟩ := socWitness_ae_measurable_of_ac 0
      (Measure.dirac (socWitnessPos 0)) hdirac_ac
      (fun ξ : ↥(socWitnessXi 0) ↦
        (socWitnessCost 0 x₀ (socWitnessAltPolicy 0 x₀) ξ +
          socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
            socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter
            socWitnessAltPolicy (0 : Fin 2).succ
            (socWitnessTransition 0 x₀ (socWitnessAltPolicy 0 x₀) ξ)) -
          socWitnessCost 0 x₀ (socWitnessBarPolicy 0 x₀) ξ)
    have hf₀_val : f₀ (socWitnessPos 0) =
        (socWitnessCost 0 x₀ (socWitnessAltPolicy 0 x₀) (socWitnessPos 0) +
          socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
            socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter
            socWitnessAltPolicy (0 : Fin 2).succ
            (socWitnessTransition 0 x₀ (socWitnessAltPolicy 0 x₀) (socWitnessPos 0))) -
          socWitnessCost 0 x₀ (socWitnessBarPolicy 0 x₀) (socWitnessPos 0) := by
      have hae_pt : ∀ᵐ ξ ∂(Measure.dirac (socWitnessPos 0)), _ = f₀ ξ := hf_ae
      by_contra hne
      have hzero : Measure.dirac (socWitnessPos 0) {socWitnessPos 0} = 0 :=
        measure_mono_null (fun ξ hξ ↦ by
          rw [Set.mem_singleton_iff] at hξ
          subst hξ; exact fun h ↦ hne h.symm) (ae_iff.mp hae_pt)
      simp at hzero
    have hae_const : f₀ =ᵐ[Measure.dirac (socWitnessPos 0)]
        fun _ ↦ f₀ (socWitnessPos 0) := by
      change ∀ᵐ ξ ∂(Measure.dirac (socWitnessPos 0)), f₀ ξ = f₀ (socWitnessPos 0)
      rw [ae_dirac_iff (measurableSet_eq_fun hf₀_m measurable_const)]
    have hdirac_eq : rvValueAtRisk (Measure.dirac (socWitnessPos 0)) (1 - 1 / 2)
        (fun ξ ↦ (socWitnessCost 0 x₀ (socWitnessAltPolicy 0 x₀) ξ +
          socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
            socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter
            socWitnessAltPolicy (0 : Fin 2).succ
            (socWitnessTransition 0 x₀ (socWitnessAltPolicy 0 x₀) ξ)) -
          socWitnessCost 0 x₀ (socWitnessBarPolicy 0 x₀) ξ) =
        (socWitnessCost 0 x₀ (socWitnessAltPolicy 0 x₀) (socWitnessPos 0) +
          socValueFunction socWitnessMeasure socWitnessCost socWitnessTransition
            socWitnessRisk socWitnessBarPolicy socWitness_noUniformlyBetter
            socWitnessAltPolicy (0 : Fin 2).succ
            (socWitnessTransition 0 x₀ (socWitnessAltPolicy 0 x₀) (socWitnessPos 0))) -
          socWitnessCost 0 x₀ (socWitnessBarPolicy 0 x₀) (socWitnessPos 0) := by
      rw [rvValueAtRisk_eq_quantile, Measure.map_congr (hf_ae.trans hae_const), hf₀_val,
        ← rvValueAtRisk_eq_quantile,
        (isRiskMeasureOn_rvValueAtRisk (Measure.dirac (socWitnessPos 0)) hα).map_const_of_posHom
          (isPosHomOn_rvValueAtRisk (Measure.dirac (socWitnessPos 0)) hα)]
    rw [hdirac_eq]
    have hval1 : socWitnessCost 0 x₀ (socWitnessAltPolicy 0 x₀) (socWitnessPos 0) = 1 := by
      simp [socWitnessCost, socWitnessAltPolicy, socWitnessPos]
    have hval0 : socWitnessCost 0 x₀ (socWitnessBarPolicy 0 x₀) (socWitnessPos 0) = 0 := by
      simp [socWitnessCost, socWitnessBarPolicy]
    have hnn :=
      hV1_nonneg (socWitnessTransition 0 x₀ (socWitnessAltPolicy 0 x₀) (socWitnessPos 0))
    linarith
  exact ⟨hbar, hnonneg, halt_pos⟩

end ConcreteWitness

end Papers.arxiv_2611_23640
