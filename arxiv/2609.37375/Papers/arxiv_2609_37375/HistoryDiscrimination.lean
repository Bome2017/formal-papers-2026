module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37375.ConsistencyRate
public import Papers.arxiv_2609_37375.HelstromOptimality
public import Papers.arxiv_2609_37375.IteratedRegister

/-!
# Optimal Helstrom Discrimination of Histories and Fuchs--Caves Fidelity

This module formalizes Theorem 6.4, Remark 6.5,
and Remark 6.6 of Andrew Lesniewski, *"Consistent histories and the
ultrametric on infinite tensor products of Hilbert spaces"* (`arXiv:2609.37375v1`), under
standard Lean axioms.

## Main declarations

* `RecordFamily.helstromError`, `RecordFamily.helstromError_def`,
  `RecordFamily.isLeast_helstromError`,
  `BranchStructure.norm_inner_iteratedRecordVec_eq_norm_dowkerHalliwellRatio`,
  `RecordFamily.helstromError_eq_div`, `RecordFamily.helstromError_bounds`,
  `RecordFamily.neg_log_helstromError_bounds`,
  `RecordFamily.consistencyRate_eq_limsup_helstromError`,
  `RecordFamily.optimal_discrimination_of_histories`,
  `BranchStructure.optimal_discrimination_of_histories`: optimal joint measurement discrimination of
  $N$-step cumulative records and operational hypothesis-testing characterization of the consistency
  rate.
* `FinitePOVM`, `FinitePOVM.bhattacharyyaFidelity`, `FinitePOVM.bhattacharyyaFidelity_def`,
  `pureFidelity_le_bhattacharyyaFidelity`, `fuchsCavesOptimalPOVM`,
  `fuchsCavesOptimalPOVM_bhattacharyyaFidelity`, `isLeast_bhattacharyyaFidelity`,
  `RecordFamily.isLeast_stepFidelity_bhattacharyya`: Fuchs--Caves per-step variational
  characterization of quantum fidelity via classical Bhattacharyya fidelity over finite POVMs.
* `RecordFamily.three_readings_of_consistencyRate`: equivalence of the sector ultrametric,
  decoherence rate, and Helstrom hypothesis-testing rate.

## Source correspondence

* Section 6: Theorem 6.4 (`\label{thm:helstrom}`, Equations
  `\eqref{eq:helstrom}`--`\eqref{eq:helstrom-SN}`), Remark 6.5, and
  Remark 6.6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter Set
open scoped Real NNReal ComplexInnerProductSpace BigOperators Topology

/-! ### 1. Optimal Discrimination of Cumulative History Records (Theorem 6.4) -/

section HistoryDiscrimination

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For a branch structure `B`, the modulus of the overlap of the $N$-step cumulative record
vectors coincides with the modulus of the Dowker--Halliwell consistency ratio:
$|\langle R_N(\boldsymbol{\Theta}), R_N(\boldsymbol{\Omega})\rangle| =
|\mathfrak{d}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})|$. -/
theorem BranchStructure.norm_inner_iteratedRecordVec_eq_norm_dowkerHalliwellRatio
    (B : BranchStructure X H) (Ω Θ : History X) (N : ℕ) :
    ‖⟪iteratedRecordVec B.record Θ N, iteratedRecordVec B.record Ω N⟫‖ =
      ‖B.dowkerHalliwellRatio Ω Θ N‖ := by
  rw [norm_inner_iteratedRecordVec, B.norm_dowkerHalliwellRatio]

namespace RecordFamily

variable (r : RecordFamily X H)

/-- The Helstrom minimum error probability
$\mathbb{P}_{\mathrm{err}}^{(N)} = \frac{1}{2}\bigl(1 - \sqrt{1 - q_N^2}\bigr)$ for discriminating
two pure $N$-step cumulative record states presented with equal prior probabilities, where
$q_N = \prod_{m < N} F_m(\boldsymbol{\Omega}, \boldsymbol{\Theta})$. -/
noncomputable def helstromError (Ω Θ : History X) (N : ℕ) : ℝ :=
  (1 - Real.sqrt (1 - (r.cumulativeFidelity Ω Θ N) ^ 2)) / 2

theorem helstromError_def (Ω Θ : History X) (N : ℕ) :
    r.helstromError Ω Θ N =
      (1 - Real.sqrt (1 - (r.cumulativeFidelity Ω Θ N) ^ 2)) / 2 := by
  rfl

/-- `r.helstromError Ω Θ N` is the minimum equal-prior discrimination error probability over all
binary POVMs on `IteratedRegister H N` deciding between `iteratedRecordVec r Ω N` and
`iteratedRecordVec r Θ N`. -/
theorem isLeast_helstromError (Ω Θ : History X) (N : ℕ) :
    IsLeast {p : ℝ | ∃ M : BinaryPOVM (IteratedRegister H N),
      p = M.errorProb (iteratedRecordVec r Ω N) (iteratedRecordVec r Θ N)}
      (r.helstromError Ω Θ N) := by
  have hleast := isLeast_binaryPOVM_errorProb
    (norm_iteratedRecordVec r Ω N) (norm_iteratedRecordVec r Θ N)
  have hq : ‖⟪iteratedRecordVec r Ω N, iteratedRecordVec r Θ N⟫‖ =
      r.cumulativeFidelity Ω Θ N := by
    rw [norm_inner_symm, norm_inner_iteratedRecordVec]
  have heq : (1 / 2 : ℝ) *
      (1 - Real.sqrt (1 - ‖⟪iteratedRecordVec r Ω N, iteratedRecordVec r Θ N⟫‖ ^ 2)) =
      r.helstromError Ω Θ N := by
    rw [hq, r.helstromError_def]
    ring
  rwa [heq] at hleast

/-- Rationalized form of the Helstrom discrimination error probability:
$$\mathbb{P}_{\mathrm{err}}^{(N)} = \frac{q_N^2}{2(1 + \sqrt{1 - q_N^2})}.$$ -/
theorem helstromError_eq_div (Ω Θ : History X) (N : ℕ) :
    r.helstromError Ω Θ N =
      (r.cumulativeFidelity Ω Θ N) ^ 2 /
        (2 * (1 + Real.sqrt (1 - (r.cumulativeFidelity Ω Θ N) ^ 2))) := by
  rw [r.helstromError_def]
  set q := r.cumulativeFidelity Ω Θ N
  have hq_nn : 0 ≤ q := r.cumulativeFidelity_nonneg Ω Θ N
  have hq_le : q ≤ 1 := r.cumulativeFidelity_le_one Ω Θ N
  have h1q : 0 ≤ 1 - q ^ 2 := by nlinarith
  set s := Real.sqrt (1 - q ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - q ^ 2 := Real.sq_sqrt h1q
  have hdenom : 2 * (1 + s) ≠ 0 := by linarith
  rw [div_eq_div_iff two_ne_zero hdenom]
  nlinarith

/-- Two-sided quadratic fidelity bounds on the Helstrom discrimination error probability:
$$q_N^2 / 4 \le \mathbb{P}_{\mathrm{err}}^{(N)} \le q_N^2 / 2.$$ -/
theorem helstromError_bounds (Ω Θ : History X) (N : ℕ) :
    (r.cumulativeFidelity Ω Θ N) ^ 2 / 4 ≤ r.helstromError Ω Θ N ∧
      r.helstromError Ω Θ N ≤ (r.cumulativeFidelity Ω Θ N) ^ 2 / 2 := by
  rw [r.helstromError_eq_div]
  set q := r.cumulativeFidelity Ω Θ N
  have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
  set s := Real.sqrt (1 - q ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le_one : s ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  constructor
  · exact div_le_div_of_nonneg_left hq2_nn (by linarith) (by linarith)
  · exact div_le_div_of_nonneg_left hq2_nn (by norm_num) (by linarith)

/-- Two-sided logarithmic comparison between the Helstrom discrimination error probability and the
negative log-interference when all per-step fidelities up to step $N$ are positive:
$$2 S_N + \log 2 \le -\log \mathbb{P}_{\mathrm{err}}^{(N)} \le 2 S_N + \log 4.$$ -/
theorem neg_log_helstromError_bounds (Ω Θ : History X) {N : ℕ}
    (hpos : ∀ m < N, 0 < r.stepFidelity Ω Θ m) :
    2 * r.negLogInterference Ω Θ N + Real.log 2 ≤ -Real.log (r.helstromError Ω Θ N) ∧
      -Real.log (r.helstromError Ω Θ N) ≤ 2 * r.negLogInterference Ω Θ N + Real.log 4 := by
  obtain ⟨hlow, hhigh⟩ := r.helstromError_bounds Ω Θ N
  set q := r.cumulativeFidelity Ω Θ N
  have hq_pos : 0 < q := r.cumulativeFidelity_pos_of_forall_pos hpos
  have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq_pos
  have hq4_pos : 0 < q ^ 2 / 4 := div_pos hq2_pos (by norm_num)
  have hP_pos : 0 < r.helstromError Ω Θ N := lt_of_lt_of_le hq4_pos hlow
  have hlog_low : Real.log (q ^ 2 / 4) ≤ Real.log (r.helstromError Ω Θ N) :=
    Real.log_le_log hq4_pos hlow
  have hlog_high : Real.log (r.helstromError Ω Θ N) ≤ Real.log (q ^ 2 / 2) :=
    Real.log_le_log hP_pos hhigh
  have hlog_q2 : Real.log (q ^ 2) = -2 * r.negLogInterference Ω Θ N := by
    rw [Real.log_pow, r.negLogInterference_def]
    push_cast
    ring
  rw [Real.log_div hq2_pos.ne' (by norm_num), hlog_q2] at hlog_low
  rw [Real.log_div hq2_pos.ne' (by norm_num), hlog_q2] at hlog_high
  constructor <;> linarith

private lemma tendsto_const_div_log_nat (c : ℝ) :
    Tendsto (fun N : ℕ ↦ c / Real.log (N : ℝ)) atTop (𝓝 0) := by
  simpa using tendsto_const_nhds.div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma limsup_eq_of_sub_tendsto_zero {u v : ℕ → ℝ}
    (hu_bdd : atTop.IsBoundedUnder (· ≤ ·) u)
    (hu_cobdd : atTop.IsCoboundedUnder (· ≤ ·) u)
    (hdiff : Tendsto (fun N : ℕ ↦ v N - u N) atTop (𝓝 0)) :
    limsup v atTop = limsup u atTop := by
  have hev_one : ∀ᶠ N in atTop, |v N - u N| < 1 := by
    have h := (Metric.tendsto_nhds.mp hdiff) 1 zero_lt_one
    simpa [Real.dist_eq] using h
  rcases hu_bdd with ⟨B, hB⟩
  have hB' : ∀ᶠ N in atTop, u N ≤ B := eventually_map.mp hB
  have hu_bdd' : atTop.IsBoundedUnder (· ≤ ·) u := ⟨B, hB⟩
  have hv_bdd : atTop.IsBoundedUnder (· ≤ ·) v := by
    refine ⟨B + 1, eventually_map.mpr ?_⟩
    filter_upwards [hB', hev_one] with N hBN hN
    linarith [(abs_lt.mp hN).2]
  have hv_cobdd : atTop.IsCoboundedUnder (· ≤ ·) v := by
    rcases hu_cobdd with ⟨A, hA⟩
    refine ⟨A - 1, fun a ha ↦ ?_⟩
    have ha' : ∀ᶠ N in atTop, v N ≤ a := eventually_map.mp ha
    have hu_le : A ≤ a + 1 := by
      apply hA
      rw [eventually_map]
      filter_upwards [ha', hev_one] with N hNa hN
      linarith [(abs_lt.mp hN).1]
    linarith
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    have hu_lt : ∀ᶠ N in atTop, u N < limsup u atTop + ε / 2 :=
      eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε2) hu_bdd'
    have hdiff_lt : ∀ᶠ N in atTop, |v N - u N| < ε / 2 := by
      have h := (Metric.tendsto_nhds.mp hdiff) (ε / 2) hε2
      simpa [Real.dist_eq] using h
    refine limsup_le_of_le hv_cobdd ?_
    filter_upwards [hu_lt, hdiff_lt] with N huN hdN
    linarith [(abs_lt.mp hdN).2]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    have hv_lt : ∀ᶠ N in atTop, v N < limsup v atTop + ε / 2 :=
      eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε2) hv_bdd
    have hdiff_lt : ∀ᶠ N in atTop, |v N - u N| < ε / 2 := by
      have h := (Metric.tendsto_nhds.mp hdiff) (ε / 2) hε2
      simpa [Real.dist_eq] using h
    refine limsup_le_of_le hu_cobdd ?_
    filter_upwards [hv_lt, hdiff_lt] with N hvN hdN
    linarith [(abs_lt.mp hdN).1]

/-- Operational Helstrom characterization of the consistency rate: for a decohering pair
($\boldsymbol{\Omega} \not\sim \boldsymbol{\Theta}$) with $\inf_m F_m \ge c > 0$,
$$\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) =
\limsup_{N \to \infty} \frac{\log(-\log \mathbb{P}_{\mathrm{err}}^{(N)})}{\log N}.$$ -/
theorem consistencyRate_eq_limsup_helstromError {Ω Θ : History X} {c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m)
    (hnot : ¬ r.MergerEquiv Ω Θ) :
    r.consistencyRate Ω Θ =
      limsup (fun N : ℕ ↦ Real.log (-Real.log (r.helstromError Ω Θ N)) / Real.log (N : ℝ))
        atTop := by
  have hS_top : Tendsto (r.negLogInterference Ω Θ) atTop atTop :=
    r.tendsto_negLogInterference_atTop (fun m ↦ hc.trans_le (hF m)) hnot
  set u : ℕ → ℝ := fun N ↦ posLog (r.negLogInterference Ω Θ N) / Real.log (N : ℝ)
  set v : ℕ → ℝ := fun N ↦ Real.log (-Real.log (r.helstromError Ω Θ N)) / Real.log (N : ℝ)
  rw [r.consistencyRate_eq_limsup_posLog_negLogInterference hc hF]
  obtain ⟨hu_bdd, hu_cobdd⟩ := r.posLog_negLogInterference_div_log_bdd hc hF
  symm
  refine limsup_eq_of_sub_tendsto_zero hu_bdd hu_cobdd ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_log_nat (Real.log 3)) ?_ ?_
  · filter_upwards [hS_top.eventually_ge_atTop 1, eventually_ge_atTop 2] with N hS1 hN2
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
    have hS_pos : 0 < r.negLogInterference Ω Θ N := lt_of_lt_of_le zero_lt_one hS1
    obtain ⟨hP_low, _⟩ :=
      r.neg_log_helstromError_bounds Ω Θ (N := N) (fun m _ ↦ hc.trans_le (hF m))
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hS_le_P : r.negLogInterference Ω Θ N ≤ -Real.log (r.helstromError Ω Θ N) := by linarith
    have hposLog_eq : posLog (r.negLogInterference Ω Θ N) =
        Real.log (r.negLogInterference Ω Θ N) := by
      rw [posLog_def]
      exact max_eq_right (Real.log_nonneg hS1)
    have hlog_le : posLog (r.negLogInterference Ω Θ N) ≤
        Real.log (-Real.log (r.helstromError Ω Θ N)) := by
      rw [hposLog_eq]
      exact Real.log_le_log hS_pos hS_le_P
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right hlog_le hlog_pos.le)
  · filter_upwards [hS_top.eventually_ge_atTop (max 1 (Real.log 4)), eventually_ge_atTop 2]
      with N hS_ge hN2
    have hS1 : 1 ≤ r.negLogInterference Ω Θ N := (le_max_left 1 _).trans hS_ge
    have hS_log4 : Real.log 4 ≤ r.negLogInterference Ω Θ N := (le_max_right 1 _).trans hS_ge
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
    have hS_pos : 0 < r.negLogInterference Ω Θ N := lt_of_lt_of_le zero_lt_one hS1
    obtain ⟨hP_low, hP_high⟩ :=
      r.neg_log_helstromError_bounds Ω Θ (N := N) (fun m _ ↦ hc.trans_le (hF m))
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hP_pos : 0 < -Real.log (r.helstromError Ω Θ N) := by linarith
    have hP_le_3S : -Real.log (r.helstromError Ω Θ N) ≤
        3 * r.negLogInterference Ω Θ N := by linarith
    have hposLog_eq : posLog (r.negLogInterference Ω Θ N) =
        Real.log (r.negLogInterference Ω Θ N) := by
      rw [posLog_def]
      exact max_eq_right (Real.log_nonneg hS1)
    have hlog_le : Real.log (-Real.log (r.helstromError Ω Θ N)) ≤
        Real.log 3 + posLog (r.negLogInterference Ω Θ N) := by
      rw [hposLog_eq, ← Real.log_mul (by norm_num) hS_pos.ne']
      exact Real.log_le_log hP_pos hP_le_3S
    have hdiv := div_le_div_of_nonneg_right hlog_le hlog_pos.le
    rw [add_div] at hdiv
    dsimp [u, v]
    linarith

/-- Optimal discrimination of histories: for a decohering pair ($\sum_m b_m = \infty$) with
$\inf_m F_m \ge c > 0$, `r.helstromError Ω Θ N` is the minimum equal-prior error probability over
all binary POVMs on `IteratedRegister H N` deciding between the $N$-step cumulative records
$R_{\boldsymbol{\Omega}, N}$ and $R_{\boldsymbol{\Theta}, N}$, the cumulative overlap modulus
$q_N = |\langle R_{\boldsymbol{\Theta}, N}, R_{\boldsymbol{\Omega}, N}\rangle|$ coincides with
$|\mathfrak{d}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})|$ for every branch structure over `r`,
and the consistency rate equals
$\limsup_{N \to \infty} \log(-\log \mathbb{P}_{\mathrm{err}}^{(N)}) / \log N$. -/
theorem optimal_discrimination_of_histories {Ω Θ : History X} {c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m)
    (hnot : ¬ r.MergerEquiv Ω Θ) :
    (∀ N : ℕ, IsLeast {p : ℝ | ∃ M : BinaryPOVM (IteratedRegister H N),
        p = M.errorProb (iteratedRecordVec r Ω N) (iteratedRecordVec r Θ N)}
        (r.helstromError Ω Θ N)) ∧
      (∀ N : ℕ, ‖⟪iteratedRecordVec r Θ N, iteratedRecordVec r Ω N⟫‖ =
        r.cumulativeFidelity Ω Θ N) ∧
      (∀ B : BranchStructure X H, B.record = r → ∀ N : ℕ,
        ‖⟪iteratedRecordVec r Θ N, iteratedRecordVec r Ω N⟫‖ =
          ‖B.dowkerHalliwellRatio Ω Θ N‖) ∧
      r.consistencyRate Ω Θ =
        limsup (fun N : ℕ ↦ Real.log (-Real.log (r.helstromError Ω Θ N)) / Real.log (N : ℝ))
          atTop := by
  refine ⟨r.isLeast_helstromError Ω Θ, norm_inner_iteratedRecordVec r Ω Θ, ?_,
    r.consistencyRate_eq_limsup_helstromError hc hF hnot⟩
  intro B hB N
  subst hB
  exact B.norm_inner_iteratedRecordVec_eq_norm_dowkerHalliwellRatio Ω Θ N

end RecordFamily

/-- Branch-structure form of optimal history discrimination combining POVM optimality of
$\mathbb{P}_{\mathrm{err}}^{(N)}$, the Dowker--Halliwell overlap identity
$|\langle R_{\boldsymbol{\Theta}, N}, R_{\boldsymbol{\Omega}, N}\rangle| =
|\mathfrak{d}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})|$, and the asymptotic rate formula
$\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) =
\limsup_{N \to \infty} \log(-\log \mathbb{P}_{\mathrm{err}}^{(N)}) / \log N$. -/
theorem BranchStructure.optimal_discrimination_of_histories (B : BranchStructure X H)
    {Ω Θ : History X} {c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ B.record.stepFidelity Ω Θ m)
    (hnot : ¬ B.record.MergerEquiv Ω Θ) :
    (∀ N : ℕ, IsLeast {p : ℝ | ∃ M : BinaryPOVM (IteratedRegister H N),
        p = M.errorProb (iteratedRecordVec B.record Ω N) (iteratedRecordVec B.record Θ N)}
        (B.record.helstromError Ω Θ N)) ∧
      (∀ N : ℕ, ‖⟪iteratedRecordVec B.record Θ N, iteratedRecordVec B.record Ω N⟫‖ =
        ‖B.dowkerHalliwellRatio Ω Θ N‖) ∧
      B.record.consistencyRate Ω Θ =
        limsup (fun N : ℕ ↦
          Real.log (-Real.log (B.record.helstromError Ω Θ N)) / Real.log (N : ℝ)) atTop :=
  ⟨B.record.isLeast_helstromError Ω Θ,
    B.norm_inner_iteratedRecordVec_eq_norm_dowkerHalliwellRatio Ω Θ,
    B.record.consistencyRate_eq_limsup_helstromError hc hF hnot⟩

end HistoryDiscrimination

/-! ### 2. Fuchs--Caves Per-Step Variational Fidelity and Three Readings of the Rate -/

/-- A finite-outcome positive operator-valued measure (POVM) indexed by a finite type `ι` on a
complex inner product space `E`, consisting of symmetric positive semidefinite effect operators
`effect i : E →L[ℂ] E` summing to the identity operator `1`. -/
structure FinitePOVM (ι : Type*) [Fintype ι] (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  /-- Effect operator associated with outcome `i : ι`. -/
  effect : ι → E →L[ℂ] E
  /-- Symmetry (Hermiticity) of each effect operator. -/
  isSymm_effect : ∀ i x y, ⟪effect i x, y⟫ = ⟪x, effect i y⟫
  /-- Positive semidefiniteness of each effect operator. -/
  nonneg_effect : ∀ i x, 0 ≤ (⟪x, effect i x⟫).re
  /-- Completeness relation `∑ i, effect i = 1`. -/
  sum_effect_eq_one : ∑ i : ι, effect i = 1

section FuchsCaves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Classical Bhattacharyya fidelity (affinity) between the Born outcome distributions induced by a
finite POVM `M` on vectors `u, v ∈ E`:
$$F_{\mathrm{cl}}(M; u, v) =
\sum_{i \in \iota} \sqrt{\mathrm{Re}\langle u, E_i u\rangle \,
  \mathrm{Re}\langle v, E_i v\rangle}.$$ -/
noncomputable def FinitePOVM.bhattacharyyaFidelity {ι : Type*} [Fintype ι]
    (M : FinitePOVM ι E) (u v : E) : ℝ :=
  ∑ i : ι, Real.sqrt ((⟪u, M.effect i u⟫).re * (⟪v, M.effect i v⟫).re)

theorem FinitePOVM.bhattacharyyaFidelity_def {ι : Type*} [Fintype ι]
    (M : FinitePOVM ι E) (u v : E) :
    M.bhattacharyyaFidelity u v =
      ∑ i : ι, Real.sqrt ((⟪u, M.effect i u⟫).re * (⟪v, M.effect i v⟫).re) := by
  rfl

private lemma norm_inner_effect_le_sqrt {ι : Type*} [Fintype ι]
    (M : FinitePOVM ι E) (i : ι) (u v : E) :
    ‖⟪u, M.effect i v⟫‖ ≤
      Real.sqrt ((⟪u, M.effect i u⟫).re * (⟪v, M.effect i v⟫).re) := by
  set A := M.effect i
  set a := (⟪u, A u⟫).re
  set b := (⟪v, A v⟫).re
  set r := ‖⟪u, A v⟫‖
  have ha : 0 ≤ a := M.nonneg_effect i u
  have hb : 0 ≤ b := M.nonneg_effect i v
  have hr : 0 ≤ r := norm_nonneg _
  rcases exists_unit_phase_inner_eq_norm u (A v) with ⟨c, hc, halign⟩
  set u' := c • u
  have hu'_re : (⟪u', A u'⟫).re = a := by
    dsimp [u', a]
    rw [inner_op_smul_of_norm_eq_one A hc u]
  have hv_u' : ⟪v, A u'⟫ = (r : ℂ) := by
    rw [← M.isSymm_effect i v u', ← inner_conj_symm, halign, Complex.conj_ofReal]
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * r * t + b := by
    intro t
    have hnn : 0 ≤ (⟪t • u' - v, A (t • u' - v)⟫).re := M.nonneg_effect i (t • u' - v)
    have hexp :
        ⟪t • u' - v, A (t • u' - v)⟫ =
          ((t : ℝ) ^ 2 : ℂ) * ⟪u', A u'⟫ - (t : ℂ) * (r : ℂ) -
            (t : ℂ) * (r : ℂ) + ⟪v, A v⟫ := by
      rw [← Complex.coe_smul t]
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, halign, hv_u']
      ring
    have hre := congrArg Complex.re hexp
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← Complex.ofReal_pow, hu'_re] at hre
    have hb_eq : (⟪v, A v⟫).re = b := rfl
    rw [hb_eq] at hre
    linarith
  have hr_sq : r ^ 2 ≤ a * b := by
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · rw [← ha0] at hquad ⊢
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        have hq := hquad ((b + 1) / (2 * r))
        have hcancel : 2 * r * ((b + 1) / (2 * r)) = b + 1 := by
          field_simp [hr_pos.ne']
        rw [zero_mul, zero_sub, hcancel] at hq
        linarith
    · have hq := hquad (r / a)
      have hrew : a * (r / a) ^ 2 - 2 * r * (r / a) + b = b - r ^ 2 / a := by
        field_simp [ha_pos.ne']
        ring
      rw [hrew] at hq
      have hle : r ^ 2 / a ≤ b := by linarith
      linarith [(div_le_iff₀ ha_pos).mp hle]
  rw [← Real.sqrt_sq hr]
  exact Real.sqrt_le_sqrt hr_sq

/-- Fuchs--Caves inequality for pure-state fidelity: for any finite-outcome POVM `M` on `E` and any
vectors `u, v ∈ E`, the quantum fidelity $|\langle u, v\rangle|$ is bounded above by the classical
Bhattacharyya fidelity of the measurement outcome distributions. -/
theorem pureFidelity_le_bhattacharyyaFidelity {ι : Type*} [Fintype ι]
    (M : FinitePOVM ι E) (u v : E) :
    pureFidelity u v ≤ M.bhattacharyyaFidelity u v := by
  rw [pureFidelity_def, M.bhattacharyyaFidelity_def]
  have hsum : ⟪u, v⟫ = ∑ i : ι, ⟪u, M.effect i v⟫ := by
    calc
      ⟪u, v⟫ = ⟪u, (1 : E →L[ℂ] E) v⟫ := rfl
      _ = ⟪u, (∑ i : ι, M.effect i) v⟫ := by rw [M.sum_effect_eq_one]
      _ = ∑ i : ι, ⟪u, M.effect i v⟫ := by
        rw [sum_apply, inner_sum]
  rw [hsum]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ norm_inner_effect_le_sqrt M i u v)

/-- Two-outcome projective POVM $\{|u\rangle\langle u|, 1 - |u\rangle\langle u|\}$ indexed by
`Bool` realizing the Fuchs--Caves equality for a unit vector `u ∈ E`. -/
noncomputable def fuchsCavesOptimalPOVM {u : E} (hu : ‖u‖ = 1) : FinitePOVM Bool E where
  effect b := if b then rankOneCLM u else 1 - rankOneCLM u
  isSymm_effect b := by
    cases b
    · simpa using (projectiveBinaryPOVM hu).isSymm_M₁
    · simpa using (projectiveBinaryPOVM hu).isSymm_M₀
  nonneg_effect b := by
    cases b
    · simpa using (projectiveBinaryPOVM hu).nonneg_M₁
    · simpa using (projectiveBinaryPOVM hu).nonneg_M₀
  sum_effect_eq_one := by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte]
    exact add_sub_cancel (rankOneCLM u) 1

/-- The projective measurement `fuchsCavesOptimalPOVM hu` achieves equality in the Fuchs--Caves
bound: its classical Bhattacharyya fidelity equals the quantum fidelity `pureFidelity u v`. -/
theorem fuchsCavesOptimalPOVM_bhattacharyyaFidelity {u : E} (hu : ‖u‖ = 1) (v : E) :
    (fuchsCavesOptimalPOVM hu).bhattacharyyaFidelity u v = pureFidelity u v := by
  rw [FinitePOVM.bhattacharyyaFidelity_def, Fintype.sum_bool]
  have htrue_u : (⟪u, (fuchsCavesOptimalPOVM hu).effect true u⟫).re = 1 := by
    change (⟪u, rankOneCLM u u⟫).re = 1
    rw [re_inner_rankOneCLM_self, inner_self_eq_norm_sq_to_K, hu]
    simp
  have htrue_v : (⟪v, (fuchsCavesOptimalPOVM hu).effect true v⟫).re = ‖⟪u, v⟫‖ ^ 2 := by
    change (⟪v, rankOneCLM u v⟫).re = ‖⟪u, v⟫‖ ^ 2
    exact re_inner_rankOneCLM_self u v
  have hfalse_u : (⟪u, (fuchsCavesOptimalPOVM hu).effect false u⟫).re = 0 := by
    change (⟪u, (1 - rankOneCLM u) u⟫).re = 0
    rw [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re, re_inner_self,
      re_inner_rankOneCLM_self, inner_self_eq_norm_sq_to_K, hu]
    simp
  rw [htrue_u, htrue_v, hfalse_u, one_mul, zero_mul, Real.sqrt_zero, add_zero,
    Real.sqrt_sq (norm_nonneg _), pureFidelity_def]

/-- Variational characterization of `pureFidelity u v` as the minimum classical Bhattacharyya
fidelity over binary POVMs on `E` when `‖u‖ = 1`. -/
theorem isLeast_bhattacharyyaFidelity {u : E} (hu : ‖u‖ = 1) (v : E) :
    IsLeast {q : ℝ | ∃ M : FinitePOVM Bool E, q = M.bhattacharyyaFidelity u v}
      (pureFidelity u v) := by
  refine ⟨⟨fuchsCavesOptimalPOVM hu,
    (fuchsCavesOptimalPOVM_bhattacharyyaFidelity hu v).symm⟩, ?_⟩
  rintro _ ⟨M, rfl⟩
  exact pureFidelity_le_bhattacharyyaFidelity M u v

end FuchsCaves

namespace RecordFamily

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (r : RecordFamily X H)

/-- Per-register Fuchs--Caves optimality: at each step `m`, the quantum record fidelity
`r.stepFidelity Ω Θ m` is bounded above by the classical Bhattacharyya fidelity of any finite POVM
on the register space `H`, and equals the minimum classical Bhattacharyya fidelity over two-outcome
register measurements (`FinitePOVM Bool H`). -/
theorem isLeast_stepFidelity_bhattacharyya (Ω Θ : History X) (m : ℕ) :
    (∀ (ι : Type*) [Fintype ι] (M : FinitePOVM ι H),
        r.stepFidelity Ω Θ m ≤ M.bhattacharyyaFidelity (r.vec (Ω m)) (r.vec (Θ m))) ∧
      IsLeast {q : ℝ | ∃ M : FinitePOVM Bool H,
        q = M.bhattacharyyaFidelity (r.vec (Ω m)) (r.vec (Θ m))}
        (r.stepFidelity Ω Θ m) := by
  rw [r.stepFidelity_def, r.twoPointFidelity_def]
  exact ⟨fun _ _ M ↦ pureFidelity_le_bhattacharyyaFidelity M (r.vec (Ω m)) (r.vec (Θ m)),
    isLeast_bhattacharyyaFidelity (r.norm_vec (Ω m)) (r.vec (Θ m))⟩

/-- Three equivalent readings of the consistency rate $\delta(\boldsymbol{\Omega},
\boldsymbol{\Theta})$ for a decohering pair with $\inf_m F_m \ge c > 0$:
(i) as the gauge-invariant sector ultrametric $\tilde{d}(R(\boldsymbol{\Omega}),
R(\boldsymbol{\Theta}))$;
(ii) as the polynomial growth exponent $\limsup_{N \to \infty} (\log^+ S_N) / \log N$ of the
negative log-interference; and
(iii) as the polynomial growth exponent
$\limsup_{N \to \infty} \log(-\log \mathbb{P}_{\mathrm{err}}^{(N)}) / \log N$ of the negative
logarithm of the Helstrom minimum record discrimination error. -/
theorem three_readings_of_consistencyRate {Ω Θ : History X} {c : ℝ}
    (hc : 0 < c) (hF : ∀ m, c ≤ r.stepFidelity Ω Θ m)
    (hnot : ¬ r.MergerEquiv Ω Θ) :
    r.consistencyRate Ω Θ = sectorUltrametric (r.recordSeq Ω) (r.recordSeq Θ) ∧
      r.consistencyRate Ω Θ =
        limsup (fun N : ℕ ↦ posLog (r.negLogInterference Ω Θ N) / Real.log (N : ℝ)) atTop ∧
      r.consistencyRate Ω Θ =
        limsup (fun N : ℕ ↦ Real.log (-Real.log (r.helstromError Ω Θ N)) / Real.log (N : ℝ))
          atTop :=
  ⟨r.consistencyRate_eq_sectorUltrametric Ω Θ,
    r.consistencyRate_eq_limsup_posLog_negLogInterference hc hF,
    r.consistencyRate_eq_limsup_helstromError hc hF hnot⟩

end RecordFamily

end Papers.arxiv_2609_37375
