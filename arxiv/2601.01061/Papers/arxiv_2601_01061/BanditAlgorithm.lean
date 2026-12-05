module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Liu, Erkao Bao, Linqi Song, "A UCB
   Bandit Algorithm for General ML-Based Estimators", arXiv:2601.01061 (v1),
   https://arxiv.org/abs/2601.01061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01061.ConcentrationCalibration

/-!
# Multi-Armed Bandit Environment, Classical UCB, and the ML-UCB Algorithm

This module formalizes Sections 2, 3 (Equations (2)–(4)), and 4 (Equation (8) and
the ML-UCB score formula) of Yajing Liu, Erkao Bao, and Linqi Song, *"A UCB Bandit Algorithm for
General ML-Based Estimators"* (`arXiv:2601.01061v1`):

1. **Bandit environment, pull counts, pseudo-regret, and classical UCB** (`ml_ucb.tex`,
   Sections 2 and 3): `suboptimalityGap`, `pullCount`, `pullCount_le_add_card_filter_ge`,
   `trajectoryRegret`, `pseudoRegret`, `pseudoRegret_eq_sum_gap_mul_expected_pullCount`,
   `classicalUCBScore`, `classicalUCBStdErrScore`, and `classicalUCBScore_eq_stdErrScore`.
2. **$\psi$-UCB and ML-UCB scores, greedy arm-selection policy, and measurability**
   (`ml_ucb.tex`, Sections 2, 3, and 4): `mlUCBBuffer`, `mlUCBScore`, `IsMLUCBPolicy`,
   `argmaxArm`, `greedyMLUCBPolicy`, `isMLUCBPolicy_greedyMLUCBPolicy`, and
   `measurableSet_greedyMLUCBPolicy_eq`.

## Main declarations

* `Papers.arxiv_2601_01061.suboptimalityGap`
* `Papers.arxiv_2601_01061.classicalUCBScore`
* `Papers.arxiv_2601_01061.classicalUCBStdErrScore`
* `Papers.arxiv_2601_01061.classicalUCBScore_eq_stdErrScore`
* `Papers.arxiv_2601_01061.pullCount`
* `Papers.arxiv_2601_01061.pullCount_le_add_card_filter_ge`
* `Papers.arxiv_2601_01061.trajectoryRegret`
* `Papers.arxiv_2601_01061.pseudoRegret`
* `Papers.arxiv_2601_01061.pseudoRegret_eq_sum_gap_mul_expected_pullCount`
* `Papers.arxiv_2601_01061.mlUCBBuffer`
* `Papers.arxiv_2601_01061.mlUCBScore`
* `Papers.arxiv_2601_01061.IsMLUCBPolicy`
* `Papers.arxiv_2601_01061.argmaxArm`
* `Papers.arxiv_2601_01061.greedyMLUCBPolicy`
* `Papers.arxiv_2601_01061.isMLUCBPolicy_greedyMLUCBPolicy`
* `Papers.arxiv_2601_01061.measurableSet_greedyMLUCBPolicy_eq`

## Source correspondence

* `ml_ucb.tex` (`arXiv:2601.01061v1`):
  - Section 2 (lines 150–164) and Section 4 (lines 288–302): `mlUCBBuffer`, `mlUCBScore`,
    `IsMLUCBPolicy`, `greedyMLUCBPolicy`, `isMLUCBPolicy_greedyMLUCBPolicy`.
  - Section 3, Equations (2)–(4) (lines 221–239): `classicalUCBScore`,
    `classicalUCBStdErrScore`, `classicalUCBScore_eq_stdErrScore`, `pullCount`, `pseudoRegret`,
    `pseudoRegret_eq_sum_gap_mul_expected_pullCount`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01061

/-! ### 1. Bandit Environment, Arm Pull Counts, Pseudo-Regret, and Classical UCB -/

section BanditSetup

variable {A Ω : Type*}

/-- The sub-optimality gap $\Delta_j = \mu_{j_0} - \mu_j$ between a reference optimal arm $j_0$ and
arm $j$ (`ml_ucb.tex`, Section 4 line 296 and Section 6 line 381). -/
def suboptimalityGap (μ : A → ℝ) (j₀ j : A) : ℝ :=
  μ j₀ - μ j

/-- Definitional unfolding of `suboptimalityGap`. -/
lemma suboptimalityGap_def (μ : A → ℝ) (j₀ j : A) :
    suboptimalityGap μ j₀ j = μ j₀ - μ j := rfl

/-- The sub-optimality gap of the optimal arm $j_0$ with itself is $0$. -/
@[simp, grind =]
lemma suboptimalityGap_self (μ : A → ℝ) (j₀ : A) :
    suboptimalityGap μ j₀ j₀ = 0 := sub_self _

/-- Decomposition $\mu_j + \Delta_j = \mu_{j_0}$ (`ml_ucb.tex`, Section 6, line 402). -/
@[simp, grind =]
lemma add_suboptimalityGap (μ : A → ℝ) (j₀ j : A) :
    μ j + suboptimalityGap μ j₀ j = μ j₀ := add_sub_cancel _ _

/-- If $j_0$ maximizes $\mu$, then $\Delta_j \ge 0$ for every arm $j \in A$. -/
lemma suboptimalityGap_nonneg {μ : A → ℝ} {j₀ : A} (hbest : ∀ i : A, μ i ≤ μ j₀) (j : A) :
    0 ≤ suboptimalityGap μ j₀ j :=
  sub_nonneg.mpr (hbest j)

/-- The classical UCB score
$\mathrm{UCB}_{j, t} = \hat{\mu}_{j, t-1} + \sqrt{\frac{6 \log t}{T_j(t - 1)}} \cdot
\hat{\sigma}_{j, t-1}$ (`ml_ucb.tex`, Section 3, Equation (2),
line 222). -/
def classicalUCBScore (empMean empStd : ℝ) (pulls t : ℕ) : ℝ :=
  empMean + √(6 * log (t : ℝ) / (pulls : ℝ)) * empStd

/-- Definitional unfolding of `classicalUCBScore`. -/
lemma classicalUCBScore_def (empMean empStd : ℝ) (pulls t : ℕ) :
    classicalUCBScore empMean empStd pulls t =
      empMean + √(6 * log (t : ℝ) / (pulls : ℝ)) * empStd := rfl

/-- The standard-error form of the classical UCB score
$\mathrm{UCB}_{j, t} = \hat{\mu}_{j, t-1} + \sqrt{6 \log t} \cdot
\hat{\sigma}_{\hat{\mu}_{j, t-1}}$ (`ml_ucb.tex`, Section 3, Equation (4), line 237). -/
def classicalUCBStdErrScore (empMean stdErr : ℝ) (t : ℕ) : ℝ :=
  empMean + √(6 * log (t : ℝ)) * stdErr

/-- Definitional unfolding of `classicalUCBStdErrScore`. -/
lemma classicalUCBStdErrScore_def (empMean stdErr : ℝ) (t : ℕ) :
    classicalUCBStdErrScore empMean stdErr t = empMean + √(6 * log (t : ℝ)) * stdErr := rfl

/-- Equivalence between the classical UCB formula (Equation (2)) and its
standard-error rewrite (`ml_ucb.tex`, Section 3, lines 233–239) where
$\hat{\sigma}_{\hat{\mu}} = \hat{\sigma} / \sqrt{T_j(t - 1)}$. -/
theorem classicalUCBScore_eq_stdErrScore (empMean empStd : ℝ) (pulls t : ℕ) :
    classicalUCBScore empMean empStd pulls t =
      classicalUCBStdErrScore empMean (empStd / √(pulls : ℝ)) t := by
  rw [classicalUCBScore_def, classicalUCBStdErrScore_def, Real.sqrt_div' _ (Nat.cast_nonneg pulls)]
  ring

/-- The number of times $T_j(t)$ arm $j$ has been selected during steps $1, \dots, t$ along an
arm-selection trajectory $I : \mathbb{N} \to A$ (`ml_ucb.tex`, Section 3, line 225). -/
def pullCount [DecidableEq A] (I : ℕ → A) (j : A) (t : ℕ) : ℕ :=
  ((Finset.Icc 1 t).filter fun s ↦ I s = j).card

/-- Definitional unfolding of `pullCount`. -/
lemma pullCount_def [DecidableEq A] (I : ℕ → A) (j : A) (t : ℕ) :
    pullCount I j t = ((Finset.Icc 1 t).filter fun s ↦ I s = j).card := rfl

/-- At time $t = 0$, no arm has been pulled yet: $T_j(0) = 0$. -/
@[simp, grind =]
lemma pullCount_zero [DecidableEq A] (I : ℕ → A) (j : A) :
    pullCount I j 0 = 0 := by
  simp [pullCount_def]

/-- One-step recursion for `pullCount`: $T_j(t + 1) = T_j(t) + \mathbb{I}\{I_{t + 1} = j\}$. -/
lemma pullCount_succ [DecidableEq A] (I : ℕ → A) (j : A) (t : ℕ) :
    pullCount I j (t + 1) = pullCount I j t + if I (t + 1) = j then 1 else 0 := by
  rw [pullCount_def, pullCount_def]
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : t + 1 ∉ Finset.Icc 1 t := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm ↦ hnotMem (Finset.mem_filter.mp hm).1)]
  · rw [add_zero]

/-- Monotonicity of `pullCount` in time: $t_1 \le t_2 \implies T_j(t_1) \le T_j(t_2)$. -/
lemma pullCount_mono [DecidableEq A] (I : ℕ → A) (j : A) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    pullCount I j t₁ ≤ pullCount I j t₂ := by
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  exact Finset.Icc_subset_Icc_right h

/-- Upper bound $T_j(t) \le t$ on the number of pulls of arm $j$ up to time $t$. -/
lemma pullCount_le [DecidableEq A] (I : ℕ → A) (j : A) (t : ℕ) :
    pullCount I j t ≤ t := by
  calc pullCount I j t
      ≤ (Finset.Icc 1 t).card := Finset.card_filter_le _ _
    _ = t := by simp

/-- If $1 \le t$ and $I_t = j$, then $T_j(t) = T_j(t - 1) + 1$. -/
lemma pullCount_eq_pullCount_sub_one_add_one [DecidableEq A] {I : ℕ → A} {j : A} {t : ℕ}
    (ht : 1 ≤ t) (hIt : I t = j) :
    pullCount I j t = pullCount I j (t - 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simpa [hIt] using pullCount_succ I j m

/-- On the set of steps $t \ge 1$ where arm $j$ is pulled ($I_t = j$), the pre-step pull count
$t \mapsto T_j(t - 1)$ is strictly increasing: if $1 \le s < t$ and $I_s = j$, then
$T_j(s - 1) < T_j(t - 1)$. -/
lemma pullCount_sub_one_lt_of_lt [DecidableEq A] {I : ℕ → A} {j : A} {s t : ℕ}
    (hs : 1 ≤ s) (hst : s < t) (hIs : I s = j) :
    pullCount I j (s - 1) < pullCount I j (t - 1) := by
  have hle : s ≤ t - 1 := Nat.le_sub_one_of_lt hst
  calc pullCount I j (s - 1)
      < pullCount I j (s - 1) + 1 := Nat.lt_succ_self _
    _ = pullCount I j s := (pullCount_eq_pullCount_sub_one_add_one hs hIs).symm
    _ ≤ pullCount I j (t - 1) := pullCount_mono I j hle

/-- **Combinatorial pull-count decomposition above a threshold $k$** (`ml_ucb.tex`, Section 6,
lines 418–435):
Along any trajectory $I : \mathbb{N} \to A$, for any arm $j \in A$, horizon $n \in \mathbb{N}$,
and threshold $k \in \mathbb{N}$, the total number of pulls $T_j(n)$ satisfies
$T_j(n) \le k + |\{t \in \{1, \dots, n\} \mid I_t = j \land k \le T_j(t - 1)\}|$. -/
theorem pullCount_le_add_card_filter_ge [DecidableEq A] (I : ℕ → A) (j : A) (n k : ℕ) :
    pullCount I j n ≤
      k + ((Finset.Icc 1 n).filter fun t ↦ I t = j ∧ k ≤ pullCount I j (t - 1)).card := by
  let S := (Finset.Icc 1 n).filter fun t ↦ I t = j
  have hsplit : S.card = (S.filter fun t ↦ pullCount I j (t - 1) < k).card +
      (S.filter fun t ↦ ¬(pullCount I j (t - 1) < k)).card :=
    (Finset.card_filter_add_card_filter_not (s := S)
      (p := fun t ↦ pullCount I j (t - 1) < k)).symm
  have hlt_le : (S.filter fun t ↦ pullCount I j (t - 1) < k).card ≤ k := by
    calc (S.filter fun t ↦ pullCount I j (t - 1) < k).card
        ≤ (Finset.range k).card := by
          refine Finset.card_le_card_of_injOn (fun t ↦ pullCount I j (t - 1)) ?_ ?_
          · intro t ht
            simp only [Finset.mem_coe, Finset.mem_filter] at ht
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr ht.2)
          · intro s hs t ht hEq
            simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_Icc] at hs ht
            rcases lt_trichotomy s t with hst | rfl | hts
            · exact absurd hEq (ne_of_lt (pullCount_sub_one_lt_of_lt hs.1.1.1 hst hs.1.2))
            · rfl
            · exact absurd hEq.symm (ne_of_lt (pullCount_sub_one_lt_of_lt ht.1.1.1 hts ht.1.2))
      _ = k := Finset.card_range k
  have hge_eq : (S.filter fun t ↦ ¬(pullCount I j (t - 1) < k)) =
      (Finset.Icc 1 n).filter fun t ↦ I t = j ∧ k ≤ pullCount I j (t - 1) := by
    ext t
    simp only [S, Finset.mem_filter, not_lt, and_assoc]
  rw [pullCount_def]
  change S.card ≤ _
  rw [hsplit, hge_eq]
  exact Nat.add_le_add_right hlt_le _

/-- Pointwise trajectory regret $n \mu_{j_0} - \sum_{t=1}^n \mu_{I_t}$ over horizon $n$. -/
def trajectoryRegret (μ : A → ℝ) (j₀ : A) (I : ℕ → A) (n : ℕ) : ℝ :=
  (n : ℝ) * μ j₀ - ∑ t ∈ Finset.Icc 1 n, μ (I t)

/-- Definitional unfolding of `trajectoryRegret`. -/
lemma trajectoryRegret_def (μ : A → ℝ) (j₀ : A) (I : ℕ → A) (n : ℕ) :
    trajectoryRegret μ j₀ I n = (n : ℝ) * μ j₀ - ∑ t ∈ Finset.Icc 1 n, μ (I t) := rfl

/-- Pointwise decomposition of `trajectoryRegret` into a sum over arms $j \in A$ of
$\Delta_j \cdot T_j(n)$. -/
theorem trajectoryRegret_eq_sum_gap_mul_pullCount [Fintype A] [DecidableEq A]
    (μ : A → ℝ) (j₀ : A) (I : ℕ → A) (n : ℕ) :
    trajectoryRegret μ j₀ I n =
      ∑ j : A, suboptimalityGap μ j₀ j * (pullCount I j n : ℝ) := by
  rw [trajectoryRegret_def]
  have hcard : (n : ℝ) * μ j₀ = ∑ _t ∈ Finset.Icc 1 n, μ j₀ := by
    simp
  rw [hcard, ← Finset.sum_sub_distrib]
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 n) (t := Finset.univ)
    (g := I) (f := fun t ↦ μ j₀ - μ (I t)) (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∑ x ∈ (Finset.Icc 1 n).filter (fun x ↦ I x = j), (μ j₀ - μ (I x)) =
      ∑ _x ∈ (Finset.Icc 1 n).filter (fun x ↦ I x = j), suboptimalityGap μ j₀ j := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2, suboptimalityGap_def]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, pullCount_def]

variable [MeasurableSpace Ω]

/-- The **pseudo-regret** $R_n = n \mu_{j_0} - \sum_{t=1}^n \mathbb{E}[\mu_{I_t}]$ over horizon $n$
with respect to optimal arm $j_0$ and probability measure $P$ (`ml_ucb.tex`, Section 3,
line 231). -/
def pseudoRegret (μ : A → ℝ) (j₀ : A) (I : ℕ → Ω → A) (P : Measure Ω) (n : ℕ) : ℝ :=
  (n : ℝ) * μ j₀ - ∑ t ∈ Finset.Icc 1 n, ∫ ω, μ (I t ω) ∂P

/-- Definitional unfolding of `pseudoRegret`. -/
lemma pseudoRegret_def (μ : A → ℝ) (j₀ : A) (I : ℕ → Ω → A) (P : Measure Ω) (n : ℕ) :
    pseudoRegret μ j₀ I P n = (n : ℝ) * μ j₀ - ∑ t ∈ Finset.Icc 1 n, ∫ ω, μ (I t ω) ∂P := rfl

/-- Fundamental Wald / pseudo-regret decomposition (`ml_ucb.tex`, Section 3 line 231 and Section 6
line 435):
$R_n = \sum_{j : \Delta_j > 0} \Delta_j \, \mathbb{E}[T_j(n)]$. -/
theorem pseudoRegret_eq_sum_gap_mul_expected_pullCount [Fintype A] [DecidableEq A]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ : A → ℝ) (j₀ : A)
    (hbest : ∀ i : A, μ i ≤ μ j₀) (I : ℕ → Ω → A) (n : ℕ)
    (hmeas : ∀ t ∈ Finset.Icc 1 n, ∀ j : A, MeasurableSet {ω | I t ω = j}) :
    pseudoRegret μ j₀ I P n =
      ∑ j ∈ Finset.univ.filter (fun j : A ↦ 0 < suboptimalityGap μ j₀ j),
        suboptimalityGap μ j₀ j * ∫ ω, (pullCount (I · ω) j n : ℝ) ∂P := by
  have hint_pull : ∀ j : A, Integrable (fun ω ↦ (pullCount (I · ω) j n : ℝ)) P := by
    intro j
    have hfun : (fun ω ↦ (pullCount (I · ω) j n : ℝ)) =
        fun ω ↦ ∑ t ∈ Finset.Icc 1 n,
          ({ω' | I t ω' = j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω
      simp only [pullCount_def, Finset.card_filter, Nat.cast_sum, Set.indicator_apply,
        mem_ofPred_eq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hfun]
    exact integrable_finsetSum _ fun t ht ↦
      (integrable_const (1 : ℝ)).indicator (hmeas t ht j)
  have hint_step : ∀ t ∈ Finset.Icc 1 n, Integrable (fun ω ↦ μ (I t ω)) P := by
    intro t ht
    have hfun : (fun ω ↦ μ (I t ω)) =
        fun ω ↦ ∑ j : A, ({ω' | I t ω' = j} : Set Ω).indicator (fun _ ↦ μ j) ω := by
      ext ω
      simp only [Set.indicator_apply, mem_ofPred_eq]
      rw [Finset.sum_eq_single (I t ω)]
      · simp
      · intro j _ hne; simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hfun]
    exact integrable_finsetSum _ fun j _ ↦
      (integrable_const (μ j)).indicator (hmeas t ht j)
  have hInt : pseudoRegret μ j₀ I P n = ∫ ω, trajectoryRegret μ j₀ (I · ω) n ∂P := by
    rw [pseudoRegret_def, ← integral_finsetSum (Finset.Icc 1 n) hint_step]
    have hconst : (n : ℝ) * μ j₀ = ∫ _ω, (n : ℝ) * μ j₀ ∂P := by simp
    rw [hconst, ← integral_sub (integrable_const _)
      (integrable_finsetSum (Finset.Icc 1 n) hint_step)]
    rfl
  rw [hInt]
  have hpt : (fun ω ↦ trajectoryRegret μ j₀ (I · ω) n) =
      fun ω ↦ ∑ j : A, suboptimalityGap μ j₀ j * (pullCount (I · ω) j n : ℝ) := by
    ext ω
    exact trajectoryRegret_eq_sum_gap_mul_pullCount μ j₀ (I · ω) n
  rw [hpt, integral_finsetSum Finset.univ
    (fun j _ ↦ (hint_pull j).const_mul (suboptimalityGap μ j₀ j))]
  simp_rw [integral_const_mul]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro j _ hjnot
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjnot
  have hzero : suboptimalityGap μ j₀ j = 0 :=
    le_antisymm hjnot (suboptimalityGap_nonneg hbest j)
  simp [hzero]

end BanditSetup

/-! ### 2. ML-UCB and $\psi$-UCB Scores, Greedy Arm Selection, and Measurability -/

section MLUCBAlgorithm

variable {A Ω : Type*}

/-- The exploration buffer $\epsilon_{j, u, t} = (\psi_{j, u}^*)^{-1}(3 \log t)$ added to the
estimator for arm $j$ at time step $t$ when arm $j$ has $u$ observations
(`ml_ucb.tex`, Section 2 line 151, Section 4 lines 289 and 301, and Section 6 line 382). -/
def mlUCBBuffer (ψ : A → ℕ → ℝ → ℝ) (j : A) (u t : ℕ) : ℝ :=
  rateInv (fenchelLegendre (ψ j u)) (3 * log (t : ℝ))

/-- Definitional unfolding of `mlUCBBuffer`. -/
lemma mlUCBBuffer_def (ψ : A → ℕ → ℝ → ℝ) (j : A) (u t : ℕ) :
    mlUCBBuffer ψ j u t = rateInv (fenchelLegendre (ψ j u)) (3 * log (t : ℝ)) := rfl

/-- Nonnegativity of `mlUCBBuffer`. -/
lemma mlUCBBuffer_nonneg (ψ : A → ℕ → ℝ → ℝ) (j : A) (u t : ℕ) :
    0 ≤ mlUCBBuffer ψ j u t :=
  rateInv_nonneg _ _

/-- The ML-UCB score
$\mathrm{UCB}_{j, t}(\omega) = \hat{E}_{j, T_j(t-1)(\omega)}(\omega) +
(\psi_{\hat{E}_{j, T_j(t-1)(\omega)}}^*)^{-1}(3 \log t)$
of arm $j$ at step $t$ (`ml_ucb.tex`, Section 2 line 151 and Section 4 line 301). -/
def mlUCBScore [DecidableEq A] (E : A → ℕ → Ω → ℝ) (ψ : A → ℕ → ℝ → ℝ)
    (I : ℕ → Ω → A) (j : A) (t : ℕ) (ω : Ω) : ℝ :=
  E j (pullCount (I · ω) j (t - 1)) ω +
    mlUCBBuffer ψ j (pullCount (I · ω) j (t - 1)) t

/-- Definitional unfolding of `mlUCBScore`. -/
lemma mlUCBScore_def [DecidableEq A] (E : A → ℕ → Ω → ℝ) (ψ : A → ℕ → ℝ → ℝ)
    (I : ℕ → Ω → A) (j : A) (t : ℕ) (ω : Ω) :
    mlUCBScore E ψ I j t ω =
      E j (pullCount (I · ω) j (t - 1)) ω +
        mlUCBBuffer ψ j (pullCount (I · ω) j (t - 1)) t := rfl

/-- An arm-selection sequence $I : \mathbb{N} \to \Omega \to A$ is an **ML-UCB policy** over
horizon $n$ if at every step $t \in \{1, \dots, n\}$ and state $\omega \in \Omega$, the selected
arm $I_t(\omega)$ maximizes the ML-UCB score across all arms (`ml_ucb.tex`, Section 2 Step 4 and
Section 3 Equation (3), line 228). -/
def IsMLUCBPolicy [DecidableEq A] (E : A → ℕ → Ω → ℝ) (ψ : A → ℕ → ℝ → ℝ)
    (I : ℕ → Ω → A) (n : ℕ) : Prop :=
  ∀ t ∈ Finset.Icc 1 n, ∀ ω : Ω, ∀ j : A,
    mlUCBScore E ψ I j t ω ≤ mlUCBScore E ψ I (I t ω) t ω

/-- Unfolding characterization of `IsMLUCBPolicy`. -/
@[simp, grind =]
lemma isMLUCBPolicy_iff [DecidableEq A] {E : A → ℕ → Ω → ℝ} {ψ : A → ℕ → ℝ → ℝ}
    {I : ℕ → Ω → A} {n : ℕ} :
    IsMLUCBPolicy E ψ I n ↔
      ∀ t ∈ Finset.Icc 1 n, ∀ ω : Ω, ∀ j : A,
        mlUCBScore E ψ I j t ω ≤ mlUCBScore E ψ I (I t ω) t ω := Iff.rfl

/-- The set of arms maximizing $s : A \to \mathbb{R}$ on a finite nonempty arm set $A$ is
nonempty. -/
lemma argmaxArm_filter_nonempty [Fintype A] [Nonempty A] (s : A → ℝ) :
    (Finset.univ.filter fun i : A ↦ ∀ j : A, s j ≤ s i).Nonempty := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ hi j (Finset.mem_univ j)⟩⟩

/-- Canonical tie-breaking argmax selector on a finite nonempty linearly ordered arm type $A$,
choosing the least arm $i \in A$ that maximizes the score $s : A \to \mathbb{R}$. -/
def argmaxArm [Fintype A] [Nonempty A] [LinearOrder A] (s : A → ℝ) : A :=
  (Finset.univ.filter fun i : A ↦ ∀ j : A, s j ≤ s i).min' (argmaxArm_filter_nonempty s)

/-- `argmaxArm s` maximizes `s` across all arms $j \in A$. -/
lemma le_argmaxArm [Fintype A] [Nonempty A] [LinearOrder A] (s : A → ℝ) (j : A) :
    s j ≤ s (argmaxArm s) := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun i : A ↦ ∀ k : A, s k ≤ s i)
    (argmaxArm_filter_nonempty s)
  exact (Finset.mem_filter.mp hmem).2 j

/-- Constructive greedy ML-UCB arm-selection recursion $I_t(\omega) = \arg\max_{j \in A}
\mathrm{UCB}_{j, t}(\omega)$. -/
def greedyMLUCBPolicy [Fintype A] [Nonempty A] [LinearOrder A]
    (E : A → ℕ → Ω → ℝ) (ψ : A → ℕ → ℝ → ℝ) : ℕ → Ω → A
  | 0, _ => Finset.univ.min' Finset.univ_nonempty
  | t + 1, ω =>
    let I_prev : ℕ → A := fun s ↦
      if s ≤ t then greedyMLUCBPolicy E ψ s ω else Finset.univ.min' Finset.univ_nonempty
    argmaxArm fun j ↦
      E j (pullCount I_prev j t) ω + mlUCBBuffer ψ j (pullCount I_prev j t) (t + 1)

/-- At step $t + 1$, `pullCount` along `greedyMLUCBPolicy` up to time $t$ agrees with the truncated
history used in `greedyMLUCBPolicy`. -/
private lemma pullCount_greedyMLUCBPolicy_trunc [Fintype A] [Nonempty A] [LinearOrder A]
    (E : A → ℕ → Ω → ℝ) (ψ : A → ℕ → ℝ → ℝ) (t : ℕ) (ω : Ω) (j : A) :
    pullCount (fun s ↦ if s ≤ t then greedyMLUCBPolicy E ψ s ω
        else Finset.univ.min' Finset.univ_nonempty) j t =
      pullCount (greedyMLUCBPolicy E ψ · ω) j t := by
  rw [pullCount_def, pullCount_def]
  congr 1
  refine Finset.filter_congr fun s hs ↦ ?_
  have hle : s ≤ t := (Finset.mem_Icc.mp hs).2
  simp [hle]

/-- Step evaluation of `greedyMLUCBPolicy` at time $t + 1$: it selects `argmaxArm` of
`mlUCBScore E ψ (greedyMLUCBPolicy E ψ) · (t + 1) ω`. -/
lemma greedyMLUCBPolicy_succ [Fintype A] [Nonempty A] [LinearOrder A]
    (E : A → ℕ → Ω → ℝ) (ψ : A → ℕ → ℝ → ℝ) (t : ℕ) (ω : Ω) :
    greedyMLUCBPolicy E ψ (t + 1) ω =
      argmaxArm (fun j ↦ mlUCBScore E ψ (greedyMLUCBPolicy E ψ) j (t + 1) ω) := by
  simp_rw [mlUCBScore_def, Nat.add_sub_cancel]
  rw [greedyMLUCBPolicy]
  congr 1
  funext j
  rw [pullCount_greedyMLUCBPolicy_trunc]

/-- The constructive greedy recursion `greedyMLUCBPolicy` satisfies `IsMLUCBPolicy` for every
horizon $n \in \mathbb{N}$. -/
theorem isMLUCBPolicy_greedyMLUCBPolicy [Fintype A] [Nonempty A] [LinearOrder A]
    (E : A → ℕ → Ω → ℝ) (ψ : A → ℕ → ℝ → ℝ) (n : ℕ) :
    IsMLUCBPolicy E ψ (greedyMLUCBPolicy E ψ) n := by
  intro t ht ω j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp ht).1
  rw [greedyMLUCBPolicy_succ]
  exact le_argmaxArm (fun k ↦ mlUCBScore E ψ (greedyMLUCBPolicy E ψ) k (m + 1) ω) j

variable [MeasurableSpace Ω]

/-- Measurability of the tie-breaking `argmaxArm` selector for a family of measurable real
scores on a finite linearly ordered arm type $A$. -/
lemma measurableSet_argmaxArm_eq [Fintype A] [Nonempty A] [LinearOrder A]
    {f : A → Ω → ℝ} (hf : ∀ i : A, Measurable (f i)) (j : A) :
    MeasurableSet {ω : Ω | argmaxArm (fun i ↦ f i ω) = j} := by
  have hmax_meas : ∀ i : A, MeasurableSet {ω : Ω | ∀ k : A, f k ω ≤ f i ω} := fun i ↦ by
    have heq : {ω : Ω | ∀ k : A, f k ω ≤ f i ω} =
        ⋂ k ∈ (Finset.univ : Finset A), {ω : Ω | f k ω ≤ f i ω} := by
      ext ω; simp
    rw [heq]
    exact Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_le (hf k) (hf i)
  have hchar : {ω : Ω | argmaxArm (fun i ↦ f i ω) = j} =
      {ω : Ω | ∀ k : A, f k ω ≤ f j ω} ∩
      ⋂ i ∈ (Finset.univ.filter fun i : A ↦ i < j),
        {ω : Ω | ∀ k : A, f k ω ≤ f i ω}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_compl_iff]
    constructor
    · intro hEq
      refine ⟨by rw [← hEq]; exact le_argmaxArm (fun i ↦ f i ω), fun i hij hmax_i ↦ ?_⟩
      have hmin_le : argmaxArm (fun k ↦ f k ω) ≤ i :=
        Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmax_i⟩)
      rw [hEq] at hmin_le
      exact not_lt_of_ge hmin_le hij
    · rintro ⟨hmax_j, hlt⟩
      have hj_mem : j ∈ Finset.univ.filter (fun i : A ↦ ∀ k : A, f k ω ≤ f i ω) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmax_j⟩
      refine le_antisymm (Finset.min'_le _ j hj_mem) ?_
      by_contra hnot
      push Not at hnot
      have hmem := Finset.min'_mem
        (Finset.univ.filter fun i : A ↦ ∀ k : A, f k ω ≤ f i ω)
        (argmaxArm_filter_nonempty fun i ↦ f i ω)
      exact hlt (argmaxArm fun i ↦ f i ω) hnot (Finset.mem_filter.mp hmem).2
  rw [hchar]
  exact (hmax_meas j).inter
    (Finset.measurableSet_biInter _ fun i _ ↦ (hmax_meas i).compl)

/-- Measurability of the pull-count level sets $\{ \omega \mid T_j(m)(\omega) = u \}$ whenever
all arm-selection events $\{ \omega \mid I_t(\omega) = j \}$ up to step $m$ are measurable. -/
lemma measurableSet_pullCount_eq [DecidableEq A] {I : ℕ → Ω → A} {n : ℕ}
    (hmeas : ∀ t ∈ Finset.Icc 1 n, ∀ i : A, MeasurableSet {ω : Ω | I t ω = i})
    {m : ℕ} (hm : m ≤ n) (j : A) (u : ℕ) :
    MeasurableSet {ω : Ω | pullCount (I · ω) j m = u} := by
  induction m generalizing u with
  | zero =>
    by_cases hu : u = 0
    · subst hu; simp
    · have hemp : {ω : Ω | pullCount (I · ω) j 0 = u} = ∅ := by
        ext ω; simp [Ne.symm hu]
      rw [hemp]
      exact MeasurableSet.empty
  | succ m ih =>
    have hm_mem : m + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hm⟩
    by_cases hu : u = 0
    · subst hu
      have hrec0 : {ω : Ω | pullCount (I · ω) j (m + 1) = 0} =
          {ω : Ω | I (m + 1) ω = j}ᶜ ∩ {ω : Ω | pullCount (I · ω) j m = 0} := by
        ext ω
        simp only [mem_ofPred_eq, pullCount_succ, mem_inter_iff, mem_compl_iff]
        split_ifs with h <;> simp [h]
      rw [hrec0]
      exact (hmeas (m + 1) hm_mem j).compl.inter (ih (by omega) 0)
    · have hrec : {ω : Ω | pullCount (I · ω) j (m + 1) = u} =
          ({ω : Ω | I (m + 1) ω = j} ∩ {ω : Ω | pullCount (I · ω) j m = u - 1}) ∪
          ({ω : Ω | I (m + 1) ω = j}ᶜ ∩ {ω : Ω | pullCount (I · ω) j m = u}) := by
        ext ω
        simp only [mem_ofPred_eq, pullCount_succ, mem_union, mem_inter_iff, mem_compl_iff]
        split_ifs with h
        · simp only [h, true_and, not_true_eq_false, false_and, or_false]
          omega
        · simp [h]
      rw [hrec]
      exact ((hmeas (m + 1) hm_mem j).inter (ih (by omega) (u - 1))).union
        ((hmeas (m + 1) hm_mem j).compl.inter (ih (by omega) u))

/-- Measurability of the arm-selection events $\{ \omega \mid I_t(\omega) = j \}$ for the
constructive greedy policy `greedyMLUCBPolicy` whenever every estimator $\hat{E}_{i, u}$ is
measurable. -/
theorem measurableSet_greedyMLUCBPolicy_eq [Fintype A] [Nonempty A] [LinearOrder A]
    {E : A → ℕ → Ω → ℝ} (hE : ∀ i : A, ∀ u : ℕ, Measurable (E i u))
    (ψ : A → ℕ → ℝ → ℝ) (t : ℕ) (j : A) :
    MeasurableSet {ω : Ω | greedyMLUCBPolicy E ψ t ω = j} := by
  induction t using Nat.strong_induction_on generalizing j with
  | ind t ih =>
    cases t with
    | zero =>
      by_cases hj : Finset.univ.min' Finset.univ_nonempty = j
      · have huniv : {ω : Ω | greedyMLUCBPolicy E ψ 0 ω = j} = univ := by
          ext ω; simp [greedyMLUCBPolicy, hj]
        rw [huniv]
        exact MeasurableSet.univ
      · have hemp : {ω : Ω | greedyMLUCBPolicy E ψ 0 ω = j} = ∅ := by
          ext ω; simp [greedyMLUCBPolicy, hj]
        rw [hemp]
        exact MeasurableSet.empty
    | succ m =>
      have hmeas_prev : ∀ s ∈ Finset.Icc 1 m, ∀ i : A,
          MeasurableSet {ω : Ω | greedyMLUCBPolicy E ψ s ω = i} :=
        fun s hs i ↦ ih s (Nat.lt_succ_of_le (Finset.mem_Icc.mp hs).2) i
      have hscore_meas : ∀ i : A,
          Measurable (fun ω : Ω ↦ mlUCBScore E ψ (greedyMLUCBPolicy E ψ) i (m + 1) ω) := by
        intro i
        have hsum : (fun ω : Ω ↦ mlUCBScore E ψ (greedyMLUCBPolicy E ψ) i (m + 1) ω) =
            fun ω : Ω ↦ ∑ u ∈ Finset.range (m + 1),
              ({ω' : Ω | pullCount (greedyMLUCBPolicy E ψ · ω') i m = u}).indicator
                (fun ω' ↦ E i u ω' + mlUCBBuffer ψ i u (m + 1)) ω := by
          ext ω
          simp only [mlUCBScore_def, Nat.add_sub_cancel, Set.indicator_apply, mem_ofPred_eq]
          rw [Finset.sum_eq_single (pullCount (greedyMLUCBPolicy E ψ · ω) i m)]
          · simp
          · intro u _ hne; simp [hne.symm]
          · intro hmem
            exfalso
            exact hmem (Finset.mem_range.mpr
              (Nat.lt_succ_of_le (pullCount_le (greedyMLUCBPolicy E ψ · ω) i m)))
        rw [hsum]
        refine Finset.measurable_fun_sum _ fun u _ ↦ ?_
        exact ((hE i u).add_const (mlUCBBuffer ψ i u (m + 1))).indicator
          (measurableSet_pullCount_eq hmeas_prev le_rfl i u)
      have hstep : {ω : Ω | greedyMLUCBPolicy E ψ (m + 1) ω = j} =
          {ω : Ω | argmaxArm (fun i ↦
            mlUCBScore E ψ (greedyMLUCBPolicy E ψ) i (m + 1) ω) = j} := by
        ext ω
        simp only [mem_ofPred_eq, greedyMLUCBPolicy_succ]
      rw [hstep]
      exact measurableSet_argmaxArm_eq hscore_meas j

end MLUCBAlgorithm

end Papers.arxiv_2601_01061
