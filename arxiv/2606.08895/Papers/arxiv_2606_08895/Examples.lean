module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyun-Young Park, Si-Hyeon Lee, "Optimal
   Regret Exponents for Bayesian Statistical Decision Problems", arXiv:2606.08895 (v1),
   https://arxiv.org/abs/2606.08895, DOI: https://doi.org/10.1109/LSP.2026.3715442. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08895.MainResults

/-!
# Concrete Models and Intended-Domain Non-Vacuity Witnesses

This module instantiates Theorem 2 and its applications on concrete
non-degenerate Bayesian statistical decision models:

1. **Full-support 3-hypothesis Bernoulli model (`threeStateBernoulliModel`)** on
   $\mathcal{H} = \mathrm{Fin}\, 3$, $\mathcal{X} = \mathrm{Bool}$, tested with both Hypothesis
   Testing (`htLoss`) and a non-zero-one asymmetric real-valued loss with negative entries
   (`asymmetricLoss : Fin 3 → Fin 2 → ℝ`) where $\mathcal{H} \neq \mathcal{A}$,
   $\ell^* \not\equiv 0$, and $\mathcal{T}_\ell = \{\{0, 1\}, \{0, 2\}\}$.
2. **Mixed-support 3-hypothesis model (`mixedSupportModel`)** with
   $P_0 = \delta_{\mathrm{true}}$, $P_1 = \delta_{\mathrm{false}}$,
   $P_2 = \frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$, where
   $C(\{P_0, P_1\}) = \infty$ while $C(\{P_0, P_2\}) = C(\{P_1, P_2\}) = \log 2$, demonstrating
   unconditional convergence of Theorem 2 and Equation (6) to the finite minimum $\log 2$ without
   excluding disjoint-support pairs.
3. **Disjoint-support 2-hypothesis model (`disjointSupportModel`)** with
   $P_0 = \delta_{\mathrm{true}}$, $P_1 = \delta_{\mathrm{false}}$, where $C(\{P_0, P_1\}) = \infty$
   and Theorem 2 yields the extended-real limit $\top$.
-/

@[expose] public section

namespace Papers.arxiv_2606_08895

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Constant Family and 3-Hypothesis Bernoulli Model -/

section ThreeStateBernoulli

/-- For any constant family of probability measures $P_h = \nu$ and any nonempty subset
$T \subseteq \mathcal{H}$, the multivariate Chernoff affinity equals $1$. -/
theorem chernoffAffinity_const {H X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {T : Finset H} (hT : T.Nonempty) :
    chernoffAffinity (fun _ : H ↦ ν) T = 1 := by
  let P : H → Measure X := fun _ ↦ ν
  let μ := domMeasure P T
  have hν : ν ≪ μ := by
    rcases hT with ⟨h₀, hh₀⟩; exact absolutelyContinuous_domMeasure P hh₀
  have hint_eq (s : H → ℝ) (hs : s ∈ simplexOn T) : chernoffIntegral P T s = 1 := by
    rw [chernoffIntegral_def, chernoffIntegralWith_def]
    have hpt (x : X) :
        (∏ h ∈ T, chernoffPow (rnDensity (P h) (domMeasure P T) x) (s h)) =
          rnDensity ν (domMeasure P T) x :=
      le_antisymm
        (prod_chernoffPow_le_of_forall_le hs (rnDensity_nonneg ν μ x) fun _ _ ↦ le_rfl)
        (le_prod_chernoffPow_of_forall_le hs (rnDensity_nonneg ν μ x) fun _ _ ↦ le_rfl)
    simp_rw [hpt]
    exact integral_rnDensity_eq_one hν
  obtain ⟨s₀, hs₀⟩ := simplexOn_nonempty hT
  refine le_antisymm ((chernoffAffinity_le P hs₀).trans (hint_eq s₀ hs₀).le) ?_
  rw [chernoffAffinity_def]
  refine le_csInf ((simplexOn_nonempty hT).image _) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact (hint_eq s hs).ge

/-- Concrete 3-hypothesis uniform prior $\eta(h) = 1/3$ on $\mathcal{H} = \mathrm{Fin}\, 3$. -/
noncomputable def threeStateUniformPrior : Fin 3 → ℝ := fun _ ↦ 1 / 3

/-- Concrete 3-hypothesis Bernoulli probability model on $\mathcal{X} = \mathrm{Bool}$ with
distinct full-support distributions $P_h(\{\mathrm{true}\}) = \frac{h+1}{4}$ and
$P_h(\{\mathrm{false}\}) = \frac{3-h}{4}$ for $h \in \{0, 1, 2\}$. -/
noncomputable def threeStateBernoulliModel (h : Fin 3) : Measure Bool :=
  ENNReal.ofReal (((h : ℕ) + 1 : ℝ) / 4) • Measure.dirac true +
    ENNReal.ofReal ((3 - (h : ℕ) : ℝ) / 4) • Measure.dirac false

/-- Reference counting measure $\mu_0 = \delta_{\mathrm{true}} + \delta_{\mathrm{false}}$ on
$\mathrm{Bool}$. -/
noncomputable def boolRefMeasure : Measure Bool :=
  Measure.dirac true + Measure.dirac false

instance instIsFiniteMeasureBoolRefMeasure : IsFiniteMeasure boolRefMeasure := by
  dsimp [boolRefMeasure]; infer_instance

instance instIsProbabilityMeasureThreeStateBernoulliModel (h : Fin 3) :
    IsProbabilityMeasure (threeStateBernoulliModel h) := by
  constructor
  dsimp [threeStateBernoulliModel]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  have h1 : (0 : ℝ) ≤ ((h : ℕ) + 1 : ℝ) / 4 := by positivity
  have h2 : (0 : ℝ) ≤ (3 - (h : ℕ) : ℝ) / 4 := by
    have : (h : ℕ) ≤ 2 := Nat.le_of_lt_succ h.isLt
    have : ((h : ℕ) : ℝ) ≤ 2 := by exact_mod_cast this
    linarith
  rw [← ENNReal.ofReal_add h1 h2]
  have hsum : (((h : ℕ) + 1 : ℝ) / 4) + ((3 - (h : ℕ) : ℝ) / 4) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- The 3-state Bernoulli model assigns distinct probability distributions to the three
hypotheses. -/
theorem threeStateBernoulliModel_injective :
    Function.Injective threeStateBernoulliModel := by
  intro i j hij
  have happ := congr_arg (fun ν : Measure Bool ↦ (ν {true}).toReal) hij
  dsimp [threeStateBernoulliModel] at happ
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton true),
    Measure.dirac_apply' false (measurableSet_singleton true),
    Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
    mul_one, mul_zero, add_zero] at happ
  have hi : (0 : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / 4 := by positivity
  have hj : (0 : ℝ) ≤ ((j : ℕ) + 1 : ℝ) / 4 := by positivity
  rw [ENNReal.toReal_ofReal hi, ENNReal.toReal_ofReal hj] at happ
  have hval : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hval)

private lemma absolutelyContinuous_boolRefMeasure {ν : Measure Bool}
    (hdom : ν ≪ boolRefMeasure) (b : Bool) [IsFiniteMeasure ν] :
    rnDensity ν boolRefMeasure b = (ν {b}).toReal := by
  let ind : Bool → ℝ := ({b} : Set Bool).indicator (fun _ ↦ (1 : ℝ))
  have hint_bool (g : Bool → ℝ) : (∫ x : Bool, g x ∂boolRefMeasure) = g true + g false := by
    dsimp [boolRefMeasure]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac g true, integral_dirac g false]
  have hind_ref : (∫ x : Bool, rnDensity ν boolRefMeasure x * ind x ∂boolRefMeasure) =
      rnDensity ν boolRefMeasure b := by
    rw [hint_bool]; cases b <;> simp [ind]
  have hind_P : (∫ x : Bool, ind x ∂ν) = (ν {b}).toReal := by
    dsimp [ind]
    rw [integral_indicator_const _ (measurableSet_singleton b), smul_eq_mul, mul_one, Measure.real]
  rw [← hind_ref, ← integral_rnDensity_mul hdom, hind_P]

private lemma integral_boolRefMeasure (g : Bool → ℝ) :
    (∫ b : Bool, g b ∂boolRefMeasure) = g true + g false := by
  dsimp [boolRefMeasure]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac g true, integral_dirac g false]

private lemma absolutelyContinuous_threeStateBernoulliModel (h : Fin 3) :
    threeStateBernoulliModel h ≪ boolRefMeasure := by
  intro S hS
  dsimp [boolRefMeasure] at hS
  simp only [add_apply, add_eq_zero] at hS
  dsimp [threeStateBernoulliModel]
  simp [hS.1, hS.2]

private lemma rnDensity_threeStateBernoulliModel_ge (h : Fin 3) (b : Bool) :
    (1 / 4 : ℝ) ≤ rnDensity (threeStateBernoulliModel h) boolRefMeasure b := by
  rw [absolutelyContinuous_boolRefMeasure (absolutelyContinuous_threeStateBernoulliModel h)]
  have hle : (h : ℕ) ≤ 2 := Nat.le_of_lt_succ h.isLt
  have hleR : ((h : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hle
  have hnnR : (0 : ℝ) ≤ ((h : ℕ) : ℝ) := Nat.cast_nonneg _
  cases b
  · dsimp [threeStateBernoulliModel]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton false),
      Measure.dirac_apply' true (measurableSet_singleton false),
      Set.indicator_of_notMem (by decide : true ∉ ({false} : Set Bool)),
      mul_one, mul_zero, zero_add]
    rw [ENNReal.toReal_ofReal (by linarith)]
    linarith
  · dsimp [threeStateBernoulliModel]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton true),
      Measure.dirac_apply' false (measurableSet_singleton true),
      Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
      mul_one, mul_zero, add_zero]
    rw [ENNReal.toReal_ofReal (by linarith)]
    linarith

/-- For every nonempty subset $T \subseteq \mathrm{Fin}\, 3$, the multivariate Chernoff affinity
of `threeStateBernoulliModel` is at least $1/2 > 0$. -/
theorem chernoffAffinity_threeStateBernoulliModel_pos {T : Finset (Fin 3)} (hT : T.Nonempty) :
    0 < chernoffAffinity threeStateBernoulliModel T := by
  have hdom : ∀ h ∈ T, threeStateBernoulliModel h ≪ boolRefMeasure :=
    fun h _ ↦ absolutelyContinuous_threeStateBernoulliModel h
  have hge (s : Fin 3 → ℝ) (hs : s ∈ simplexOn T) :
      (1 / 2 : ℝ) ≤ chernoffIntegral threeStateBernoulliModel T s := by
    rw [← chernoffIntegralWith_eq_chernoffIntegral threeStateBernoulliModel boolRefMeasure hT
      hdom hs, chernoffIntegralWith_def, integral_boolRefMeasure]
    have hpt (b : Bool) :
        (1 / 4 : ℝ) ≤ ∏ h ∈ T,
          chernoffPow (rnDensity (threeStateBernoulliModel h) boolRefMeasure b) (s h) :=
      le_prod_chernoffPow_of_forall_le hs (by norm_num)
        (fun h _ ↦ rnDensity_threeStateBernoulliModel_ge h b)
    linarith [hpt true, hpt false]
  have hle : (1 / 2 : ℝ) ≤ chernoffAffinity threeStateBernoulliModel T := by
    rw [chernoffAffinity_def]
    refine le_csInf ((simplexOn_nonempty hT).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hge s hs
  linarith

/-- For every subset $T \subseteq \mathrm{Fin}\, 3$ with $|T| \ge 2$, the multivariate Chernoff
affinity of `threeStateBernoulliModel` is strictly less than $1$. -/
theorem chernoffAffinity_threeStateBernoulliModel_lt_one {T : Finset (Fin 3)} (hT : 2 ≤ T.card) :
    chernoffAffinity threeStateBernoulliModel T < 1 :=
  chernoffAffinity_lt_one_of_injective threeStateBernoulliModel
    threeStateBernoulliModel_injective hT

theorem threeStateUniformPrior_pos (h : Fin 3) : 0 < threeStateUniformPrior h := by
  dsimp [threeStateUniformPrior]; norm_num

theorem sum_threeStateUniformPrior : (∑ h : Fin 3, threeStateUniformPrior h) = 1 := by
  dsimp [threeStateUniformPrior]; norm_num

theorem isIncompatible_htLoss_finThree :
    IsIncompatible (htLoss (H := Fin 3)) Set.univ := by
  rw [← Finset.coe_univ, isIncompatible_htLoss_iff]; decide

theorem isIncompatible_heLoss_finThree :
    IsIncompatible (heLoss (H := Fin 3)) Set.univ := by
  rw [← Finset.coe_univ, isIncompatible_heLoss_iff]

theorem isIncompatible_listHtLoss_finThree :
    IsIncompatible (listHtLoss (H := Fin 3) 1) Set.univ := by
  have hm1 : 1 ≤ 1 := le_rfl
  have hmlt : 1 < Fintype.card (Fin 3) := by decide
  rw [← Finset.coe_univ, isIncompatible_listHtLoss_iff hm1 hmlt, Finset.card_univ]; decide

/-- Joint intended-domain non-vacuity of Theorem 2
(`sInf_multChernoffInfo_minIncompatibleFinsets_pos`,
`tendsto_neg_div_log_optBayesRisk_regretLoss`, and `tendsto_optBayesRisk_regretLoss_zero`) on the
concrete 3-hypothesis Bernoulli Bayesian decision problem
$(\mathrm{Fin}\, 3, \mathrm{Fin}\, 3, \ell_{\mathrm{HT}(\mathrm{Fin}\, 3)}, P, \eta)$. -/
theorem nonvacuity_tendsto_neg_div_log_optBayesRisk_finThree :
    0 < sInf (multChernoffInfo threeStateBernoulliModel ''
        (minIncompatibleFinsets (htLoss (H := Fin 3)) : Set (Finset (Fin 3)))) ∧
      Tendsto
        (fun n : ℕ ↦
          -(((1 / (n : ℝ) : ℝ) : EReal) *
            ENNReal.log (ENNReal.ofReal (optBayesRisk threeStateBernoulliModel
              threeStateUniformPrior (regretLoss (htLoss (H := Fin 3))) n))))
        atTop
        (𝓝 (sInf (multChernoffInfo threeStateBernoulliModel ''
          (minIncompatibleFinsets (htLoss (H := Fin 3)) : Set (Finset (Fin 3)))))) ∧
      Tendsto
        (fun n : ℕ ↦
          optBayesRisk threeStateBernoulliModel threeStateUniformPrior
            (regretLoss (htLoss (H := Fin 3))) n)
        atTop (𝓝 0) :=
  ⟨sInf_multChernoffInfo_minIncompatibleFinsets_pos threeStateBernoulliModel
      threeStateBernoulliModel_injective isIncompatible_htLoss_finThree,
    tendsto_neg_div_log_optBayesRisk_regretLoss threeStateBernoulliModel
      threeStateUniformPrior_pos isIncompatible_htLoss_finThree,
    tendsto_optBayesRisk_regretLoss_zero threeStateBernoulliModel
      threeStateBernoulliModel_injective threeStateUniformPrior_pos
      isIncompatible_htLoss_finThree⟩

/-- Finite real-valued non-vacuity specialization of Theorem 2 on `threeStateBernoulliModel`. -/
theorem nonvacuity_tendsto_neg_div_log_optBayesRisk_finThree_real :
    Tendsto
      (fun n : ℕ ↦
        -(1 / (n : ℝ)) * Real.log (optBayesRisk threeStateBernoulliModel threeStateUniformPrior
          (regretLoss (htLoss (H := Fin 3))) n))
      atTop
      (𝓝 (sInf (multChernoffInfo threeStateBernoulliModel ''
        (minIncompatibleFinsets (htLoss (H := Fin 3)) : Set (Finset (Fin 3))))).toReal) := by
  refine tendsto_neg_div_log_optBayesRisk_regretLoss_real threeStateBernoulliModel
    threeStateUniformPrior_pos isIncompatible_htLoss_finThree ?_
  obtain ⟨T, hT⟩ := minIncompatibleFinsets_nonempty isIncompatible_htLoss_finThree
  exact ⟨T, hT, chernoffAffinity_threeStateBernoulliModel_pos
    (Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two
      (two_le_card_of_mem_minIncompatibleFinsets hT)))⟩

end ThreeStateBernoulli

/-! ### General Non-Zero-One Asymmetric Loss with Negative Entries -/

section AsymmetricLossExample

/-- An asymmetric real-valued loss $\ell : \mathrm{Fin}\, 3 \to \mathrm{Fin}\, 2 \to \mathbb{R}$
with negative entries ($\ell^*(0) = -2$, $\ell^*(1) = -1$, $\ell^*(2) = 2$), distinct state and
action spaces ($\mathcal{H} = \mathrm{Fin}\, 3 \neq \mathrm{Fin}\, 2 = \mathcal{A}$), and
nontrivial regret supports $S_\ell(0) = \{1, 2\}$, $S_\ell(1) = \{0\}$, yielding
$\mathcal{T}_\ell = \{\{0, 1\}, \{0, 2\}\}$. -/
def asymmetricLoss : Fin 3 → Fin 2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => -2
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 5
  | ⟨1, _⟩, ⟨1, _⟩ => -1
  | ⟨2, _⟩, ⟨0, _⟩ => 3
  | ⟨2, _⟩, ⟨1, _⟩ => 2

theorem minLoss_asymmetricLoss (h : Fin 3) :
    minLoss asymmetricLoss h = match h with | ⟨0, _⟩ => -2 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 2 := by
  fin_cases h
  · refine le_antisymm ?_ ?_
    · exact (minLoss_le asymmetricLoss 0 0).trans (by norm_num [asymmetricLoss])
    · rw [minLoss_def]; refine le_csInf (Set.univ_nonempty.image _) ?_
      rintro _ ⟨a, _, rfl⟩; fin_cases a <;> norm_num [asymmetricLoss]
  · refine le_antisymm ?_ ?_
    · exact (minLoss_le asymmetricLoss 1 1).trans (by norm_num [asymmetricLoss])
    · rw [minLoss_def]; refine le_csInf (Set.univ_nonempty.image _) ?_
      rintro _ ⟨a, _, rfl⟩; fin_cases a <;> norm_num [asymmetricLoss]
  · refine le_antisymm ?_ ?_
    · exact (minLoss_le asymmetricLoss 2 1).trans (by norm_num [asymmetricLoss])
    · rw [minLoss_def]; refine le_csInf (Set.univ_nonempty.image _) ?_
      rintro _ ⟨a, _, rfl⟩; fin_cases a <;> norm_num [asymmetricLoss]

theorem isIncompatible_asymmetricLoss :
    IsIncompatible asymmetricLoss Set.univ := by
  intro a h
  fin_cases a
  · have h1 := h 1 (Set.mem_univ _)
    rw [minLoss_asymmetricLoss] at h1; norm_num [asymmetricLoss] at h1
  · have h0 := h 0 (Set.mem_univ _)
    rw [minLoss_asymmetricLoss] at h0; norm_num [asymmetricLoss] at h0

theorem minIncompatibleFinsets_asymmetricLoss :
    minIncompatibleFinsets asymmetricLoss = {{0, 1}, {0, 2}} := by
  classical
  have hmem (T : Finset (Fin 3)) :
      IsIncompatible asymmetricLoss (T : Set (Fin 3)) ↔
        (0 : Fin 3) ∈ T ∧ ((1 : Fin 3) ∈ T ∨ (2 : Fin 3) ∈ T) := by
    constructor
    · intro hT
      have h1 := hT 1
      have h0 := hT 0
      push Not at h1 h0
      rcases h1 with ⟨x, hxT, hxne⟩
      have hx0 : x = 0 := by
        fin_cases x
        · rfl
        · rw [minLoss_asymmetricLoss] at hxne; norm_num [asymmetricLoss] at hxne
        · rw [minLoss_asymmetricLoss] at hxne; norm_num [asymmetricLoss] at hxne
      rcases h0 with ⟨y, hyT, hyne⟩
      have hy12 : y = 1 ∨ y = 2 := by
        fin_cases y
        · rw [minLoss_asymmetricLoss] at hyne; norm_num [asymmetricLoss] at hyne
        · exact Or.inl rfl
        · exact Or.inr rfl
      refine ⟨hx0 ▸ Finset.mem_coe.mp hxT, ?_⟩
      rcases hy12 with rfl | rfl
      · exact Or.inl (Finset.mem_coe.mp hyT)
      · exact Or.inr (Finset.mem_coe.mp hyT)
    · rintro ⟨h0, h1 | h2⟩ a ha
      · fin_cases a
        · have hx := ha 1 (Finset.mem_coe.mpr h1)
          rw [minLoss_asymmetricLoss] at hx; norm_num [asymmetricLoss] at hx
        · have hx := ha 0 (Finset.mem_coe.mpr h0)
          rw [minLoss_asymmetricLoss] at hx; norm_num [asymmetricLoss] at hx
      · fin_cases a
        · have hx := ha 2 (Finset.mem_coe.mpr h2)
          rw [minLoss_asymmetricLoss] at hx; norm_num [asymmetricLoss] at hx
        · have hx := ha 0 (Finset.mem_coe.mpr h0)
          rw [minLoss_asymmetricLoss] at hx; norm_num [asymmetricLoss] at hx
  ext T
  rw [mem_minIncompatibleFinsets_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hTinc, hTmin⟩
    rcases (hmem T).mp hTinc with ⟨h0, h1 | h2⟩
    · left
      have hsub : ({0, 1} : Finset (Fin 3)) ⊆ T := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h01 : IsIncompatible asymmetricLoss (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) :=
        (hmem {0, 1}).mpr ⟨by decide, Or.inl (by decide)⟩
      exact Finset.Subset.antisymm (Finset.coe_subset.mp (hTmin h01 (Finset.coe_subset.mpr hsub)))
        hsub
    · right
      have hsub : ({0, 2} : Finset (Fin 3)) ⊆ T := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h02 : IsIncompatible asymmetricLoss (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) :=
        (hmem {0, 2}).mpr ⟨by decide, Or.inr (by decide)⟩
      exact Finset.Subset.antisymm (Finset.coe_subset.mp (hTmin h02 (Finset.coe_subset.mpr hsub)))
        hsub
  · rintro (rfl | rfl)
    · refine ⟨(hmem {0, 1}).mpr ⟨by decide, Or.inl (by decide)⟩, fun S hSinc hSsub ↦ ?_⟩
      obtain ⟨S₀, rfl⟩ : ∃ S₀ : Finset (Fin 3), (S₀ : Set (Fin 3)) = S :=
        ⟨S.toFinset, Set.coe_toFinset S⟩
      rcases (hmem S₀).mp hSinc with ⟨h0, h1 | h2⟩
      · refine Finset.coe_subset.mpr fun x hx ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · have h2in : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := Finset.coe_subset.mp hSsub h2
        exact absurd h2in (by decide)
    · refine ⟨(hmem {0, 2}).mpr ⟨by decide, Or.inr (by decide)⟩, fun S hSinc hSsub ↦ ?_⟩
      obtain ⟨S₀, rfl⟩ : ∃ S₀ : Finset (Fin 3), (S₀ : Set (Fin 3)) = S :=
        ⟨S.toFinset, Set.coe_toFinset S⟩
      rcases (hmem S₀).mp hSinc with ⟨h0, h1 | h2⟩
      · have h1in : (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := Finset.coe_subset.mp hSsub h1
        exact absurd h1in (by decide)
      · refine Finset.coe_subset.mpr fun x hx ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption

/-- Joint intended-domain non-vacuity of Theorem 2 on the general non-zero-one asymmetric loss
`asymmetricLoss` with negative entries ($\mathcal{H} = \mathrm{Fin}\, 3$,
$\mathcal{A} = \mathrm{Fin}\, 2$, $\mathcal{T}_\ell = \{\{0, 1\}, \{0, 2\}\}$). -/
theorem nonvacuity_asymmetricLoss_theorem2 :
    0 < sInf (multChernoffInfo threeStateBernoulliModel ''
        (({{0, 1}, {0, 2}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3)))) ∧
      Tendsto
        (fun n : ℕ ↦
          -(((1 / (n : ℝ) : ℝ) : EReal) *
            ENNReal.log (ENNReal.ofReal (optBayesRisk threeStateBernoulliModel
              threeStateUniformPrior (regretLoss asymmetricLoss) n))))
        atTop
        (𝓝 (sInf (multChernoffInfo threeStateBernoulliModel ''
          (({{0, 1}, {0, 2}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3)))))) ∧
      Tendsto
        (fun n : ℕ ↦
          optBayesRisk threeStateBernoulliModel threeStateUniformPrior
            (regretLoss asymmetricLoss) n)
        atTop (𝓝 0) := by
  have hpos := sInf_multChernoffInfo_minIncompatibleFinsets_pos threeStateBernoulliModel
    threeStateBernoulliModel_injective isIncompatible_asymmetricLoss
  have hexp := tendsto_neg_div_log_optBayesRisk_regretLoss threeStateBernoulliModel
    threeStateUniformPrior_pos isIncompatible_asymmetricLoss
  have hzero := tendsto_optBayesRisk_regretLoss_zero threeStateBernoulliModel
    threeStateBernoulliModel_injective threeStateUniformPrior_pos isIncompatible_asymmetricLoss
  rw [minIncompatibleFinsets_asymmetricLoss] at hpos hexp
  exact ⟨hpos, hexp, hzero⟩

end AsymmetricLossExample

/-! ### Mixed-Support and Disjoint-Support Models (Infinite-Chernoff Regimes) -/

section MixedAndDisjointSupport

/-- Mixed-support 3-hypothesis model on $\mathrm{Bool}$:
$P_0 = \delta_{\mathrm{true}}$, $P_1 = \delta_{\mathrm{false}}$,
$P_2 = \frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$.
Here $\{0, 1\}$ has disjoint supports ($C(\{P_0, P_1\}) = \infty$) while $\{0, 2\}$ and $\{1, 2\}$
have overlapping supports ($C = \log 2$). -/
noncomputable def mixedSupportModel : Fin 3 → Measure Bool
  | ⟨0, _⟩ => Measure.dirac true
  | ⟨1, _⟩ => Measure.dirac false
  | ⟨2, _⟩ =>
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac true +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac false

instance instIsProbabilityMeasureMixedSupportModel (h : Fin 3) :
    IsProbabilityMeasure (mixedSupportModel h) := by
  fin_cases h
  · dsimp [mixedSupportModel]; infer_instance
  · dsimp [mixedSupportModel]; infer_instance
  · constructor
    dsimp [mixedSupportModel]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

private lemma absolutelyContinuous_mixedSupportModel (h : Fin 3) :
    mixedSupportModel h ≪ boolRefMeasure := by
  intro S hS
  dsimp [boolRefMeasure] at hS
  simp only [add_apply, add_eq_zero] at hS
  fin_cases h <;> dsimp [mixedSupportModel] <;> simp [hS.1, hS.2]

private lemma rnDensity_mixedSupportModel_eval (h : Fin 3) (b : Bool) :
    rnDensity (mixedSupportModel h) boolRefMeasure b =
      match h, b with
      | ⟨0, _⟩, true => 1
      | ⟨0, _⟩, false => 0
      | ⟨1, _⟩, true => 0
      | ⟨1, _⟩, false => 1
      | ⟨2, _⟩, _ => 1 / 2 := by
  rw [absolutelyContinuous_boolRefMeasure (absolutelyContinuous_mixedSupportModel h)]
  fin_cases h <;> cases b <;> dsimp [mixedSupportModel]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton false),
      Measure.dirac_apply' true (measurableSet_singleton false),
      Set.indicator_of_notMem (by decide : true ∉ ({false} : Set Bool)),
      mul_one, mul_zero, zero_add]
    rw [ENNReal.toReal_ofReal (by norm_num)]
  · simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton true),
      Measure.dirac_apply' false (measurableSet_singleton true),
      Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
      mul_one, mul_zero, add_zero]
    rw [ENNReal.toReal_ofReal (by norm_num)]

/-- The disjoint pair $\{0, 1\}$ in `mixedSupportModel` has Chernoff affinity $0$. -/
theorem chernoffAffinity_mixedSupportModel_zero_one :
    chernoffAffinity mixedSupportModel ({0, 1} : Finset (Fin 3)) = 0 := by
  refine le_antisymm ?_ (chernoffAffinity_nonneg _ _)
  let s : Fin 3 → ℝ := fun h ↦ if h = 0 then 1 / 2 else if h = 1 then 1 / 2 else 0
  have hs : s ∈ simplexOn ({0, 1} : Finset (Fin 3)) := by
    refine ⟨fun h _ ↦ by dsimp [s]; split_ifs <;> norm_num,
      fun h hh ↦ by
        fin_cases h
        · exact absurd (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hh
        · exact absurd (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hh
        · simp [s], ?_⟩
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num [s]
  refine (chernoffAffinity_le mixedSupportModel hs).trans (le_of_eq ?_)
  rw [← chernoffIntegralWith_eq_chernoffIntegral mixedSupportModel boolRefMeasure
      (by decide) (fun h _ ↦ absolutelyContinuous_mixedSupportModel h) hs,
    chernoffIntegralWith_def, integral_boolRefMeasure,
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  simp [rnDensity_mixedSupportModel_eval, chernoffPow_def]

/-- The disjoint pair $\{0, 1\}$ has infinite multivariate Chernoff information. -/
theorem multChernoffInfo_mixedSupportModel_zero_one :
    multChernoffInfo mixedSupportModel ({0, 1} : Finset (Fin 3)) = ⊤ :=
  multChernoffInfo_eq_top_of_chernoffAffinity_eq_zero mixedSupportModel
    chernoffAffinity_mixedSupportModel_zero_one

private lemma chernoffAffinity_mixedSupportModel_pair_two (i : Fin 3) (hi : i = 0 ∨ i = 1) :
    chernoffAffinity mixedSupportModel ({i, 2} : Finset (Fin 3)) = 1 / 2 := by
  have hi2 : i ≠ 2 := by rcases hi with rfl | rfl <;> decide
  have hne : ({i, 2} : Finset (Fin 3)).Nonempty := ⟨i, by simp⟩
  have hval (s : Fin 3 → ℝ) (hs : s ∈ simplexOn ({i, 2} : Finset (Fin 3))) :
      chernoffIntegral mixedSupportModel ({i, 2} : Finset (Fin 3)) s =
        (1 / 2 : ℝ) ^ (s 2) := by
    rw [← chernoffIntegralWith_eq_chernoffIntegral mixedSupportModel boolRefMeasure hne
        (fun h _ ↦ absolutelyContinuous_mixedSupportModel h) hs,
      chernoffIntegralWith_def, integral_boolRefMeasure,
      Finset.prod_pair hi2, Finset.prod_pair hi2]
    rcases hi with rfl | rfl <;>
      · simp [rnDensity_mixedSupportModel_eval, chernoffPow_def]; norm_num
  refine le_antisymm ?_ ?_
  · let s₀ : Fin 3 → ℝ := fun h ↦ if h = 2 then 1 else 0
    have hs₀ : s₀ ∈ simplexOn ({i, 2} : Finset (Fin 3)) := by
      refine ⟨fun h _ ↦ by dsimp [s₀]; split_ifs <;> norm_num,
        fun h hh ↦ by
          dsimp [s₀]; split_ifs with h2
          · subst h2
            exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self (2 : Fin 3))) hh
          · rfl, ?_⟩
      rw [Finset.sum_pair hi2]
      simp [s₀, hi2]
    refine (chernoffAffinity_le mixedSupportModel hs₀).trans (le_of_eq ?_)
    rw [hval s₀ hs₀]
    simp [s₀]
  · rw [chernoffAffinity_def]
    refine le_csInf ((simplexOn_nonempty hne).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [hval s hs]
    have hs2_le : s 2 ≤ 1 := by
      have hsum := hs.2.2
      rw [Finset.sum_pair hi2] at hsum
      linarith [hs.1 i (Finset.mem_insert_self i _)]
    calc
      (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 2 : ℝ) ^ (s 2) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs2_le

theorem chernoffAffinity_mixedSupportModel_zero_two :
    chernoffAffinity mixedSupportModel ({0, 2} : Finset (Fin 3)) = 1 / 2 :=
  chernoffAffinity_mixedSupportModel_pair_two 0 (Or.inl rfl)

theorem chernoffAffinity_mixedSupportModel_one_two :
    chernoffAffinity mixedSupportModel ({1, 2} : Finset (Fin 3)) = 1 / 2 :=
  chernoffAffinity_mixedSupportModel_pair_two 1 (Or.inr rfl)

/-- On `mixedSupportModel`, Hypothesis Testing has minimum pairwise Chernoff information equal to
$\log 2$ despite the disjoint pair $\{0, 1\}$ having $C(\{P_0, P_1\}) = \infty$. -/
theorem sInf_multChernoffInfo_mixedSupportModel_htLoss :
    sInf (multChernoffInfo mixedSupportModel ''
      ((Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) : Finset (Finset (Fin 3))) :
        Set (Finset (Fin 3)))) = ((Real.log 2 : ℝ) : EReal) := by
  have hlog2 : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  have hc02 : multChernoffInfo mixedSupportModel ({0, 2} : Finset (Fin 3)) =
      ((Real.log 2 : ℝ) : EReal) := by
    rw [multChernoffInfo_eq_neg_log_of_pos mixedSupportModel
        (by rw [chernoffAffinity_mixedSupportModel_zero_two]; norm_num),
      chernoffAffinity_mixedSupportModel_zero_two, hlog2]
  have hc12 : multChernoffInfo mixedSupportModel ({1, 2} : Finset (Fin 3)) =
      ((Real.log 2 : ℝ) : EReal) := by
    rw [multChernoffInfo_eq_neg_log_of_pos mixedSupportModel
        (by rw [chernoffAffinity_mixedSupportModel_one_two]; norm_num),
      chernoffAffinity_mixedSupportModel_one_two, hlog2]
  refine le_antisymm ?_ ?_
  · rw [← hc02]
    exact sInf_le ⟨{0, 2}, Finset.mem_coe.mpr (by decide), rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨T, hT_coe, rfl⟩
    have hT : T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) := Finset.mem_coe.mp hT_coe
    have hcases : T = {0, 1} ∨ T = {0, 2} ∨ T = {1, 2} := by revert T hT; decide
    rcases hcases with rfl | rfl | rfl
    · rw [multChernoffInfo_mixedSupportModel_zero_one]; exact le_top
    · rw [hc02]
    · rw [hc12]

/-- Intended-domain witness of Theorem 2 / Equation (6) on `mixedSupportModel`: even though
$C(\{P_0, P_1\}) = \infty$, both the unconditional extended-real limit and the finite real-valued
limit converge to $\log 2$. -/
theorem nonvacuity_mixedSupportModel_htLoss :
    Tendsto (fun n : ℕ ↦
        -(((1 / (n : ℝ) : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal
            (optBayesRisk mixedSupportModel threeStateUniformPrior (htLoss (H := Fin 3)) n))))
      atTop (𝓝 ((Real.log 2 : ℝ) : EReal)) ∧
      Tendsto (fun n : ℕ ↦
        -(1 / (n : ℝ)) *
          Real.log (optBayesRisk mixedSupportModel threeStateUniformPrior (htLoss (H := Fin 3)) n))
        atTop (𝓝 (Real.log 2)) := by
  have h1 := tendsto_neg_div_log_optBayesRisk_htLoss mixedSupportModel threeStateUniformPrior_pos
  rw [sInf_multChernoffInfo_mixedSupportModel_htLoss] at h1
  have h2 := tendsto_neg_div_log_optBayesRisk_htLoss_real mixedSupportModel
    threeStateUniformPrior_pos
    ⟨{0, 2}, by decide, by rw [chernoffAffinity_mixedSupportModel_zero_two]; norm_num⟩
  rw [sInf_multChernoffInfo_mixedSupportModel_htLoss, EReal.toReal_coe] at h2
  exact ⟨h1, h2⟩

/-- Pure disjoint-support 2-hypothesis model on $\mathrm{Bool}$:
$P_0 = \delta_{\mathrm{true}}$ and $P_1 = \delta_{\mathrm{false}}$. -/
noncomputable def disjointSupportModel : Fin 2 → Measure Bool
  | ⟨0, _⟩ => Measure.dirac true
  | ⟨1, _⟩ => Measure.dirac false

instance instIsProbabilityMeasureDisjointSupportModel (h : Fin 2) :
    IsProbabilityMeasure (disjointSupportModel h) := by
  fin_cases h <;> dsimp [disjointSupportModel] <;> infer_instance

private lemma absolutelyContinuous_disjointSupportModel (h : Fin 2) :
    disjointSupportModel h ≪ boolRefMeasure := by
  intro S hS
  dsimp [boolRefMeasure] at hS
  simp only [add_apply, add_eq_zero] at hS
  fin_cases h <;> dsimp [disjointSupportModel] <;> simp [hS.1, hS.2]

private lemma rnDensity_disjointSupportModel_eval (h : Fin 2) (b : Bool) :
    rnDensity (disjointSupportModel h) boolRefMeasure b =
      match h, b with
      | ⟨0, _⟩, true => 1
      | ⟨0, _⟩, false => 0
      | ⟨1, _⟩, true => 0
      | ⟨1, _⟩, false => 1 := by
  rw [absolutelyContinuous_boolRefMeasure (absolutelyContinuous_disjointSupportModel h)]
  fin_cases h <;> cases b <;> dsimp [disjointSupportModel] <;>
    simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

theorem chernoffAffinity_disjointSupportModel :
    chernoffAffinity disjointSupportModel (Finset.univ : Finset (Fin 2)) = 0 := by
  refine le_antisymm ?_ (chernoffAffinity_nonneg _ _)
  let s : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hs : s ∈ simplexOn (Finset.univ : Finset (Fin 2)) :=
    ⟨fun _ _ ↦ by norm_num [s], fun _ hh ↦ absurd (Finset.mem_univ _) hh, by
      rw [Fin.sum_univ_two]; norm_num [s]⟩
  refine (chernoffAffinity_le disjointSupportModel hs).trans (le_of_eq ?_)
  rw [← chernoffIntegralWith_eq_chernoffIntegral disjointSupportModel boolRefMeasure
      Finset.univ_nonempty (fun h _ ↦ absolutelyContinuous_disjointSupportModel h) hs,
    chernoffIntegralWith_def, integral_boolRefMeasure, Fin.prod_univ_two, Fin.prod_univ_two]
  simp [rnDensity_disjointSupportModel_eval, chernoffPow_def]

theorem multChernoffInfo_disjointSupportModel :
    multChernoffInfo disjointSupportModel (Finset.univ : Finset (Fin 2)) = ⊤ :=
  multChernoffInfo_eq_top_of_chernoffAffinity_eq_zero disjointSupportModel
    chernoffAffinity_disjointSupportModel

/-- Intended-domain witness of Theorem 2 / Equation (6) in the infinite-exponent regime: on the
disjoint-support model $(P_0 = \delta_{\mathrm{true}}, P_1 = \delta_{\mathrm{false}})$, the
optimal regret exponent is unconditionally $\top$. -/
theorem nonvacuity_disjointSupportModel_htLoss :
    Tendsto (fun n : ℕ ↦
        -(((1 / (n : ℝ) : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal
            (optBayesRisk disjointSupportModel (fun _ ↦ (1 / 2 : ℝ)) (htLoss (H := Fin 2)) n))))
      atTop (𝓝 (⊤ : EReal)) := by
  have h1 := tendsto_neg_div_log_optBayesRisk_htLoss disjointSupportModel
    (η := fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
  have hpow : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by decide
  rw [hpow, Finset.coe_singleton, Set.image_singleton, sInf_singleton,
    multChernoffInfo_disjointSupportModel] at h1
  exact h1

end MixedAndDisjointSupport

end Papers.arxiv_2606_08895
