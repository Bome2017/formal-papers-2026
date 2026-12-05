module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Keslin,
   "A Proof of the Convergence a Lipschitz Upper Confidence Bound",
   arXiv:2608.03081 (V2.tex), https://arxiv.org/abs/2608.03081.
   Original paper copyright (c) 2026 Gregory Keslin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Papers.arxiv_2608_03081.UniformLLNAndGap

import Mathlib.Probability.Moments.Variance

/-!
# Full-Class Discrepancy Gap and Power-1 Consistency

Formalizes Lemma 3 (`\label{lemma: unboundedFiniteN}`, uniform infimum discrepancy gap over the
unbounded Lipschitz class $\overline{M}_\lambda$ for bounded replication counts) and the
asymptotic power-1 consistency of the discrepancy test and lower confidence bound
$\hat{\lambda}_\alpha$ from Gregory Keslin, *"A Proof of the Convergence a Lipschitz Upper
Confidence Bound"* (`arXiv:2608.03081`, `V2.tex`).

## Main declarations

* `Papers.arxiv_2608_03081.truncSingleTerm` and
  `Papers.arxiv_2608_03081.truncDesignDiscrepancy`: truncated discrepancy lower bound on the
  complement class $Q_\lambda^u = \overline{M}_\lambda \setminus \overline{M}_\lambda^u$,
  together with `Papers.arxiv_2608_03081.truncDesignDiscrepancy_le_infDesignDiscrepancy` and
  Chebyshev concentration `Papers.arxiv_2608_03081.measureReal_truncDesignDiscrepancy_lt_le`.
* `Papers.arxiv_2608_03081.unbounded_lipschitz_finiteN_gap_tendsto_zero`: Lemma 3
  (`\label{lemma: unboundedFiniteN}`, `V2.tex` lines 269–308).
* `Papers.arxiv_2608_03081.tendsto_prob_infDesignDiscrepancy_gt_cutoff` and
  `Papers.arxiv_2608_03081.eventually_sub_le_prob_le_lipschitzLowerConfidenceBound`: asymptotic
  power-1 consistency of the test $\inf_{\phi \in \overline{M}_\lambda} d^1(\phi) > D_\alpha$ and
  lower confidence bound $\hat{\lambda}_\alpha$ (`V2.tex` line 121).

## Source correspondence

Corresponds to `V2.tex`:
* Section 2, line 121: `tendsto_prob_infDesignDiscrepancy_gt_cutoff`,
  `eventually_sub_le_prob_le_lipschitzLowerConfidenceBound`.
* Section 2, Lemma `\label{lemma: unboundedFiniteN}` (lines 269–308): `truncSingleTerm`,
  `truncDesignDiscrepancy`, `truncDesignDiscrepancy_le_infDesignDiscrepancy`,
  `measureReal_truncDesignDiscrepancy_lt_le`, `unbounded_lipschitz_finiteN_gap_tendsto_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2608_03081

/-! ### Truncated Discrepancy Lower Bound on the Unbounded Complement $Q_\lambda^u$ -/

section TruncatedDiscrepancy

/-- Truncated single-term discrepancy lower bound
`√m * max (M - |repSampleMean m y - mean|) 0 / repSampleStd m y` (`V2.tex` line 284). -/
def truncSingleTerm (m : ℕ) (mean M : ℝ) (y : ℕ → ℝ) : ℝ :=
  √(m : ℝ) * max (M - |repSampleMean m y - mean|) 0 / repSampleStd m y

lemma truncSingleTerm_def (m : ℕ) (mean M : ℝ) :
    truncSingleTerm m mean M =
      fun y : ℕ → ℝ ↦ √(m : ℝ) * max (M - |repSampleMean m y - mean|) 0 / repSampleStd m y := rfl

@[simp, grind =]
lemma truncSingleTerm_apply (m : ℕ) (mean M : ℝ) (y : ℕ → ℝ) :
    truncSingleTerm m mean M y =
      √(m : ℝ) * max (M - |repSampleMean m y - mean|) 0 / repSampleStd m y := rfl

lemma truncSingleTerm_nonneg (m : ℕ) (mean M : ℝ) (y : ℕ → ℝ) :
    0 ≤ truncSingleTerm m mean M y :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)) (repSampleStd_nonneg m y)

/-- Pointwise lower bound `truncSingleTerm m mean M y ≤ singleTermDiscrepancy m val y` whenever
`M ≤ |val - mean|` (`V2.tex` line 284). -/
lemma truncSingleTerm_le_singleTermDiscrepancy (m : ℕ) {mean val M : ℝ} (hM : M ≤ |val - mean|)
    (y : ℕ → ℝ) :
    truncSingleTerm m mean M y ≤ singleTermDiscrepancy m val y := by
  rw [truncSingleTerm_apply, singleTermDiscrepancy_apply]
  refine div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) (repSampleStd_nonneg m y)
  refine max_le ?_ (abs_nonneg _)
  have htri : |val - mean| - |repSampleMean m y - mean| ≤ |repSampleMean m y - val| := by
    have h1 := abs_sub_abs_le_abs_sub (val - mean) (repSampleMean m y - mean)
    have h2 : |(val - mean) - (repSampleMean m y - mean)| = |repSampleMean m y - val| := by
      rw [← abs_neg]; congr 1; ring
    linarith
  linarith

/-- Multi-covariate truncated discrepancy sum
`∑ i : Fin k, truncSingleTerm (n k (x i)) (μ (x i)) M (y i)` (`V2.tex` line 284). -/
def truncDesignDiscrepancy {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (x : Fin k → X)
    (y : Fin k → ℕ → ℝ) (μ : X → ℝ) (M : ℝ) : ℝ :=
  ∑ i : Fin k, truncSingleTerm (n k (x i)) (μ (x i)) M (y i)

lemma truncDesignDiscrepancy_def {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (x : Fin k → X)
    (y : Fin k → ℕ → ℝ) (μ : X → ℝ) (M : ℝ) :
    truncDesignDiscrepancy k n x y μ M =
      ∑ i : Fin k, truncSingleTerm (n k (x i)) (μ (x i)) M (y i) := rfl

@[simp, grind =]
lemma truncDesignDiscrepancy_apply {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (x : Fin k → X)
    (y : Fin k → ℕ → ℝ) (μ : X → ℝ) (M : ℝ) :
    truncDesignDiscrepancy k n x y μ M =
      ∑ i : Fin k, truncSingleTerm (n k (x i)) (μ (x i)) M (y i) := rfl

/-- Uniform lower bound `truncDesignDiscrepancy k n x y μ M ≤ infDesignDiscrepancy k n x y S` on
any nonempty function class `S` whose members satisfy `M ≤ |φ z - μ z|` everywhere. -/
theorem truncDesignDiscrepancy_le_infDesignDiscrepancy {X : Type*} (k : ℕ) (n : ℕ → X → ℕ)
    (x : Fin k → X) (y : Fin k → ℕ → ℝ) (μ : X → ℝ) {M : ℝ} {S : Set (X → ℝ)} (hS : S.Nonempty)
    (hsep : ∀ φ ∈ S, ∀ z : X, M ≤ |φ z - μ z|) :
    truncDesignDiscrepancy k n x y μ M ≤ infDesignDiscrepancy k n x y S := by
  rw [infDesignDiscrepancy_def]
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  dsimp only
  rw [truncDesignDiscrepancy_apply, designDiscrepancy_apply]
  exact Finset.sum_le_sum fun i _ ↦
    truncSingleTerm_le_singleTermDiscrepancy (n k (x i)) (hsep φ hφ (x i)) (y i)

private lemma measurable_prod_nat_trunc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℕ × α → β} (hf : ∀ m : ℕ, Measurable fun a : α ↦ f (m, a)) : Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ m : ℕ, ({m} : Set ℕ) ×ˢ ((fun a : α ↦ f (m, a)) ⁻¹' s) := by
    ext ⟨m, a⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod (hf m hs)

private lemma measurable_truncSingleTerm_pair {X : Type*} [MeasurableSpace X] {m : X → ℕ}
    (hm : Measurable m) {μ : X → ℝ} (hμ : Measurable μ) (M : ℝ) :
    Measurable fun p : X × (ℕ → ℝ) ↦ truncSingleTerm (m p.1) (μ p.1) M p.2 := by
  have htriple : Measurable fun q : ℕ × (ℝ × (ℕ → ℝ)) ↦ truncSingleTerm q.1 q.2.1 M q.2.2 := by
    refine measurable_prod_nat_trunc fun k ↦ ?_
    simp_rw [truncSingleTerm_apply]
    exact (measurable_const.mul ((measurable_const.sub (continuous_abs.measurable.comp
      (((measurable_repSampleMean (m := k)).comp measurable_snd).sub measurable_fst))).max
      measurable_const)).div ((measurable_repSampleStd (m := k)).comp measurable_snd)
  exact htriple.comp
    ((hm.comp measurable_fst).prodMk ((hμ.comp measurable_fst).prodMk measurable_snd))

private lemma integrable_sq_truncSingleTerm_designRepLaw {X : Type*} [MeasurableSpace X]
    (k N : ℕ) (π : Measure X) [IsProbabilityMeasure π] {n : ℕ → X → ℕ}
    (hn_meas : Measurable (n k)) (hn_gt3 : ∀ x, 3 < n k x) (hn_le : ∀ x, n k x ≤ N)
    {μ σ : X → ℝ} (hμ : Measurable μ) (hσ : Measurable σ) {σ_min : ℝ} (hσ_min : 0 < σ_min)
    (hσ_lo : ∀ x, σ_min ≤ σ x) {M : ℝ} (hM : 0 ≤ M) :
    Integrable (fun p : X × (ℕ → ℝ) ↦ truncSingleTerm (n k p.1) (μ p.1) M p.2 ^ 2)
      (designRepLaw π μ σ) := by
  set C : ℝ := 3 * (N : ℝ) * M ^ 2 / σ_min ^ 2
  have hg_meas : Measurable fun p : X × (ℕ → ℝ) ↦
      truncSingleTerm (n k p.1) (μ p.1) M p.2 ^ 2 :=
    (measurable_truncSingleTerm_pair hn_meas hμ M).pow_const 2
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, designRepLaw_def, Measure.lintegral_compProd hg_meas.eNorm]
  have hinner : ∀ x : X,
      ∫⁻ y, ‖truncSingleTerm (n k x) (μ x) M y ^ 2‖ₑ ∂gaussianRepKernel μ σ x ≤
        ENNReal.ofReal C := by
    intro x
    have hσx : 0 < σ x := lt_of_lt_of_le hσ_min (hσ_lo x)
    rw [gaussianRepKernel_apply_of_measurable hμ hσ]
    have hint_x := integrable_sq_trunc_singleTermDiscrepancy_gaussianRepMeasure (μ := μ) (σ := σ)
      (x := x) (hn_gt3 x) hσx M
    have heq : (∫⁻ y, ‖truncSingleTerm (n k x) (μ x) M y ^ 2‖ₑ ∂gaussianRepMeasure μ σ x) =
        ENNReal.ofReal (∫ y, truncSingleTerm (n k x) (μ x) M y ^ 2 ∂gaussianRepMeasure μ σ x) := by
      simp_rw [truncSingleTerm_apply]
      rw [ofReal_integral_eq_lintegral_ofReal hint_x (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun y ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [heq]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      ∫ y, truncSingleTerm (n k x) (μ x) M y ^ 2 ∂gaussianRepMeasure μ σ x
          ≤ 3 * (n k x : ℝ) * M ^ 2 / σ x ^ 2 :=
            integral_sq_trunc_singleTermDiscrepancy_le (hn_gt3 x) hσx hM
      _ ≤ 3 * (N : ℝ) * M ^ 2 / σ_min ^ 2 := by
            have hnR : (n k x : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hn_le x)
            have hsq_le : σ_min ^ 2 ≤ σ x ^ 2 := pow_le_pow_left₀ hσ_min.le (hσ_lo x) 2
            exact div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnR (by norm_num))
                (sq_nonneg M))
              (sq_pos_of_pos hσ_min) hsq_le
  calc
    ∫⁻ x, ∫⁻ y, ‖truncSingleTerm (n k x) (μ x) M y ^ 2‖ₑ ∂gaussianRepKernel μ σ x ∂π
        ≤ ∫⁻ _x : X, ENNReal.ofReal C ∂π := lintegral_mono hinner
    _ = ENNReal.ofReal C * π Set.univ := lintegral_const _
    _ = ENNReal.ofReal C := by rw [measure_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma variance_truncDesignDiscrepancy_le {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] {m N : ℕ} {n : ℕ → X → ℕ}
    (hn_meas : Measurable (n (m + 1))) (hn_gt3 : ∀ x, 3 < n (m + 1) x)
    (hn_le : ∀ x, n (m + 1) x ≤ N)
    {μ σ : X → ℝ} (hμ : Measurable μ) (hσ : Measurable σ) {σ_min : ℝ}
    (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x) {M : ℝ} (hM : 0 ≤ M) :
    Var[fun ω : Fin (m + 1) → X × (ℕ → ℝ) ↦
      truncDesignDiscrepancy (m + 1) n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ M;
      randomDesignRepLaw (m + 1) π μ σ] ≤
      ((m + 1 : ℕ) : ℝ) * (3 * (N : ℝ) * M ^ 2 / σ_min ^ 2) := by
  set f : X × (ℕ → ℝ) → ℝ := fun p ↦ truncSingleTerm (n (m + 1) p.1) (μ p.1) M p.2
  have hf_meas : Measurable f := measurable_truncSingleTerm_pair hn_meas hμ M
  have hf_sq : Integrable (fun p ↦ f p ^ 2) (designRepLaw π μ σ) :=
    integrable_sq_truncSingleTerm_designRepLaw (m + 1) N π hn_meas hn_gt3 hn_le hμ hσ hσ_min
      hσ_lo hM
  have hf_mem : MemLp f 2 (designRepLaw π μ σ) :=
    (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).2 hf_sq
  have hfun : (∑ _i : Fin (m + 1), fun ω : Fin (m + 1) → X × (ℕ → ℝ) ↦ f (ω _i)) =
      fun ω ↦ truncDesignDiscrepancy (m + 1) n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ M :=
    funext fun ω ↦ Finset.sum_apply ω Finset.univ _
  rw [← hfun, randomDesignRepLaw_def, variance_sum_pi (fun _ ↦ hf_mem)]
  have hsingle : Var[f; designRepLaw π μ σ] ≤ 3 * (N : ℝ) * M ^ 2 / σ_min ^ 2 := by
    rw [variance_eq_sub hf_mem]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    simp only [Pi.pow_apply]
    rw [integral_designRepLaw hμ hσ hf_sq]
    have hconst : ∫ _x : X, (3 * (N : ℝ) * M ^ 2 / σ_min ^ 2) ∂π =
        3 * (N : ℝ) * M ^ 2 / σ_min ^ 2 := by
      rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    rw [← hconst]
    have hint_x := ((integrable_designRepLaw_iff hμ hσ hf_sq.aestronglyMeasurable).1 hf_sq).2
    refine integral_mono ?_ (integrable_const _) fun x ↦ ?_
    · refine hint_x.congr (.of_forall fun x ↦ ?_)
      exact integral_congr_ae (.of_forall fun y ↦ by
        dsimp only [f]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
    · have hσx : 0 < σ x := lt_of_lt_of_le hσ_min (hσ_lo x)
      have h1 : ∫ y, f (x, y) ^ 2 ∂gaussianRepMeasure μ σ x ≤
          3 * (n (m + 1) x : ℝ) * M ^ 2 / σ x ^ 2 :=
        integral_sq_trunc_singleTermDiscrepancy_le (hn_gt3 x) hσx hM
      have h2 : 3 * (n (m + 1) x : ℝ) * M ^ 2 / σ x ^ 2 ≤
          3 * (N : ℝ) * M ^ 2 / σ_min ^ 2 := by
        have hnR : (n (m + 1) x : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hn_le x)
        have hsq_le : σ_min ^ 2 ≤ σ x ^ 2 := pow_le_pow_left₀ hσ_min.le (hσ_lo x) 2
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnR (by norm_num))
            (sq_nonneg M))
          (sq_pos_of_pos hσ_min) hsq_le
      exact h1.trans h2
  have hsum_le : ∑ _i : Fin (m + 1), Var[f; designRepLaw π μ σ] ≤
      ∑ _i : Fin (m + 1), (3 * (N : ℝ) * M ^ 2 / σ_min ^ 2) :=
    Finset.sum_le_sum fun _ _ ↦ hsingle
  simpa using hsum_le

/-- Chebyshev concentration for `truncDesignDiscrepancy k n ... μ M / k` above
`𝔼[d^1(μ)] / k + δ` (`V2.tex` lines 285–289). -/
theorem measureReal_truncDesignDiscrepancy_lt_le {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] {k N : ℕ} (hk : 0 < k) {n : ℕ → X → ℕ}
    (hn_meas : Measurable (n k)) (hn_gt3 : ∀ x, 3 < n k x) (hn_le : ∀ x, n k x ≤ N)
    {μ σ : X → ℝ} (hμ : Measurable μ) (hσ : Measurable σ) {σ_min σ_max : ℝ}
    (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x) (hσ_hi : ∀ x, σ x ≤ σ_max)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hgap : 2 + 2 * δ ≤ 2 * M / σ_max - 1) :
    (randomDesignRepLaw k π μ σ).real
      {ω | truncDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ M / (k : ℝ) <
        (∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ
          ∂randomDesignRepLaw k π μ σ) / (k : ℝ) + δ} ≤
      (3 * (N : ℝ) * M ^ 2 / σ_min ^ 2) / ((k : ℝ) * δ ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hkR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 hk
  set P := randomDesignRepLaw (m + 1) π μ σ
  set f : X × (ℕ → ℝ) → ℝ := fun p ↦ truncSingleTerm (n (m + 1) p.1) (μ p.1) M p.2
  set W : (Fin (m + 1) → X × (ℕ → ℝ)) → ℝ := fun ω ↦ ∑ i : Fin (m + 1), f (ω i)
  have hf_meas : Measurable f := measurable_truncSingleTerm_pair hn_meas hμ M
  have hf_sq : Integrable (fun p ↦ f p ^ 2) (designRepLaw π μ σ) :=
    integrable_sq_truncSingleTerm_designRepLaw (m + 1) N π hn_meas hn_gt3 hn_le hμ hσ hσ_min
      hσ_lo hM
  have hf_mem : MemLp f 2 (designRepLaw π μ σ) :=
    (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).2 hf_sq
  have hf_int : Integrable f (designRepLaw π μ σ) := hf_mem.integrable one_le_two
  have hcoord := (iIndepFun_randomDesignRepLaw (m + 1) π μ σ).2
  have hW_mem : MemLp W 2 P := by
    change MemLp (fun ω : Fin (m + 1) → X × (ℕ → ℝ) ↦ ∑ i ∈ Finset.univ, f (ω i)) 2 P
    induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact memLp_const 0
    | insert a s ha ih =>
        have hstep : (fun ω : Fin (m + 1) → X × (ℕ → ℝ) ↦ ∑ i ∈ insert a s, f (ω i)) =
            fun ω ↦ f (ω a) + ∑ i ∈ s, f (ω i) :=
          funext fun ω ↦ Finset.sum_insert ha
        have ha_mem : MemLp (fun ω : Fin (m + 1) → X × (ℕ → ℝ) ↦ f (ω a)) 2 P :=
          (memLp_two_iff_integrable_sq
            (hf_meas.comp (measurable_pi_apply a)).aestronglyMeasurable).2
            ((hcoord a).integrable_fun_comp hf_sq)
        rw [hstep]
        exact ha_mem.add ih
  have hEW_eq : ∫ ω, W ω ∂P = ((m + 1 : ℕ) : ℝ) * ∫ p, f p ∂designRepLaw π μ σ := by
    have hsum_int : ∀ s : Finset (Fin (m + 1)),
        Integrable (fun ω : Fin (m + 1) → X × (ℕ → ℝ) ↦ ∑ i ∈ s, f (ω i)) P ∧
          ∫ ω, (∑ i ∈ s, f (ω i)) ∂P = ∑ i ∈ s, ∫ ω, f (ω i) ∂P := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty]
          exact ⟨integrable_zero _ _ P, integral_zero _ _⟩
      | insert a s ha ih =>
          have hstep : (fun ω : Fin (m + 1) → X × (ℕ → ℝ) ↦ ∑ i ∈ insert a s, f (ω i)) =
              fun ω ↦ f (ω a) + ∑ i ∈ s, f (ω i) :=
            funext fun ω ↦ Finset.sum_insert ha
          have ha_int := (hcoord a).integrable_fun_comp hf_int
          refine ⟨by rw [hstep]; exact ha_int.add ih.1, ?_⟩
          rw [hstep, integral_add ha_int ih.1, ih.2, Finset.sum_insert ha]
    rw [(hsum_int Finset.univ).2]
    have hterm : ∀ i : Fin (m + 1), ∫ ω, f (ω i) ∂P = ∫ p, f p ∂designRepLaw π μ σ := fun i ↦ by
      rw [← Function.comp_def (f := f), (hcoord i).integral_comp hf_int.aestronglyMeasurable]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hEf_ge : 2 * M / σ_max - 1 ≤ ∫ p, f p ∂designRepLaw π μ σ := by
    rw [integral_designRepLaw hμ hσ hf_int]
    have hconst : ∫ _x : X, (2 * M / σ_max - 1) ∂π = 2 * M / σ_max - 1 := by
      rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    rw [← hconst]
    have hint_x := ((integrable_designRepLaw_iff hμ hσ hf_int.aestronglyMeasurable).1 hf_int).2
    refine integral_mono (integrable_const _) ?_ fun x ↦
      integral_trunc_singleTermDiscrepancy_ge (hn_gt3 x) (lt_of_lt_of_le hσ_min (hσ_lo x))
        (hσ_hi x) hM
    refine hint_x.congr (.of_forall fun x ↦ ?_)
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_of_nonneg (truncSingleTerm_nonneg _ _ _ _)])
  have hEd_le :
      (∫ ω', designDiscrepancy (m + 1) n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ ∂P) /
        ((m + 1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hkR]
    exact integral_designDiscrepancy_true_randomDesign_le (m + 1) π hn_meas hn_gt3 hμ hσ
      fun x ↦ lt_of_lt_of_le hσ_min (hσ_lo x)
  have hVarW : Var[W; P] ≤ ((m + 1 : ℕ) : ℝ) * (3 * (N : ℝ) * M ^ 2 / σ_min ^ 2) :=
    variance_truncDesignDiscrepancy_le π hn_meas hn_gt3 hn_le hμ hσ hσ_min hσ_lo hM
  have hcheb := meas_ge_le_variance_div_sq hW_mem (c := ((m + 1 : ℕ) : ℝ) * δ) (by positivity)
  have hsub :
      {ω | truncDesignDiscrepancy (m + 1) n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ M /
          ((m + 1 : ℕ) : ℝ) <
        (∫ ω', designDiscrepancy (m + 1) n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ ∂P) /
          ((m + 1 : ℕ) : ℝ) + δ} ⊆
      {ω | ((m + 1 : ℕ) : ℝ) * δ ≤ |W ω - P[W]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hW_lt : W ω <
        (∫ ω', designDiscrepancy (m + 1) n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ ∂P) +
          ((m + 1 : ℕ) : ℝ) * δ := by
      rw [div_lt_iff₀ hkR] at hω
      have h1 : W ω < ((∫ ω', designDiscrepancy (m + 1) n (fun i ↦ (ω' i).1)
          (fun i ↦ (ω' i).2) μ ∂P) / ((m + 1 : ℕ) : ℝ) + δ) * ((m + 1 : ℕ) : ℝ) := hω
      have h2 : ((∫ ω', designDiscrepancy (m + 1) n (fun i ↦ (ω' i).1)
          (fun i ↦ (ω' i).2) μ ∂P) / ((m + 1 : ℕ) : ℝ) + δ) * ((m + 1 : ℕ) : ℝ) =
          (∫ ω', designDiscrepancy (m + 1) n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ ∂P) +
            ((m + 1 : ℕ) : ℝ) * δ := by field_simp [hkR.ne']
      linarith
    have hEW_ge :
        (∫ ω', designDiscrepancy (m + 1) n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ ∂P) +
          2 * (((m + 1 : ℕ) : ℝ) * δ) ≤ P[W] := by
      have h2 : ∫ ω', designDiscrepancy (m + 1) n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ ∂P ≤
          2 * ((m + 1 : ℕ) : ℝ) := (div_le_iff₀ hkR).mp hEd_le
      have h3 : ((m + 1 : ℕ) : ℝ) * (2 + 2 * δ) ≤ ((m + 1 : ℕ) : ℝ) * (2 * M / σ_max - 1) :=
        mul_le_mul_of_nonneg_left hgap hkR.le
      have h4 : ((m + 1 : ℕ) : ℝ) * (2 * M / σ_max - 1) ≤
          ((m + 1 : ℕ) : ℝ) * ∫ p, f p ∂designRepLaw π μ σ :=
        mul_le_mul_of_nonneg_left hEf_ge hkR.le
      linarith
    exact le_trans (by linarith) (neg_le_abs (W ω - P[W]))
  have hreal : P.real
      {ω | truncDesignDiscrepancy (m + 1) n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ M /
          ((m + 1 : ℕ) : ℝ) <
        (∫ ω', designDiscrepancy (m + 1) n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ ∂P) /
          ((m + 1 : ℕ) : ℝ) + δ} ≤
      (ENNReal.ofReal (Var[W; P] / (((m + 1 : ℕ) : ℝ) * δ) ^ 2)).toReal := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hcheb)
  have hreal' : (ENNReal.ofReal (Var[W; P] / (((m + 1 : ℕ) : ℝ) * δ) ^ 2)).toReal =
      Var[W; P] / (((m + 1 : ℕ) : ℝ) * δ) ^ 2 :=
    ENNReal.toReal_ofReal (div_nonneg (variance_nonneg W P) (sq_nonneg _))
  have hvar_div : Var[W; P] / (((m + 1 : ℕ) : ℝ) * δ) ^ 2 ≤
      (((m + 1 : ℕ) : ℝ) * (3 * (N : ℝ) * M ^ 2 / σ_min ^ 2)) /
        (((m + 1 : ℕ) : ℝ) * δ) ^ 2 :=
    div_le_div_of_nonneg_right hVarW (sq_nonneg _)
  have hvar_eq :
      (((m + 1 : ℕ) : ℝ) * (3 * (N : ℝ) * M ^ 2 / σ_min ^ 2)) /
        (((m + 1 : ℕ) : ℝ) * δ) ^ 2 =
      (3 * (N : ℝ) * M ^ 2 / σ_min ^ 2) / (((m + 1 : ℕ) : ℝ) * δ ^ 2) := by
    rw [mul_pow, sq ((m + 1 : ℕ) : ℝ), mul_assoc ((m + 1 : ℕ) : ℝ),
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk.ne')]
  exact ((hreal.trans_eq hreal').trans hvar_div).trans_eq hvar_eq

end TruncatedDiscrepancy

/-! ### Lemma 3: Infimum Discrepancy Gap Over $\overline{M}_\lambda$ for Bounded $n(k, \bm{x})$ -/

section Lemma3AndConsistency

/-- **Lemma 3 (`\label{lemma: unboundedFiniteN}`, `V2.tex` lines 269–308)**: when `n k x ≤ N`
uniformly and $\inf_{\phi \in \overline{M}_\lambda} \int |\phi - \mu| \, d\pi \ge \eta_0 > 0$,
there exists `ε > 0` such that
`ℙ(inf_{φ ∈ lipschitzClass L} d^1(φ) / k - 𝔼[d^1(μ) / k] < ε) → 0` as `k → ∞`. -/
theorem unbounded_lipschitz_finiteN_gap_tendsto_zero {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hn_gt3 : ∀ k x, 3 < n k x) {N : ℕ} (hn_le : ∀ k x, n k x ≤ N)
    {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x) (hσ_hi : ∀ x, σ x ≤ σ_max)
    {L η₀ : ℝ} (hL : 0 ≤ L) (hη₀ : 0 < η₀)
    (hsep : ∀ φ ∈ lipschitzClass L, η₀ ≤ ∫ x, |φ x - μ x| ∂π) :
    ∃ ε > 0, Tendsto (fun k ↦ (randomDesignRepLaw k π μ σ).real
      {ω | infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) (lipschitzClass L) /
          (k : ℝ) -
        (∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ
          ∂randomDesignRepLaw k π μ σ) / (k : ℝ) < ε})
      atTop (𝓝 0) := by
  obtain ⟨x₀, _⟩ :=
    MeasureTheory.nonempty_of_measure_ne_zero (by simp : (π : Measure X) Set.univ ≠ 0)
  have hσ_max_pos : 0 < σ_max := lt_of_lt_of_le (lt_of_lt_of_le hσ_min (hσ_lo x₀)) (hσ_hi x₀)
  obtain ⟨c, hc_pos, hc⟩ := exists_dist_lt_of_compactSpace (X := X)
  obtain ⟨M_μ, hM_μ⟩ := (isCompact_range (continuous_abs.comp hμ_cont)).bddAbove
  set Δ : ℝ := max M_μ 1
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le zero_lt_one (le_max_right M_μ 1)
  have hμ_bdd : ∀ x : X, |μ x| ≤ Δ := fun x ↦
    (hM_μ (Set.mem_range_self x)).trans (le_max_left M_μ 1)
  set δ : ℝ := 1
  set γ : ℝ := (3 + 2 * δ) * σ_max / (2 * Δ) + 1
  have hγ_pos : 0 < γ := by positivity
  have hgap_cond : 2 + 2 * δ ≤ 2 * (γ * Δ) / σ_max - 1 := by
    have h1 : 2 * (γ * Δ) / σ_max = (3 + 2 * δ) + 2 * Δ / σ_max := by
      dsimp [γ]
      field_simp [hΔ_pos.ne', hσ_max_pos.ne']
    have h2 : 0 ≤ 2 * Δ / σ_max := by positivity
    linarith
  set u : ℝ := (1 + γ) * Δ + L * c
  have hu_nonneg : 0 ≤ u := by positivity
  have hsep_bdd : ∀ φ ∈ boundedLipschitzClass L u, η₀ ≤ ∫ x, |φ x - μ x| ∂π := fun φ hφ ↦
    hsep φ (boundedLipschitzClass_subset_lipschitzClass L u hφ)
  obtain ⟨δ', hδ'_pos, hgap_bdd⟩ := expectation_gap_boundedLipschitzClass hn_lip hn_gt3 hμ_cont
    hσ_cont hσ_min hσ_lo hσ_hi hL hu_nonneg hη₀ hsep_bdd
  refine ⟨min δ (δ' / 2), lt_min zero_lt_one (half_pos hδ'_pos), ?_⟩
  set ε : ℝ := min δ (δ' / 2)
  let E₁ : ∀ k : ℕ, Set (Fin k → X × (ℕ → ℝ)) := fun k ↦
    {ω | ∃ φ ∈ boundedLipschitzClass L u,
      δ' / 2 < |designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ -
        ∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) φ
          ∂randomDesignRepLaw k π μ σ| / (k : ℝ)}
  let E₂ : ∀ k : ℕ, Set (Fin k → X × (ℕ → ℝ)) := fun k ↦
    {ω | truncDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ (γ * Δ) / (k : ℝ) <
      (∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ
        ∂randomDesignRepLaw k π μ σ) / (k : ℝ) + δ}
  have hlim₁ : Tendsto (fun k ↦ (randomDesignRepLaw k π μ σ).real (E₁ k)) atTop (𝓝 0) :=
    uniform_lln_boundedLipschitzClass hn_lip hn_gt3 hn_le hμ_cont hσ_cont hσ_min hσ_lo hL
      hu_nonneg (half_pos hδ'_pos)
  have hlim₂ : Tendsto (fun k ↦ (randomDesignRepLaw k π μ σ).real (E₂ k)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ ↦
        (3 * (N : ℝ) * (γ * Δ) ^ 2 / σ_min ^ 2) / ((k : ℝ) * δ ^ 2)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k : ℕ ↦ (k : ℝ) * δ ^ 2) atTop atTop :=
        Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < δ ^ 2) tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact .of_forall fun _ ↦ measureReal_nonneg
    · filter_upwards [eventually_gt_atTop 0] with k hk
      exact measureReal_truncDesignDiscrepancy_lt_le π hk
        (measurable_replicationSchedule hn_lip k) (hn_gt3 k) (hn_le k)
        hμ_cont.measurable hσ_cont.measurable hσ_min hσ_lo hσ_hi (by positivity) zero_lt_one
        hgap_cond
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hlim₁.add hlim₂) (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hsub :
      {ω | infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) (lipschitzClass L) /
          (k : ℝ) -
        (∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ
          ∂randomDesignRepLaw k π μ σ) / (k : ℝ) < ε} ⊆
      E₁ k ∪ E₂ k := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hnot₁, hnot₂⟩
    simp only [E₁, E₂, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot₁ hnot₂ hω
    have hbdd_ne : (boundedLipschitzClass (X := X) L u).Nonempty :=
      boundedLipschitzClass_nonempty_iff.mpr ⟨hL, hu_nonneg⟩
    have hge_bdd :
        (∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ
          ∂randomDesignRepLaw k π μ σ) / (k : ℝ) + ε ≤
        infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2)
          (boundedLipschitzClass L u) / (k : ℝ) := by
      rw [le_div_iff₀ hkR, infDesignDiscrepancy_def]
      refine le_csInf (hbdd_ne.image _) ?_
      rintro _ ⟨φ, hφ, rfl⟩
      dsimp only
      rw [← le_div_iff₀ hkR]
      have hdev_div :
          -(δ' / 2) ≤
            designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ / (k : ℝ) -
              (∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) φ
                ∂randomDesignRepLaw k π μ σ) / (k : ℝ) := by
        have h1 := (abs_le.mp ((div_le_iff₀ hkR).mp (hnot₁ φ hφ))).1
        rw [← sub_div, le_div_iff₀ hkR]
        linarith
      have hgap := hgap_bdd k hk φ hφ
      have hε_le : ε ≤ δ' / 2 := min_le_right _ _
      linarith
    have hge_all :
        (∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ
          ∂randomDesignRepLaw k π μ σ) / (k : ℝ) + ε ≤
        infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2)
          (lipschitzClass L) / (k : ℝ) := by
      rw [← boundedLipschitzClass_union_unboundedLipschitzComplement L u]
      rcases (unboundedLipschitzComplement (X := X) L u).eq_empty_or_nonempty with hemp | hne_q
      · rwa [hemp, Set.union_empty]
      · rw [infDesignDiscrepancy_union k n _ _ hbdd_ne hne_q, le_div_iff₀ hkR, le_min_iff]
        refine ⟨(le_div_iff₀ hkR).mp hge_bdd, ?_⟩
        rw [← le_div_iff₀ hkR]
        have htrunc_le :
            truncDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ (γ * Δ) / (k : ℝ) ≤
              infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2)
                (unboundedLipschitzComplement L u) / (k : ℝ) :=
          div_le_div_of_nonneg_right
            (truncDesignDiscrepancy_le_infDesignDiscrepancy k n _ _ μ hne_q
              fun φ hφ ↦ mul_le_abs_sub_of_mem_unboundedLipschitzComplement hγ_pos.le hc hμ_bdd hφ)
            hkR.le
        have hε_le : ε ≤ δ := min_le_left _ _
        linarith
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma measurable_designDiscrepancy_pi {X : Type*} [MeasurableSpace X] {k : ℕ}
    {n : ℕ → X → ℕ} (hn : Measurable (n k)) {μ : X → ℝ} (hμ : Measurable μ) :
    Measurable fun ω : Fin k → X × (ℕ → ℝ) ↦
      designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ := by
  simp_rw [designDiscrepancy_apply]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have htriple : Measurable fun q : ℕ × (ℝ × (ℕ → ℝ)) ↦
      singleTermDiscrepancy q.1 q.2.1 q.2.2 := by
    refine measurable_prod_nat_trunc fun j ↦ ?_
    simp_rw [singleTermDiscrepancy_apply]
    exact (measurable_const.mul (continuous_abs.measurable.comp
      (((measurable_repSampleMean (m := j)).comp measurable_snd).sub measurable_fst))).div
      ((measurable_repSampleStd (m := j)).comp measurable_snd)
  have hcoord : Measurable fun ω : Fin k → X × (ℕ → ℝ) ↦ ω i := measurable_pi_apply i
  exact htriple.comp
    ((hn.comp (measurable_fst.comp hcoord)).prodMk
      ((hμ.comp (measurable_fst.comp hcoord)).prodMk (measurable_snd.comp hcoord)))

private lemma measurable_infDesignDiscrepancy_lipschitzClass_pi {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {k : ℕ} {n : ℕ → X → ℕ}
    (hn : Measurable (n k)) (L : ℝ) :
    Measurable fun ω : Fin k → X × (ℕ → ℝ) ↦
      infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) (lipschitzClass L) := by
  obtain ⟨D, hD_cnt, hD_sub, hD_dense⟩ := exists_countable_dense_lipschitzClass (X := X) L
  have : Countable D := hD_cnt.to_subtype
  have heq : (fun ω : Fin k → X × (ℕ → ℝ) ↦
      infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) (lipschitzClass L)) =
      fun ω ↦ ⨅ g : D, designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) g.1 := by
    funext ω
    rcases D.eq_empty_or_nonempty with rfl | hD_ne
    · have hS_empty : lipschitzClass (X := X) L = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun φ hφ ↦ by
          obtain ⟨g, hg, _⟩ := hD_dense φ hφ 1 zero_lt_one
          exact Set.notMem_empty g hg
      have : IsEmpty (∅ : Set (X → ℝ)) := Set.isEmpty_coe_sort.mpr rfl
      rw [infDesignDiscrepancy_def, hS_empty, Set.image_empty, Real.sInf_empty,
        Real.iInf_of_isEmpty]
    · have : Nonempty D := hD_ne.to_subtype
      have hbdd_D : BddBelow (Set.range fun g : D ↦
          designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) g.1) :=
        ⟨0, Set.forall_mem_range.mpr fun g ↦ designDiscrepancy_nonneg _ _ _ _ _⟩
      refine le_antisymm ?_ ?_
      · refine le_ciInf fun g ↦ infDesignDiscrepancy_le_of_mem k n _ _ (hD_sub g.2)
      · rw [infDesignDiscrepancy_def]
        refine le_csInf ((hD_ne.mono hD_sub).image _) ?_
        rintro _ ⟨φ, hφ, rfl⟩
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        set C : ℝ := ∑ i : Fin k, √(n k (ω i).1 : ℝ) / repSampleStd (n k (ω i).1) (ω i).2
        have hC_nonneg : 0 ≤ C :=
          Finset.sum_nonneg fun i _ ↦ div_nonneg (Real.sqrt_nonneg _) (repSampleStd_nonneg _ _)
        obtain ⟨g, hgD, hg_close⟩ :=
          hD_dense φ hφ (ε / (C + 1)) (div_pos hε (by linarith))
        have hdiff := abs_designDiscrepancy_sub_le k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2)
          (φ₁ := g) (φ₂ := φ) hg_close
        have hmul : (ε / (C + 1)) * C ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < C + 1)]
          nlinarith
        have hstep : designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) g ≤
            designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ + ε := by
          linarith [(abs_le.mp hdiff).2]
        exact (ciInf_le hbdd_D ⟨g, hgD⟩).trans hstep
  rw [heq]
  exact Measurable.iInf fun g ↦
    measurable_designDiscrepancy_pi hn (continuous_of_mem_lipschitzClass (hD_sub g.2)).measurable

private lemma measureReal_compl_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) :
    P.real (sᶜ) = 1 - P.real s := by
  have hsum := prob_add_prob_compl (μ := P) hs
  have hreal : P.real s + P.real (sᶜ) = 1 := by
    rw [measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top P s) (measure_ne_top P (sᶜ)), hsum, ENNReal.toReal_one]
  linarith

private lemma memLp_sum_pi_of_memLp {ι : Type*} [Fintype ι] {α : Type*}
    [MeasurableSpace α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀] {g : α → ℝ}
    (hg_meas : Measurable g) (hg_mem : MemLp g 2 μ₀) :
    MemLp (fun ω : ι → α ↦ ∑ i : ι, g (ω i)) 2 (Measure.pi fun _ : ι ↦ μ₀) := by
  classical
  have hg_sq : Integrable (fun a : α ↦ g a ^ 2) μ₀ :=
    (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).1 hg_mem
  have hcoord : ∀ i : ι, MemLp (fun ω : ι → α ↦ g (ω i)) 2 (Measure.pi fun _ : ι ↦ μ₀) := by
    intro i
    have hlaw : HasLaw (fun ω : ι → α ↦ ω i) μ₀ (Measure.pi fun _ : ι ↦ μ₀) := by
      refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
      rw [Measure.pi_map_eval]
      simp
    refine (memLp_two_iff_integrable_sq
      (hg_meas.comp (measurable_pi_apply i)).aestronglyMeasurable).2 ?_
    exact hlaw.integrable_fun_comp hg_sq
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact memLp_const 0
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hcoord a).add ih

private lemma prob_inter_ge_of_probs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A B E : Set Ω} (hA_meas : MeasurableSet A)
    (hB_meas : MeasurableSet B) (hAB : A ∩ B ⊆ E) {α η : ℝ} (hA : 1 - η ≤ P.real A)
    (hB : 1 - α ≤ P.real B) :
    1 - α - η ≤ P.real E := by
  have h1 : 1 - P.real E ≤ P.real (Aᶜ) + P.real (Bᶜ) := by
    calc
      1 - P.real E ≤ 1 - P.real (A ∩ B) := by linarith [measureReal_mono (μ := P) hAB]
      _ = P.real ((A ∩ B)ᶜ) := (measureReal_compl_eq_one_sub P (hA_meas.inter hB_meas)).symm
      _ = P.real (Aᶜ ∪ Bᶜ) := by rw [Set.compl_inter]
      _ ≤ P.real (Aᶜ) + P.real (Bᶜ) := measureReal_union_le _ _
  have hAc : P.real (Aᶜ) ≤ η := by rw [measureReal_compl_eq_one_sub P hA_meas]; linarith
  have hBc : P.real (Bᶜ) ≤ α := by rw [measureReal_compl_eq_one_sub P hB_meas]; linarith
  linarith

private lemma cutoff_div_le_of_sum_pi {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] {g : α → ℝ} (hg_meas : Measurable g)
    (hg_mem : MemLp g 2 μ₀) {k : ℕ} (hk : 0 < k) (hcard : Fintype.card ι = k)
    (hvar : Var[fun ω : ι → α ↦ ∑ i : ι, g (ω i); Measure.pi fun _ : ι ↦ μ₀] ≤ 3 * (k : ℝ))
    {α_lvl η : ℝ} (hα0 : 0 < α_lvl) (hα1 : α_lvl < 1) (hη : 0 < η)
    (hk_large : 3 < (k : ℝ) * α_lvl * η ^ 2) :
    discrepancyCutoff ((Measure.pi fun _ : ι ↦ μ₀).map
      (fun ω : ι → α ↦ ∑ i : ι, g (ω i))) α_lvl / (k : ℝ) ≤
      (∫ ω' : ι → α, ∑ i : ι, g (ω' i) ∂Measure.pi fun _ : ι ↦ μ₀) / (k : ℝ) + η := by
  have _ := hcard
  have hsum_meas : Measurable fun ω : ι → α ↦ ∑ i : ι, g (ω i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hg_meas.comp (measurable_pi_apply i)
  exact discrepancyCutoff_div_le (Measure.pi fun _ : ι ↦ μ₀) hsum_meas
    (memLp_sum_pi_of_memLp μ₀ hg_meas hg_mem) hk hvar hα0 hα1 hη hk_large

private lemma randomDesignCutoff_true_div_le {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (π : Measure X) [IsProbabilityMeasure π]
    {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hn_gt3 : ∀ k x, 3 < n k x) {N : ℕ} (hn_le : ∀ k x, n k x ≤ N)
    {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    {σ_min : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x)
    {k : ℕ} (hk : 0 < k) {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    (hk_large : 3 < (k : ℝ) * α * η ^ 2) :
    randomDesignCutoff k π n μ σ α / (k : ℝ) ≤
      (∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ
        ∂randomDesignRepLaw k π μ σ) / (k : ℝ) + η := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hsingle_meas : Measurable fun p : X × (ℕ → ℝ) ↦
      singleTermDiscrepancy (n (m + 1) p.1) (μ p.1) p.2 := by
    have htriple : Measurable fun q : ℕ × (ℝ × (ℕ → ℝ)) ↦
        singleTermDiscrepancy q.1 q.2.1 q.2.2 := by
      refine measurable_prod_nat_trunc fun j ↦ ?_
      simp_rw [singleTermDiscrepancy_apply]
      exact (measurable_const.mul (continuous_abs.measurable.comp
        (((measurable_repSampleMean (m := j)).comp measurable_snd).sub measurable_fst))).div
        ((measurable_repSampleStd (m := j)).comp measurable_snd)
    exact htriple.comp
      (((measurable_replicationSchedule hn_lip (m + 1)).comp measurable_fst).prodMk
        ((hμ_cont.measurable.comp measurable_fst).prodMk measurable_snd))
  have hsq1 : Integrable (fun p : X × (ℕ → ℝ) ↦
      singleTermDiscrepancy (n (m + 1) p.1) (μ p.1) p.2 ^ 2) (designRepLaw π μ σ) := by
    obtain ⟨M_μ, hM_μ⟩ := (isCompact_range (continuous_abs.comp hμ_cont)).bddAbove
    exact integrable_sq_singleTermDiscrepancy_designRepLaw_of_bound
      (measurable_replicationSchedule hn_lip (m + 1)) (hn_gt3 (m + 1)) (hn_le (m + 1))
      hμ_cont hσ_cont hσ_min hσ_lo hμ_cont fun x ↦
        (hM_μ (Set.mem_range_self x)).trans (le_max_left M_μ 0)
  have hT_var := variance_designDiscrepancy_true_randomDesign_le (m + 1) π
    (measurable_replicationSchedule hn_lip (m + 1)) (hn_gt3 (m + 1)) hμ_cont.measurable
    hσ_cont.measurable fun x ↦ lt_of_lt_of_le hσ_min (hσ_lo x)
  simp_rw [designDiscrepancy_apply] at hT_var ⊢
  rw [randomDesignCutoff_def]
  rw [randomDesignRepLaw_def] at hT_var ⊢
  simp_rw [designDiscrepancy_apply]
  exact cutoff_div_le_of_sum_pi (designRepLaw π μ σ) hsingle_meas
    ((memLp_two_iff_integrable_sq hsingle_meas.aestronglyMeasurable).2 hsq1) hk
    (Fintype.card_fin (m + 1)) hT_var hα0 hα1 hη hk_large

private lemma tendsto_prob_infDesignDiscrepancy_le_cutoff {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π]
    [Measure.IsOpenPosMeasure π] {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hn_gt3 : ∀ k x, 3 < n k x) {N : ℕ} (hn_le : ∀ k x, n k x ≤ N)
    {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x) (hσ_hi : ∀ x, σ x ≤ σ_max)
    {L α : ℝ} (hL : 0 ≤ L) (hμ_not : μ ∉ lipschitzClass L) (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun k ↦ (randomDesignRepLaw k π μ σ).real
      {ω | infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) (lipschitzClass L) ≤
        randomDesignCutoff k π n μ σ α}) atTop (𝓝 0) := by
  obtain ⟨η₀, hη₀_pos, hsep⟩ :=
    exists_pos_inf_integral_abs_sub_of_notMem_lipschitzClass (π := π) hμ_cont hμ_not
  obtain ⟨ε, hε_pos, hgap_lim⟩ := unbounded_lipschitz_finiteN_gap_tendsto_zero hn_lip hn_gt3 hn_le
    hμ_cont hσ_cont hσ_min hσ_lo hσ_hi hL hη₀_pos hsep
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap_lim
    (.of_forall fun _ ↦ measureReal_nonneg) ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (3 / (α * (ε / 2) ^ 2))
  filter_upwards [eventually_gt_atTop K] with k hk
  have hk_pos : 0 < k := Nat.zero_lt_of_lt hk
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk_pos
  have hK_lt : 3 / (α * (ε / 2) ^ 2) < (k : ℝ) := hK.trans (Nat.cast_lt.mpr hk)
  have hk_large : 3 < (k : ℝ) * α * (ε / 2) ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hK_lt
    linarith
  have hcut := randomDesignCutoff_true_div_le π hn_lip hn_gt3 hn_le hμ_cont hσ_cont hσ_min
    hσ_lo hk_pos hα0 hα1 (half_pos hε_pos) hk_large
  refine measureReal_mono fun ω (hω : infDesignDiscrepancy k n (fun i ↦ (ω i).1)
      (fun i ↦ (ω i).2) (lipschitzClass L) ≤ randomDesignCutoff k π n μ σ α) ↦ ?_
  have hdiv : infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) (lipschitzClass L) /
      (k : ℝ) ≤ randomDesignCutoff k π n μ σ α / (k : ℝ) :=
    div_le_div_of_nonneg_right hω hkR.le
  have hhalf : (∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ
        ∂randomDesignRepLaw k π μ σ) / (k : ℝ) + ε / 2 <
      (∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) μ
        ∂randomDesignRepLaw k π μ σ) / (k : ℝ) + ε :=
    add_lt_add_right (half_lt_self hε_pos) _
  exact sub_lt_iff_lt_add'.mpr ((hdiv.trans hcut).trans_lt hhalf)

/-- **Power-1 Asymptotic Consistency (`V2.tex` line 121)**: when `π` has full support, `n k x ≤ N`
uniformly, and `μ ∉ lipschitzClass L` (`0 ≤ L`), the probability of rejecting the null hypothesis
$\mu \in \overline{M}_\lambda$ at level `α ∈ (0, 1)` converges to `1` as `k → ∞`:
`lim_{k → ∞} ℙ(randomDesignCutoff k π n μ σ α < infDesignDiscrepancy ... (lipschitzClass L)) = 1`.
-/
theorem tendsto_prob_infDesignDiscrepancy_gt_cutoff {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π]
    [Measure.IsOpenPosMeasure π] {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hn_gt3 : ∀ k x, 3 < n k x) {N : ℕ} (hn_le : ∀ k x, n k x ≤ N)
    {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x) (hσ_hi : ∀ x, σ x ≤ σ_max)
    {L α : ℝ} (hL : 0 ≤ L) (hμ_not : μ ∉ lipschitzClass L) (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun k ↦ (randomDesignRepLaw k π μ σ).real
      {ω | randomDesignCutoff k π n μ σ α <
        infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) (lipschitzClass L)})
      atTop (𝓝 1) := by
  have hle_lim := tendsto_prob_infDesignDiscrepancy_le_cutoff (π := π) hn_lip hn_gt3 hn_le
    hμ_cont hσ_cont hσ_min hσ_lo hσ_hi hL hμ_not hα0 hα1
  have hcompl : ∀ k, (randomDesignRepLaw k π μ σ).real
      {ω | randomDesignCutoff k π n μ σ α <
        infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) (lipschitzClass L)} =
      1 - (randomDesignRepLaw k π μ σ).real
        {ω | infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) (lipschitzClass L) ≤
          randomDesignCutoff k π n μ σ α} := by
    intro k
    have hmset : MeasurableSet {ω : Fin k → X × (ℕ → ℝ) |
        infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) (lipschitzClass L) ≤
          randomDesignCutoff k π n μ σ α} :=
      measurableSet_le
        (measurable_infDesignDiscrepancy_lipschitzClass_pi
          (measurable_replicationSchedule hn_lip k) L)
        measurable_const
    have hset : {ω : Fin k → X × (ℕ → ℝ) |
        randomDesignCutoff k π n μ σ α <
          infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) (lipschitzClass L)} =
        {ω : Fin k → X × (ℕ → ℝ) |
          infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) (lipschitzClass L) ≤
            randomDesignCutoff k π n μ σ α}ᶜ := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [hset, measureReal_compl_eq_one_sub (randomDesignRepLaw k π μ σ) hmset]
  simp_rw [hcompl]
  have hsub1 : Tendsto (fun k ↦ (1 : ℝ) - (randomDesignRepLaw k π μ σ).real
      {ω | infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) (lipschitzClass L) ≤
        randomDesignCutoff k π n μ σ α}) atTop (𝓝 ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub hle_lim
  rw [sub_zero] at hsub1
  exact hsub1

/-- **Asymptotic Lower-Confidence-Bound Detection (`V2.tex` line 121)**: when
`μ ∈ lipschitzClass L_star` and `0 ≤ L` with `μ ∉ lipschitzClass L`, for every `η > 0`, eventually
as `k → ∞` the level-`α` lower confidence bound satisfies `L ≤ lipschitzLowerConfidenceBound ...`
with probability at least `1 - α - η`. -/
theorem eventually_sub_le_prob_le_lipschitzLowerConfidenceBound {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π]
    [Measure.IsOpenPosMeasure π] {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hn_gt3 : ∀ k x, 3 < n k x) {N : ℕ} (hn_le : ∀ k x, n k x ≤ N)
    {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x) (hσ_hi : ∀ x, σ x ≤ σ_max)
    {L L_star α η : ℝ} (hL : 0 ≤ L) (hμ_not : μ ∉ lipschitzClass L)
    (hμ_star : μ ∈ lipschitzClass L_star) (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    ∀ᶠ k in atTop, 1 - α - η ≤ (randomDesignRepLaw k π μ σ).real
      {ω | L ≤ lipschitzLowerConfidenceBound k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2)
        (randomDesignCutoff k π n μ σ α)} := by
  have hgt_lim : Tendsto (fun k ↦ (randomDesignRepLaw k π μ σ).real
      {ω | randomDesignCutoff k π n μ σ α <
        infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) (lipschitzClass L)})
      atTop (𝓝 1) :=
    tendsto_prob_infDesignDiscrepancy_gt_cutoff (π := π) hn_lip hn_gt3 hn_le hμ_cont
      hσ_cont hσ_min hσ_lo hσ_hi hL hμ_not hα0 hα1
  filter_upwards [(tendsto_order.mp hgt_lim).1 (1 - η) (by linarith)] with k hk
  have hT_meas := measurable_designDiscrepancy_pi (measurable_replicationSchedule hn_lip k)
    hμ_cont.measurable
  have hcov : 1 - α ≤ (randomDesignRepLaw k π μ σ).real
      {ω | designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ ≤
        randomDesignCutoff k π n μ σ α} := by
    have _ : IsProbabilityMeasure ((randomDesignRepLaw k π μ σ).map fun ω ↦
        designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ) :=
      ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    calc
      1 - α ≤ ((randomDesignRepLaw k π μ σ).map fun ω ↦
          designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ).real
            (Iic (randomDesignCutoff k π n μ σ α)) := by
          rw [randomDesignCutoff_def]
          exact le_measureReal_Iic_discrepancyCutoff _ hα0
      _ = (randomDesignRepLaw k π μ σ).real
            {ω | designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ ≤
              randomDesignCutoff k π n μ σ α} := by
          rw [measureReal_def, measureReal_def, Measure.map_apply hT_meas measurableSet_Iic]
          rfl
  exact prob_inter_ge_of_probs (randomDesignRepLaw k π μ σ)
    (measurableSet_lt (measurable_const : Measurable fun _ : Fin k → X × (ℕ → ℝ) ↦
        randomDesignCutoff k π n μ σ α)
      (measurable_infDesignDiscrepancy_lipschitzClass_pi
        (measurable_replicationSchedule hn_lip k) L))
    (measurableSet_le hT_meas measurable_const)
    (fun ω ⟨hA, hB⟩ ↦ le_lipschitzLowerConfidenceBound_of_lt k n _ _ hA hμ_star.1
      ((infDesignDiscrepancy_le_of_mem k n _ _ hμ_star).trans hB))
    hk.le hcov

end Lemma3AndConsistency

end Papers.arxiv_2608_03081
