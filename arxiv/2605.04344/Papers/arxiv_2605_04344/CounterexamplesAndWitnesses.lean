module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Jin Zhu, Xinwei Shen, Chengchun
   Shi, "Perturbation is All You Need for Extrapolating Language Models", arXiv:2605.04344 (v2),
   https://arxiv.org/abs/2605.04344. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04344.Defs
public import Papers.arxiv_2605_04344.CoreTheorems
public import Papers.arxiv_2605_04344.FeatureAndRKHS
public import Papers.arxiv_2605_04344.SynonymAndEngression
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Joint Non-Vacuity Witnesses, Counterexamples, and Disproofs

Non-degenerate joint witnesses across `CoreTheorems.lean`, `FeatureAndRKHS.lean`, and
`SynonymAndEngression.lean` (`witness_joint_core`, `witness_joint_feature_map`,
`witness_joint_rkhs`, `witness_joint_engression`, `witness_joint_synonym`,
`witness_joint_v2_core`, `witness_joint_v2_tokenReplace`,
`witness_prop_extrap_synonym_standing_hyps`), genuine-carrier counterexamples for
`arXiv:2605.04344v2` (`main_v3_arxiv.tex`:
`counterexample_thm4_i_factor`, `counterexample_thm6_assumpSPLiteral`,
`counterexample_prop2_proof_identity`, `counterexample_lipschitz_tv_factor`,
`counterexample_prop2_partial_ell`, `counterexample_thm7_unbounded_fubini`), and the
universal disproof `disproof_prop_extrap_synonym_assumpUI` refuting the final claim of
Proposition 2 (`prop: extrap_synonym`). All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_04344

open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

section PrivateHelpers

private noncomputable def mixDirac {α : Type*} [MeasurableSpace α] (p : ℝ) (a b : α) :
    Measure α := ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal (1 - p) • Measure.dirac b

private lemma isProb_mix {α : Type*} [MeasurableSpace α] (a b : α) {p : ℝ}
    (hp₀ : 0 ≤ p := by norm_num) (hp₁ : p ≤ 1 := by norm_num) :
    IsProbabilityMeasure (mixDirac p a b) := ⟨by
  simp only [mixDirac, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁)]; norm_num⟩

private lemma mixDirac_real {α : Type*} [MeasurableSpace α] {p : ℝ} (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (a b : α) {B : Set α} (hB : MeasurableSet B) : (mixDirac p a b).real B =
      p * B.indicator (fun _ ↦ 1) a + (1 - p) * B.indicator (fun _ ↦ 1) b := by
  rw [measureReal_def, mixDirac, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁),
    Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hB]
  by_cases ha : a ∈ B <;> by_cases hb : b ∈ B <;> simp [ha, hb]

private lemma mixDirac_real_singleton_left {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {a b : α}
    (hab : a ≠ b) : (mixDirac p a b).real {a} = p := by
  rw [mixDirac_real hp₀ hp₁ a b (measurableSet_singleton a),
    Set.indicator_of_mem rfl, Set.indicator_of_notMem hab.symm]; ring

private lemma integral_mixDirac {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ} (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (a b : α) (f : α → E) (hfa : Integrable f (Measure.dirac a))
    (hfb : Integrable f (Measure.dirac b)) :
    ∫ y, f y ∂mixDirac p a b = p • f a + (1 - p) • f b := by
  rw [mixDirac, integral_add_measure (hfa.smul_measure ENNReal.ofReal_ne_top)
      (hfb.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp₀,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁)]

private lemma integrable_bounded_real {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ y, |f y| ≤ C) :
    Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
  (Filter.Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hC y))

private lemma integrable_ite_le_zero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (v₀ v₁ : E) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun y : ℝ ↦ if y ≤ 0 then v₀ else v₁) μ :=
  Integrable.of_bound (Measurable.ite measurableSet_Iic measurable_const
    measurable_const).aestronglyMeasurable (max ‖v₀‖ ‖v₁‖) (Filter.Eventually.of_forall fun y ↦ by
      split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _])

private lemma perturbedKernel_mixDirac_real_zero {𝓧 Θ : Type*} [MeasurableSpace 𝓧]
    [MeasurableSingletonClass 𝓧] (P : Θ → Kernel 𝓧 (Fin 2)) (T : Kernel 𝓧 𝓧) (θ : Θ)
    [IsMarkovKernel (P θ)] {x a b : 𝓧} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hTx : T x = mixDirac p a b) :
    (perturbedKernel P T θ x).real {0} = p * (P θ a).real {0} + (1 - p) * (P θ b).real {0} := by
  rw [perturbedKernel_real_apply_set P T θ x (measurableSet_singleton 0), hTx]
  have hb (μ : Measure 𝓧) [IsFiniteMeasure μ] : Integrable (fun y : 𝓧 ↦ (P θ y).real {0}) μ :=
    integrable_bounded_real μ _ ((Kernel.measurable_coe (P θ)
      (measurableSet_singleton 0)).ennreal_toReal) 1
      fun _ ↦ (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
  rw [integral_mixDirac hp₀ hp₁ a b _ (hb _) (hb _)]; simp [smul_eq_mul]

private lemma fin2_real_one {μ : Measure (Fin 2)} [IsProbabilityMeasure μ] :
    μ.real {1} = 1 - μ.real {0} := by
  linarith [show μ.real {0} + μ.real {1} = 1 from by
    rw [← measureReal_union (Set.disjoint_singleton.mpr (by decide)) (measurableSet_singleton _),
      show ({(0 : Fin 2)} ∪ {1} : Set (Fin 2)) = Set.univ from by ext i; fin_cases i <;> simp,
      measureReal_def, measure_univ, ENNReal.toReal_one]]

private lemma tvMetric_fin2_eq {μ ν : Measure (Fin 2)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : tvMetric μ ν = |μ.real {0} - ν.real {0}| := by
  refine le_antisymm ?_ (abs_measureReal_sub_le_tvMetric μ ν (measurableSet_singleton 0))
  rw [tvMetric_eq_iSup_abs_measureReal_sub]; refine Real.iSup_le (fun B ↦ ?_) (abs_nonneg _)
  rw [ciSup_pos (MeasurableSet.of_discrete (s := B))]
  by_cases h0 : (0 : Fin 2) ∈ B <;> by_cases h1 : (1 : Fin 2) ∈ B
  · rw [show B = Set.univ from by ext i; fin_cases i <;> simp [h0, h1]]; simp [abs_nonneg]
  · rw [show B = {0} from by ext i; fin_cases i <;> simp [h0, h1]]
  · rw [show B = {1} from by ext i; fin_cases i <;> simp [h0, h1], fin2_real_one (μ := μ),
      fin2_real_one (μ := ν), sub_sub_sub_cancel_left, abs_sub_comm]
  · rw [show B = ∅ from by ext i; fin_cases i <;> simp [h0, h1]]; simp [abs_nonneg]

private noncomputable def iteKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Set α) (hs : MeasurableSet s) [DecidablePred (· ∈ s)] (μ₀ μ₁ : Measure β) : Kernel α β :=
  ⟨fun x ↦ if x ∈ s then μ₀ else μ₁, Measurable.ite hs measurable_const measurable_const⟩

private lemma isMarkov_ite {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {s : Set α} {hs : MeasurableSet s} [DecidablePred (· ∈ s)] {μ₀ μ₁ : Measure β}
    (h0 : IsProbabilityMeasure μ₀ := by infer_instance)
    (h1 : IsProbabilityMeasure μ₁ := by infer_instance) : IsMarkovKernel (iteKernel s hs μ₀ μ₁) :=
  ⟨fun x ↦ by dsimp [iteKernel]; split_ifs <;> assumption⟩

private lemma iteKernel_of_mem {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {s : Set α}
    {hs : MeasurableSet s} [DecidablePred (· ∈ s)] {μ₀ μ₁ : Measure β} {x : α} (hx : x ∈ s) :
    iteKernel s hs μ₀ μ₁ x = μ₀ := ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma iteKernel_of_notMem {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {s : Set α} {hs : MeasurableSet s} [DecidablePred (· ∈ s)] {μ₀ μ₁ : Measure β} {x : α}
    (hx : x ∉ s) : iteKernel s hs μ₀ μ₁ x = μ₁ := ite_eq_right_iff.mpr fun h ↦ absurd h hx

private noncomputable def leZeroFin2 (p₀ p₁ : ℝ) : Kernel ℝ (Fin 2) :=
  iteKernel (Set.Iic 0) measurableSet_Iic (mixDirac p₀ 0 1) (mixDirac p₁ 0 1)

private lemma isMarkov_leZero {p₀ p₁ : ℝ} (h0a : 0 ≤ p₀ := by norm_num)
    (h0b : p₀ ≤ 1 := by norm_num) (h1a : 0 ≤ p₁ := by norm_num) (h1b : p₁ ≤ 1 := by norm_num) :
    IsMarkovKernel (leZeroFin2 p₀ p₁) :=
      isMarkov_ite (isProb_mix _ _ h0a h0b) (isProb_mix _ _ h1a h1b)

private lemma leZero_real {p₀ p₁ : ℝ} (x : ℝ) (h0a : 0 ≤ p₀ := by norm_num)
    (h0b : p₀ ≤ 1 := by norm_num) (h1a : 0 ≤ p₁ := by norm_num) (h1b : p₁ ≤ 1 := by norm_num) :
    (leZeroFin2 p₀ p₁ x).real {0} = if x ≤ 0 then p₀ else p₁ := by
  by_cases hx : x ≤ 0
  · rw [leZeroFin2, iteKernel_of_mem hx, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    exact mixDirac_real_singleton_left h0a h0b (by decide : (0 : Fin 2) ≠ 1)
  · rw [leZeroFin2, iteKernel_of_notMem hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    exact mixDirac_real_singleton_left h1a h1b (by decide : (0 : Fin 2) ≠ 1)

private lemma kernel_ne_of_real_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Zero β] {K₁ K₂ : Kernel α β} (x : α) (h : (K₁ x).real {0} ≠ (K₂ x).real {0}) : K₁ ≠ K₂ :=
  fun heq ↦ h (congrArg (fun k ↦ (k x).real {0}) heq)

private lemma fin2_eq_of_tv_eq_zero {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓥]
    (K : Fin 2 → Kernel 𝓧 𝓥) {𝒳 : Set 𝓧} {x₀ : 𝓧} (hx₀ : x₀ ∈ 𝒳)
    (hne : tvMetric (K 0 x₀) (K 1 x₀) ≠ 0) {θ θ' : Fin 2}
    (hEq : ∀ x ∈ 𝒳, tvMetric (K θ x) (K θ' x) = 0) : θ = θ' := by
  match θ, θ' with
  | 0, 0 | 1, 1 => rfl
  | 0, 1 => exact absurd (hEq x₀ hx₀) hne
  | 1, 0 => exact absurd (by simpa [tvMetric_comm] using hEq x₀ hx₀) hne

private lemma baseClass_extrap_of_ne {𝓧 𝓥 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓥] (P : Fin 2 → Kernel 𝓧 𝓥) [∀ θ, IsMarkovKernel (P θ)] {𝒳 : Set 𝓧}
    (x₀ : 𝓧) (hx₀ : x₀ ∈ 𝒳) (hne : tvMetric (P 0 x₀) (P 1 x₀) ≠ 0) :
    IsExtrapolable (baseClass P) 𝒳 := by
  rw [isExtrapolable_iff (fun _ hQ ↦ isMarkovKernel_of_mem_baseClass hQ) 𝒳]
  intro Q₁ hQ₁ Q₂ hQ₂ hEq _; obtain ⟨θ, rfl⟩ := (mem_baseClass_iff P Q₁).mp hQ₁
  obtain ⟨θ', rfl⟩ := (mem_baseClass_iff P Q₂).mp hQ₂
  rw [fin2_eq_of_tv_eq_zero P hx₀ hne hEq, tvMetric_self]

private lemma tvMetric_mixDirac_mixDirac_real {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) {a b : α} (hab : a ≠ b) :
    tvMetric (mixDirac p a b) (mixDirac q a b) = |p - q| := by
  have := isProb_mix a b hp₀ hp₁; have := isProb_mix a b hq₀ hq₁
  refine le_antisymm ?_ ((abs_measureReal_sub_le_tvMetric (mixDirac p a b) (mixDirac q a b)
    (measurableSet_singleton a)).trans_eq' (by
      rw [mixDirac_real_singleton_left hp₀ hp₁ hab, mixDirac_real_singleton_left hq₀ hq₁ hab]))
  rw [tvMetric_eq_iSup_abs_measureReal_sub]; refine Real.iSup_le (fun B ↦ ?_) (abs_nonneg _)
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB, mixDirac_real hp₀ hp₁ a b hB, mixDirac_real hq₀ hq₁ a b hB,
      show p * B.indicator (fun _ ↦ 1) a + (1 - p) * B.indicator (fun _ ↦ 1) b -
        (q * B.indicator (fun _ ↦ 1) a + (1 - q) * B.indicator (fun _ ↦ 1) b) =
        (p - q) * (B.indicator (fun _ ↦ 1) a - B.indicator (fun _ ↦ 1) b) by ring, abs_mul]
    have h1 : |B.indicator (fun _ ↦ (1 : ℝ)) a - B.indicator (fun _ ↦ 1) b| ≤ 1 := by
      by_cases ha : a ∈ B <;> by_cases hb : b ∈ B <;> simp [ha, hb]
    nlinarith [abs_nonneg (p - q)]
  · simp [hB, abs_nonneg]

private lemma ennreal_tsum_succ (f : ℕ → ℝ≥0∞) : ∑' n : ℕ, f n = f 0 + ∑' n : ℕ, f (n + 1) := by
  simp_rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun i ↦ ?_)
  · cases i with | zero => simp | succ i =>
      rw [Finset.sum_range_succ', add_comm]; exact le_iSup_of_le i le_rfl
  · exact le_iSup_of_le (i + 1) (by rw [Finset.sum_range_succ', add_comm])

private lemma hamming_preimage_singleton {L : ℕ} {𝒱 : Type*} (y : Hamming (fun _ : Fin L ↦ 𝒱)) :
    Hamming.toHamming ⁻¹' ({y} : Set (Hamming (fun _ : Fin L ↦ 𝒱))) =
      Set.univ.pi fun l : Fin L ↦ {Hamming.ofHamming y l} := by
  ext f; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
    true_implies]
  exact ⟨fun h l ↦ by rw [← h]; rfl, fun h ↦ Hamming.ofHamming.injective (funext h)⟩

private lemma synonymKernel1_eq_mixDirac {k : ℕ}
    [MeasurableSpace (@Hamming (Fin 1) (fun _ ↦ Fin k))]
    [DiscreteMeasurableSpace (@Hamming (Fin 1) (fun _ ↦ Fin k))]
    (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (synDraw : Fin k → Measure (Fin k))
    [∀ v, IsProbabilityMeasure (synDraw v)] {a b : Fin k} (hsyn : synDraw a = Measure.dirac b) :
    synonymKernel (L := 1) β synDraw (Hamming.toHamming ![a]) =
      mixDirac (1 - β) (Hamming.toHamming ![a]) (Hamming.toHamming ![b]) := by
  have _ : ∀ l : Fin 1, IsProbabilityMeasure (siteReplaceMeasure β synDraw
      (Hamming.ofHamming (Hamming.toHamming ![a]) l)) :=
    fun _ ↦ isProbabilityMeasure_siteReplaceMeasure hβ₀ hβ₁ synDraw _
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [synonymKernel_apply, hamming_preimage_singleton, Measure.pi_pi, Fin.prod_univ_one]
  simp only [Hamming.ofHamming_toHamming, Matrix.cons_val_zero]
  rw [siteReplaceMeasure_apply, hsyn, mixDirac, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, sub_sub_cancel]
  have heq (c : Fin k) : Measure.dirac c ({Hamming.ofHamming y 0} : Set (Fin k)) =
      Measure.dirac (Hamming.toHamming ![c]) {y} := by
    simp [Set.indicator_apply, show c = Hamming.ofHamming y 0 ↔ Hamming.toHamming ![c] = y from
      ⟨fun h ↦ Hamming.ofHamming.injective (funext fun i ↦ by fin_cases i; exact h),
       fun h ↦ by simpa using congrArg (fun z ↦ Hamming.ofHamming z 0) h⟩]
  rw [heq a, heq b]

private lemma tokenReplaceKernel_pi_singleton {L : ℕ} {𝒱 : Type*} [Finite 𝒱]
    [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    (ℓ : ℕ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (Q₀ : Measure 𝒱) [IsProbabilityMeasure Q₀]
    (x y : Hamming (fun _ : Fin L ↦ 𝒱)) : tokenReplaceKernel (L := L) ℓ β Q₀ x {y} =
      ∏ l : Fin L, (if L - ℓ ≤ l.1 then siteReplaceMeasure β (fun _ ↦ Q₀)
        (Hamming.ofHamming x l) else Measure.dirac (Hamming.ofHamming x l))
          {Hamming.ofHamming y l} := by
  have _ : ∀ l : Fin L, IsProbabilityMeasure (if L - ℓ ≤ l.1 then
      siteReplaceMeasure β (fun _ ↦ Q₀) (Hamming.ofHamming x l)
      else Measure.dirac (Hamming.ofHamming x l)) := fun l ↦ by
    split_ifs <;> [exact isProbabilityMeasure_siteReplaceMeasure hβ₀ hβ₁ (fun _ ↦ Q₀) _;
      infer_instance]
  rw [tokenReplaceKernel_apply, hamming_preimage_singleton, Measure.pi_pi]

private lemma hamming1_dist_le_one {k : ℕ} (x y : Hamming (fun _ : Fin 1 ↦ Fin k)) :
    dist x y ≤ 1 := by
  rw [Hamming.dist_eq_hammingDist]
  exact_mod_cast (by simpa using (hammingDist_le_card_fintype :
    hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) ≤ Fintype.card (Fin 1)))

private lemma singleton_ne_univ {α : Type*} {x₀ x₁ : α} (hne : x₁ ≠ x₀) :
    ({x₀} : Set α) ≠ Set.univ := fun huniv ↦
  hne (Set.mem_singleton_iff.mp (by rw [huniv]; exact Set.mem_univ x₁))

private lemma hamming2_pair_ne_univ {x₀ x₁ : Hamming (fun _ : Fin 2 ↦ Fin 3)}
    (h0 : Hamming.ofHamming x₀ 0 = 0) (h1 : Hamming.ofHamming x₁ 0 = 0) :
    ({x₀, x₁} : Set (Hamming (fun _ : Fin 2 ↦ Fin 3))) ≠ Set.univ := fun huniv ↦ by
  rcases (huniv ▸ Set.mem_univ (Hamming.toHamming ![2, 2])) with rfl | rfl <;>
    [simp at h0; simp at h1]

private lemma etaT_singleton_ge {𝓧 : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧]
    (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] {x₀ x' : 𝓧} {δ : ℝ} (hd : supportDist x' {x₀} ≤ δ) :
    tvMetric (T x₀) (T x') ≤ etaT T {x₀} δ := by
  have : Nonempty ({x₀} : Set 𝓧) := ⟨⟨x₀, Set.mem_singleton x₀⟩⟩
  have hinf : (⨅ x : ({x₀} : Set 𝓧), tvMetric (T x.1) (T x')) = tvMetric (T x₀) (T x') :=
    ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun x ↦ by rw [Set.mem_singleton_iff.mp x.2])
      (fun _ hw ↦ ⟨⟨x₀, Set.mem_singleton x₀⟩, hw⟩)
  linarith [iInf_tvMetric_le_etaT T ⟨x₀, Set.mem_singleton x₀⟩ hd]

private lemma extrapUncertainty_perturbed_eq_one {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) [∀ θ, IsMarkovKernel (P θ)]
    (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] {x₀ x₁ : 𝓧} (hd : supportDist x₁ {x₀} ≤ 1) {θ₀ θ₁ : Θ}
    (hEq : ∀ x ∈ ({x₀} : Set 𝓧),
      tvMetric (perturbedKernel P T θ₀ x) (perturbedKernel P T θ₁ x) = 0)
    (htv1 : tvMetric (perturbedKernel P T θ₀ x₁) (perturbedKernel P T θ₁ x₁) = 1) :
    extrapUncertainty (perturbedClass P T) {x₀} 1 = 1 :=
  le_antisymm (extrapUncertainty_le_one (fun _ hQ ↦ isMarkovKernel_of_mem_perturbedClass hQ) _ 1)
    (by have := tvMetric_le_extrapUncertainty (fun _ hQ ↦ isMarkovKernel_of_mem_perturbedClass hQ)
          zero_le_one hd ((mem_perturbedClass_iff P T _).mpr ⟨θ₀, rfl⟩)
          ((mem_perturbedClass_iff P T _).mpr ⟨θ₁, rfl⟩) hEq
        linarith)

private lemma gaussianReal_0_1_props :
    let μ : Measure ℝ := gaussianReal 0 1
    μ.map (-·) = μ ∧ MemLp (id : ℝ → ℝ) 2 μ ∧ ∀ R : ℝ, 0 < μ {z : ℝ | R ≤ |z|} := by
  let μ : Measure ℝ := gaussianReal 0 1
  refine ⟨by simpa [μ] using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)),
    memLp_id_gaussianReal 2, fun R ↦ pos_iff_ne_zero.mpr fun h0 ↦ ?_⟩
  have hsub : Set.Ici (max R 0) ⊆ {z : ℝ | R ≤ |z|} := fun z hz ↦ by
    simpa [abs_of_nonneg (le_trans (le_max_right R 0) hz)] using le_trans (le_max_left R 0) hz
  exact ENNReal.top_ne_zero (le_antisymm (by rw [← Real.volume_Ici (a := max R 0),
    ← (gaussianReal_absolutelyContinuous' 0 one_ne_zero) h0]; exact measure_mono hsub) bot_le)

end PrivateHelpers

section JointNonVacuityWitnesses

/-- Joint non-vacuity witness for `CoreTheorems.lean`: Markov kernels `P : Fin 2 → Kernel ℝ
(Fin 2)` and `T : Kernel ℝ ℝ` with `𝒳 = {0} ⊂ ℝ`, `P 0 ≠ P 1`, `P θ 0 ≠ P θ 1`, satisfying
`AssumpUI`, `AssumpZeroSCE`, base/perturbed extrapolability, and `AssumpSPPerturb T 𝒳 1`. -/
theorem witness_joint_core :
    ∃ (P : Fin 2 → Kernel ℝ (Fin 2)) (T : Kernel ℝ ℝ) (𝒳 : Set ℝ)
      (hMP : ∀ θ, IsMarkovKernel (P θ)),
      let : ∀ θ, IsMarkovKernel (P θ) := hMP
      IsMarkovKernel T ∧ 𝒳.Nonempty ∧ 𝒳 ≠ Set.univ ∧ P 0 ≠ P 1 ∧ (∀ θ, P θ 0 ≠ P θ 1) ∧
      AssumpUI P T 𝒳 ∧ AssumpZeroSCE P T 𝒳 ∧ IsExtrapolable (baseClass P) 𝒳 ∧
      IsExtrapolable (perturbedClass P T) 𝒳 ∧ AssumpSPPerturb T 𝒳 1 := by
  let P : Fin 2 → Kernel ℝ (Fin 2) | 0 => leZeroFin2 1 (1 / 2) | 1 => leZeroFin2 0 (1 / 4)
  let T : Kernel ℝ ℝ := iteKernel {x : ℝ | |x| ≤ 1}
    (isClosed_le continuous_abs continuous_const).measurableSet (mixDirac (1 / 2) 0 1)
    (Measure.dirac 1)
  let 𝒳 : Set ℝ := {0}; have hMP : ∀ θ, IsMarkovKernel (P θ) | 0 | 1 => isMarkov_leZero
  have : ∀ θ, IsMarkovKernel (P θ) := hMP; have : IsMarkovKernel (P 0) := hMP 0
  have : IsMarkovKernel (P 1) := hMP 1
  have : IsMarkovKernel T := isMarkov_ite (isProb_mix (0 : ℝ) 1)
  have hP0 := leZero_real (p₀ := 1) (p₁ := 1 / 2); have hP1 := leZero_real (p₀ := 0) (p₁ := 1 / 4)
  have hT0_eq : T 0 = mixDirac (1 / 2 : ℝ) (0 : ℝ) 1 :=
    iteKernel_of_mem (by norm_num : |(0 : ℝ)| ≤ 1)
  have hpert (θ : Fin 2) : (perturbedKernel P T θ 0).real {0} =
      if θ = 0 then 3 / 4 else 1 / 8 := by
    rw [perturbedKernel_mixDirac_real_zero P T θ (by norm_num) (by norm_num) hT0_eq]
    fin_cases θ <;> dsimp [P] <;> [rw [hP0 0, hP0 1]; rw [hP1 0, hP1 1]] <;> norm_num
  have hUI : AssumpUI P T 𝒳 := (assumpUI_iff P T 𝒳).mpr fun θ θ' hEq ↦ by
    rw [fin2_eq_of_tv_eq_zero (perturbedKernel P T) (Set.mem_singleton 0)
      (by rw [tvMetric_fin2_eq, hpert 0, hpert 1]; norm_num) hEq]; simp
  have hBase := baseClass_extrap_of_ne P 0 (Set.mem_singleton 0)
    (by rw [tvMetric_fin2_eq]; dsimp [P]; rw [hP0 0, hP1 0]; norm_num)
  exact ⟨P, T, 𝒳, hMP, inferInstance, ⟨0, Set.mem_singleton 0⟩, singleton_ne_univ one_ne_zero,
    kernel_ne_of_real_zero 0 (by dsimp [P]; rw [hP0 0, hP1 0]; norm_num), fun θ h ↦ by
      have := congrArg (fun μ : Measure (Fin 2) ↦ μ.real {0}) h; fin_cases θ <;>
        dsimp [P] at this <;> [rw [hP0 0, hP0 1] at this; rw [hP1 0, hP1 1] at this] <;>
        norm_num at this,
    hUI, lemma_ui_imply_zero_cost P T 𝒳 hUI, hBase, thm_simple_extrap_feature_map P T hUI hBase,
    (assumpSPPerturb_iff T 𝒳 1).mpr fun x' hx' ↦ ⟨0, Set.mem_singleton 0, by
      rw [hT0_eq]; exact iteKernel_of_mem (by
        simpa [𝒳, supportDist_def, Metric.infDist_singleton, Real.dist_eq] using hx')⟩⟩

/-- Joint non-vacuity witness for `FeatureAndRKHS.lean` (`thm_extrap_feature_map` and
`thm_extrap_feature_map_rightInverse`): concrete `d = 2, N = 2` affine feature-map model on `ℝ`
with `a = 1 / 2 ≠ 0`, `b = 1 / 4`, and invertible `2 × 2` expectation matrix `Φ`. -/
theorem witness_joint_feature_map :
    ∃ (P : Fin 2 → Kernel ℝ (Fin 2)) (T : Kernel ℝ ℝ) (x : Fin 2 → ℝ)
      (φ : ℝ → EuclideanSpace ℝ (Fin 2)) (ψ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (a b : ℝ) (Φ R : Matrix (Fin 2) (Fin 2) ℝ) (hMP : ∀ θ, IsMarkovKernel (P θ)),
      let : ∀ θ, IsMarkovKernel (P θ) := hMP
      IsMarkovKernel T ∧ a ≠ 0 ∧ b ≠ 0 ∧ P 0 ≠ P 1 ∧
      (∀ θ z v, (P θ z).real {v} = a * ⟪ψ θ v, φ z⟫_ℝ + b) ∧
      (∀ j : Fin 2, Integrable φ (T (x j))) ∧
      (∀ (k j : Fin 2), Φ k j = (∫ y, φ y ∂T (x j)) k) ∧ Φ * R = 1 ∧
      Submodule.span ℝ ((fun z ↦ ∫ y, φ y ∂T z) '' Set.range x) = ⊤ ∧
      AssumpUI P T (Set.range x) ∧ AssumpZeroSCE P T (Set.range x) ∧
      IsExtrapolable (perturbedClass P T) (Set.range x) ∧ (∀ δ > 0,
        extrapUncertainty (perturbedClass P T) (Set.range x) δ ≤
          extrapUncertaintyE (baseClass P) (Set.range x) (rhoTE T (Set.range x) δ)) := by
  let P : Fin 2 → Kernel ℝ (Fin 2)
    | 0 => leZeroFin2 (3 / 4) (1 / 4) | 1 => leZeroFin2 (1 / 4) (3 / 4)
  let T : Kernel ℝ ℝ := iteKernel (Set.Iic 0) measurableSet_Iic
    (mixDirac (3 / 4) 0 1) (mixDirac (1 / 4) 0 1)
  let x : Fin 2 → ℝ := ![0, 1]; let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ if z ≤ 0 then e₀ else e₁
  let ψ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)
    | 0, 0 => e₀ | 0, 1 => e₁ | 1, 0 => e₁ | 1, 1 => e₀
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 2, -1 / 2; -1 / 2, 3 / 2]
  have hMP : ∀ θ, IsMarkovKernel (P θ) | 0 | 1 => isMarkov_leZero
  have : ∀ θ, IsMarkovKernel (P θ) := hMP
  have : IsMarkovKernel (P 0) := hMP 0; have : IsMarkovKernel (P 1) := hMP 1
  have : IsMarkovKernel T := isMarkov_ite (isProb_mix (0 : ℝ) 1) (isProb_mix (0 : ℝ) 1)
  have hP0 := leZero_real (p₀ := 3 / 4) (p₁ := 1 / 4)
  have hP1 := leZero_real (p₀ := 1 / 4) (p₁ := 3 / 4)
  have hP_aff : ∀ θ z v, (P θ z).real {v} = (1 / 2 : ℝ) * ⟪ψ θ v, φ z⟫_ℝ + 1 / 4 := fun θ z v ↦ by
    have hdot (u w : EuclideanSpace ℝ (Fin 2)) : ⟪u, w⟫_ℝ = u 0 * w 0 + u 1 * w 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]
    rw [show (P θ z).real {v} = if v = 0 then (P θ z).real {0} else 1 - (P θ z).real {0} by
      fin_cases v <;> simp [fin2_real_one]]
    fin_cases θ <;> fin_cases v <;> by_cases hz : z ≤ 0 <;>
      (dsimp [P, ψ, φ]; first | rw [hP0 z] | rw [hP1 z]) <;>
      (rw [hdot]; simp [hz, e₀, e₁]); all_goals norm_num
  have hint_all (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable φ μ :=
    integrable_ite_le_zero e₀ e₁ μ
  have hE (z p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hTz : T z = mixDirac p 0 1) :
      ∫ y, φ y ∂T z = p • e₀ + (1 - p) • e₁ := by
    rw [hTz, integral_mixDirac hp0 hp1 0 1 _ (hint_all _) (hint_all _)]; simp [φ]
  have hE0 := hE (x 0) (3 / 4) (by norm_num) (by norm_num) (iteKernel_of_mem (by simp [x]))
  have hE1 := hE (x 1) (1 / 4) (by norm_num) (by norm_num) (iteKernel_of_notMem (by simp [x]))
  norm_num at hE0 hE1
  have hΦ (k j : Fin 2) : Φ k j = (∫ y, φ y ∂T (x j)) k := by
    fin_cases k <;> fin_cases j <;> simp [Φ, hE0, hE1, e₀, e₁]
  have hR : Φ * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, R, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hspan : Submodule.span ℝ ((fun z ↦ ∫ y, φ y ∂T z) '' Set.range x) = ⊤ :=
    eq_top_iff.mpr fun w _ ↦ by
      let S := Submodule.span ℝ ((fun z ↦ ∫ y, φ y ∂T z) '' Set.range x)
      have hm0 : (3 / 4 : ℝ) • e₀ + (1 / 4 : ℝ) • e₁ ∈ S :=
        hE0 ▸ Submodule.subset_span ⟨x 0, Set.mem_range_self 0, rfl⟩
      have hm1 : (1 / 4 : ℝ) • e₀ + (3 / 4 : ℝ) • e₁ ∈ S :=
        hE1 ▸ Submodule.subset_span ⟨x 1, Set.mem_range_self 1, rfl⟩
      have he (c₀ c₁ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
          (hv : c₀ • ((3 / 4 : ℝ) • e₀ + (1 / 4 : ℝ) • e₁) +
            c₁ • ((1 / 4 : ℝ) • e₀ + (3 / 4 : ℝ) • e₁) = v) : v ∈ S :=
        hv ▸ S.add_mem (S.smul_mem c₀ hm0) (S.smul_mem c₁ hm1)
      have he₀ : e₀ ∈ S :=
        he (3 / 2) (-1 / 2) e₀ (by ext k; fin_cases k <;> simp [e₀, e₁] <;> norm_num)
      have he₁ : e₁ ∈ S :=
        he (-1 / 2) (3 / 2) e₁ (by ext k; fin_cases k <;> simp [e₀, e₁] <;> norm_num)
      rw [show w = w 0 • e₀ + w 1 • e₁ by ext k; fin_cases k <;> simp [e₀, e₁]]
      exact S.add_mem (S.smul_mem _ he₀) (S.smul_mem _ he₁)
  have hRI := thm_extrap_feature_map_rightInverse P T x φ ψ (1 / 2) (1 / 4) hP_aff
    (fun j ↦ hint_all _) Φ R hΦ hR
  have hFM := thm_extrap_feature_map P T (Set.range x) φ ψ (1 / 2) (1 / 4) hP_aff
    (by rintro z ⟨j, rfl⟩; exact hint_all _) hspan
  exact ⟨P, T, x, φ, ψ, 1 / 2, 1 / 4, Φ, R, hMP, inferInstance, by norm_num, by norm_num,
    kernel_ne_of_real_zero 0 (by dsimp [P]; rw [hP0 0, hP1 0]; norm_num),
    hP_aff, fun j ↦ hint_all _, hΦ, hR, hspan, hRI.1, hRI.2,
    thm_simple_extrap_feature_map P T hRI.1 (baseClass_extrap_of_ne P (x 0) (Set.mem_range_self 0)
      (by rw [tvMetric_fin2_eq, show x 0 = 0 by rfl]; dsimp [P]; rw [hP0 0, hP1 0]; norm_num)),
    hFM.2⟩

/-- Joint non-vacuity witness for Theorem S9 (`thm: extrap_RKHS`, `FeatureAndRKHS.lean`): rank-2
PSD kernel `K` on `ℝ` (`Matrix.PosSemidef.rkhs`), instantiating `thm_extrap_RKHS` and
`thm_extrap_RKHS_of_bounded` over `𝒳 = {0, 1} ⊂ ℝ`. -/
theorem witness_joint_rkhs :
    ∃ (K : ℝ → ℝ → ℝ) (hK : Matrix.PosSemidef K) (P : Fin 2 → Kernel ℝ (Fin 2)) (T : Kernel ℝ ℝ)
      (𝒳 : Set ℝ) (f : Fin 1 → Fin 2 → ℝ) (h : Fin 2 → Fin 1 → hK.KolmogorovSpace)
      (hMP : ∀ θ, IsMarkovKernel (P θ)),
      let : RKHS ℝ hK.KolmogorovSpace ℝ ℝ := hK.rkhs; let : ∀ θ, IsMarkovKernel (P θ) := hMP
      IsMarkovKernel T ∧ 𝒳 = {0, 1} ∧ P 0 ≠ P 1 ∧ (∀ θ j y, (h θ j) y = ∫ v, f j v ∂P θ y) ∧
      (∀ u v : hK.KolmogorovSpace,
        (∀ x ∈ 𝒳, rkhsLinearFunctional T x u = rkhsLinearFunctional T x v) → u = v) ∧
      (∀ θ θ', (∀ j, h θ j = h θ' j) → θ = θ') ∧ AssumpUI P T 𝒳 ∧ AssumpZeroSCE P T 𝒳 := by
  let u₀ : ℝ → ℝ := fun z ↦ if z ≤ 0 then 1 else 0
  let u₁ : ℝ → ℝ := fun z ↦ if 0 < z then 1 else 0
  let K : ℝ → ℝ → ℝ := fun x y ↦ u₀ x * u₀ y + u₁ x * u₁ y
  have hK : Matrix.PosSemidef K := ⟨by ext x y; change star (K y x) = K x y; simp [K]; ring,
    fun c ↦ by
      simp only [K, star_trivial]
      rw [show (c.sum fun i ci ↦ c.sum fun j cj ↦ ci * (u₀ i * u₀ j + u₁ i * u₁ j) * cj) =
          (c.sum fun i ci ↦ ci * u₀ i) ^ 2 + (c.sum fun i ci ↦ ci * u₁ i) ^ 2 from by
        simp_rw [mul_add, add_mul, Finsupp.sum_add]; congr 1 <;>
        · rw [sq, Finsupp.sum_mul]; refine Finsupp.sum_congr fun i _ ↦ ?_
          rw [Finsupp.mul_sum]; refine Finsupp.sum_congr fun j _ ↦ by ring]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)⟩
  let : RKHS ℝ hK.KolmogorovSpace ℝ ℝ := hK.rkhs
  let P : Fin 2 → Kernel ℝ (Fin 2)
    | 0 => leZeroFin2 (3 / 4) (1 / 4) | 1 => leZeroFin2 (1 / 4) (3 / 4)
  let T : Kernel ℝ ℝ := iteKernel (Set.Iic 0) measurableSet_Iic
    (mixDirac (3 / 4) 0 1) (mixDirac (1 / 4) 0 1)
  let 𝒳 : Set ℝ := {0, 1}; let f : Fin 1 → Fin 2 → ℝ := fun _ v ↦ if v = 0 then 1 else 0
  let h : Fin 2 → Fin 1 → hK.KolmogorovSpace
    | 0, _ => (3 / 4 : ℝ) • hK.kolmogorovFeature 0 + (1 / 4 : ℝ) • hK.kolmogorovFeature 1
    | 1, _ => (1 / 4 : ℝ) • hK.kolmogorovFeature 0 + (3 / 4 : ℝ) • hK.kolmogorovFeature 1
  have : IsMarkovKernel T := isMarkov_ite (isProb_mix (0 : ℝ) 1) (isProb_mix (0 : ℝ) 1)
  have hMP : ∀ θ, IsMarkovKernel (P θ) | 0 | 1 => isMarkov_leZero
  have : ∀ θ, IsMarkovKernel (P θ) := hMP
  have hP0_z := leZero_real (p₀ := 3 / 4) (p₁ := 1 / 4)
  have hP1_z := leZero_real (p₀ := 1 / 4) (p₁ := 3 / 4)
  have hf_int (μ : Measure (Fin 2)) [IsFiniteMeasure μ] : Integrable (f 0) μ :=
    integrable_bounded_real μ (f 0) Measurable.of_discrete 1 fun v ↦ by fin_cases v <;> simp [f]
  have hP0_eval (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
      ∫ v, f 0 v ∂mixDirac p (0 : Fin 2) 1 = p := by
    rw [integral_mixDirac hp₀ hp₁ 0 1 _ (hf_int _) (hf_int _)]; simp [f]
  have hh : ∀ θ j y, (h θ j) y = ∫ v, f j v ∂P θ y := fun θ j y ↦ by
    have hev (c₀ c₁ z : ℝ) : (c₀ • hK.kolmogorovFeature 0 + c₁ • hK.kolmogorovFeature 1) z =
        c₀ * K 0 z + c₁ * K 1 z := by
      rw [hK.rkhs_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hK.inner_kolmogorovFeature, hK.inner_kolmogorovFeature,
        show K z 0 = K 0 z by simp [K]; ring, show K z 1 = K 1 z by simp [K]; ring]
    fin_cases θ <;> fin_cases j <;>
    · dsimp [h, P, leZeroFin2, iteKernel]
      rw [hev, show K 0 y = u₀ y by norm_num [K, u₀, u₁],
        show K 1 y = u₁ y by norm_num [K, u₀, u₁]]
      by_cases hy : y ≤ 0 <;>
        [simp only [u₀, u₁, hy, Set.mem_Iic, ↓reduceIte, not_lt_of_ge hy];
         simp only [u₀, u₁, hy, Set.mem_Iic, ↓reduceIte, lt_of_not_ge hy]] <;>
        (rw [hP0_eval _ (by norm_num) (by norm_num)]; ring)
  have hu_step (u : hK.KolmogorovSpace) (z : ℝ) : u z = if z ≤ 0 then u 0 else u 1 := by
    have hfeat (c : ℝ) (hzc : K z c = 1) (hcc : K c c = 1) (hzz : K z z = 1) :
        hK.kolmogorovFeature z = hK.kolmogorovFeature c := by
      rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, hK.norm_kolmogorovFeature_sub_sq,
        hzc, hcc, hzz]; norm_num
    rw [hK.rkhs_apply, hK.rkhs_apply, hK.rkhs_apply]; split_ifs with hz
    · rw [hfeat 0 (by simp [K, u₀, u₁, hz]) (by simp [K, u₀, u₁]) (by simp [K, u₀, u₁, hz])]
    · rw [hfeat 1 (by simp [K, u₀, u₁, hz, lt_of_not_ge hz, zero_lt_one])
        (by simp [K, u₀, u₁, zero_lt_one]) (by simp [K, u₀, u₁, hz, lt_of_not_ge hz])]
  have hL_inj : ∀ u v : hK.KolmogorovSpace, (∀ x ∈ 𝒳,
      rkhsLinearFunctional T x u = rkhsLinearFunctional T x v) → u = v := fun u v hEq ↦ by
    have hL_eval (z p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hTz : T z = mixDirac p 0 1)
        (w : hK.KolmogorovSpace) : rkhsLinearFunctional T z w = p * w 0 + (1 - p) * w 1 := by
      have hw (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (fun y ↦ w y) μ := by
        rw [show (fun y : ℝ ↦ w y) = fun y ↦ if y ≤ 0 then w 0 else w 1 from funext (hu_step w)]
        exact integrable_ite_le_zero (w 0) (w 1) μ
      rw [rkhsLinearFunctional_apply, hTz, integral_mixDirac hp₀ hp₁ 0 1 _ (hw _) (hw _),
        smul_eq_mul, smul_eq_mul]
    have e0 := hEq 0 (by simp [𝒳]); have e1 := hEq 1 (by simp [𝒳])
    rw [hL_eval 0 (3 / 4) (by norm_num) (by norm_num) (iteKernel_of_mem (by simp)) u,
      hL_eval 0 (3 / 4) (by norm_num) (by norm_num) (iteKernel_of_mem (by simp)) v] at e0
    rw [hL_eval 1 (1 / 4) (by norm_num) (by norm_num) (iteKernel_of_notMem (by simp)) u,
      hL_eval 1 (1 / 4) (by norm_num) (by norm_num) (iteKernel_of_notMem (by simp)) v] at e1
    exact RKHS.coeCLM_injective (𝕜 := ℝ) (H := hK.KolmogorovSpace) (funext fun z ↦ by
      change u z = v z; rw [hu_step u z, hu_step v z, show u 0 = v 0 by linarith,
        show u 1 = v 1 by linarith])
  have hh_inj : ∀ θ θ', (∀ j, h θ j = h θ' j) → θ = θ' := fun θ θ' hEq ↦ by
    match θ, θ' with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 | 1, 0 =>
      have hv := congrArg (fun g : hK.KolmogorovSpace ↦ g 0) (hEq 0)
      rw [hh 0 0 0, hh 1 0 0] at hv; dsimp [P, leZeroFin2, iteKernel] at hv
      simp only [Set.mem_Iic, le_refl, ↓reduceIte] at hv
      rw [hP0_eval _ (by norm_num) (by norm_num), hP0_eval _ (by norm_num) (by norm_num)] at hv
      norm_num at hv
  have hRes := thm_extrap_RKHS_of_bounded P T f h (fun _ ↦ Measurable.of_discrete)
    ⟨1, fun _ v ↦ by fin_cases v <;> simp [f]⟩ hh hL_inj hh_inj
  exact ⟨K, hK, P, T, 𝒳, f, h, hMP, inferInstance, rfl,
    kernel_ne_of_real_zero 0 (by dsimp [P]; rw [hP0_z 0, hP1_z 0]; norm_num),
    hh, hL_inj, hh_inj, hRes.1, hRes.2⟩

/-- Joint non-vacuity witness for `lemma_identify_under_shift` and `prop_propF1_engression`:
uses standard Gaussian density `gaussianPDFReal 0 1` and `gaussianReal 0 1` on `𝒳 = {0, 1, 2}`. -/
theorem witness_joint_engression :
    ∃ (f : ℝ → ℝ) (μ_η μ_ξ : Measure ℝ)
      (hη : IsProbabilityMeasure μ_η) (hξ : IsProbabilityMeasure μ_ξ) (𝒳 : Set ℝ),
      Continuous f ∧ (∀ x, 0 < f x) ∧ Integrable f volume ∧ ∫ x, f x = 1 ∧
      (∀ a b : ℝ, (∫ x, |f (x - a) - f (x - b)| = 0) ↔ a = b) ∧
      μ_η.map (-·) = μ_η ∧ μ_ξ.map (-·) = μ_ξ ∧ MemLp (id : ℝ → ℝ) 2 μ_η ∧
      MemLp (id : ℝ → ℝ) 2 μ_ξ ∧ (∀ R : ℝ, 0 < μ_η {z : ℝ | R ≤ |z|}) ∧ 0 < ∫ z, z ^ 2 ∂μ_η ∧
      𝒳 = Set.insert 0 (Set.insert 1 {2}) ∧
      IsExtrapolable (Set.range (@engressKernel μ_η μ_ξ hη hξ)) 𝒳 ∧
      @engressKernel μ_η μ_ξ hη hξ ((0, 0, 1), 0) ≠
        @engressKernel μ_η μ_ξ hη hξ ((0, 0, 2), 0) := by
  let f : ℝ → ℝ := gaussianPDFReal 0 1; let μ : Measure ℝ := gaussianReal 0 1
  let 𝒳 : Set ℝ := Set.insert 0 (Set.insert 1 {2})
  have hf_cont : Continuous f := by
    rw [show f = fun x ↦ (√(2 * Real.pi * 1))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * 1)) from
      funext fun x ↦ by dsimp [f]; rw [gaussianPDFReal_def]; simp]; fun_prop
  obtain ⟨hsymm, hL2, hunbdd⟩ := gaussianReal_0_1_props
  have h𝒳 : ∃ x₁ ∈ 𝒳, ∃ x₂ ∈ 𝒳, ∃ x₃ ∈ 𝒳, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ :=
    ⟨0, Set.mem_insert _ _, 1, Set.mem_insert_of_mem _ (Set.mem_insert _ _), 2,
     Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl), by norm_num, by norm_num, by norm_num⟩
  have hne : engressKernel μ μ ((0, 0, 1), 0) ≠ engressKernel μ μ ((0, 0, 2), 0) := fun heq ↦ by
    have hid : Integrable (fun z : ℝ ↦ z) μ := hL2.integrable (by norm_num)
    have hsq : Integrable (fun z : ℝ ↦ z ^ 2) μ :=
      (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mp hL2
    have hE_calc (c : ℝ) : ∫ y, y ∂engressKernel μ μ ((0, 0, c), 0) 0 = c * ∫ z, z ^ 2 ∂μ := by
      have hm : Measurable fun z : ℝ × ℝ ↦ quadPoly (0, 0, c) (0 + z.1) + 0 * 0 + z.2 := by
        simp only [quadPoly_apply]; fun_prop
      rw [engressKernel_apply, engressLaw_def]; dsimp only; change ∫ y, id y ∂Measure.map _ _ = _
      rw [integral_map hm.aemeasurable continuous_id.aestronglyMeasurable,
        show (fun z : ℝ × ℝ ↦ id (quadPoly (0, 0, c) (0 + z.1) + 0 * 0 + z.2)) =
          fun z : ℝ × ℝ ↦ c * z.1 ^ 2 + z.2 from funext fun ⟨η, ξ⟩ ↦ by simp [quadPoly_apply],
        integral_add (f := fun z : ℝ × ℝ ↦ c * z.1 ^ 2) (g := fun z : ℝ × ℝ ↦ z.2)
          ((hsq.const_mul c).comp_fst μ) (hid.comp_snd μ),
        integral_prod _ ((hsq.const_mul c).comp_fst μ), integral_prod _ (hid.comp_snd μ)]
      dsimp only; simp_rw [integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul]
      rw [integral_const_mul, show ∫ z, z ∂μ = 0 by simp [μ], add_zero]
    have hsq_pos := integral_sq_pos_of_unbounded_support hL2 hunbdd
    linarith [hE_calc 1, hE_calc 2, congrArg (fun ρ ↦ ∫ y, y ∂ρ)
      (congrArg (fun k : Kernel ℝ ℝ ↦ k 0) heq)]
  exact ⟨f, μ, μ, inferInstance, inferInstance, 𝒳, hf_cont,
    fun x ↦ gaussianPDFReal_pos 0 1 x one_ne_zero, integrable_gaussianPDFReal 0 1,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero,
    lemma_identify_under_shift_iff hf_cont (fun x ↦ gaussianPDFReal_pos 0 1 x one_ne_zero)
      (integrable_gaussianPDFReal 0 1) (integral_gaussianPDFReal_eq_one 0 one_ne_zero),
    hsymm, hsymm, hL2, hL2, hunbdd, integral_sq_pos_of_unbounded_support hL2 hunbdd, rfl,
    prop_propF1_engression h𝒳 μ μ hsymm hsymm hL2 hL2 hunbdd, hne⟩

/-- Joint non-vacuity witness for Proposition 2 (`prop_extrap_synonym` in
`SynonymAndEngression.lean`): `L = 2`, vocabulary `Fin 3`, `β = 3 / 4`, `δ = 1`, `P 0 ≠ P 1`. -/
theorem witness_joint_synonym :
    let : MeasurableSpace (@Hamming (Fin 2) (fun _ ↦ Fin 3)) := ⊤
    have : DiscreteMeasurableSpace (@Hamming (Fin 2) (fun _ ↦ Fin 3)) := ⟨fun _ ↦ trivial⟩
    ∃ (P : Fin 2 → Kernel (Hamming (fun _ : Fin 2 ↦ Fin 3)) (Fin 2))
      (synDraw : Fin 3 → Measure (Fin 3)) (𝒳 : Set (Hamming (fun _ : Fin 2 ↦ Fin 3))),
      (∀ θ, IsMarkovKernel (P θ)) ∧ (∀ v, IsProbabilityMeasure (synDraw v)) ∧
      𝒳.Nonempty ∧ 𝒳 ≠ Set.univ ∧ P 0 ≠ P 1 ∧ (∀ x₀ ∈ 𝒳, ∀ x', dist x' x₀ ≤ 1 → ∀ l : Fin 2,
        Hamming.ofHamming x₀ l ≠ Hamming.ofHamming x' l →
        synDraw (Hamming.ofHamming x₀ l) = synDraw (Hamming.ofHamming x' l)) ∧
      extrapUncertainty (perturbedClass P (synonymKernel (L := 2) (3 / 4) synDraw)) 𝒳 1 ≤
        2 * (1 - 3 / 4) * 1 := by
  let : MeasurableSpace (@Hamming (Fin 2) (fun _ ↦ Fin 3)) := ⊤
  have : DiscreteMeasurableSpace (@Hamming (Fin 2) (fun _ ↦ Fin 3)) := ⟨fun _ ↦ trivial⟩
  let P : Fin 2 → Kernel (Hamming (fun _ : Fin 2 ↦ Fin 3)) (Fin 2)
    | 0 => iteKernel {x | Hamming.ofHamming x 0 = 2} MeasurableSet.of_discrete
        (Measure.dirac 0) (Measure.dirac 1)
    | 1 => iteKernel {x | Hamming.ofHamming x 1 = 2} MeasurableSet.of_discrete
        (Measure.dirac 1) (Measure.dirac 0)
  let synDraw : Fin 3 → Measure (Fin 3) := fun _ ↦ Measure.dirac 2
  let x₀ : Hamming (fun _ : Fin 2 ↦ Fin 3) := Hamming.toHamming ![0, 0]
  let x₁ : Hamming (fun _ : Fin 2 ↦ Fin 3) := Hamming.toHamming ![0, 1]
  let 𝒳 : Set (Hamming (fun _ : Fin 2 ↦ Fin 3)) := {x₀, x₁}
  have hMP : ∀ θ, IsMarkovKernel (P θ) | 0 | 1 => isMarkov_ite
  have : ∀ θ, IsMarkovKernel (P θ) := hMP
  have hshared : ∀ y₀ ∈ 𝒳, ∀ x', dist x' y₀ ≤ 1 → ∀ l : Fin 2, Hamming.ofHamming y₀ l ≠
      Hamming.ofHamming x' l →
      synDraw (Hamming.ofHamming y₀ l) = synDraw (Hamming.ofHamming x' l) := fun _ _ _ _ _ _ ↦ rfl
  exact ⟨P, synDraw, 𝒳, hMP, fun _ ↦ inferInstance, ⟨x₀, Set.mem_insert _ _⟩,
    hamming2_pair_ne_univ rfl rfl, kernel_ne_of_real_zero x₀ (by simp [P, iteKernel, x₀]),
    hshared, prop_extrap_synonym P (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
      synDraw ⟨x₀, Set.mem_insert _ _⟩ zero_le_one hshared⟩

/-- Joint non-vacuity witness for `v2` core theorems (`CoreTheorems.lean`): `P, P_adp` on `ℝ`,
`prop_basic_extrap_part_i`..`iv` (plus `prop_basic_extrap` on `↥({0, 1} : Set ℝ)`), `AssumpUI`,
`thm_contraction_global_extrap`, `thm_just_perturb`, and `coro_dr`. -/
theorem witness_joint_v2_core :
    ∃ (P P_adp : Fin 2 → Kernel ℝ (Fin 2)) (T : Kernel ℝ ℝ) (𝒳 : Set ℝ)
      (P_fin : Fin 2 → Kernel (↥({0, 1} : Set ℝ)) (Fin 2)) (𝒳_fin : Set (↥({0, 1} : Set ℝ)))
      (hMP : ∀ θ, IsMarkovKernel (P θ)) (hMP_adp : ∀ θ, IsMarkovKernel (P_adp θ))
      (hMP_fin : ∀ θ, IsMarkovKernel (P_fin θ)),
      let : ∀ θ, IsMarkovKernel (P θ) := hMP; let : ∀ θ, IsMarkovKernel (P_adp θ) := hMP_adp
      let : ∀ θ, IsMarkovKernel (P_fin θ) := hMP_fin
      IsMarkovKernel T ∧ 𝒳 = {0} ∧ 𝒳.Nonempty ∧ 𝒳 ≠ Set.univ ∧ P 0 ≠ P 1 ∧
      P_adp 0 ≠ P_adp 1 ∧ P_fin 0 ≠ P_fin 1 ∧ 𝒳_fin.Nonempty ∧
      extrapUncertainty (perturbedClass P T) 𝒳 0 = 0 ∧
      (∀ ⦃δ₁ δ₂ : ℝ⦄, 0 ≤ δ₁ → δ₁ ≤ δ₂ → extrapUncertainty (perturbedClass P T) 𝒳 δ₁ ≤
        extrapUncertainty (perturbedClass P T) 𝒳 δ₂) ∧
      Filter.Tendsto (extrapUncertainty (perturbedClass P T) 𝒳) Filter.atTop
        (nhds (globalExtrapUncertainty (perturbedClass P T) 𝒳)) ∧
      (extrapUncertainty (baseClass P_fin) 𝒳_fin 0 = 0 ∧ (∀ ⦃δ₁ δ₂ : ℝ⦄, 0 ≤ δ₁ → δ₁ ≤ δ₂ →
        extrapUncertainty (baseClass P_fin) 𝒳_fin δ₁ ≤
          extrapUncertainty (baseClass P_fin) 𝒳_fin δ₂) ∧
        (∀ δ₀ : ℝ, 0 ≤ δ₀ → ContinuousWithinAt
          (extrapUncertainty (baseClass P_fin) 𝒳_fin) (Set.Ici δ₀) δ₀) ∧
        Filter.Tendsto (extrapUncertainty (baseClass P_fin) 𝒳_fin) Filter.atTop
          (nhds (globalExtrapUncertainty (baseClass P_fin) 𝒳_fin))) ∧
      AssumpUI P T 𝒳 ∧ ProbabilityTheory.dobrushinCoeff T < 1 / 2 ∧
      0 < globalExtrapUncertainty (baseClass P) 𝒳 ∧
      globalExtrapUncertainty (perturbedClass P T) 𝒳 ≤
        2 * ProbabilityTheory.dobrushinCoeff T * globalExtrapUncertainty (baseClass P) 𝒳 ∧
      0 < robustnessConst T 𝒳 1 ∧ (∃ C : ℝ, C = robustnessConst T 𝒳 1 ∧
        ∀ (Q : Fin 2 → Kernel ℝ (Fin 2)) [∀ θ, IsMarkovKernel (Q θ)],
          extrapUncertainty (perturbedClass Q T) 𝒳 1 ≤ 2 * C) ∧
      (AssumpUI P_adp T 𝒳 ∧ IsExtrapolable (baseClass P_adp) 𝒳) ∧
      IsExtrapolable (perturbedClass P_adp T) 𝒳 := by
  let P : Fin 2 → Kernel ℝ (Fin 2) | 0 => leZeroFin2 (1 / 2) 1 | 1 => leZeroFin2 (1 / 2) 0
  let P_adp : Fin 2 → Kernel ℝ (Fin 2) | 0 => leZeroFin2 1 (1 / 2) | 1 => leZeroFin2 0 (1 / 4)
  let T : Kernel ℝ ℝ := iteKernel (Set.Iic 0) measurableSet_Iic
    (mixDirac (3 / 4) 0 1) (mixDirac (1 / 2) 0 1)
  let 𝒳 : Set ℝ := {0}; let x₀_fin : ↥({0, 1} : Set ℝ) := ⟨0, by simp⟩
  let P_fin : Fin 2 → Kernel (↥({0, 1} : Set ℝ)) (Fin 2) :=
    fun θ ↦ Kernel.comap (P θ) Subtype.val measurable_subtype_coe
  let x₁_fin : ↥({0, 1} : Set ℝ) := ⟨1, by simp⟩; let 𝒳_fin : Set (↥({0, 1} : Set ℝ)) := {x₀_fin}
  have hMP : ∀ θ, IsMarkovKernel (P θ) | 0 | 1 => isMarkov_leZero
  have hMP_adp : ∀ θ, IsMarkovKernel (P_adp θ) | 0 | 1 => isMarkov_leZero
  have : ∀ θ, IsMarkovKernel (P θ) := hMP; have : ∀ θ, IsMarkovKernel (P_adp θ) := hMP_adp
  have : IsMarkovKernel (P 0) := hMP 0; have : IsMarkovKernel (P 1) := hMP 1
  have : IsMarkovKernel (P_adp 0) := hMP_adp 0; have : IsMarkovKernel (P_adp 1) := hMP_adp 1
  have hMP_fin : ∀ θ, IsMarkovKernel (P_fin θ) := fun θ ↦ by dsimp [P_fin]; infer_instance
  have : ∀ θ, IsMarkovKernel (P_fin θ) := hMP_fin
  have : IsMarkovKernel T := isMarkov_ite (isProb_mix (0 : ℝ) 1) (isProb_mix (0 : ℝ) 1)
  have hP0 := leZero_real (p₀ := 1 / 2) (p₁ := 1); have hP1 := leZero_real (p₀ := 1 / 2) (p₁ := 0)
  have hPa0 := leZero_real (p₀ := 1) (p₁ := 1 / 2)
  have hPa1 := leZero_real (p₀ := 0) (p₁ := 1 / 4)
  have hT0 : T 0 = mixDirac (3 / 4 : ℝ) (0 : ℝ) 1 := iteKernel_of_mem (by norm_num)
  have hT1 : T 1 = mixDirac (1 / 2 : ℝ) (0 : ℝ) 1 := iteKernel_of_notMem (by norm_num)
  have htv_T01 : tvMetric (T 0) (T 1) = 1 / 4 := by
    rw [hT0, hT1, tvMetric_mixDirac_mixDirac_real (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hT_all (x x' : ℝ) : tvMetric (T x) (T x') ≤ 1 / 4 := by
    dsimp [T, iteKernel]; split_ifs
    · rw [tvMetric_self]; norm_num
    · exact (hT0 ▸ hT1 ▸ htv_T01).le
    · rw [tvMetric_comm]; exact (hT0 ▸ hT1 ▸ htv_T01).le
    · rw [tvMetric_self]; norm_num
  have hP_agree : ∀ x ∈ 𝒳, tvMetric (P 0 x) (P 1 x) = 0 := fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx, tvMetric_fin2_eq]; dsimp [P]; rw [hP0 0, hP1 0]; norm_num
  have hUI : AssumpUI P T 𝒳 := (assumpUI_iff P T 𝒳).mpr fun θ θ' _ x hx ↦ by
    fin_cases θ <;> fin_cases θ' <;> simp [tvMetric_comm, hP_agree x hx]
  have hbase_pos : 0 < globalExtrapUncertainty (baseClass P) 𝒳 := by
    have := tvMetric_le_globalExtrapUncertainty (cP := baseClass P)
      (fun _ hQ ↦ isMarkovKernel_of_mem_baseClass hQ) (x' := 1)
      ((mem_baseClass_iff P _).mpr ⟨0, rfl⟩) ((mem_baseClass_iff P _).mpr ⟨1, rfl⟩) hP_agree
    have h1 : tvMetric (P 0 1) (P 1 1) = 1 := by
      rw [tvMetric_fin2_eq]; dsimp [P]; rw [hP0 1, hP1 1]; norm_num
    linarith
  have hpert_a (θ : Fin 2) : (perturbedKernel P_adp T θ 0).real {0} =
      if θ = 0 then 7 / 8 else 1 / 16 := by
    rw [perturbedKernel_mixDirac_real_zero P_adp T θ (by norm_num) (by norm_num) hT0]
    fin_cases θ <;> dsimp [P_adp] <;> [rw [hPa0 0, hPa0 1]; rw [hPa1 0, hPa1 1]] <;> norm_num
  have hUI_adp : AssumpUI P_adp T 𝒳 := (assumpUI_iff P_adp T 𝒳).mpr fun θ θ' hEq ↦ by
    rw [fin2_eq_of_tv_eq_zero (perturbedKernel P_adp T) (Set.mem_singleton 0)
      (by rw [tvMetric_fin2_eq, hpert_a 0, hpert_a 1]; norm_num) hEq]; simp
  have hBase_adp := baseClass_extrap_of_ne P_adp 0 (Set.mem_singleton 0)
    (by rw [tvMetric_fin2_eq]; dsimp [P_adp]; rw [hPa0 0, hPa1 0]; norm_num)
  have hMp : ∀ Q ∈ perturbedClass P T, IsMarkovKernel Q := fun _ hQ ↦
    isMarkovKernel_of_mem_perturbedClass hQ
  exact ⟨P, P_adp, T, 𝒳, P_fin, 𝒳_fin, hMP, hMP_adp, hMP_fin, inferInstance, rfl,
    ⟨0, Set.mem_singleton 0⟩, singleton_ne_univ one_ne_zero,
    kernel_ne_of_real_zero 1 (by dsimp [P]; rw [hP0 1, hP1 1]; norm_num),
    kernel_ne_of_real_zero 0 (by dsimp [P_adp]; rw [hPa0 0, hPa1 0]; norm_num),
    kernel_ne_of_real_zero (K₁ := P_fin 0) (K₂ := P_fin 1) x₁_fin (by
      change (P 0 1).real {0} ≠ (P 1 1).real {0}; dsimp [P]; rw [hP0 1, hP1 1]; norm_num),
    ⟨x₀_fin, Set.mem_singleton _⟩,
    prop_basic_extrap_part_i (perturbedClass P T) isClosed_singleton ⟨0, Set.mem_singleton 0⟩,
    fun _ _ h1 h2 ↦ prop_basic_extrap_part_ii hMp 𝒳 h1 h2, prop_basic_extrap_part_iv hMp 𝒳,
    prop_basic_extrap (fun _ hQ ↦ isMarkovKernel_of_mem_baseClass hQ)
      ⟨x₀_fin, Set.mem_singleton _⟩,
    hUI, lt_of_le_of_lt (dobrushinCoeff_le_of_forall (by norm_num) hT_all) (by norm_num),
    hbase_pos, thm_contraction_global_extrap P T ⟨0, Set.mem_singleton 0⟩ hUI,
    by have := etaT_singleton_ge T (by simp [𝒳, supportDist_def, Metric.infDist_singleton] :
         supportDist (1 : ℝ) 𝒳 ≤ 1); rw [robustnessConst_def]; linarith [htv_T01],
    thm_just_perturb T ⟨0, Set.mem_singleton 0⟩ zero_le_one,
    ⟨hUI_adp, hBase_adp⟩, coro_dr P_adp T (Or.inl ⟨hUI_adp, hBase_adp⟩)⟩

/-- Joint non-vacuity witness for `v2` token-replacement bounds (`SynonymAndEngression.lean`):
`L = 2, ℓ = 2, β = 3 / 4`, `Q₀ = mixDirac (1 / 2) 1 2`, `𝒳 ⊂ Hamming (Fin 2 → Fin 3)`. -/
theorem witness_joint_v2_tokenReplace :
    let : MeasurableSpace (@Hamming (Fin 2) (fun _ ↦ Fin 3)) := ⊤
    have : DiscreteMeasurableSpace (@Hamming (Fin 2) (fun _ ↦ Fin 3)) := ⟨fun _ ↦ trivial⟩
    ∃ (P : Fin 2 → Kernel (Hamming (fun _ : Fin 2 ↦ Fin 3)) (Fin 2))
      (Q₀ : Measure (Fin 3)) (𝒳 : Set (Hamming (fun _ : Fin 2 ↦ Fin 3)))
      (hMP : ∀ θ, IsMarkovKernel (P θ)), let : ∀ θ, IsMarkovKernel (P θ) := hMP
      IsProbabilityMeasure Q₀ ∧ IsMarkovKernel (tokenReplaceKernel (L := 2) 2 (3 / 4) Q₀) ∧
      𝒳.Nonempty ∧ 𝒳 ≠ Set.univ ∧ P 0 ≠ P 1 ∧
      ProbabilityTheory.dobrushinCoeff (tokenReplaceKernel (L := 2) 2 (3 / 4) Q₀) ≤
        min ((1 - (3 / 4 : ℝ)) * (2 : ℕ)) 1 ∧
      etaT (tokenReplaceKernel (L := 2) 2 (3 / 4) Q₀) 𝒳 1 ≤ min ((1 - (3 / 4 : ℝ)) * 1) 1 ∧
      (∃ C : ℝ, C = min ((1 - (3 / 4 : ℝ)) * 1) 1 ∧
        ∀ (Q : Fin 2 → Kernel (Hamming (fun _ : Fin 2 ↦ Fin 3)) (Fin 2))
          [∀ θ, IsMarkovKernel (Q θ)],
          extrapUncertainty (perturbedClass Q (tokenReplaceKernel (L := 2) 2 (3 / 4) Q₀)) 𝒳 1 ≤
            2 * C) ∧
      extrapUncertainty (perturbedClass P (tokenReplaceKernel (L := 2) 2 (3 / 4) Q₀)) 𝒳 1 ≤
        2 * min ((1 - (3 / 4 : ℝ)) * 1) 1 := by
  let : MeasurableSpace (@Hamming (Fin 2) (fun _ ↦ Fin 3)) := ⊤
  have : DiscreteMeasurableSpace (@Hamming (Fin 2) (fun _ ↦ Fin 3)) := ⟨fun _ ↦ trivial⟩
  let Q₀ : Measure (Fin 3) := mixDirac (1 / 2) 1 2
  have : IsProbabilityMeasure Q₀ := isProb_mix (1 : Fin 3) 2
  let x₀ : Hamming (fun _ : Fin 2 ↦ Fin 3) := Hamming.toHamming ![0, 0]
  let x₁ : Hamming (fun _ : Fin 2 ↦ Fin 3) := Hamming.toHamming ![0, 1]
  let 𝒳 : Set (Hamming (fun _ : Fin 2 ↦ Fin 3)) := {x₀, x₁}
  let P : Fin 2 → Kernel (Hamming (fun _ : Fin 2 ↦ Fin 3)) (Fin 2)
    | 0 => iteKernel {x₀} MeasurableSet.of_discrete (Measure.dirac 0) (Measure.dirac 1)
    | 1 => iteKernel {x₀} MeasurableSet.of_discrete (Measure.dirac 1) (Measure.dirac 0)
  have hMP : ∀ θ, IsMarkovKernel (P θ) | 0 | 1 => isMarkov_ite
  have : ∀ θ, IsMarkovKernel (P θ) := hMP
  obtain ⟨C, hC_eq, hC_le⟩ := prop_extrap_synonym_full (L := 2) (𝓥 := Fin 2) (Θ := Fin 2)
    (𝒳 := 𝒳) (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1) Q₀
    ⟨x₀, Set.mem_insert _ _⟩ (zero_le_one : (0 : ℝ) ≤ 1)
  exact ⟨P, Q₀, 𝒳, hMP, inferInstance,
    isMarkovKernel_tokenReplaceKernel (L := 2) 2 (by norm_num) (by norm_num) Q₀,
    ⟨x₀, Set.mem_insert _ _⟩, hamming2_pair_ne_univ rfl rfl,
    kernel_ne_of_real_zero x₀ (by simp [P, iteKernel, x₀]),
    dobrushinCoeff_tokenReplaceKernel_full_le (L := 2) (by norm_num) (by norm_num) Q₀,
    etaT_tokenReplaceKernel_full_le (L := 2) (by norm_num) (by norm_num) Q₀
      ⟨x₀, Set.mem_insert _ _⟩ zero_le_one, ⟨C, hC_eq, hC_le⟩, hC_eq ▸ hC_le P⟩

end JointNonVacuityWitnesses

section CounterexamplesAndDisproofs

/-- **Counterexample to un-doubled Theorem S6(i) (`thm: extrap_perturb`)**: exhibits Markov
kernels `P : Fin 2 → Kernel ℝ (Fin 2)` and `T : Kernel ℝ ℝ` with `𝒳 = {0}` and `δ = 1` such that
`etaT T 𝒳 1 = 1 / 2` while `extrapUncertainty (perturbedClass P T) 𝒳 1 = 1 > etaT T 𝒳 1`,
confirming sharpness of `2`. -/
theorem counterexample_thm4_i_factor :
    ∃ (P : Fin 2 → Kernel ℝ (Fin 2)) (T : Kernel ℝ ℝ) (𝒳 : Set ℝ),
      (∀ θ, IsMarkovKernel (P θ)) ∧ IsMarkovKernel T ∧ 𝒳.Nonempty ∧
      (∀ x ∈ 𝒳, tvMetric (perturbedKernel P T 0 x) (perturbedKernel P T 1 x) = 0) ∧
      etaT T 𝒳 1 = 1 / 2 ∧ extrapUncertainty (perturbedClass P T) 𝒳 1 = 1 ∧
      etaT T 𝒳 1 < extrapUncertainty (perturbedClass P T) 𝒳 1 ∧
      extrapUncertainty (perturbedClass P T) 𝒳 1 ≤ 2 * etaT T 𝒳 1 := by
  let P : Fin 2 → Kernel ℝ (Fin 2)
    | 0 => iteKernel (Set.Iic 0) measurableSet_Iic (Measure.dirac 0) (Measure.dirac 1)
    | 1 => iteKernel (Set.Iic 0) measurableSet_Iic (Measure.dirac 1) (Measure.dirac 0)
  let T : Kernel ℝ ℝ := iteKernel (Set.Iic 0) measurableSet_Iic
    (mixDirac (1 / 2) 0 1) (Measure.dirac 1)
  let 𝒳 : Set ℝ := {0}; have hMP : ∀ θ, IsMarkovKernel (P θ) | 0 | 1 => isMarkov_ite
  have : ∀ θ, IsMarkovKernel (P θ) := hMP; have : IsMarkovKernel (P 0) := hMP 0
  have : IsMarkovKernel (P 1) := hMP 1; have : IsMarkovKernel T := isMarkov_ite (isProb_mix _ _)
  have hT0 : T 0 = mixDirac (1 / 2 : ℝ) (0 : ℝ) 1 := iteKernel_of_mem le_rfl
  have hT1 : T 1 = Measure.dirac 1 := iteKernel_of_notMem (by norm_num)
  have htv_01 : tvMetric (T 0) (T 1) = 1 / 2 := by
    rw [tvMetric_comm, hT1, tvMetric_def, MeasureTheory.normTvDist_dirac_left, hT0,
      mixDirac_real (by norm_num) (by norm_num) 0 1 (measurableSet_singleton 1)]; simp
  have hd1 : supportDist (1 : ℝ) 𝒳 ≤ 1 := by simp [𝒳, supportDist_def, Metric.infDist_singleton]
  have heta : etaT T 𝒳 1 = 1 / 2 := le_antisymm (by
      rw [etaT_def]; refine Real.iSup_le (fun x' ↦ ?_) (by norm_num)
      by_cases hx' : supportDist x' 𝒳 ≤ 1
      · rw [ciSup_pos hx']
        refine (ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact tvMetric_nonneg _ _⟩
          ⟨0, Set.mem_singleton 0⟩).trans ?_
        by_cases hx0 : x' ≤ 0
        · rw [show T x' = T 0 from (iteKernel_of_mem hx0).trans hT0.symm, tvMetric_self]; norm_num
        · rw [show T x' = T 1 from (iteKernel_of_notMem hx0).trans hT1.symm, htv_01]
      · simp [hx']) (htv_01 ▸ etaT_singleton_ge T hd1)
  have hpert_0 (θ : Fin 2) : (perturbedKernel P T θ 0).real {0} = 1 / 2 := by
    rw [perturbedKernel_mixDirac_real_zero P T θ (by norm_num) (by norm_num) hT0]
    fin_cases θ <;> dsimp [P] <;>
      rw [iteKernel_of_mem le_rfl, iteKernel_of_notMem (by norm_num)] <;>
      simp [measureReal_def]; norm_num
  have hEq : ∀ x ∈ 𝒳, tvMetric (perturbedKernel P T 0 x) (perturbedKernel P T 1 x) = 0 :=
    fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx, tvMetric_fin2_eq, hpert_0 0, hpert_0 1]; norm_num
  have hpert_1 (θ : Fin 2) :
      (perturbedKernel P T θ 1).real {0} = if θ = 0 then (0 : ℝ) else 1 := by
    rw [perturbedKernel_real_apply_set P T θ 1 (measurableSet_singleton 0), hT1, integral_dirac]
    fin_cases θ <;> · dsimp [P]; rw [iteKernel_of_notMem (by norm_num)]; simp
  have hU := extrapUncertainty_perturbed_eq_one P T hd1 hEq
    (by rw [tvMetric_fin2_eq, hpert_1 0, hpert_1 1]; norm_num)
  exact ⟨P, T, 𝒳, hMP, inferInstance, ⟨0, Set.mem_singleton 0⟩, hEq, heta, hU,
    by linarith, by linarith⟩

/-- **Counterexample to literal per-model `AssumpSPLiteral` in Theorem S8
(`thm: extrap_class_charac`)**: on `𝓧 = ℝ`, `𝒳 = {0, 1}`, and `Θ = Fin 2`, `P θ = g θ ∘ₖ T θ`
satisfies `AssumpSPLiteral T 𝒳` and agrees on `𝒳`, yet `tvMetric (P 0 2) (P 1 2) = 1`
(`¬ IsExtrapolable (Set.range P) 𝒳`, `¬ AssumpSPShared T 𝒳`). -/
theorem counterexample_thm6_assumpSPLiteral :
    ∃ (P g : Fin 2 → Kernel ℝ (Fin 2)) (T : Fin 2 → Kernel ℝ ℝ) (𝒳 : Set ℝ),
      (∀ θ, IsMarkovKernel (P θ)) ∧ (∀ θ, IsMarkovKernel (g θ)) ∧
      (∀ θ, IsMarkovKernel (T θ)) ∧ (∀ θ, P θ = g θ ∘ₖ T θ) ∧ 𝒳 = {0, 1} ∧
      AssumpSPLiteral T 𝒳 ∧ ¬ AssumpSPShared T 𝒳 ∧ (∀ x ∈ 𝒳, P 0 x = P 1 x) ∧
      tvMetric (P 0 2) (P 1 2) = 1 ∧ ¬ IsExtrapolable (Set.range P) 𝒳 := by
  let hm : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton (1 : ℝ))
  let T : Fin 2 → Kernel ℝ ℝ := fun θ ↦
    ⟨fun x ↦ if x ∈ ({0, 1} : Set ℝ) then Measure.dirac x
      else Measure.dirac (if θ = 0 then (0 : ℝ) else 1),
     Measurable.ite hm Kernel.id.measurable measurable_const⟩
  let g : Fin 2 → Kernel ℝ (Fin 2) := fun _ ↦
    iteKernel {0} (measurableSet_singleton 0) (Measure.dirac 0) (Measure.dirac 1)
  let P : Fin 2 → Kernel ℝ (Fin 2) := fun θ ↦ g θ ∘ₖ T θ; let 𝒳 : Set ℝ := {0, 1}
  have hMT : ∀ θ : Fin 2, IsMarkovKernel (T θ) := fun θ ↦
    ⟨fun x ↦ by dsimp [T]; split_ifs <;> infer_instance⟩
  have hMg : ∀ θ : Fin 2, IsMarkovKernel (g θ) := fun _ ↦ isMarkov_ite
  have hMP : ∀ θ : Fin 2, IsMarkovKernel (P θ) := fun θ ↦ by
    have _ := hMg θ; have _ := hMT θ; dsimp [P]; infer_instance
  have hT_mem (θ x) (hx : x ∈ 𝒳) : T θ x = Measure.dirac x := by
    dsimp [T]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hT_out (θ x) (hx : x ∉ 𝒳) : T θ x = Measure.dirac (if θ = 0 then (0 : ℝ) else 1) := by
    dsimp [T]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hSP_lit : AssumpSPLiteral T 𝒳 := by
    rw [assumpSPLiteral_iff]; intro δ _ x' _ θ
    by_cases hx' : x' ∈ 𝒳
    · exact ⟨x', hx', rfl⟩
    · fin_cases θ
      · exact ⟨0, by simp [𝒳], (hT_out 0 x' hx').trans (hT_mem 0 0 (by simp [𝒳])).symm⟩
      · exact ⟨1, by simp [𝒳], (hT_out 1 x' hx').trans (hT_mem 1 1 (by simp [𝒳])).symm⟩
  have hnot_shared : ¬ AssumpSPShared T 𝒳 := fun hSP ↦ by
    have h2 : supportDist (2 : ℝ) 𝒳 ≤ 1 := by
      rw [supportDist_def]
      exact (Metric.infDist_le_dist_of_mem (by simp [𝒳] : (1 : ℝ) ∈ 𝒳)).trans
        (by norm_num [Real.dist_eq])
    obtain ⟨x₀, hx₀, hT⟩ := (assumpSPShared_iff T 𝒳).mp hSP 1 zero_lt_one 2 h2
    rcases hx₀ with rfl | rfl
    · have hT1 := congrArg (fun μ : Measure ℝ ↦ μ {1}) (hT 1)
      rw [hT_out 1 2 (by simp [𝒳]), hT_mem 1 0 (by simp [𝒳])] at hT1; simp at hT1
    · have hT0 := congrArg (fun μ : Measure ℝ ↦ μ {0}) (hT 0)
      rw [hT_out 0 2 (by simp [𝒳]), hT_mem 0 1 (by simp [𝒳])] at hT0; simp at hT0
  have hP_𝒳 : ∀ x ∈ 𝒳, P 0 x = P 1 x := fun x hx ↦ by
    rw [show P 0 x = (T 0 x).bind (g 0) by rfl, show P 1 x = (T 1 x).bind (g 1) by rfl,
      hT_mem 0 x hx, hT_mem 1 x hx, Measure.dirac_bind (g 0).measurable]
  have htv2 : tvMetric (P 0 2) (P 1 2) = 1 := by
    rw [show P 0 2 = (T 0 2).bind (g 0) by rfl, show P 1 2 = (T 1 2).bind (g 1) by rfl,
      hT_out 0 2 (by simp [𝒳]), hT_out 1 2 (by simp [𝒳]), Measure.dirac_bind (g 0).measurable,
      Measure.dirac_bind (g 1).measurable]
    dsimp [g, iteKernel]; rw [ite_eq_left_iff.mpr (by simp), ite_eq_right_iff.mpr (by simp),
      tvMetric_def, MeasureTheory.normTvDist_dirac_left]; simp
  have hnot_extrap : ¬ IsExtrapolable (Set.range P) 𝒳 := fun hextrap ↦ by
    have hall := (isExtrapolable_iff (by rintro Q ⟨θ, rfl⟩; exact hMP θ) 𝒳).mp hextrap
      (P 0) ⟨0, rfl⟩ (P 1) ⟨1, rfl⟩ (fun x hx ↦ by rw [hP_𝒳 x hx, tvMetric_self]) 2
    rw [htv2] at hall; norm_num at hall
  exact ⟨P, g, T, 𝒳, hMP, hMg, hMT, fun _ ↦ rfl, rfl, hSP_lit, hnot_shared, hP_𝒳,
    htv2, hnot_extrap⟩

/-- **Counterexample to the proof identity in Proposition S3 (`prop: propF1_engression`)**: for
`θ = (0, 0, 0)`, `x = 1`, `β = 1`, `η = 1`, `ξ = 0`, we have
`quadPoly θ (x + η) + β * x + ξ = 1 ≠ 2 = quadPoly (θ.1, θ.2.1 + β, θ.2.2) (x + η) + ξ`, and
under `gaussianReal 0 1`, the induced laws have distinct centered second moments (`∫ z^2` vs
`2 * ∫ z^2`). -/
theorem counterexample_prop2_proof_identity :
    let θ : ℝ × ℝ × ℝ := (0, 0, 0); let x : ℝ := 1; let β : ℝ := 1
    let η : ℝ := 1; let ξ : ℝ := 0
    let μ_η : Measure ℝ := gaussianReal 0 1; let μ_ξ : Measure ℝ := gaussianReal 0 1
    quadPoly θ (x + η) + β * x + ξ = 1 ∧
      quadPoly (θ.1, θ.2.1 + β, θ.2.2) (x + η) + ξ = 2 ∧
      quadPoly θ (x + η) + β * x + ξ ≠ quadPoly (θ.1, θ.2.1 + β, θ.2.2) (x + η) + ξ ∧
      IsProbabilityMeasure μ_η ∧ IsProbabilityMeasure μ_ξ ∧ μ_η.map (-·) = μ_η ∧
      μ_ξ.map (-·) = μ_ξ ∧ MemLp (id : ℝ → ℝ) 2 μ_η ∧ MemLp (id : ℝ → ℝ) 2 μ_ξ ∧
      (∀ R : ℝ, 0 < μ_η {z : ℝ | R ≤ |z|}) ∧ (∀ R : ℝ, 0 < μ_ξ {z : ℝ | R ≤ |z|}) ∧
      engressLaw μ_η μ_ξ (θ, β) x ≠ engressLaw μ_η μ_ξ ((θ.1, θ.2.1 + β, θ.2.2), 0) x := by
  let θ : ℝ × ℝ × ℝ := (0, 0, 0); let x : ℝ := 1; let β : ℝ := 1
  let η : ℝ := 1; let ξ : ℝ := 0; let μ : Measure ℝ := gaussianReal 0 1
  obtain ⟨hsymm, hL2, hunbdd⟩ := gaussianReal_0_1_props
  have h1 : quadPoly θ (x + η) + β * x + ξ = 1 := by simp [θ, x, β, η, ξ, quadPoly_apply]
  have h2 : quadPoly (θ.1, θ.2.1 + β, θ.2.2) (x + η) + ξ = 2 := by
    simp [θ, x, β, η, ξ, quadPoly_apply]; norm_num
  have hlaw_ne : engressLaw μ μ (θ, β) x ≠
      engressLaw μ μ ((θ.1, θ.2.1 + β, θ.2.2), 0) x := fun h ↦ by
    have hid : Integrable (fun z : ℝ ↦ z) μ := hL2.integrable (by norm_num)
    have hsq : Integrable (fun z : ℝ ↦ z ^ 2) μ :=
      (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mp hL2
    have hsq_pos := integral_sq_pos_of_unbounded_support hL2 hunbdd
    have hc : Continuous fun y : ℝ ↦ (y - 1) ^ 2 := by fun_prop
    have hsq1 : ∫ y, (y - 1) ^ 2 ∂engressLaw μ μ (θ, β) x = ∫ z, z ^ 2 ∂μ := by
      rw [engressLaw_def, integral_map (by simp only [θ, x, β, quadPoly_apply]; fun_prop :
          Measurable _).aemeasurable hc.aestronglyMeasurable,
        show (fun z : ℝ × ℝ ↦ (quadPoly θ (x + z.1) + β * x + z.2 - 1) ^ 2) =
          fun z : ℝ × ℝ ↦ z.2 ^ 2 from funext fun ⟨_, _⟩ ↦ by simp [θ, x, β, quadPoly_apply],
        integral_prod _ (hsq.comp_snd μ)]; simp
    have h1i : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (μ.prod μ) := hsq.comp_fst μ
    have h2i : Integrable (fun z : ℝ × ℝ ↦ 2 * (z.1 * z.2)) (μ.prod μ) :=
      (hid.mul_prod hid).const_mul 2
    have h3i : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (μ.prod μ) := hsq.comp_snd μ
    have hsq2 : ∫ y, (y - 1) ^ 2 ∂engressLaw μ μ ((θ.1, θ.2.1 + β, θ.2.2), 0) x =
        2 * ∫ z, z ^ 2 ∂μ := by
      rw [engressLaw_def, integral_map (by simp only [θ, x, β, quadPoly_apply]; fun_prop :
          Measurable _).aemeasurable hc.aestronglyMeasurable,
        show (fun z : ℝ × ℝ ↦ (quadPoly (θ.1, θ.2.1 + β, θ.2.2) (x + z.1) + 0 * x +
          z.2 - 1) ^ 2) = fun z : ℝ × ℝ ↦ z.1 ^ 2 + 2 * (z.1 * z.2) + z.2 ^ 2 from
          funext fun ⟨_, _⟩ ↦ by simp only [θ, x, β, quadPoly_apply]; ring,
        integral_add (f := fun z : ℝ × ℝ ↦ z.1 ^ 2 + 2 * (z.1 * z.2))
          (g := fun z : ℝ × ℝ ↦ z.2 ^ 2) (h1i.add h2i) h3i,
        integral_add (f := fun z : ℝ × ℝ ↦ z.1 ^ 2) (g := fun z : ℝ × ℝ ↦ 2 * (z.1 * z.2))
          h1i h2i,
        integral_const_mul, integral_prod _ h1i, integral_prod _ h3i,
        integral_prod_mul (f := fun z : ℝ ↦ z) (g := fun z : ℝ ↦ z)]
      simp [show ∫ z, z ∂μ = 0 by simp [μ]]; ring
    linarith [congrArg (fun ρ : Measure ℝ ↦ ∫ y, (y - 1) ^ 2 ∂ρ) h]
  exact ⟨h1, h2, by linarith, inferInstance, inferInstance, hsymm, hsymm, hL2, hL2,
    hunbdd, hunbdd, hlaw_ne⟩

/-- **Counterexample to the un-doubled Lipschitz TV remark (`main_v3_arxiv.tex:1817`)**: on
`Hamming (fun _ : Fin 1 ↦ Fin 3)` with `T := tokenReplaceKernel (L := 1) 1 (1 / 2)
(Measure.dirac 2)` (`(1 / 2)`-Lipschitz in `tvMetric`), `𝒳 = {Hamming.toHamming ![0]}`, and
`δ = 1`, perturbed models agree on `𝒳` yet `extrapUncertainty = 1 > (1 / 2) * 1`. -/
theorem counterexample_lipschitz_tv_factor :
    let : MeasurableSpace (@Hamming (Fin 1) (fun _ ↦ Fin 3)) := ⊤
    have : DiscreteMeasurableSpace (@Hamming (Fin 1) (fun _ ↦ Fin 3)) := ⟨fun _ ↦ trivial⟩
    ∃ (P : Fin 2 → Kernel (Hamming (fun _ : Fin 1 ↦ Fin 3)) (Fin 2))
      (𝒳 : Set (Hamming (fun _ : Fin 1 ↦ Fin 3))) (hMP : ∀ θ, IsMarkovKernel (P θ)),
      let : ∀ θ, IsMarkovKernel (P θ) := hMP
      let T := tokenReplaceKernel (L := 1) 1 (1 / 2) (Measure.dirac (2 : Fin 3))
      IsMarkovKernel T ∧ 𝒳.Nonempty ∧ 𝒳 ≠ Set.univ ∧ P 0 ≠ P 1 ∧
      (∀ x y, tvMetric (T x) (T y) ≤ (1 / 2 : ℝ) * dist x y) ∧
      (∀ x ∈ 𝒳, tvMetric (perturbedKernel P T 0 x) (perturbedKernel P T 1 x) = 0) ∧
      extrapUncertainty (perturbedClass P T) 𝒳 1 = 1 ∧
      (1 / 2 : ℝ) * 1 < extrapUncertainty (perturbedClass P T) 𝒳 1 ∧
      extrapUncertainty (perturbedClass P T) 𝒳 1 ≤ 2 * (1 / 2 : ℝ) * 1 := by
  let : MeasurableSpace (@Hamming (Fin 1) (fun _ ↦ Fin 3)) := ⊤
  have : DiscreteMeasurableSpace (@Hamming (Fin 1) (fun _ ↦ Fin 3)) := ⟨fun _ ↦ trivial⟩
  let x₀ : Hamming (fun _ : Fin 1 ↦ Fin 3) := Hamming.toHamming ![0]
  let x₁ : Hamming (fun _ : Fin 1 ↦ Fin 3) := Hamming.toHamming ![1]
  let x₂ : Hamming (fun _ : Fin 1 ↦ Fin 3) := Hamming.toHamming ![2]
  have hxne (a : Fin 3) (ha : a ≠ 0) : Hamming.toHamming ![a] ≠ x₀ := fun h ↦
    ha (by simpa [x₀] using congrArg (fun z ↦ Hamming.ofHamming z 0) h)
  have hx10 : x₁ ≠ x₀ := hxne 1 (by decide); have hx20 : x₂ ≠ x₀ := hxne 2 (by decide)
  let P : Fin 2 → Kernel (Hamming (fun _ : Fin 1 ↦ Fin 3)) (Fin 2)
    | 0 => iteKernel {x₀} MeasurableSet.of_discrete (Measure.dirac 0) (Measure.dirac 1)
    | 1 => iteKernel {x₀} MeasurableSet.of_discrete (Measure.dirac 1) (Measure.dirac 0)
  let Q₀ : Measure (Fin 3) := Measure.dirac 2
  let T := tokenReplaceKernel (L := 1) 1 (1 / 2) Q₀; let 𝒳 : Set _ := {x₀}
  have hMP : ∀ θ, IsMarkovKernel (P θ) | 0 | 1 => isMarkov_ite
  have : ∀ θ, IsMarkovKernel (P θ) := hMP; have : IsMarkovKernel (P 0) := hMP 0
  have : IsMarkovKernel (P 1) := hMP 1
  have : IsMarkovKernel T :=
    isMarkovKernel_tokenReplaceKernel (L := 1) 1 (by norm_num) (by norm_num) Q₀
  have hT_x (a : Fin 3) : T (Hamming.toHamming ![a]) =
      mixDirac (1 - 1 / 2 : ℝ) (Hamming.toHamming ![a]) x₂ := by
    rw [show T = tokenReplaceKernel (L := 1) 1 (1 / 2) Q₀ from rfl,
      tokenReplaceKernel_full_eq_synonymKernel]
    exact synonymKernel1_eq_mixDirac (k := 3) (1 / 2) (by norm_num) (by norm_num)
      (fun _ ↦ Q₀) (a := a) (b := 2) rfl
  have hp_eval (θ : Fin 2) (a : Fin 3) :
      (perturbedKernel P T θ (Hamming.toHamming ![a])).real {0} =
        (1 / 2 : ℝ) * (P θ (Hamming.toHamming ![a])).real {0} +
          (1 / 2 : ℝ) * (P θ x₂).real {0} := by
    linarith [perturbedKernel_mixDirac_real_zero P T θ (p := 1 - 1 / 2)
      (by norm_num) (by norm_num) (hT_x a)]
  have hEq : ∀ x ∈ 𝒳, tvMetric (perturbedKernel P T 0 x) (perturbedKernel P T 1 x) = 0 :=
    fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx, tvMetric_fin2_eq, hp_eval 0 0, hp_eval 1 0]
      change |1 / 2 * (P 0 x₀).real {0} + 1 / 2 * (P 0 x₂).real {0} -
        (1 / 2 * (P 1 x₀).real {0} + 1 / 2 * (P 1 x₂).real {0})| = 0
      simp only [P, iteKernel_of_mem (Set.mem_singleton x₀),
        iteKernel_of_notMem (Set.notMem_singleton_iff.mpr hx20)]; simp
  have htv1 : tvMetric (perturbedKernel P T 0 x₁) (perturbedKernel P T 1 x₁) = 1 := by
    rw [tvMetric_fin2_eq, hp_eval 0 1, hp_eval 1 1]
    change |1 / 2 * (P 0 x₁).real {0} + 1 / 2 * (P 0 x₂).real {0} -
      (1 / 2 * (P 1 x₁).real {0} + 1 / 2 * (P 1 x₂).real {0})| = 1
    simp only [P, iteKernel_of_notMem (Set.notMem_singleton_iff.mpr hx10),
      iteKernel_of_notMem (Set.notMem_singleton_iff.mpr hx20)]; simp; norm_num
  have hd1 : supportDist x₁ 𝒳 ≤ 1 := by
    rw [supportDist_def, Metric.infDist_singleton]; exact hamming1_dist_le_one x₁ x₀
  have hU := extrapUncertainty_perturbed_eq_one P T hd1 hEq htv1
  have hLip (x y) : tvMetric (T x) (T y) ≤ (1 / 2 : ℝ) * dist x y := by
    have htv := tvMetric_tokenReplaceKernel_le (L := 1) 1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) Q₀ (x := x) (x' := y) (fun l hl ↦ by simp at hl)
    linarith [min_le_left ((1 - (1 / 2 : ℝ)) * dist x y) 1]
  exact ⟨P, 𝒳, hMP, inferInstance, ⟨x₀, Set.mem_singleton x₀⟩, singleton_ne_univ hx10,
    kernel_ne_of_real_zero x₀ (by simp [P, iteKernel, x₀]), hLip, hEq, hU,
    by linarith, by linarith⟩

/-- **Counterexample to Proposition 2 (`prop: extrap_synonym`, `main_v3_arxiv.tex:911–923`)
when `1 ≤ ℓ < L`**: on `Hamming (fun _ : Fin 2 ↦ Fin 2)` with `L = 2, ℓ = 1, β = 3 / 4`,
`Q₀ = Measure.dirac 0`, `𝒳 = {Hamming.toHamming ![0, 0]}`, `δ = 1`, we have
`dobrushinCoeff T = 1 > 1 / 4`, `etaT T 𝒳 1 = 1 > 1 / 4`, and
`extrapUncertainty (perturbedClass P T) 𝒳 1 = 1 > 1 / 2`. -/
theorem counterexample_prop2_partial_ell :
    let : MeasurableSpace (@Hamming (Fin 2) (fun _ ↦ Fin 2)) := ⊤
    have : DiscreteMeasurableSpace (@Hamming (Fin 2) (fun _ ↦ Fin 2)) := ⟨fun _ ↦ trivial⟩
    ∃ (P : Fin 2 → Kernel (Hamming (fun _ : Fin 2 ↦ Fin 2)) (Fin 2))
      (𝒳 : Set (Hamming (fun _ : Fin 2 ↦ Fin 2))) (hMP : ∀ θ, IsMarkovKernel (P θ)),
      let : ∀ θ, IsMarkovKernel (P θ) := hMP
      let T := tokenReplaceKernel (L := 2) 1 (3 / 4) (Measure.dirac (0 : Fin 2))
      IsMarkovKernel T ∧ 𝒳 = {Hamming.toHamming ![0, 0]} ∧ 𝒳 ≠ Set.univ ∧ P 0 ≠ P 1 ∧
      ProbabilityTheory.dobrushinCoeff T = 1 ∧
      min ((1 - (3 / 4 : ℝ)) * 1) 1 < ProbabilityTheory.dobrushinCoeff T ∧
      etaT T 𝒳 1 = 1 ∧ min ((1 - (3 / 4 : ℝ)) * 1) 1 < etaT T 𝒳 1 ∧
      (∀ x ∈ 𝒳, tvMetric (perturbedKernel P T 0 x) (perturbedKernel P T 1 x) = 0) ∧
      extrapUncertainty (perturbedClass P T) 𝒳 1 = 1 ∧
      2 * min ((1 - (3 / 4 : ℝ)) * 1) 1 < extrapUncertainty (perturbedClass P T) 𝒳 1 := by
  let : MeasurableSpace (@Hamming (Fin 2) (fun _ ↦ Fin 2)) := ⊤
  have : DiscreteMeasurableSpace (@Hamming (Fin 2) (fun _ ↦ Fin 2)) := ⟨fun _ ↦ trivial⟩
  let Q₀ : Measure (Fin 2) := Measure.dirac 0; let T := tokenReplaceKernel (L := 2) 1 (3 / 4) Q₀
  let x₀ : Hamming (fun _ : Fin 2 ↦ Fin 2) := Hamming.toHamming ![0, 0]
  let x₁ : Hamming (fun _ : Fin 2 ↦ Fin 2) := Hamming.toHamming ![1, 0]
  let 𝒳 : Set (Hamming (fun _ : Fin 2 ↦ Fin 2)) := {x₀}
  have hx10 : x₁ ≠ x₀ := fun h ↦ by
    have := congrArg (fun z ↦ Hamming.ofHamming z 0) h; simp [x₀, x₁] at this
  have hsite (c : Fin 2) :
      siteReplaceMeasure (3 / 4) (fun _ ↦ Q₀) 0 {c} = Measure.dirac 0 {c} := by
    rw [siteReplaceMeasure_apply, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hTx (a : Fin 2) :
      T (Hamming.toHamming ![a, 0]) = Measure.dirac (Hamming.toHamming ![a, 0]) := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [show T = tokenReplaceKernel (L := 2) 1 (3 / 4) Q₀ from rfl,
      tokenReplaceKernel_pi_singleton (L := 2) 1 (by norm_num) (by norm_num) Q₀,
      Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Hamming.ofHamming_toHamming, Matrix.cons_val_zero,
      Matrix.cons_val_one, show ¬(2 - 1 ≤ 0) by omega, show (2 - 1 ≤ 1) by omega, ↓reduceIte,
      hsite]
    by_cases hy : y = Hamming.toHamming ![a, 0]
    · subst hy; simp
    · rw [Measure.dirac_apply' _ (measurableSet_singleton y),
        Set.indicator_of_notMem (Ne.symm hy)]
      have hne : Hamming.ofHamming y 0 ≠ a ∨ Hamming.ofHamming y 1 ≠ 0 := by
        by_contra! h
        exact hy (Hamming.ofHamming.injective (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2]))
      rcases hne with h | h <;> simp [Measure.dirac_apply' _ (measurableSet_singleton _), h.symm]
  have hTx₀ : T x₀ = Measure.dirac x₀ := hTx 0; have hTx₁ : T x₁ = Measure.dirac x₁ := hTx 1
  have : IsMarkovKernel T :=
    isMarkovKernel_tokenReplaceKernel (L := 2) 1 (by norm_num) (by norm_num) Q₀
  have htv_T : tvMetric (T x₀) (T x₁) = 1 := by
    rw [hTx₀, hTx₁, tvMetric_def, MeasureTheory.normTvDist_dirac_dirac_of_ne hx10.symm]
  have hdob : ProbabilityTheory.dobrushinCoeff T = 1 := le_antisymm
    (dobrushinCoeff_le_of_forall zero_le_one fun _ _ ↦ tvMetric_le_one _ _)
    (htv_T ▸ tvMetric_le_dobrushinCoeff T x₀ x₁)
  have hd1 : supportDist x₁ 𝒳 ≤ 1 := by
    rw [supportDist_def, Metric.infDist_singleton, Hamming.dist_eq_hammingDist,
      (by decide : hammingDist (Hamming.ofHamming x₁) (Hamming.ofHamming x₀) = 1)]; norm_num
  have heta : etaT T 𝒳 1 = 1 := le_antisymm (etaT_le_one T ⟨x₀, Set.mem_singleton x₀⟩ 1)
    (by have := etaT_singleton_ge T (hd1 : supportDist x₁ {x₀} ≤ 1); linarith [htv_T])
  let P : Fin 2 → Kernel (Hamming (fun _ : Fin 2 ↦ Fin 2)) (Fin 2)
    | 0 => Kernel.const _ (Measure.dirac 0)
    | 1 => iteKernel {x₀} MeasurableSet.of_discrete (Measure.dirac 0) (Measure.dirac 1)
  have hMP : ∀ θ, IsMarkovKernel (P θ) | 0 => by dsimp [P]; infer_instance | 1 => isMarkov_ite
  have : ∀ θ, IsMarkovKernel (P θ) := hMP; have : IsMarkovKernel (P 0) := hMP 0
  have : IsMarkovKernel (P 1) := hMP 1
  have hp0 (θ : Fin 2) : perturbedKernel P T θ x₀ = Measure.dirac 0 := by
    rw [perturbedKernel_apply, hTx₀, Measure.dirac_bind (P θ).measurable]
    fin_cases θ <;> simp [P, iteKernel]
  have hp1 (θ : Fin 2) : perturbedKernel P T θ x₁ = Measure.dirac θ := by
    rw [perturbedKernel_apply, hTx₁, Measure.dirac_bind (P θ).measurable]
    fin_cases θ <;> [simp [P]; (dsimp [P]; rw [iteKernel_of_notMem (by simp [hx10])])]
  have hEq : ∀ x ∈ 𝒳, tvMetric (perturbedKernel P T 0 x) (perturbedKernel P T 1 x) = 0 :=
    fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx, hp0 0, hp0 1, tvMetric_self]
  have hU := extrapUncertainty_perturbed_eq_one P T hd1 hEq
    (by rw [hp1 0, hp1 1, tvMetric_def, MeasureTheory.normTvDist_dirac_dirac_of_ne (by decide)])
  exact ⟨P, 𝒳, hMP, inferInstance, rfl, singleton_ne_univ hx10,
    kernel_ne_of_real_zero x₁ (by simp [P, iteKernel, hx10]), hdob, by rw [hdob]; norm_num, heta,
    by rw [heta]; norm_num, hEq, hU, by rw [hU]; norm_num⟩

/-- **Disproof of the final claim of Proposition 2 (`prop: extrap_synonym`,
`main_v3_arxiv.tex:921–922`)**: for every `1 ≤ ℓ ≤ L` and `β ∈ (0, 1)`, there exist `Q₀`,
nonempty strict `𝒳 ⊂ Hamming (Fin L → Fin 2)`, and `P 0 ≠ P 1` with `Q₀` supported outside `𝒳`
and `tokenReplaceKernel ℓ β Q₀` assigning positive mass outside `𝒳`, yet `¬ AssumpUI P T 𝒳`. -/
theorem disproof_prop_extrap_synonym_assumpUI :
    ∀ (L ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ L → ∀ (β : ℝ), 0 < β → β < 1 →
      let : MeasurableSpace (@Hamming (Fin L) (fun _ ↦ Fin 2)) := ⊤
      have : DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ Fin 2)) := ⟨fun _ ↦ trivial⟩
      ∃ (Q₀ : Measure (Fin 2)) (𝒳 : Set (Hamming (fun _ : Fin L ↦ Fin 2)))
        (P : Fin 2 → Kernel (Hamming (fun _ : Fin L ↦ Fin 2)) (Fin 2))
        (hMP : ∀ θ, IsMarkovKernel (P θ)), let : ∀ θ, IsMarkovKernel (P θ) := hMP
        IsProbabilityMeasure Q₀ ∧ IsMarkovKernel (tokenReplaceKernel (L := L) ℓ β Q₀) ∧
        𝒳.Nonempty ∧ 𝒳 ≠ Set.univ ∧
        (∀ v, 0 < Q₀ {v} → ∀ x ∈ 𝒳, ∀ l : Fin L, Hamming.ofHamming x l ≠ v) ∧
        (∀ x ∈ 𝒳, 0 < tokenReplaceKernel (L := L) ℓ β Q₀ x 𝒳ᶜ) ∧
        P 0 ≠ P 1 ∧ ¬ AssumpUI P (tokenReplaceKernel (L := L) ℓ β Q₀) 𝒳 := by
  intro L ℓ hℓ₁ hℓL β hβ₀ hβ₁
  let : MeasurableSpace (@Hamming (Fin L) (fun _ ↦ Fin 2)) := ⊤
  have : DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ Fin 2)) := ⟨fun _ ↦ trivial⟩
  let x₀ : Hamming (fun _ : Fin L ↦ Fin 2) := Hamming.toHamming (fun _ ↦ 0)
  let x₁ : Hamming (fun _ : Fin L ↦ Fin 2) := Hamming.toHamming (fun _ ↦ 1)
  have hx01 : x₁ ≠ x₀ := fun h ↦ by
    have h0 := congrArg (fun z ↦ Hamming.ofHamming z ⟨0, by omega⟩) h; simp [x₀, x₁] at h0
  let 𝒳 : Set _ := {x₀}; let Q₀ : Measure (Fin 2) := Measure.dirac 1
  let T := tokenReplaceKernel (L := L) ℓ β Q₀
  have hMT : IsMarkovKernel T := isMarkovKernel_tokenReplaceKernel ℓ hβ₀.le hβ₁.le Q₀
  have : IsMarkovKernel T := hMT; let q : ℝ := (1 - β) ^ ℓ
  have hq_pos : 0 < q := pow_pos (sub_pos.mpr hβ₁) ℓ
  have hq_lt : q < 1 := pow_lt_one₀ (sub_nonneg.mpr hβ₁.le) (by linarith) (by omega)
  let ε : ℝ := (1 / 4 : ℝ) * (1 - q); let η : ℝ := (1 / 4 : ℝ) * q
  have ⟨hε0, hε1⟩ : 0 < ε ∧ ε < 1 / 4 := by dsimp [ε]; constructor <;> linarith
  have ⟨hη0, hη1⟩ : 0 < η ∧ η < 1 / 4 := by dsimp [η]; constructor <;> linarith
  let P : Fin 2 → Kernel (Hamming (fun _ : Fin L ↦ Fin 2)) (Fin 2)
    | 0 => iteKernel {x₀} MeasurableSet.of_discrete
        (mixDirac (1 / 2 + ε) 0 1) (mixDirac (1 / 2 - η) 0 1)
    | 1 => iteKernel {x₀} MeasurableSet.of_discrete
        (mixDirac (1 / 2 - ε) 0 1) (mixDirac (1 / 2 + η) 0 1)
  have hMP : ∀ θ, IsMarkovKernel (P θ)
    | 0 | 1 => isMarkov_ite (isProb_mix _ _ (by linarith) (by linarith))
        (isProb_mix _ _ (by linarith) (by linarith))
  have : ∀ θ, IsMarkovKernel (P θ) := hMP; have : IsMarkovKernel (P 0) := hMP 0
  have : IsMarkovKernel (P 1) := hMP 1
  have hTx₀ : T x₀ {x₀} = ENNReal.ofReal q := by
    rw [show T = tokenReplaceKernel (L := L) ℓ β Q₀ from rfl,
      tokenReplaceKernel_pi_singleton ℓ hβ₀.le hβ₁.le Q₀]
    simp_rw [show ∀ l : Fin L, (if L - ℓ ≤ l.1 then siteReplaceMeasure β (fun _ ↦ Q₀)
        (Hamming.ofHamming x₀ l) else Measure.dirac (Hamming.ofHamming x₀ l))
        {Hamming.ofHamming x₀ l} = if L - ℓ ≤ l.1 then ENNReal.ofReal (1 - β) else 1 from
      fun l ↦ by split_ifs <;> simp [x₀, siteReplaceMeasure_apply, Q₀], Finset.prod_ite,
      Finset.prod_const, one_pow, mul_one]
    have hIm : (Finset.univ.filter fun l : Fin L ↦ L - ℓ ≤ l.1).image Fin.val =
        Finset.Ico (L - ℓ) L := by
      ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico]
      exact ⟨by rintro ⟨l, hl, rfl⟩; exact ⟨hl, l.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨k, h2⟩, h1, rfl⟩⟩
    rw [show (Finset.univ.filter fun l : Fin L ↦ L - ℓ ≤ l.1).card = ℓ by
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hIm, Nat.card_Ico]; omega,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr hβ₁.le)]
  have hTx₀_compl : ∀ x ∈ 𝒳, 0 < T x 𝒳ᶜ := fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx, show 𝒳ᶜ = ({x₀}ᶜ : Set _) from rfl,
      measure_compl (measurableSet_singleton x₀) (measure_ne_top _ _), measure_univ, hTx₀]
    exact tsub_pos_iff_lt.mpr (ENNReal.ofReal_lt_one.mpr hq_lt)
  have hP_ind {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (y) :
      (iteKernel {x₀} MeasurableSet.of_discrete (mixDirac a (0 : Fin 2) 1)
        (mixDirac b 0 1) y).real {0} = ({x₀} : Set _).indicator (fun _ ↦ a - b) y + b := by
    by_cases hy : y = x₀ <;>
      [rw [hy, Set.indicator_of_mem rfl, iteKernel_of_mem rfl,
        mixDirac_real_singleton_left ha0 ha1 (by decide : (0 : Fin 2) ≠ 1)];
       rw [Set.indicator_of_notMem hy, iteKernel_of_notMem hy,
        mixDirac_real_singleton_left hb0 hb1 (by decide : (0 : Fin 2) ≠ 1)]] <;> ring
  have hP0_real (y) : (P 0 y).real {0} =
      ({x₀} : Set _).indicator (fun _ ↦ ε + η) y + (1 / 2 - η) := by
    dsimp [P]; rw [hP_ind (by linarith) (by linarith) (by linarith) (by linarith) y]; ring
  have hP1_real (y) : (P 1 y).real {0} =
      ({x₀} : Set _).indicator (fun _ ↦ -(ε + η)) y + (1 / 2 + η) := by
    dsimp [P]; rw [hP_ind (by linarith) (by linarith) (by linarith) (by linarith) y]; ring
  have hpert (θ : Fin 2) : (perturbedKernel P T θ x₀).real {0} = 1 / 2 := by
    rw [perturbedKernel_real_apply_set P T θ x₀ (measurableSet_singleton 0)]
    have hstep (a b : ℝ) (hfun : ∀ y, (P θ y).real {0} =
        ({x₀} : Set _).indicator (fun _ ↦ a) y + b) (hab : q * a + b = 1 / 2) :
        ∫ y, (P θ y).real {0} ∂T x₀ = 1 / 2 := by
      simp_rw [hfun]
      rw [integral_add ((integrable_const _).indicator (measurableSet_singleton x₀))
          (integrable_const _), integral_indicator (measurableSet_singleton x₀),
        setIntegral_const, smul_eq_mul, show (T x₀).real {x₀} = q by
          rw [measureReal_def, hTx₀, ENNReal.toReal_ofReal hq_pos.le],
        integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_mul, hab]
    match θ with
    | 0 => exact hstep (ε + η) (1 / 2 - η) hP0_real (by dsimp [ε, η]; ring)
    | 1 => exact hstep (-(ε + η)) (1 / 2 + η) hP1_real (by dsimp [ε, η]; ring)
  have hEq : ∀ x ∈ 𝒳, tvMetric (perturbedKernel P T 0 x) (perturbedKernel P T 1 x) = 0 :=
    fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx, tvMetric_fin2_eq, hpert 0, hpert 1]; norm_num
  have hnotUI : ¬ AssumpUI P T 𝒳 := fun hUI ↦ by
    have h0 := (assumpUI_iff P T 𝒳).mp hUI 0 1 hEq x₀ (Set.mem_singleton x₀)
    rw [tvMetric_fin2_eq, hP0_real x₀, hP1_real x₀] at h0
    simp only [Set.indicator_of_mem (Set.mem_singleton x₀)] at h0
    rw [show (ε + η + (1 / 2 - η)) - (-(ε + η) + (1 / 2 + η)) = 2 * ε by ring,
      abs_of_pos (by linarith)] at h0; linarith
  exact ⟨Q₀, 𝒳, P, hMP, inferInstance, hMT, ⟨x₀, Set.mem_singleton x₀⟩,
    singleton_ne_univ hx01, fun v hv x hx l ↦ by
      have hv1 : v = 1 := by by_contra hne; simp [Q₀, hne] at hv
      rw [Set.mem_singleton_iff.mp hx, hv1]; simp [x₀],
    hTx₀_compl, kernel_ne_of_real_zero x₀ (by rw [hP0_real x₀, hP1_real x₀]; simp; linarith),
    hnotUI⟩

/-- Non-vacuity witness inhabiting all standing and local hypotheses of
`disproof_prop_extrap_synonym_assumpUI` at `L = 1, ℓ = 1, β = 1 / 2`. -/
theorem witness_prop_extrap_synonym_standing_hyps :
    let : MeasurableSpace (@Hamming (Fin 1) (fun _ ↦ Fin 2)) := ⊤
    have : DiscreteMeasurableSpace (@Hamming (Fin 1) (fun _ ↦ Fin 2)) := ⟨fun _ ↦ trivial⟩
    ∃ (Q₀ : Measure (Fin 2)) (𝒳 : Set (Hamming (fun _ : Fin 1 ↦ Fin 2)))
      (P : Fin 2 → Kernel (Hamming (fun _ : Fin 1 ↦ Fin 2)) (Fin 2))
      (hMP : ∀ θ, IsMarkovKernel (P θ)), let : ∀ θ, IsMarkovKernel (P θ) := hMP
      IsProbabilityMeasure Q₀ ∧ IsMarkovKernel (tokenReplaceKernel (L := 1) 1 (1 / 2) Q₀) ∧
      𝒳.Nonempty ∧ 𝒳 ≠ Set.univ ∧
      (∀ v, 0 < Q₀ {v} → ∀ x ∈ 𝒳, ∀ l : Fin 1, Hamming.ofHamming x l ≠ v) ∧
      (∀ x ∈ 𝒳, 0 < tokenReplaceKernel (L := 1) 1 (1 / 2) Q₀ x 𝒳ᶜ) ∧ P 0 ≠ P 1 := by
  let : MeasurableSpace (@Hamming (Fin 1) (fun _ ↦ Fin 2)) := ⊤
  have : DiscreteMeasurableSpace (@Hamming (Fin 1) (fun _ ↦ Fin 2)) := ⟨fun _ ↦ trivial⟩
  obtain ⟨Q₀, 𝒳, P, hMP, hQ₀, hT, h𝒳, hne_u, hsupp, hcompl, hP_ne, _⟩ :=
    disproof_prop_extrap_synonym_assumpUI 1 1 le_rfl le_rfl (1 / 2) (by norm_num) (by norm_num)
  exact ⟨Q₀, 𝒳, P, hMP, hQ₀, hT, h𝒳, hne_u, hsupp, hcompl, hP_ne⟩

private def thm7Seq (n : ℕ) : ℤ := (2 ^ (n + 2) : ℤ) - 4

private lemma thm7Seq_strictMono : StrictMono thm7Seq := fun _ _ h ↦
  sub_lt_sub_right (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)) 4

private lemma thm7Seq_ge_pow (m : ℕ) : (2 ^ (m + 2) : ℤ) ≤ thm7Seq (m + 1) := by
  have h4 : (4 : ℤ) ≤ 2 ^ (m + 2) := by
    exact_mod_cast (show 2 ^ 2 ≤ 2 ^ (m + 2) from Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [thm7Seq, show (2 : ℤ) ^ (m + 1 + 2) = 2 * (2 : ℤ) ^ (m + 2) by
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ']]; linarith

private noncomputable def thm7Measure : Fin 2 → ℕ → Measure ℤ
  | 0, 0 => Measure.dirac 0
  | 0, m + 1 => mixDirac (1 / 2) (thm7Seq (m + 1)) (-(thm7Seq (m + 1)))
  | 1, 0 => mixDirac (3 / 4) 0 (thm7Seq 1)
  | 1, m + 1 => ENNReal.ofReal (1 / 4) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 4) • Measure.dirac (thm7Seq (m + 2)) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (-(thm7Seq (m + 1)))

private lemma isProbabilityMeasure_thm7Measure (θ : Fin 2) (n : ℕ) :
    IsProbabilityMeasure (thm7Measure θ n) := by
  match θ, n with
  | 0, 0 => change IsProbabilityMeasure (Measure.dirac 0); infer_instance
  | 0, _ + 1 | 1, 0 => exact isProb_mix _ _ (by norm_num) (by norm_num)
  | 1, _ + 1 =>
    refine ⟨?_⟩
    simp only [thm7Measure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private lemma thm7Measure_integrable_and_integral (θ : Fin 2) (n : ℕ) :
    Integrable (fun v : ℤ ↦ (v : ℝ)) (thm7Measure θ n) ∧
      ∫ v : ℤ, (v : ℝ) ∂thm7Measure θ n = if θ = 0 then 0 else 1 := by
  have hi (a : ℤ) : Integrable (fun v : ℤ ↦ (v : ℝ)) (Measure.dirac a) :=
    integrable_dirac eNorm_lt_top
  have his (c : ℝ) (a : ℤ) : Integrable (fun v : ℤ ↦ (v : ℝ))
      (ENNReal.ofReal c • Measure.dirac a) := (hi a).smul_measure ENNReal.ofReal_ne_top
  match θ, n with
  | 0, 0 => exact ⟨hi 0, by simp [thm7Measure, integral_dirac]⟩
  | 0, m + 1 => exact ⟨(his _ _).add_measure (his _ _), by
      rw [thm7Measure, integral_mixDirac (by norm_num) (by norm_num) _ _ _ (hi _) (hi _)]
      simp [smul_eq_mul]; ring⟩
  | 1, 0 => exact ⟨(his _ _).add_measure (his _ _), by
      rw [thm7Measure, integral_mixDirac (by norm_num) (by norm_num) _ _ _ (hi _) (hi _)]
      simp [thm7Seq, show (1 : Fin 2) ≠ 0 by decide]; norm_num⟩
  | 1, m + 1 => exact ⟨((his _ _).add_measure (his _ _)).add_measure (his _ _), by
      rw [thm7Measure, integral_add_measure ((his _ _).add_measure (his _ _)) (his _ _),
        integral_add_measure (his _ _) (his _ _), integral_smul_measure, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      dsimp [thm7Seq]; push_cast
      rw [show m + 2 + 2 = (m + 3) + 1 by omega, show m + 1 + 2 = m + 3 by omega, pow_succ']
      ring⟩

private noncomputable def thm7MuT : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac n

private lemma thm7MuT_tsum : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1)) = 1 := by
  simp_rw [pow_succ']
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma isProbabilityMeasure_thm7MuT : IsProbabilityMeasure thm7MuT := ⟨by
  simp only [thm7MuT, Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
    measure_univ, mul_one, thm7MuT_tsum]⟩

private noncomputable def thm7P : Fin 2 → Kernel ℕ ℤ :=
  fun θ ↦ ⟨thm7Measure θ, Measurable.of_discrete⟩

private lemma isMarkovKernel_thm7P (θ : Fin 2) : IsMarkovKernel (thm7P θ) :=
  ⟨fun n ↦ isProbabilityMeasure_thm7Measure θ n⟩

private lemma thm7_coeff_eqs : ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ ∧
    ENNReal.ofReal (1 / 4 : ℝ) = (2⁻¹ : ℝ≥0∞) ^ 2 ∧
    ENNReal.ofReal (3 / 4 : ℝ) = 3 * (2⁻¹ : ℝ≥0∞) ^ 2 := by
  have h1 : ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h2 : ENNReal.ofReal (1 / 4 : ℝ) = (2⁻¹ : ℝ≥0∞) ^ 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ENNReal.ofReal_pow (by norm_num), h1]
  exact ⟨h1, h2, by rw [show (3 / 4 : ℝ) = 3 * (1 / 4) by norm_num, ENNReal.ofReal_mul
    (by norm_num), ENNReal.ofReal_ofNat, h2]⟩

private lemma thm7_pert_eval (θ : Fin 2) (v : ℤ) :
    (perturbedKernel thm7P (Kernel.const ℕ thm7MuT) θ 0) {v} =
      (2⁻¹ : ℝ≥0∞) * thm7Measure θ 0 {v} +
        ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + 2) * thm7Measure θ (m + 1) {v} := by
  have := isProbabilityMeasure_thm7MuT
  rw [perturbedKernel_apply, Kernel.const_apply,
    Measure.bind_apply (measurableSet_singleton v) (thm7P θ).measurable.aemeasurable]
  simp only [thm7MuT, lintegral_sum_measure, lintegral_smul_measure,
    lintegral_dirac' _ (Kernel.measurable_coe (thm7P θ) (measurableSet_singleton v))]
  rw [ennreal_tsum_succ]; simp only [zero_add, pow_one]; rfl

private lemma thm7_pert_eq :
    perturbedKernel thm7P (Kernel.const ℕ thm7MuT) 0 0 =
      perturbedKernel thm7P (Kernel.const ℕ thm7MuT) 1 0 := by
  refine Measure.ext_of_singleton fun v ↦ ?_
  have hdir (a : ℤ) : Measure.dirac a {v} = if v = a then 1 else 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton v)]; simp [Set.indicator_apply, eq_comm]
  obtain ⟨hc1, hc2, hc3⟩ := thm7_coeff_eqs
  let rhs : ℝ≥0∞ := (if v = 0 then (2⁻¹ : ℝ≥0∞) else 0) +
    (∑' m : ℕ, if v = thm7Seq (m + 1) then (2⁻¹ : ℝ≥0∞) ^ (m + 3) else 0) +
    (∑' m : ℕ, if v = -(thm7Seq (m + 1)) then (2⁻¹ : ℝ≥0∞) ^ (m + 3) else 0)
  have h0v : (perturbedKernel thm7P (Kernel.const ℕ thm7MuT) 0 0) {v} = rhs := by
    rw [thm7_pert_eval 0 v]; simp only [thm7Measure, mixDirac, add_apply, smul_apply, smul_eq_mul,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hc1, hdir]
    simp_rw [mul_add, ← mul_assoc, ← pow_succ]; rw [tsum_add]
    simp_rw [mul_ite, mul_one, mul_zero]; ring
  have h1v : (perturbedKernel thm7P (Kernel.const ℕ thm7MuT) 1 0) {v} = rhs := by
    rw [thm7_pert_eval 1 v]; simp only [thm7Measure, mixDirac, add_apply, smul_apply, smul_eq_mul,
      show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num, hc3, hc2, hc1, hdir]
    simp_rw [mul_add, ← mul_assoc]; rw [tsum_add, tsum_add]
    have hsum0 : (if v = 0 then (2⁻¹ : ℝ≥0∞) * 3 * (2⁻¹ : ℝ≥0∞) ^ 2 else 0) +
        ∑' m : ℕ, (if v = 0 then (2⁻¹ : ℝ≥0∞) ^ (m + 2) * (2⁻¹ : ℝ≥0∞) ^ 2 else 0) =
        if v = 0 then 2⁻¹ else 0 := by
      split_ifs
      · have htail : ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + 2) * (2⁻¹ : ℝ≥0∞) ^ 2 = (2⁻¹ : ℝ≥0∞) ^ 3 := by
          simp_rw [show ∀ m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + 2) * (2⁻¹ : ℝ≥0∞) ^ 2 =
            (2⁻¹ : ℝ≥0∞) ^ (m + 1) * (2⁻¹ : ℝ≥0∞) ^ 3 from fun m ↦ by
              rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']; ring]
          rw [ENNReal.tsum_mul_right, thm7MuT_tsum, one_mul]
        rw [htail, show (2⁻¹ : ℝ≥0∞) * 3 * (2⁻¹ : ℝ≥0∞) ^ 2 + (2⁻¹ : ℝ≥0∞) ^ 3 =
          4 * (2⁻¹ : ℝ≥0∞) ^ 3 by ring, ← ENNReal.ofReal_ofNat, ← hc1,
          ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      · simp
    have hsum_pos : (if v = thm7Seq 1 then (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 2 else 0) +
        ∑' m : ℕ, (if v = thm7Seq (m + 2) then (2⁻¹ : ℝ≥0∞) ^ (m + 2) * (2⁻¹ : ℝ≥0∞) ^ 2
          else 0) = ∑' m : ℕ, if v = thm7Seq (m + 1) then (2⁻¹ : ℝ≥0∞) ^ (m + 3) else 0 := by
      refine Eq.symm ?_; rw [ennreal_tsum_succ]
      refine congrArg₂ (· + ·) (by simp only [zero_add]; split_ifs <;> [ring; rfl])
        (tsum_congr fun m ↦ by simp only [show m + 1 + 3 = (m + 2) + 2 by omega, pow_add])
    simp_rw [mul_ite, mul_one, mul_zero, ← pow_succ]; dsimp [rhs]
    rw [← hsum_pos, ← hsum0]; ring
  exact h0v.trans h1v.symm

private lemma thm7_pert0_at (k : ℕ) :
    (perturbedKernel thm7P (Kernel.const ℕ thm7MuT) 0 0) {thm7Seq (k + 1)} =
      (2⁻¹ : ℝ≥0∞) ^ (k + 3) := by
  have hz : thm7Seq (k + 1) ≠ 0 := (thm7Seq_strictMono (Nat.succ_pos k)).ne'
  have hneg (m : ℕ) : thm7Seq (k + 1) ≠ -(thm7Seq (m + 1)) := by
    have ha := thm7Seq_strictMono (Nat.succ_pos k)
    have hb := thm7Seq_strictMono (Nat.succ_pos m)
    change thm7Seq 0 < thm7Seq (k + 1) at ha; change thm7Seq 0 < thm7Seq (m + 1) at hb
    intro h; dsimp [thm7Seq] at ha hb h; linarith
  rw [thm7_pert_eval 0 (thm7Seq (k + 1))]
  have h0 : thm7Measure 0 0 {thm7Seq (k + 1)} = 0 := by
    simp [thm7Measure, Measure.dirac_apply' _ (measurableSet_singleton _), hz.symm]
  have hm (m : ℕ) : thm7Measure 0 (m + 1) {thm7Seq (k + 1)} =
      if m = k then (2⁻¹ : ℝ≥0∞) else 0 := by
    simp only [thm7Measure, mixDirac, add_apply, smul_apply, smul_eq_mul,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, thm7_coeff_eqs.1,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, (hneg m).symm, ↓reduceIte, mul_zero, add_zero,
      thm7Seq_strictMono.injective.eq_iff, Nat.succ.injEq]
    split_ifs <;> simp
  simp only [h0, mul_zero, zero_add, hm, mul_ite, mul_zero, tsum_ite_eq, ← pow_succ]

private lemma thm7_not_integrable :
    ¬ Integrable (fun v : ℤ ↦ (v : ℝ)) (perturbedKernel thm7P (Kernel.const ℕ thm7MuT) 0 0) := by
  intro hint; let μ := perturbedKernel thm7P (Kernel.const ℕ thm7MuT) 0 0
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (∫⁻ v, ‖(v : ℝ)‖ₑ ∂μ).toReal)
  let t : Finset ℤ := (Finset.range N).image fun k ↦ thm7Seq (k + 1)
  have hle_sum : (N : ℝ≥0∞) * 2⁻¹ ≤ ∫⁻ z, ‖(z : ℝ)‖ₑ ∂μ := calc
    (N : ℝ≥0∞) * 2⁻¹ = ∑ _ ∈ Finset.range N, (2⁻¹ : ℝ≥0∞) := by simp
    _ ≤ ∑ k ∈ Finset.range N, ‖(thm7Seq (k + 1) : ℝ)‖ₑ * μ {thm7Seq (k + 1)} :=
        Finset.sum_le_sum fun k _ ↦ by
          have hn : (2 : ℝ≥0∞) ^ (k + 2) ≤ ‖(thm7Seq (k + 1) : ℝ)‖ₑ := by
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat,
              ← ENNReal.ofReal_pow (by norm_num)]
            exact ENNReal.ofReal_le_ofReal
              ((by exact_mod_cast thm7Seq_ge_pow k : (2 : ℝ) ^ (k + 2) ≤ _).trans (le_abs_self _))
          calc (2⁻¹ : ℝ≥0∞)
            _ = (2 : ℝ≥0∞) ^ (k + 2) * (2⁻¹ : ℝ≥0∞) ^ (k + 3) := by
              rw [show (2⁻¹ : ℝ≥0∞) ^ (k + 3) = (2⁻¹ : ℝ≥0∞) ^ (k + 2) * 2⁻¹ by ring, ← mul_assoc,
                ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
            _ ≤ ‖(thm7Seq (k + 1) : ℝ)‖ₑ * (2⁻¹ : ℝ≥0∞) ^ (k + 3) := mul_le_mul' hn le_rfl
            _ = ‖(thm7Seq (k + 1) : ℝ)‖ₑ * μ {thm7Seq (k + 1)} := by rw [thm7_pert0_at k]
    _ = ∑ v ∈ t, ‖(v : ℝ)‖ₑ * μ {v} := (Finset.sum_image (f := fun v : ℤ ↦ ‖(v : ℝ)‖ₑ * μ {v})
          (fun _ _ _ _ h ↦ Nat.succ.inj (thm7Seq_strictMono.injective h))).symm
    _ = ∫⁻ z in ↑t, ‖(z : ℝ)‖ₑ ∂μ := (MeasureTheory.lintegral_finset t _).symm
    _ ≤ ∫⁻ z, ‖(z : ℝ)‖ₑ ∂μ := setLIntegral_le_lintegral _ _
  have hreal := ENNReal.toReal_mono hint.hasFiniteIntegral.ne hle_sum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    at hreal; linarith

private lemma thm7_not_sce (hMP : ∀ θ, IsMarkovKernel (thm7P θ))
    (htv01 : 1 / 4 ≤ tvMetric (thm7P 0 0) (thm7P 1 0)) :
    ¬ AssumpZeroSCE thm7P (Kernel.const ℕ thm7MuT) {(0 : ℕ)} := by
  have : ∀ θ, IsMarkovKernel (thm7P θ) := hMP; intro hSCE
  have hcost0 := (assumpZeroSCE_iff thm7P (Kernel.const ℕ thm7MuT) {(0 : ℕ)}).mp hSCE 1
    zero_lt_one
  have : Nonempty {p : Fin 2 × Fin 2 //
      ∀ x ∈ ({(0 : ℕ)} : Set ℕ), tvMetric (thm7P p.1 x) (thm7P p.2 x) = 0} :=
    ⟨⟨(0, 0), fun _ _ ↦ tvMetric_self _⟩⟩
  have hpt0 : 1 / 4 ≤ perturbationCostPoint thm7P (Kernel.const ℕ thm7MuT) {(0 : ℕ)} 0 := by
    refine (le_ciInf fun ⟨⟨a, b⟩, hab⟩ ↦ ?_).trans (iInf_signedTvDist_le_perturbationCostPoint
      thm7P (Kernel.const ℕ thm7MuT) {(0 : ℕ)} (θ := 0) (θ' := 1) 0 fun x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx, thm7_pert_eq, tvMetric_self])
    rw [fin2_eq_of_tv_eq_zero thm7P (Set.mem_singleton 0) (by linarith) hab, signedTvDist_def,
      VectorMeasure.etvDist, sub_sub_sub_cancel_right, ← VectorMeasure.etvDist,
      ← signedTvDist_def, signedTvDist_toSignedMeasure]; exact htv01
  obtain ⟨S, hS_ae, hS_le⟩ := exists_ae_full_le_perturbationCost thm7P (Kernel.const ℕ thm7MuT)
    {(0 : ℕ)} (by simp [supportDist_eq_zero_of_mem] : supportDist (0 : ℕ) {(0 : ℕ)} ≤ 1)
  have h0_mem : 0 ∈ S := by
    by_contra h0n
    have hpos : (0 : ℝ≥0∞) < Kernel.const ℕ thm7MuT 0 {0} := by
      simp only [Kernel.const_apply, thm7MuT, Measure.sum_apply _ (measurableSet_singleton 0),
        smul_apply, smul_eq_mul]
      rw [ennreal_tsum_succ]; simp
    exact hpos.not_ge ((measure_mono (Set.singleton_subset_iff.mpr h0n)).trans_eq hS_ae)
  linarith [hS_le 0 h0_mem]

/-- **Counterexample to Theorem S9 (`thm: extrap_RKHS`, `main_v3_arxiv.tex:1847–1867`) without
composite `perturbedKernel`-integrability (`hf_int`)**: on `𝓧 = ℕ`, `𝓥 = ℤ`, `𝒳 = {(0 : ℕ)}`,
rank-1 kernel `K _ _ = 1`, `f 0 v = (v : ℝ)` is `P θ y`-integrable, yet
`¬ Integrable (f 0) (perturbedKernel P T 0 0)` and `AssumpUI`/`AssumpZeroSCE` both fail. -/
theorem counterexample_thm7_unbounded_fubini :
    ∃ (K : ℕ → ℕ → ℝ) (hK : Matrix.PosSemidef K) (P : Fin 2 → Kernel ℕ ℤ) (T : Kernel ℕ ℕ)
      (𝒳 : Set ℕ) (f : Fin 1 → ℤ → ℝ) (h : Fin 2 → Fin 1 → hK.KolmogorovSpace)
      (hMP : ∀ θ, IsMarkovKernel (P θ)),
      let : RKHS ℝ hK.KolmogorovSpace ℕ ℝ := hK.rkhs; let : ∀ θ, IsMarkovKernel (P θ) := hMP
      IsMarkovKernel T ∧ 𝒳 = {(0 : ℕ)} ∧ 𝒳 ≠ Set.univ ∧ P 0 ≠ P 1 ∧
      (∀ θ j y, Integrable (f j) (P θ y)) ∧ (∀ θ j y, (h θ j) y = ∫ v, f j v ∂P θ y) ∧
      (∀ u v : hK.KolmogorovSpace, (∀ x ∈ 𝒳,
        rkhsLinearFunctional T x u = rkhsLinearFunctional T x v) → u = v) ∧
      (∀ θ θ', (∀ j, h θ j = h θ' j) → θ = θ') ∧ ¬ Integrable (f 0) (perturbedKernel P T 0 0) ∧
      ¬ AssumpUI P T 𝒳 ∧ ¬ AssumpZeroSCE P T 𝒳 := by
  let K : ℕ → ℕ → ℝ := fun _ _ ↦ 1
  have hK : Matrix.PosSemidef K := ⟨by ext x y; change star (1 : ℝ) = 1; norm_num, fun c ↦ by
    simp only [K, star_trivial, mul_one]
    rw [show (c.sum fun i ci ↦ c.sum fun j cj ↦ ci * cj) = (c.sum fun _ c ↦ c) ^ 2 from by
      rw [sq, Finsupp.sum_mul]; exact Finsupp.sum_congr fun _ _ ↦ (Finsupp.mul_sum ..).symm]
    exact sq_nonneg _⟩
  let : RKHS ℝ hK.KolmogorovSpace ℕ ℝ := hK.rkhs
  have := isProbabilityMeasure_thm7MuT
  have : ∀ θ, IsMarkovKernel (thm7P θ) := isMarkovKernel_thm7P
  let T : Kernel ℕ ℕ := Kernel.const ℕ thm7MuT; let 𝒳 : Set ℕ := {(0 : ℕ)}
  let f : Fin 1 → ℤ → ℝ := fun _ v ↦ (v : ℝ)
  let h : Fin 2 → Fin 1 → hK.KolmogorovSpace :=
    fun θ _ ↦ if θ = 0 then 0 else hK.kolmogorovFeature 0
  have hh : ∀ θ j y, (h θ j) y = ∫ v, f j v ∂thm7P θ y := fun θ j y ↦ by
    dsimp [thm7P]; rw [(thm7Measure_integrable_and_integral θ y).2]
    match θ with
    | 0 => dsimp [h]; rw [hK.rkhs_apply, inner_zero_right]
    | 1 => dsimp [h]; rw [hK.rkhs_apply, hK.inner_kolmogorovFeature]
  have hu_const (u : hK.KolmogorovSpace) (z : ℕ) : u z = u 0 := by
    rw [hK.rkhs_apply, hK.rkhs_apply, show hK.kolmogorovFeature z = hK.kolmogorovFeature 0 from by
      rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, hK.norm_kolmogorovFeature_sub_sq]
      simp [K]; norm_num]
  have hL_inj : ∀ u v : hK.KolmogorovSpace, (∀ x ∈ 𝒳,
      rkhsLinearFunctional T x u = rkhsLinearFunctional T x v) → u = v := fun u v hEq ↦ by
    have h0 := hEq 0 (Set.mem_singleton 0)
    simp only [rkhsLinearFunctional_apply, T, Kernel.const_apply] at h0
    simp_rw [hu_const u, hu_const v, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul] at h0
    exact RKHS.coeCLM_injective (𝕜 := ℝ) (H := hK.KolmogorovSpace) (funext fun z ↦ by
      change u z = v z; rw [hu_const u z, hu_const v z, h0])
  have hh_inj : ∀ θ θ', (∀ j, h θ j = h θ' j) → θ = θ' := fun θ θ' hEq ↦ by
    have hv := congrArg (fun g : hK.KolmogorovSpace ↦ g 0) (hEq 0)
    match θ, θ' with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 | 1, 0 => dsimp [h] at hv; simp [hK.rkhs_apply, K] at hv
  have hP00 : (thm7P 0 0).real {0} = 1 := by simp [thm7P, thm7Measure, measureReal_def]
  have hP10 : (thm7P 1 0).real {0} = 3 / 4 := by
    dsimp [thm7P, thm7Measure]
    exact mixDirac_real_singleton_left (by norm_num) (by norm_num) (by simp [thm7Seq])
  have htv01 : 1 / 4 ≤ tvMetric (thm7P 0 0) (thm7P 1 0) := by
    have hle := abs_measureReal_sub_le_tvMetric (thm7P 0 0) (thm7P 1 0)
      (measurableSet_singleton 0)
    rw [hP00, hP10] at hle; norm_num at hle; exact hle
  have hnotUI : ¬ AssumpUI thm7P T 𝒳 := fun hUI ↦ by
    have h0 := (assumpUI_iff thm7P T 𝒳).mp hUI 0 1
      (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx, thm7_pert_eq, tvMetric_self])
      0 (Set.mem_singleton 0); linarith
  exact ⟨K, hK, thm7P, T, 𝒳, f, h, isMarkovKernel_thm7P, inferInstance, rfl,
    singleton_ne_univ (by norm_num : (1 : ℕ) ≠ 0),
    kernel_ne_of_real_zero 0 (by rw [hP00, hP10]; norm_num),
    fun θ _ y ↦ (thm7Measure_integrable_and_integral θ y).1, hh, hL_inj, hh_inj,
    thm7_not_integrable, hnotUI, thm7_not_sce isMarkovKernel_thm7P htv01⟩

end CounterexamplesAndDisproofs

end Papers.arxiv_2605_04344
