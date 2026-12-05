module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08783.DyadicPartition
public import Papers.arxiv_2609_08783.ErrorMoments
public import Papers.arxiv_2609_08783.HolderClasses
public import Papers.arxiv_2609_08783.ModelAndDesign
public import Papers.arxiv_2609_08783.WitnessScreen

/-!
# Direct Close-Pair Estimators and Quadratic Form Representation

Formalizes the consecutive close-pair collection `𝒜_n(δ)`, the unclipped and clipped estimators
`\widetilde\sigma_{n,\mathrm{pair}}^2(δ)` and `\widehat\sigma_{n,\mathrm{pair}}^2(δ)`
(`eq:direct-pair-estimator-definition`), measurability, integrability, the symmetric trace-one
block-rank-1 matrix `directPairMatrix`, and exact conditional expectation (`m.tex:2521--2549,
2735--2748`) of Dobriban, Mukherjee, Robins, and Wang (`arXiv:2609.08783v1`), supporting
`ClosePairGeometry.lean` and `ClosePairBenchmark.lean`.

## Main declarations

* `Papers.«arxiv-2609.08783».directClosePairs`, `directPairUnclippedEst`,
  `directPairClippedEst`, `directPairMatrix`: close-pair set, estimators, and quadratic form
  matrix.
* `Papers.«arxiv-2609.08783».directPairMatrix_trace`, `directPairMatrix_mul_self_trace`,
  `directPairMatrix_mulVec_sq`, `directPair_condExp_eq`, `directPair_unclipped_memLp_fiber`:
  matrix properties and conditional expectation / integrability.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_08783

lemma continuous_clipInterval (a b : ℝ) : Continuous (clipInterval a b) := by
  have h : clipInterval a b = fun z => min b (max a z) := funext (clipInterval_def a b)
  rw [h]; exact continuous_const.min (continuous_const.max continuous_id)

lemma cellScale_eq_two_pow (d : ℕ) (lam0 : ℝ) (n : ℕ) :
    cellScale d lam0 n = (2 ^ dyadicScaleExp lam0 n : ℝ) ^ (-(1 : ℝ) / d) := by
  rw [cellScale_def, cellCount_def]; push_cast; rfl

lemma measurable_obsShift (d n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : Measurable f) :
    Measurable (fun ω : SampleSpace d n =>
      (ω.1, fun i : Fin n => f (ω.1 i) + ω.2 i)) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
    (hf.comp ((measurable_pi_apply i).comp measurable_fst)).add
      ((measurable_pi_apply i).comp measurable_snd))

lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x⁻¹ := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg]; exact inv_anti₀ hx h1

lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1x : 0 < 1 - x := by linarith
  have hadd := Real.add_one_le_exp (x / (1 - x))
  have hinv : x / (1 - x) + 1 = (1 - x)⁻¹ := by field_simp [h1x.ne']; ring
  rw [hinv] at hadd
  have hrec : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
    rw [Real.exp_neg]; simpa using inv_anti₀ (inv_pos.mpr h1x) hadd
  refine (Real.exp_le_exp.mpr ?_).trans hrec
  rw [neg_mul, neg_le_neg_iff, div_le_iff₀ h1x]; nlinarith

lemma clip_sub_sq_le_diam {a b z v : ℝ} (hz : z ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    (z - v) ^ 2 ≤ (b - a) ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [hz.1, hv.2], by linarith [hz.2, hv.1]⟩) 2

lemma integral_le_const_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) {C : ℝ}
    (h : ∀ᵐ x ∂μ, f x ≤ C) : ∫ x, f x ∂μ ≤ C :=
  (integral_mono_ae hf (integrable_const C) h).trans_eq (by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul])

lemma sSup_inTheta_bounds (c : ModelConstants)
    (est : {n : ℕ} → SampleSpace c.d n → ℝ) (n : ℕ)
    (hm : Measurable (fun ω : SampleSpace c.d n => est ω))
    (hclip : ∀ ω : SampleSpace c.d n, est ω ∈ Set.Icc c.vMin c.vMax) :
    BddAbove ((fun θ : RegressionParam c.d =>
      ∫ ω : SampleSpace c.d n,
        (est (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
          ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ∧
    0 ≤ sSup ((fun θ : RegressionParam c.d =>
      ∫ ω : SampleSpace c.d n,
        (est (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
          ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) := by
  refine ⟨⟨(c.vMax - c.vMin) ^ 2, ?_⟩, Real.sSup_nonneg fun _ ⟨_, _, hr⟩ =>
    hr ▸ integral_nonneg fun _ => sq_nonneg _⟩
  rintro _ ⟨θ, hθ, rfl⟩
  have : IsProbabilityMeasure (jointSampleLaw θ n) :=
    isProbabilityMeasure_jointSampleLaw_of_inTheta hθ n
  have hθ' := (InTheta_def c θ).mp hθ
  have hmeas : Measurable (fun ω : SampleSpace c.d n =>
      (est (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2) :=
    ((hm.comp (measurable_obsShift c.d n θ.f θ.measurable_f)).sub_const θ.sigmaSq).pow_const 2
  have hbd : ∀ ω : SampleSpace c.d n,
      (est (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2 ≤ (c.vMax - c.vMin) ^ 2 :=
    fun ω => clip_sub_sq_le_diam (hclip _) ⟨hθ'.2.2.1, hθ'.2.2.2.1⟩
  have hint : Integrable (fun ω : SampleSpace c.d n =>
      (est (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2) (jointSampleLaw θ n) :=
    (integrable_const _).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd ω)
  exact integral_le_const_of_ae hint (Filter.Eventually.of_forall hbd)


/-! ### 1. Consecutive close pairs, estimators, and quadratic form (`m.tex:2527--2549`) -/

/-- Disjoint consecutive close-pair blocks `𝒜_n(δ)` inside dyadic cells (`m.tex:2529--2537`). -/
noncomputable def directClosePairs {d : ℕ} (hd : 0 < d) (r : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    Finset (CellIndex d r × Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e =>
    ∃ (hi : e.2.1 ∈ cellIndices hd r e.1 X) (hj : e.2.2 ∈ cellIndices hd r e.1 X),
      ∃ k : ℕ,
        ((cellOrderIso hd r e.1 X).symm ⟨e.2.1, hi⟩).1 = 2 * k ∧
        ((cellOrderIso hd r e.1 X).symm ⟨e.2.2, hj⟩).1 = 2 * k + 1 ∧
        linfNorm (normCoord e.1 (X e.2.1) - normCoord e.1 (X e.2.2)) ≤ δ

lemma mem_directClosePairs_iff {d : ℕ} (hd : 0 < d) (r : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (e : CellIndex d r × Fin n × Fin n) :
    e ∈ directClosePairs hd r X δ ↔
      ∃ (hi : e.2.1 ∈ cellIndices hd r e.1 X) (hj : e.2.2 ∈ cellIndices hd r e.1 X),
        ∃ k : ℕ,
          ((cellOrderIso hd r e.1 X).symm ⟨e.2.1, hi⟩).1 = 2 * k ∧
          ((cellOrderIso hd r e.1 X).symm ⟨e.2.2, hj⟩).1 = 2 * k + 1 ∧
          linfNorm (normCoord e.1 (X e.2.1) - normCoord e.1 (X e.2.2)) ≤ δ := by
  classical
  simp [directClosePairs]

lemma lt_of_mem_directClosePairs {d : ℕ} {hd : 0 < d} {r n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {δ : ℝ} {e : CellIndex d r × Fin n × Fin n}
    (he : e ∈ directClosePairs hd r X δ) : e.2.1 < e.2.2 := by
  obtain ⟨hi, hj, k, hk1, hk2, _⟩ := (mem_directClosePairs_iff hd r X δ e).mp he
  have hlt : ((cellOrderIso hd r e.1 X).symm ⟨e.2.1, hi⟩) <
      ((cellOrderIso hd r e.1 X).symm ⟨e.2.2, hj⟩) := by
    rw [Fin.lt_def, hk1, hk2]; omega
  simpa using cellOrderIso_strictMono hd r e.1 X hlt

private lemma cellOrderIso_symm_val_eq_iff {d : ℕ} (hd : 0 < d) (r : ℕ) {n : ℕ}
    (Q : CellIndex d r) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {a : Fin n} (ha : a ∈ cellIndices hd r Q X) (m : ℕ) :
    ((cellOrderIso hd r Q X).symm ⟨a, ha⟩).1 = m ↔
      ∃ hm : m < (cellIndices hd r Q X).card,
        ((cellIndices hd r Q X).orderIsoOfFin rfl ⟨m, hm⟩).1 = a := by
  constructor
  · intro h
    have hlt : m < cellOccupancy hd r Q X := h ▸ ((cellOrderIso hd r Q X).symm ⟨a, ha⟩).2
    have hm : m < (cellIndices hd r Q X).card := by rwa [← cellOccupancy_def hd r Q X]
    refine ⟨hm, ?_⟩
    have hcast : Fin.cast (cellOccupancy_def hd r Q X) ((cellOrderIso hd r Q X).symm ⟨a, ha⟩) =
        ⟨m, hm⟩ := Fin.ext h
    rw [← hcast, ← cellOrderIso_val_eq, (cellOrderIso hd r Q X).apply_symm_apply]
  · rintro ⟨hm, heq⟩
    let k : Fin (cellOccupancy hd r Q X) := ⟨m, by rw [cellOccupancy_def]; exact hm⟩
    have hk : cellOrderIso hd r Q X k = ⟨a, ha⟩ :=
      Subtype.ext (by rw [cellOrderIso_val_eq]; exact heq)
    have hsym := congrArg (cellOrderIso hd r Q X).symm hk
    rw [OrderIso.symm_apply_apply] at hsym
    exact congrArg Fin.val hsym.symm

private lemma cellOrderIso_symm_self_val {d : ℕ} (hd : 0 < d) (r : ℕ) {n : ℕ}
    (Q : CellIndex d r) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {m : ℕ} (hm : m < cellOccupancy hd r Q X) :
    ((cellOrderIso hd r Q X).symm
      ⟨(cellOrderIso hd r Q X ⟨m, hm⟩).1, (cellOrderIso hd r Q X ⟨m, hm⟩).2⟩).1 = m := by
  have h : (⟨(cellOrderIso hd r Q X ⟨m, hm⟩).1, (cellOrderIso hd r Q X ⟨m, hm⟩).2⟩ :
      cellIndices hd r Q X) = cellOrderIso hd r Q X ⟨m, hm⟩ := rfl
  rw [h, OrderIso.symm_apply_apply]

lemma pairwise_disjoint_directClosePairs {d : ℕ} (hd : 0 < d) (r : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    Set.Pairwise (directClosePairs hd r X δ : Set (CellIndex d r × Fin n × Fin n))
      (fun e₁ e₂ => Disjoint ({e₁.2.1, e₁.2.2} : Finset (Fin n)) {e₂.2.1, e₂.2.2}) := by
  intro e₁ he₁ e₂ he₂ hne
  obtain ⟨hi₁, hj₁, k₁, h1a, h1b, _⟩ :=
    (mem_directClosePairs_iff hd r X δ e₁).mp (Finset.mem_coe.mp he₁)
  obtain ⟨hi₂, hj₂, k₂, h2a, h2b, _⟩ :=
    (mem_directClosePairs_iff hd r X δ e₂).mp (Finset.mem_coe.mp he₂)
  have hord : ∀ (Q₁ Q₂ : CellIndex d r) (_hQ : Q₁ = Q₂) {a : Fin n}
      (ha₁ : a ∈ cellIndices hd r Q₁ X) (ha₂ : a ∈ cellIndices hd r Q₂ X),
      ((cellOrderIso hd r Q₁ X).symm ⟨a, ha₁⟩).1 =
        ((cellOrderIso hd r Q₂ X).symm ⟨a, ha₂⟩).1 := fun _ _ hQ _ _ _ => by subst hQ; rfl
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  have ht1 : t = e₁.2.1 ∨ t = e₁.2.2 := by simpa using ht₁
  have ht2 : t = e₂.2.1 ∨ t = e₂.2.2 := by simpa using ht₂
  by_cases hQ : e₁.1 = e₂.1
  · have hidx : ∀ {a b : Fin n} (ha : a ∈ cellIndices hd r e₁.1 X)
        (hb : b ∈ cellIndices hd r e₁.1 X),
        ((cellOrderIso hd r e₁.1 X).symm ⟨a, ha⟩).1 =
          ((cellOrderIso hd r e₁.1 X).symm ⟨b, hb⟩).1 → a = b := fun ha hb hm =>
      congrArg Subtype.val ((cellOrderIso hd r e₁.1 X).symm.injective (Fin.ext hm))
    have hi₂' : e₂.2.1 ∈ cellIndices hd r e₁.1 X := hQ ▸ hi₂
    have hj₂' : e₂.2.2 ∈ cellIndices hd r e₁.1 X := hQ ▸ hj₂
    have h2a' : ((cellOrderIso hd r e₁.1 X).symm ⟨e₂.2.1, hi₂'⟩).1 = 2 * k₂ :=
      (hord e₁.1 e₂.1 hQ hi₂' hi₂).trans h2a
    have h2b' : ((cellOrderIso hd r e₁.1 X).symm ⟨e₂.2.2, hj₂'⟩).1 = 2 * k₂ + 1 :=
      (hord e₁.1 e₂.1 hQ hj₂' hj₂).trans h2b
    have hkeq : k₁ = k₂ := by
      have hm : ((cellOrderIso hd r e₁.1 X).symm ⟨e₁.2.1, hi₁⟩).1 =
          ((cellOrderIso hd r e₁.1 X).symm ⟨e₂.2.1, hi₂'⟩).1 ∨
          ((cellOrderIso hd r e₁.1 X).symm ⟨e₁.2.1, hi₁⟩).1 =
          ((cellOrderIso hd r e₁.1 X).symm ⟨e₂.2.2, hj₂'⟩).1 ∨
          ((cellOrderIso hd r e₁.1 X).symm ⟨e₁.2.2, hj₁⟩).1 =
          ((cellOrderIso hd r e₁.1 X).symm ⟨e₂.2.1, hi₂'⟩).1 ∨
          ((cellOrderIso hd r e₁.1 X).symm ⟨e₁.2.2, hj₁⟩).1 =
          ((cellOrderIso hd r e₁.1 X).symm ⟨e₂.2.2, hj₂'⟩).1 := by
        rcases ht1 with rfl | rfl <;> rcases ht2 with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inr (Or.inl (by simp [h])))
        · exact Or.inr (Or.inr (Or.inr (by simp [h])))
      rcases hm with h | h | h | h <;> omega
    exact hne (Prod.ext hQ (Prod.ext (hidx hi₁ hi₂' (by omega)) (hidx hj₁ hj₂' (by omega))))
  · rcases ht1 with rfl | rfl <;> rcases ht2 with h | h
    · exact Finset.disjoint_left.mp (pairwise_disjoint_cellIndices hd r X (Set.mem_univ e₁.1)
        (Set.mem_univ e₂.1) hQ) hi₁ (h ▸ hi₂)
    · exact Finset.disjoint_left.mp (pairwise_disjoint_cellIndices hd r X (Set.mem_univ e₁.1)
        (Set.mem_univ e₂.1) hQ) hi₁ (h ▸ hj₂)
    · exact Finset.disjoint_left.mp (pairwise_disjoint_cellIndices hd r X (Set.mem_univ e₁.1)
        (Set.mem_univ e₂.1) hQ) hj₁ (h ▸ hi₂)
    · exact Finset.disjoint_left.mp (pairwise_disjoint_cellIndices hd r X (Set.mem_univ e₁.1)
        (Set.mem_univ e₂.1) hQ) hj₁ (h ▸ hj₂)

private lemma measurableSet_directClosePairs_mem {d : ℕ} (hd : 0 < d) (r n : ℕ) (δ : ℝ)
    (e : CellIndex d r × Fin n × Fin n) :
    MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) | e ∈ directClosePairs hd r X δ} := by
  classical
  let cond (S : Finset (Fin n)) : Prop := ∃ k : ℕ,
    (∃ hm1 : 2 * k < S.card, (S.orderIsoOfFin rfl ⟨2 * k, hm1⟩).1 = e.2.1) ∧
    (∃ hm2 : 2 * k + 1 < S.card, (S.orderIsoOfFin rfl ⟨2 * k + 1, hm2⟩).1 = e.2.2)
  let P (S : Finset (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d)) : Bool :=
    if cond S then
      decide (linfNorm (normCoord e.1 (X e.2.1) - normCoord e.1 (X e.2.2)) ≤ δ)
    else false
  have hP : ∀ S : Finset (Fin n), Measurable (P S) := fun S =>
    measurable_to_countable' fun b => by
      have htrue : MeasurableSet (P S ⁻¹' {true}) := by
        by_cases hc : cond S
        · rw [show P S ⁻¹' {true} =
              {X | linfNorm (normCoord e.1 (X e.2.1) - normCoord e.1 (X e.2.2)) ≤ δ} from by
            ext X; simp [P, hc, Set.mem_ofPred_eq]]
          exact measurableSet_le ((measurable_linfNorm d).comp
            (((measurable_normCoord e.1).comp (measurable_pi_apply e.2.1)).sub
              ((measurable_normCoord e.1).comp (measurable_pi_apply e.2.2)))) measurable_const
        · rw [show P S ⁻¹' {true} = ∅ from by ext X; simp [P, hc]]
          exact MeasurableSet.empty
      cases b
      · rw [show P S ⁻¹' {false} = (P S ⁻¹' {true})ᶜ from by ext X; simp]; exact htrue.compl
      · exact htrue
  have heq : {X : Fin n → EuclideanSpace ℝ (Fin d) | e ∈ directClosePairs hd r X δ} =
      (fun X => P (cellIndices hd r e.1 X) X) ⁻¹' {true} := by
    ext X
    simp only [Set.mem_ofPred_eq, mem_directClosePairs_iff, Set.mem_preimage,
      Set.mem_singleton_iff, P]
    split_ifs with hc
    · obtain ⟨k, ⟨hm1, h1⟩, ⟨hm2, h2⟩⟩ := hc
      have h1' := (cellOrderIso_symm_val_eq_iff hd r e.1 X
        (h1 ▸ ((cellIndices hd r e.1 X).orderIsoOfFin rfl ⟨2 * k, hm1⟩).2) (2 * k)).mpr
        ⟨hm1, h1⟩
      have h2' := (cellOrderIso_symm_val_eq_iff hd r e.1 X
        (h2 ▸ ((cellIndices hd r e.1 X).orderIsoOfFin rfl ⟨2 * k + 1, hm2⟩).2) (2 * k + 1)).mpr
        ⟨hm2, h2⟩
      simp only [decide_eq_true_eq]
      exact ⟨fun ⟨_, _, _, _, _, h⟩ => h, fun h => ⟨_, _, k, h1', h2', h⟩⟩
    · simp only [iff_false]
      rintro ⟨hi, hj, k, hk1, hk2, _⟩
      exact hc ⟨k, (cellOrderIso_symm_val_eq_iff hd r e.1 X hi (2 * k)).mp hk1,
        (cellOrderIso_symm_val_eq_iff hd r e.1 X hj (2 * k + 1)).mp hk2⟩
  rw [heq]
  exact measurable_of_cellIndices_partition hd r e.1 P hP (measurableSet_singleton true)

lemma measurable_directClosePairs {d : ℕ} (hd : 0 < d) (r n : ℕ) (δ : ℝ) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) => directClosePairs hd r X δ) := by
  refine measurable_to_countable' fun A => ?_
  have hpre : (fun X => directClosePairs hd r X δ) ⁻¹' {A} =
      (⋂ e ∈ A, {X | e ∈ directClosePairs hd r X δ}) ∩
        (⋂ e ∈ Aᶜ, {X | e ∉ directClosePairs hd r X δ}) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Finset.mem_compl, Finset.ext_iff]
    exact ⟨fun h => ⟨fun e he => (h e).mpr he, fun e he hm => he ((h e).mp hm)⟩,
      fun ⟨h1, h2⟩ e => ⟨fun hm => by_contra fun hn => h2 e hn hm, fun he => h1 e he⟩⟩
  rw [hpre]
  exact (MeasurableSet.biInter A.countable_toSet fun e _ =>
      measurableSet_directClosePairs_mem hd r n δ e).inter
    (MeasurableSet.biInter Aᶜ.countable_toSet fun e _ =>
      (measurableSet_directClosePairs_mem hd r n δ e).compl)

lemma measurable_directClosePairs_card {d : ℕ} (hd : 0 < d) (r n : ℕ) (δ : ℝ) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) =>
      (directClosePairs hd r X δ).card) := by
  have heq : (fun X : Fin n → EuclideanSpace ℝ (Fin d) => (directClosePairs hd r X δ).card) =
      fun X => ∑ e : CellIndex d r × Fin n × Fin n,
        if e ∈ directClosePairs hd r X δ then 1 else 0 := by
    ext X
    classical
    rw [directClosePairs, Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ => by simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun e _ =>
    Measurable.ite (measurableSet_directClosePairs_mem hd r n δ e) measurable_const measurable_const

/-- Unclipped consecutive close-pair estimator `\widetilde\sigma_{n,\mathrm{pair}}^2(\delta)`
(`eq:direct-pair-estimator-definition`, `m.tex:2538--2547`). -/
noncomputable def directPairUnclippedEst (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {n : ℕ}
    (δ : ℝ) (ω : SampleSpace c.d n) : ℝ :=
  let A := directClosePairs hd r ω.1 δ
  if 0 < A.card then
    (A.card : ℝ)⁻¹ * ∑ e ∈ A, (ω.2 e.2.1 - ω.2 e.2.2) ^ 2 / 2
  else (c.vMin + c.vMax) / 2

lemma directPairUnclippedEst_def (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {n : ℕ}
    (δ : ℝ) (ω : SampleSpace c.d n) :
    directPairUnclippedEst c hd r δ ω =
      if 0 < (directClosePairs hd r ω.1 δ).card then
        ((directClosePairs hd r ω.1 δ).card : ℝ)⁻¹ *
          ∑ e ∈ directClosePairs hd r ω.1 δ, (ω.2 e.2.1 - ω.2 e.2.2) ^ 2 / 2
      else (c.vMin + c.vMax) / 2 := by rfl

/-- Clipped consecutive close-pair estimator `\widehat\sigma_{n,\mathrm{pair}}^2(\delta)`
(`m.tex:2547--2548`). -/
noncomputable def directPairClippedEst (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {n : ℕ}
    (δ : ℝ) (ω : SampleSpace c.d n) : ℝ :=
  clipInterval c.vMin c.vMax (directPairUnclippedEst c hd r δ ω)

lemma directPairClippedEst_def (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {n : ℕ}
    (δ : ℝ) (ω : SampleSpace c.d n) :
    directPairClippedEst c hd r δ ω =
      clipInterval c.vMin c.vMax (directPairUnclippedEst c hd r δ ω) := by rfl

private lemma measurable_of_finset_partition_cp {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {g : α → γ} (hg : Measurable g) (F : γ → α → β) (hF : ∀ S : γ, Measurable (F S)) :
    Measurable (fun x => F (g x) x) := by
  intro A hA
  have hpre : (fun x => F (g x) x) ⁻¹' A = ⋃ S : γ, (g ⁻¹' {S}) ∩ (F S ⁻¹' A) := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨g x, rfl, h⟩, fun ⟨S, hS, hFA⟩ => hS ▸ hFA⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun S => (hg (measurableSet_singleton S)).inter ((hF S) hA)

lemma measurable_directPairUnclippedEst (c : ModelConstants) (hd : 0 < c.d) (r n : ℕ) (δ : ℝ) :
    Measurable (directPairUnclippedEst c hd r (n := n) δ) := by
  refine measurable_of_finset_partition_cp
    ((measurable_directClosePairs hd r n δ).comp measurable_fst)
    (fun A (ω : SampleSpace c.d n) => if 0 < A.card then
      (A.card : ℝ)⁻¹ * ∑ e ∈ A, (ω.2 e.2.1 - ω.2 e.2.2) ^ 2 / 2
    else (c.vMin + c.vMax) / 2) fun A => ?_
  split_ifs
  · exact measurable_const.mul (Finset.measurable_sum A fun e _ =>
      ((((measurable_pi_apply e.2.1).comp measurable_snd).sub
        ((measurable_pi_apply e.2.2).comp measurable_snd)).pow_const 2).div_const 2)
  · exact measurable_const

lemma measurable_directPairClippedEst (c : ModelConstants) (hd : 0 < c.d) (r n : ℕ) (δ : ℝ) :
    Measurable (directPairClippedEst c hd r (n := n) δ) :=
  (continuous_clipInterval c.vMin c.vMax).measurable.comp
    (measurable_directPairUnclippedEst c hd r n δ)

lemma integrable_directPairClippedEst_sq_sub (c : ModelConstants) (hd : 0 < c.d) (r : ℕ)
    {n : ℕ} (δ : ℝ) {θ : RegressionParam c.d} (hθ : InTheta c θ) :
    Integrable (fun ω : SampleSpace c.d n =>
      (directPairClippedEst c hd r δ (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2)
      (jointSampleLaw θ n) := by
  have : IsProbabilityMeasure (jointSampleLaw θ n) :=
    isProbabilityMeasure_jointSampleLaw_of_inTheta hθ n
  have hθ' := (InTheta_def c θ).mp hθ
  have hm : Measurable (fun ω : SampleSpace c.d n =>
      (directPairClippedEst c hd r δ (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2) :=
    (((measurable_directPairClippedEst c hd r n δ).comp
      (measurable_obsShift c.d n θ.f θ.measurable_f)).sub_const θ.sigmaSq).pow_const 2
  refine (integrable_const ((c.vMax - c.vMin) ^ 2)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact clip_sub_sq_le_diam (clipInterval_mem_Icc c.vMin_le_vMax _) ⟨hθ'.2.2.1, hθ'.2.2.2.1⟩

/-- Symmetric block-rank-1 matrix `A_pair(X)` representing `directPairUnclippedEst`. -/
noncomputable def directPairMatrix {d : ℕ} (hd : 0 < d) (r : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let A := directClosePairs hd r X δ
  ∑ e ∈ A, ((A.card : ℝ)⁻¹ / 2) •
    Matrix.vecMulVec (pairContrast e.2.1 e.2.2) (pairContrast e.2.1 e.2.2)

lemma directPairMatrix_apply {d : ℕ} (hd : 0 < d) (r : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (i j : Fin n) :
    directPairMatrix hd r X δ i j =
      ∑ e ∈ directClosePairs hd r X δ,
        ((directClosePairs hd r X δ).card : ℝ)⁻¹ / 2 *
          pairContrast e.2.1 e.2.2 i * pairContrast e.2.1 e.2.2 j := by
  simp only [directPairMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma directPairMatrix_isSymm {d : ℕ} (hd : 0 < d) (r : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    (directPairMatrix hd r X δ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, directPairMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma pairContrast_dot_self {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    pairContrast a b ⬝ᵥ pairContrast a b = 2 := by
  simp only [pairContrast_def, dotProduct, Pi.sub_apply, Pi.single_apply]
  have hsplit : ∀ i : Fin n,
      ((if i = a then (1 : ℝ) else 0) - if i = b then 1 else 0) *
        ((if i = a then 1 else 0) - if i = b then 1 else 0) =
      (if i = a then 1 else 0) + (if i = b then 1 else 0) := fun i => by
    by_cases hia : i = a <;> by_cases hib : i = b
    · exact absurd (hia.symm.trans hib) hab
    · subst hia; simp [hab]
    · subst hib; simp [hab.symm]
    · simp only [hia, hib, ↓reduceIte]; norm_num
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

private lemma pairContrast_dot_disjoint {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n}
    (hdisj : Disjoint ({a₁, b₁} : Finset (Fin n)) {a₂, b₂}) :
    pairContrast a₁ b₁ ⬝ᵥ pairContrast a₂ b₂ = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h1 : i ∈ ({a₁, b₁} : Finset (Fin n))
  · have h2 := Finset.disjoint_left.mp hdisj h1
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    simp [pairContrast_def, h2.1, h2.2]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
    simp [pairContrast_def, h1.1, h1.2]

private lemma pairContrast_dot_fn {n : ℕ} (a b : Fin n) (Y : Fin n → ℝ) :
    pairContrast a b ⬝ᵥ Y = Y a - Y b := by
  simp [pairContrast_def, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

private lemma directPair_sum_sq_orthog {d : ℕ} (hd : 0 < d) (r : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (w : CellIndex d r × Fin n × Fin n → ℝ) :
    ∑ i : Fin n, (∑ e ∈ directClosePairs hd r X δ, w e * pairContrast e.2.1 e.2.2 i) ^ 2 =
      2 * ∑ e ∈ directClosePairs hd r X δ, w e ^ 2 := by
  set A := directClosePairs hd r X δ
  have hexp : ∀ i : Fin n, (∑ e ∈ A, w e * pairContrast e.2.1 e.2.2 i) ^ 2 =
      ∑ e₁ ∈ A, ∑ e₂ ∈ A, w e₁ * w e₂ *
        (pairContrast e₁.2.1 e₁.2.2 i * pairContrast e₂.2.1 e₂.2.2 i) := fun i => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm (s := Finset.univ) (t := A)]
  have hswap : ∀ e₁ ∈ A, ∑ i : Fin n, ∑ e₂ ∈ A,
      w e₁ * w e₂ * (pairContrast e₁.2.1 e₁.2.2 i * pairContrast e₂.2.1 e₂.2.2 i) =
      ∑ e₂ ∈ A, w e₁ * w e₂ *
        (pairContrast e₁.2.1 e₁.2.2 ⬝ᵥ pairContrast e₂.2.1 e₂.2.2) := fun e₁ _ => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_congr rfl hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₁ he₁ => ?_
  rw [Finset.sum_eq_single e₁]
  · rw [pairContrast_dot_self (lt_of_mem_directClosePairs he₁).ne]; ring
  · intro e₂ he₂ hne
    rw [pairContrast_dot_disjoint (pairwise_disjoint_directClosePairs hd r X δ
      (Finset.mem_coe.mpr he₁) (Finset.mem_coe.mpr he₂) hne.symm), mul_zero]
  · intro h; exact absurd he₁ h

lemma directPairMatrix_trace {d : ℕ} (hd : 0 < d) (r : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    (hM : 0 < (directClosePairs hd r X δ).card) :
    (directPairMatrix hd r X δ).trace = 1 := by
  set A := directClosePairs hd r X δ
  simp only [Matrix.trace, Matrix.diag_apply, directPairMatrix_apply]
  rw [Finset.sum_comm]
  calc ∑ e ∈ A, ∑ i : Fin n, ((A.card : ℝ)⁻¹ / 2) *
          pairContrast e.2.1 e.2.2 i * pairContrast e.2.1 e.2.2 i
      = ∑ e ∈ A, ((A.card : ℝ)⁻¹ / 2) * (pairContrast e.2.1 e.2.2 ⬝ᵥ pairContrast e.2.1 e.2.2) :=
        Finset.sum_congr rfl fun _ _ => by
          simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ _e ∈ A, (A.card : ℝ)⁻¹ := Finset.sum_congr rfl fun e he => by
          rw [pairContrast_dot_self (lt_of_mem_directClosePairs he).ne]; ring
    _ = 1 := by
          have hpos : (A.card : ℝ) ≠ 0 := by positivity
          rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos]

lemma directPairMatrix_mul_self_trace {d : ℕ} (hd : 0 < d) (r : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    (hM : 0 < (directClosePairs hd r X δ).card) :
    (directPairMatrix hd r X δ * directPairMatrix hd r X δ).trace =
      ((directClosePairs hd r X δ).card : ℝ)⁻¹ := by
  set A := directClosePairs hd r X δ
  rw [← sum_sq_eq_trace_mul_self (directPairMatrix_isSymm hd r X δ)]
  have hrow : ∀ i : Fin n, ∑ j : Fin n, directPairMatrix hd r X δ i j ^ 2 =
      2 * ∑ e ∈ A, (((A.card : ℝ)⁻¹ / 2) * pairContrast e.2.1 e.2.2 i) ^ 2 := fun i => by
    have h := directPair_sum_sq_orthog hd r X δ
      (fun e => ((A.card : ℝ)⁻¹ / 2) * pairContrast e.2.1 e.2.2 i)
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [directPairMatrix_apply]
  simp_rw [hrow, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := A)]
  have hdot : ∀ e ∈ A, ∑ i : Fin n, (((A.card : ℝ)⁻¹ / 2) * pairContrast e.2.1 e.2.2 i) ^ 2 =
      2 * ((A.card : ℝ)⁻¹ / 2) ^ 2 := fun e he => by
    calc ∑ i : Fin n, (((A.card : ℝ)⁻¹ / 2) * pairContrast e.2.1 e.2.2 i) ^ 2
        = ((A.card : ℝ)⁻¹ / 2) ^ 2 * (pairContrast e.2.1 e.2.2 ⬝ᵥ pairContrast e.2.1 e.2.2) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 2 * ((A.card : ℝ)⁻¹ / 2) ^ 2 := by
          rw [pairContrast_dot_self (lt_of_mem_directClosePairs he).ne]; ring
  rw [Finset.sum_congr rfl hdot, Finset.sum_const, nsmul_eq_mul]
  have hpos : (A.card : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

lemma directPairMatrix_mulVec_sq {d : ℕ} (hd : 0 < d) (r : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (fVec : Fin n → ℝ) :
    ∑ i : Fin n, (∑ j : Fin n, directPairMatrix hd r X δ i j * fVec j) ^ 2 =
      ((directClosePairs hd r X δ).card : ℝ)⁻¹ ^ 2 *
        ∑ e ∈ directClosePairs hd r X δ, (fVec e.2.1 - fVec e.2.2) ^ 2 / 2 := by
  set A := directClosePairs hd r X δ
  let α : CellIndex d r × Fin n × Fin n → ℝ := fun e =>
    ((A.card : ℝ)⁻¹ / 2) * (fVec e.2.1 - fVec e.2.2)
  have hrow : ∀ i : Fin n, ∑ j : Fin n, directPairMatrix hd r X δ i j * fVec j =
      ∑ e ∈ A, α e * pairContrast e.2.1 e.2.2 i := fun i => by
    simp only [directPairMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    calc ∑ j : Fin n, ((A.card : ℝ)⁻¹ / 2) * pairContrast e.2.1 e.2.2 i *
            pairContrast e.2.1 e.2.2 j * fVec j
        = ((A.card : ℝ)⁻¹ / 2) * (pairContrast e.2.1 e.2.2 ⬝ᵥ fVec) *
            pairContrast e.2.1 e.2.2 i := by
          simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = α e * pairContrast e.2.1 e.2.2 i := by rw [pairContrast_dot_fn]
  simp_rw [hrow]
  rw [directPair_sum_sq_orthog hd r X δ α, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by dsimp only [α]; ring

lemma directPairUnclippedEst_eq_quadForm (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {n : ℕ}
    (δ : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin c.d)) (Y : Fin n → ℝ)
    (hM : 0 < (directClosePairs hd r X δ).card) :
    directPairUnclippedEst c hd r δ (X, Y) =
      ∑ i : Fin n, ∑ j : Fin n, directPairMatrix hd r X δ i j * Y i * Y j := by
  rw [directPairUnclippedEst_def]; simp only [hM, ↓reduceIte]
  set A := directClosePairs hd r X δ
  simp only [directPairMatrix_apply, Finset.sum_mul]
  have hswap : ∀ i : Fin n,
      (∑ j : Fin n, ∑ e ∈ directClosePairs hd r X δ,
        (((directClosePairs hd r X δ).card : ℝ)⁻¹ / 2 * pairContrast e.2.1 e.2.2 i *
          pairContrast e.2.1 e.2.2 j) * Y i * Y j) =
      ∑ e ∈ directClosePairs hd r X δ, ∑ j : Fin n,
        (((directClosePairs hd r X δ).card : ℝ)⁻¹ / 2 * pairContrast e.2.1 e.2.2 i *
          pairContrast e.2.1 e.2.2 j) * Y i * Y j := fun _ => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm (s := Finset.univ) (t := directClosePairs hd r X δ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hdiv : (A.card : ℝ)⁻¹ * ((Y e.2.1 - Y e.2.2) ^ 2 / 2) =
      ((A.card : ℝ)⁻¹ / 2) * (Y e.2.1 - Y e.2.2) ^ 2 := by ring
  rw [hdiv, ← pairContrast_dot_fn e.2.1 e.2.2 Y, sq, dotProduct, Finset.sum_mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma directPair_condExp_eq (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {n : ℕ}
    (δ : ℝ) (θ : RegressionParam c.d) (x : Fin n → EuclideanSpace ℝ (Fin c.d))
    (hM : 0 < (directClosePairs hd r x δ).card)
    (herr : ∀ i : Fin n, ErrorMomentsAt c.M4 θ.sigmaSq θ.Q (x i)) :
    condExpGivenX θ (fun ω => directPairUnclippedEst c hd r δ
        (ω.1, fun i => θ.f (ω.1 i) + ω.2 i)) x =
      θ.sigmaSq + ((directClosePairs hd r x δ).card : ℝ)⁻¹ *
        ∑ e ∈ directClosePairs hd r x δ, (θ.f (x e.2.1) - θ.f (x e.2.2)) ^ 2 / 2 := by
  have : ∀ i, IsProbabilityMeasure (θ.Q (x i)) := fun i =>
    θ.isMarkovKernel_Q.isProbabilityMeasure (x i)
  have herr' := fun i => (ErrorMomentsAt_def c.M4 θ.sigmaSq θ.Q (x i)).mp (herr i)
  have h2 : ∀ i, Integrable (fun u : ℝ => u ^ 2) (θ.Q (x i)) := fun i =>
    (herr i).integrable_pow (this i) (k := 2) (by omega)
  have h1 : ∀ i, Integrable (fun u : ℝ => u) (θ.Q (x i)) := fun i => by
    simpa only [pow_one] using (herr i).integrable_pow (this i) (k := 1) (by omega)
  let A := directPairMatrix hd r x δ
  let fVec : Fin n → ℝ := fun i => θ.f (x i)
  have hTr := directPairMatrix_trace hd r x δ hM
  have hexp : ∀ ε : Fin n → ℝ,
      directPairUnclippedEst c hd r δ (x, fun i => θ.f (x i) + ε i) =
      (∑ i, ∑ j, A i j * fVec i * fVec j) + 2 * (∑ i, (∑ j, A i j * fVec j) * ε i) +
      (∑ i, ∑ j, A i j * ε i * ε j) := fun ε => by
    rw [directPairUnclippedEst_eq_quadForm c hd r δ x _ hM]
    have h1' : (∑ i, ∑ j, A i j * fVec i * ε j) = ∑ i, (∑ j, A i j * fVec j) * ε i := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [A]; rw [(directPairMatrix_isSymm hd r x δ).apply i j]
    have h2' : (∑ i, ∑ j, A i j * ε i * fVec j) = ∑ i, (∑ j, A i j * fVec j) * ε i :=
      Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    have h3' : (∑ i, ∑ j, A i j * (fVec i + ε i) * (fVec j + ε j)) =
        (∑ i, ∑ j, A i j * fVec i * fVec j) + (∑ i, ∑ j, A i j * fVec i * ε j) +
        (∑ i, ∑ j, A i j * ε i * fVec j) + (∑ i, ∑ j, A i j * ε i * ε j) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    change ∑ i, ∑ j, A i j * (fVec i + ε i) * (fVec j + ε j) = _
    linarith
  have hquad_f : ∑ i, ∑ j, A i j * fVec i * fVec j =
      ((directClosePairs hd r x δ).card : ℝ)⁻¹ *
        ∑ e ∈ directClosePairs hd r x δ, (fVec e.2.1 - fVec e.2.2) ^ 2 / 2 := by
    have h0 := directPairUnclippedEst_eq_quadForm c hd r δ x fVec hM
    rw [directPairUnclippedEst_def] at h0; simp only [hM, ↓reduceIte] at h0
    exact h0.symm
  rw [condExpGivenX_def, errorPiKernel_apply θ.Q θ.isMarkovKernel_Q n x]
  have hint_const : Integrable (fun _ : Fin n → ℝ => ∑ i, ∑ j, A i j * fVec i * fVec j)
      (Measure.pi fun i => θ.Q (x i)) := integrable_const _
  have hint_lin : Integrable (fun ε : Fin n → ℝ => 2 * ∑ i, (∑ j, A i j * fVec j) * ε i)
      (Measure.pi fun i => θ.Q (x i)) := (integrable_pi_linear h1 _).const_mul 2
  have hint_quad : Integrable (fun ε : Fin n → ℝ => ∑ i, ∑ j, A i j * ε i * ε j)
      (Measure.pi fun i => θ.Q (x i)) := integrable_pi_quadForm h2 A
  calc ∫ ε : Fin n → ℝ, directPairUnclippedEst c hd r δ (x, fun i => θ.f (x i) + ε i)
        ∂(Measure.pi fun i => θ.Q (x i))
      = ∫ ε : Fin n → ℝ,
          ((∑ i, ∑ j, A i j * fVec i * fVec j) + 2 * (∑ i, (∑ j, A i j * fVec j) * ε i)) +
          (∑ i, ∑ j, A i j * ε i * ε j) ∂(Measure.pi fun i => θ.Q (x i)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ε => ?_)
          exact hexp ε
    _ = (∫ ε : Fin n → ℝ,
          (∑ i, ∑ j, A i j * fVec i * fVec j) + 2 * (∑ i, (∑ j, A i j * fVec j) * ε i)
          ∂(Measure.pi fun i => θ.Q (x i))) +
        ∫ ε : Fin n → ℝ, (∑ i, ∑ j, A i j * ε i * ε j) ∂(Measure.pi fun i => θ.Q (x i)) :=
          integral_add (hint_const.add hint_lin) hint_quad
    _ = ((∫ _ : Fin n → ℝ, (∑ i, ∑ j, A i j * fVec i * fVec j)
            ∂(Measure.pi fun i => θ.Q (x i))) +
          ∫ ε : Fin n → ℝ, 2 * (∑ i, (∑ j, A i j * fVec j) * ε i)
            ∂(Measure.pi fun i => θ.Q (x i))) +
        θ.sigmaSq * A.trace := by
          rw [integral_add hint_const hint_lin,
            integral_pi_quadForm_eq_trace (fun i => (herr' i).1) h2 (fun i => (herr' i).2.1) A]
    _ = θ.sigmaSq + ((directClosePairs hd r x δ).card : ℝ)⁻¹ *
          ∑ e ∈ directClosePairs hd r x δ, (θ.f (x e.2.1) - θ.f (x e.2.2)) ^ 2 / 2 := by
          rw [integral_const, probReal_univ, one_smul, integral_const_mul,
            integral_pi_linear_eq_zero h1 (fun i => (herr' i).1), mul_zero, add_zero,
            hTr, mul_one, hquad_f, add_comm]

lemma directPair_unclipped_memLp_fiber (c : ModelConstants) (hd : 0 < c.d) (r : ℕ)
    {n : ℕ} (δ : ℝ) (θ : RegressionParam c.d) (x : Fin n → EuclideanSpace ℝ (Fin c.d))
    (herr : ∀ i : Fin n, ErrorMomentsAt c.M4 θ.sigmaSq θ.Q (x i)) :
    MemLp (fun ε : Fin n → ℝ =>
      directPairUnclippedEst c hd r δ (x, fun i => θ.f (x i) + ε i))
      2 (errorPiKernel θ.Q n x) := by
  have : ∀ i, IsProbabilityMeasure (θ.Q (x i)) := fun i =>
    θ.isMarkovKernel_Q.isProbabilityMeasure (x i)
  have hm : Measurable (fun ε : Fin n → ℝ =>
      directPairUnclippedEst c hd r δ (x, fun i => θ.f (x i) + ε i)) :=
    (measurable_directPairUnclippedEst c hd r n δ).comp
      (measurable_const.prodMk (measurable_pi_iff.mpr fun i =>
        measurable_const.add (measurable_pi_apply i)))
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
    errorPiKernel_apply θ.Q θ.isMarkovKernel_Q n x]
  by_cases hM : 0 < (directClosePairs hd r x δ).card
  · have h4 : ∀ i, Integrable (fun u : ℝ => u ^ 4) (θ.Q (x i)) := fun i =>
      (herr i).integrable_pow (this i) (k := 4) (by omega)
    have hpi4 : ∀ i : Fin n, Integrable (fun ε : Fin n → ℝ => ε i ^ 4)
        (Measure.pi fun i => θ.Q (x i)) := fun i =>
      (measurePreserving_eval (fun i => θ.Q (x i)) i).integrable_comp_of_integrable (h4 i)
    have hdom_pair : ∀ e ∈ directClosePairs hd r x δ,
        Integrable (fun ε : Fin n → ℝ =>
          ((θ.f (x e.2.1) + ε e.2.1 - (θ.f (x e.2.2) + ε e.2.2)) ^ 2 / 2) ^ 2)
          (Measure.pi fun i => θ.Q (x i)) := fun e _ => by
      let C₀ : ℝ := (θ.f (x e.2.1) - θ.f (x e.2.2)) ^ 4
      have hdom : Integrable (fun ε : Fin n → ℝ =>
          27 * (C₀ + ε e.2.1 ^ 4 + ε e.2.2 ^ 4)) (Measure.pi fun i => θ.Q (x i)) :=
        (((integrable_const C₀).add (hpi4 e.2.1)).add (hpi4 e.2.2)).const_mul 27
      have hm_e : Measurable (fun ε : Fin n → ℝ =>
          ((θ.f (x e.2.1) + ε e.2.1 - (θ.f (x e.2.2) + ε e.2.2)) ^ 2 / 2) ^ 2) :=
        ((((measurable_const.add (measurable_pi_apply e.2.1)).sub
          (measurable_const.add (measurable_pi_apply e.2.2))).pow_const 2).div_const 2).pow_const
          2
      refine hdom.mono' hm_e.aestronglyMeasurable (Filter.Eventually.of_forall fun ε => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      set a := θ.f (x e.2.1) - θ.f (x e.2.2)
      set b := ε e.2.1
      set c₀ := -ε e.2.2
      have h3 : (a + b + c₀) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c₀ ^ 4) := by
        have hsq1 : (a + b + c₀) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c₀ ^ 2) := by
          nlinarith [sq_nonneg (a - b), sq_nonneg (b - c₀), sq_nonneg (c₀ - a)]
        have hsq2 : (a ^ 2 + b ^ 2 + c₀ ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c₀ ^ 4) := by
          nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c₀ ^ 2),
            sq_nonneg (c₀ ^ 2 - a ^ 2)]
        have h4pow : (a + b + c₀) ^ 4 = ((a + b + c₀) ^ 2) ^ 2 := by ring
        nlinarith
      have hpow : ((θ.f (x e.2.1) + ε e.2.1 - (θ.f (x e.2.2) + ε e.2.2)) ^ 2 / 2) ^ 2 =
          (a + b + c₀) ^ 4 / 4 := by dsimp [a, b, c₀]; ring
      have hc0_4 : c₀ ^ 4 = ε e.2.2 ^ 4 := by dsimp [c₀]; ring
      rw [hc0_4] at h3
      rw [hpow]
      nlinarith [sq_nonneg (a ^ 2), sq_nonneg (ε e.2.1 ^ 2), sq_nonneg (ε e.2.2 ^ 2)]
    set A := directClosePairs hd r x δ
    have hdom_all : Integrable (fun ε : Fin n → ℝ => (A.card : ℝ)⁻¹ * ∑ e ∈ A,
        ((θ.f (x e.2.1) + ε e.2.1 - (θ.f (x e.2.2) + ε e.2.2)) ^ 2 / 2) ^ 2)
        (Measure.pi fun i => θ.Q (x i)) :=
      (integrable_finsetSum A fun e he => hdom_pair e he).const_mul _
    refine hdom_all.mono' (hm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ε => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), directPairUnclippedEst_def]
    dsimp only
    simp only [show 0 < (directClosePairs hd r x δ).card from hM, ↓reduceIte]
    let g : CellIndex c.d r × Fin n × Fin n → ℝ := fun e =>
      (θ.f (x e.2.1) + ε e.2.1 - (θ.f (x e.2.2) + ε e.2.2)) ^ 2 / 2
    have hcs : (∑ e ∈ A, g e) ^ 2 ≤ (A.card : ℝ) * ∑ e ∈ A, g e ^ 2 := by
      have h1 : ∀ e₁ ∈ A, ∑ e₂ ∈ A, (g e₁ - g e₂) ^ 2 =
          (A.card : ℝ) * g e₁ ^ 2 - 2 * g e₁ * (∑ e₂ ∈ A, g e₂) + ∑ e₂ ∈ A, g e₂ ^ 2 := by
        intro e₁ _
        simp_rw [sub_sq]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
      have hnn : (0 : ℝ) ≤ ∑ e₁ ∈ A, ∑ e₂ ∈ A, (g e₁ - g e₂) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, ← sq,
        Finset.sum_const, nsmul_eq_mul] at hnn
      linarith
    rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    have hA_pos : (0 : ℝ) < A.card := by positivity
    calc (∑ e ∈ A, g e) ^ 2
        ≤ (A.card : ℝ) * ∑ e ∈ A, g e ^ 2 := hcs
      _ = ((A.card : ℝ)⁻¹ * ∑ e ∈ A, g e ^ 2) * (A.card : ℝ) ^ 2 := by
          field_simp [hA_pos.ne']
  · have hconst : (fun ε : Fin n → ℝ =>
        (directPairUnclippedEst c hd r δ (x, fun i => θ.f (x i) + ε i)) ^ 2) =
        fun _ => ((c.vMin + c.vMax) / 2) ^ 2 := by
      ext ε; simp [directPairUnclippedEst_def, hM]
    rw [hconst]; exact integrable_const _


end Papers.arxiv_2609_08783
