module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "The Moran--Hutchinson
   formula in semimetric spaces", arXiv:2608.16817, https://arxiv.org/abs/2608.16817v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16817.SimilitudesAndCutSets

/-!
# The Moran--Hutchinson Formula in Semimetric Spaces

This module formalizes the main dimension and Hausdorff measure results of Section 4 of
Kazuki Okamura, *The Moran--Hutchinson formula in semimetric spaces* (`arXiv:2608.16817v1`),
under standard Lean axioms:
- Similarity dimension existence, uniqueness, alphabet bound $\ell \ge 2$, minimal cut-set weight
  sum, and attractor decompositions (`two_le_of_sum_rpow_eq_one`, `existsUnique_similarityDim`,
  `sum_wordProd_of_isMinimalCutSet`, `attractor_eq_biUnion_of_isCutSet`).
- Small-scale open-set mass upper bound $\mu_{\mathbf{p}}(U) \le C_0 \rho^\alpha$
  (`exists_invariantMeasure_open_bound`) and non-atomicity
  (`nullSingletonClass_invariantMeasure`).
- Linear-diameter open supersets (`exists_open_superset_diam_le`), the
  Moran--Hutchinson formula (`moran_hutchinson_formula`), and converse
  exponent bounds (`one_le_sum_rpow_of_hausdorffMeasure_pos_lt_top`,
  `sum_rpow_eq_one_of_hausdorffMeasure_inter_eq_zero`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_16817

variable {X : Type*}

/-! ### Similarity dimension, cut-set mass identity, and attractor decompositions -/

/-- If $r_j \in (0, 1)$ for all $j \in \mathrm{Fin}\,\ell$ and $\sum_{j=1}^\ell r_j^\alpha = 1$
with $\alpha > 0$, then $\ell \ge 2$. -/
theorem two_le_of_sum_rpow_eq_one {ℓ : ℕ} {r : Fin ℓ → ℝ} {α : ℝ} (hα : 0 < α)
    (hr : ∀ j : Fin ℓ, 0 < r j ∧ r j < 1) (hsum : ∑ j : Fin ℓ, r j ^ α = 1) : 2 ≤ ℓ := by
  rcases ℓ with _ | _ | ℓ
  · simp at hsum
  · rw [Fin.sum_univ_one] at hsum; linarith [Real.rpow_lt_one (hr 0).1.le (hr 0).2 hα]
  · omega

/-- For $\ell \ge 2$ and contraction ratios $r_j \in (0, 1)$, there exists a unique similarity
dimension $\alpha > 0$ such that $\sum_{j=1}^\ell r_j^\alpha = 1$. -/
theorem existsUnique_similarityDim {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {r : Fin ℓ → ℝ}
    (hr : ∀ j : Fin ℓ, 0 < r j ∧ r j < 1) : ∃! α : ℝ, 0 < α ∧ ∑ j : Fin ℓ, r j ^ α = 1 := by
  classical
  have _ : NeZero ℓ := ⟨by omega⟩
  let g : ℝ → ℝ := fun α ↦ ∑ j : Fin ℓ, r j ^ α
  have hg_anti : StrictAnti g := fun α₁ α₂ hlt ↦
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
      Real.rpow_lt_rpow_of_exponent_gt (hr j).1 (hr j).2 hlt
  have hg_cont : Continuous g := by
    suffices ∀ s : Finset (Fin ℓ), Continuous fun α : ℝ ↦ ∑ j ∈ s, r j ^ α from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j t hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (continuous_const.rpow continuous_id fun _ ↦ Or.inl (hr j).1.ne').add ih
  have hlim : Tendsto (fun α : ℝ ↦ (ℓ : ℝ) * maxRatio r ^ α) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_atTop_of_base_lt_one (maxRatio r)
      (by linarith [maxRatio_pos fun j ↦ (hr j).1])
      (maxRatio_lt_one fun j ↦ (hr j).2)).const_mul (ℓ : ℝ)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds zero_lt_one))
  let B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hgB_lt : g B < 1 := (Finset.sum_le_sum fun j _ ↦
    Real.rpow_le_rpow (hr j).1.le (le_maxRatio r j) hB_pos.le).trans_lt
      (by simpa using hM B (le_max_left M 1))
  have hg0_gt : 1 < g 0 := by
    rw [show g 0 = (ℓ : ℝ) by simp [g]]; linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
  obtain ⟨α, ⟨hα0, _⟩, hgα⟩ :=
    intermediate_value_Icc' hB_pos.le hg_cont.continuousOn ⟨hgB_lt.le, hg0_gt.le⟩
  exact ⟨α, ⟨lt_of_le_of_ne hα0 fun h0 ↦ by subst h0; linarith, hgα⟩,
    fun β ⟨_, hgβ⟩ ↦ hg_anti.injective (hgβ.trans hgα.symm)⟩

/-- Along any finite minimal cut-set $P$, positive normalized weights $p_j > 0$ with
$\sum_{j=1}^\ell p_j = 1$ satisfy $\sum_{\sigma \in P} p_\sigma = 1$. -/
theorem sum_wordProd_of_isMinimalCutSet {ℓ : ℕ} {p : Fin ℓ → ℝ} (hp_pos : ∀ j : Fin ℓ, 0 < p j)
    (hp_sum : ∑ j : Fin ℓ, p j = 1) {P : Finset (List (Fin ℓ))}
    (hP : IsMinimalCutSet (P : Set (List (Fin ℓ)))) : ∑ σ ∈ P, wordProd p σ = 1 := by
  let ν := symbolProductMeasure p
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_symbolProductMeasure p hp_pos hp_sum
  let C : List (Fin ℓ) → Set (ℕ → Fin ℓ) := fun σ ↦ {ξ | IsWordPrefixOfSeq σ ξ}
  have hpart : (univ : Set (ℕ → Fin ℓ)) = ⋃ σ ∈ P, C σ := by
    ext ξ; simp only [mem_univ, mem_iUnion, C, mem_ofPred_eq, true_iff]
    obtain ⟨σ, hσP, hσξ⟩ := isCutSet_iff.mp (isMinimalCutSet_iff.mp hP).1 ξ
    exact ⟨σ, Finset.mem_coe.mp hσP, hσξ⟩
  have hdisj : (P : Set (List (Fin ℓ))).PairwiseDisjoint C := fun σ hσ τ hτ hne ↦
    Set.disjoint_left.mpr fun ξ hσξ hτξ ↦ hne ((hP.existsUnique ξ).unique ⟨hσ, hσξ⟩ ⟨hτ, hτξ⟩)
  have h1 : (1 : ℝ≥0∞) = ∑ σ ∈ P, ENNReal.ofReal (wordProd p σ) := by
    rw [← measure_univ (μ := ν), hpart, measure_biUnion_finset hdisj fun σ _ ↦
      measurableSet_cylinder_isWordPrefixOfSeq σ]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [show C σ = {ξ | IsWordPrefixOfSeq σ ξ ∧ (fun i ↦ ξ (i + σ.length)) ∈ univ} by
      ext; simp [C]]
    change symbolProductMeasure p _ = _
    rw [symbolProductMeasure_word_shift p hp_pos hp_sum σ MeasurableSet.univ]
    change ENNReal.ofReal (wordProd p σ) * ν univ = _; rw [measure_univ, mul_one]
  have hnn : ∀ σ ∈ P, 0 ≤ wordProd p σ := fun σ _ ↦ wordProd_nonneg (fun j ↦ (hp_pos j).le) σ
  rw [← ENNReal.ofReal_sum_of_nonneg hnn] at h1
  simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)] using (congrArg ENNReal.toReal h1).symm

/-- For positive ratios $r_j > 0$ with $\sum_{j=1}^\ell r_j^\alpha = 1$, the sum of $r_w^\alpha$
over all words $w$ of length $n$ equals $1$. -/
theorem sum_wordProd_rpow_length_eq_one {ℓ : ℕ} {r : Fin ℓ → ℝ} {α : ℝ}
    (hr : ∀ j : Fin ℓ, 0 < r j) (hsum : ∑ j : Fin ℓ, r j ^ α = 1) (n : ℕ) :
    ∑ w : Fin n → Fin ℓ, wordProd r (List.ofFn w) ^ α = 1 := by
  induction n with
  | zero =>
    have _ : Unique (Fin 0 → Fin ℓ) := Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique, List.ofFn_zero, wordProd_nil, Real.one_rpow]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin ℓ), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_cons, wordProd_cons]
    simp_rw [fun (j : Fin ℓ) (w : Fin n → Fin ℓ) ↦
      Real.mul_rpow (z := α) (hr j).le (wordProd_pos hr (List.ofFn w)).le, ← Finset.mul_sum, ih,
      mul_one]
    exact hsum

/-- Iterating $K = \bigcup_{j=1}^\ell f_j(K)$ $n$ times expresses $K$ as the union of $f_w(K)$
over all words $w$ of length $n$. -/
theorem attractor_eq_iUnion_length {ℓ : ℕ} {f : Fin ℓ → X → X} {K : Set X}
    (hK : K = ⋃ j : Fin ℓ, f j '' K) (n : ℕ) :
    K = ⋃ w : Fin n → Fin ℓ, wordMap f (List.ofFn w) '' K := by
  induction n with
  | zero =>
    ext x; simp only [mem_iUnion, List.ofFn_zero, wordMap_nil, image_id]
    exact ⟨fun hx ↦ ⟨Fin.elim0, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  | succ n ih =>
    ext x; simp only [mem_iUnion]; constructor
    · intro hx; rw [hK, mem_iUnion] at hx; obtain ⟨j, y, hyK, rfl⟩ := hx
      rw [ih, mem_iUnion] at hyK; obtain ⟨w, z, hzK, rfl⟩ := hyK
      exact ⟨Fin.cons j w, z, hzK, by simp⟩
    · rintro ⟨w, z, hzK, rfl⟩; rw [hK, mem_iUnion]
      refine ⟨w 0, wordMap f (List.ofFn (Fin.tail w)) z, ?_, ?_⟩
      · rw [ih, mem_iUnion]; exact ⟨Fin.tail w, mem_image_of_mem _ hzK⟩
      · conv_rhs => rw [← Fin.cons_self_tail w]
        rw [List.ofFn_cons, wordMap_cons, Function.comp_apply]

/-- For any cut-set $P \subseteq \{1, \dots, \ell\}^*$, the attractor $K$ decomposes as
$K = \bigcup_{\sigma \in P} f_\sigma(K)$. -/
theorem attractor_eq_biUnion_of_isCutSet {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ] {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    {P : Set (List (Fin ℓ))} (hP : IsCutSet P) :
    (K : Set X) = ⋃ σ ∈ P, wordMap f σ '' (K : Set X) := by
  refine Subset.antisymm (fun x hxK ↦ ?_)
    (iUnion₂_subset fun σ _ ↦ wordMap_image_subset_attractor hK σ)
  obtain ⟨ξ, hξ⟩ := (codingMap_continuous_and_surjective hc hnorm hφ hf hK).2 ⟨x, hxK⟩
  obtain ⟨σ, hσP, hσξ⟩ := isCutSet_iff.mp hP ξ
  have hmem := codingMap_mem_prefixWord_image hc hnorm hφ hf hK ξ σ.length
  rw [isWordPrefixOfSeq_iff.mp hσξ, congrArg Subtype.val hξ] at hmem
  exact mem_iUnion₂.mpr ⟨σ, hσP, hmem⟩

/-! ### Open-set mass bound and non-atomicity of the invariant measure -/

/-- Under strong regularity, normality, local geometric doubling, the open set condition, and a
contracting surjective similitude system with $\sum_{j=1}^\ell r_j^\alpha = 1$ ($\alpha > 0$),
there exist $C_0 > 0$ and $\delta_0 > 0$ such that $\mu_{\mathbf{p}}(U) \le C_0 \rho^\alpha$ for
every $\rho \in (0, \delta_0)$ and every open set $U$ with $\mathrm{diam}(U) \le \rho$. -/
theorem exists_invariantMeasure_open_bound_of_local_doubling {c : X → X → ℝ}
    (hstrong : IsStronglyRegularSemimetric c) (hnorm : IsNormalSemimetric c)
    (hdoub : IsLocallySemimetricDoubling c) {ℓ : ℕ} [NeZero ℓ] {f : Fin ℓ → X → X}
    {r : Fin ℓ → ℝ} (hosc : OpenSetCondition c f) (hsim : IsContractingSimilitudeSystem c f r)
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1) :
    ∃ C₀ > 0, ∃ δ₀ > 0, ∀ {ρ : ℝ}, 0 < ρ → ρ < δ₀ → ∀ {U : Set X},
      @IsOpen X (semimetricTopology c) U → semimetricDiam c U ≤ ENNReal.ofReal ρ →
      invariantMeasure hstrong.isRegularSemimetric hnorm
        (fun j ↦ hsim.isRightContinuousComparisonFunction j)
        (fun j ↦ hsim.isSemimetricPhiContraction j) hK (fun j ↦ r j ^ α) U ≤
        ENNReal.ofReal (C₀ * ρ ^ α) := by
  classical
  let hc := hstrong.isRegularSemimetric
  let hφ := fun j : Fin ℓ ↦ hsim.isRightContinuousComparisonFunction j
  let hf := fun j : Fin ℓ ↦ hsim.isSemimetricPhiContraction j
  let p : Fin ℓ → ℝ := fun j ↦ r j ^ α
  have hp_pos : ∀ j, 0 < p j := fun j ↦ Real.rpow_pos_of_pos (hsim.ratio_pos j) α
  let _ : TopologicalSpace X := semimetricTopology c
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨V, ⟨z, hzV⟩, hV_bdd, hV_open, hV_inv, hV_disj⟩ := openSetCondition_iff.mp hosc
  obtain ⟨N₀, r₀, hr₀_pos, hdoub'⟩ := isLocallySemimetricDoubling_iff.mp hdoub
  obtain ⟨δ', hδ'_pos, hball_z⟩ := isOpen_semimetricTopology_iff.mp hV_open z hzV
  let δ : ℝ := min δ' (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ'_pos (by norm_num)
  have hδ_lt_one : δ < 1 := (min_le_right δ' (1 / 2)).trans_lt (by norm_num)
  have hball_sub_V : semimetricBall c z δ ⊆ V :=
    (semimetricBall_mono' z (min_le_left δ' (1 / 2))).trans hball_z
  have hV_diam_lt : semimetricDiam c V < ⊤ :=
    semimetricDiam_lt_top_of_isSemimetricBounded hc.isSemimetric hnorm hV_bdd
  let b : ℝ := 1 + (semimetricDiam c V).toReal
  have hb_ge_one : 1 ≤ b := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hV_sub_ball : V ⊆ semimetricBall c z b := fun y hyV ↦ by
    have h1 := ENNReal.ofReal_toReal hV_diam_lt.ne ▸ ofReal_le_semimetricDiam (c := c) hzV hyV
    rw [mem_semimetricBall_iff]
    linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1]
  have hrmin_pos : 0 < minRatio r := minRatio_pos hsim.ratio_pos
  have hrmin_lt_one : minRatio r < 1 := minRatio_lt_one hsim.ratio_lt_one
  let a : ℝ := δ * minRatio r
  obtain ⟨n₀, R₀, hR₀_pos, hcard_bound⟩ := exists_disjoint_sandwiched_card_bound_of_local_doubling
    hstrong hr₀_pos hdoub' (mul_pos hδ_pos hrmin_pos) ((by nlinarith : a < 1).trans_le hb_ge_one)
  have hN₀_pos : 0 < N₀ := by
    obtain ⟨s, hs_card, hs_cov⟩ := hdoub' z (half_pos hr₀_pos) (half_lt_self hr₀_pos)
    obtain ⟨w, hws, _⟩ :=
      mem_iUnion₂.mp (hs_cov (mem_semimetricBall_self hc.isSemimetric z (half_pos hr₀_pos)))
    exact (Finset.card_pos.mpr ⟨w, hws⟩).trans_le hs_card
  let C₀ : ℝ := ((N₀ ^ n₀ : ℕ) : ℝ)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; exact_mod_cast Nat.pow_pos hN₀_pos
  refine ⟨C₀, hC₀_pos, min R₀ (minRatio r), lt_min hR₀_pos hrmin_pos,
    fun {ρ} hρ_pos hρ_lt_δ₀ {U} hU_open hU_diam ↦ ?_⟩
  let P := scaleCutFinset hsim.ratio_pos hsim.ratio_lt_one ρ
  have hP_min : IsMinimalCutSet (P : Set (List (Fin ℓ))) := by
    rw [coe_scaleCutFinset]
    exact isMinimalCutSet_scaleCutSet hsim.ratio_pos hsim.ratio_lt_one hρ_pos
      ((hρ_lt_δ₀.trans_le (min_le_right _ _)).trans hrmin_lt_one)
  let μ := invariantMeasure hc hnorm hφ hf hK p
  obtain ⟨hμ_prob, hμ_supp, _, _⟩ :=
    exists_invariant_borel_probMeasure hc hnorm hφ hf hK p hp_pos hα_sum
  have hKc_subset := attractor_subset_closure_of_similitude hc hnorm hsim hK ⟨z, hzV⟩ hV_inv
  let Q := P.filter fun σ ↦ (U ∩ wordMap f σ '' V).Nonempty
  have hzero_outside : ∀ σ ∈ P, σ ∉ Q → μ (wordMap f σ ⁻¹' U) = 0 := fun σ hσP hσQ ↦ by
    by_contra hne_zero
    have hK_meet : (wordMap f σ ⁻¹' U ∩ (K : Set X)).Nonempty := by
      by_contra hempty; exact hne_zero (measure_mono_null
        (show wordMap f σ ⁻¹' U ⊆ (K : Set X)ᶜ from fun x hx hxK ↦ hempty ⟨x, hx, hxK⟩) hμ_supp)
    obtain ⟨x, hxU, hxK⟩ := hK_meet
    obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.mp (hKc_subset hxK) _
      (hU_open.preimage (wordMap_continuous hc hf σ)) hxU
    exact hσQ (Finset.mem_filter.mpr ⟨hσP, ⟨wordMap f σ y, hyU, mem_image_of_mem _ hyV⟩⟩)
  have hμ_le_Q : μ U ≤ (Q.card : ℝ≥0∞) * ENNReal.ofReal (ρ ^ α) := by
    change invariantMeasure hc hnorm hφ hf hK p U ≤ _
    rw [invariantMeasure_minimalCutSet_apply hc hnorm hφ hf hK p hp_pos hα_sum hP_min
      hU_open.measurableSet]
    change ∑ σ ∈ P, ENNReal.ofReal (wordProd p σ) * μ (wordMap f σ ⁻¹' U) ≤ _
    rw [← Finset.sum_subset (Finset.filter_subset _ P) fun σ hσP hσQ ↦ by
      rw [hzero_outside σ hσP hσQ, mul_zero]]
    refine (Finset.sum_le_sum fun σ hσQ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hσ_mem := mem_scaleCutFinset_iff.mp (Finset.filter_subset _ P hσQ)
    have hrpow_le : wordProd p σ ≤ ρ ^ α := by
      rw [show wordProd p σ = wordProd r σ ^ α from wordProd_rpow hsim.ratio_pos α σ]
      exact Real.rpow_le_rpow (wordProd_pos hsim.ratio_pos σ).le
        (mem_scaleCutSet_iff.mp hσ_mem).2.1 hα_pos.le
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hrpow_le) prob_le_one).trans_eq (mul_one _)
  let e : Fin Q.card ≃ {σ // σ ∈ Q} := Q.equivFin.symm
  let W : Fin Q.card → Set X := fun i ↦ wordMap f (e i).1 '' V
  have hP_disj := pairwise_disjoint_image_of_isMinimalCutSet (hsim.injective hc.isSemimetric)
    hV_inv hV_disj hP_min
  have hW_disj : Pairwise (Disjoint on W) := fun i j hij ↦
    hP_disj (Finset.filter_subset _ P (e i).2) (Finset.filter_subset _ P (e j).2) fun heq ↦
      hij (e.injective (Subtype.ext heq))
  have hW_sand : ∀ i : Fin Q.card,
      (∃ y, semimetricBall c y (a * ρ) ⊆ W i) ∧ (∃ w, W i ⊆ semimetricBall c w (b * ρ)) := by
    intro i; let σ := (e i).1
    have hσ_mem := mem_scaleCutFinset_iff.mp (Finset.filter_subset _ P (e i).2)
    refine ⟨⟨wordMap f σ z, ?_⟩, ⟨wordMap f σ z, ?_⟩⟩
    · have hgt := mul_minRatio_lt_wordProd_of_mem_scaleCutSet hsim.ratio_pos hρ_pos hσ_mem
      refine (semimetricBall_mono' _ (by dsimp [a]; nlinarith : a * ρ ≤ δ * wordProd r σ)).trans ?_
      rw [semimetricBall_wordMap_eq hsim σ δ z]; exact image_mono hball_sub_V
    · refine (image_mono hV_sub_ball).trans ?_
      rw [← semimetricBall_wordMap_eq hsim σ b z]
      exact semimetricBall_mono' _ (mul_le_mul_of_nonneg_left
        (mem_scaleCutSet_iff.mp hσ_mem).2.1 (zero_lt_one.trans_le hb_ge_one).le)
  have hQ_le : Q.card ≤ N₀ ^ n₀ := hcard_bound hρ_pos (hρ_lt_δ₀.trans_le (min_le_left _ _))
    W hW_disj hW_sand ⟨U, hU_diam, fun i ↦ (Finset.mem_filter.mp (e i).2).2⟩
  calc μ U ≤ (Q.card : ℝ≥0∞) * ENNReal.ofReal (ρ ^ α) := hμ_le_Q
    _ ≤ ((N₀ ^ n₀ : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ρ ^ α) := by gcongr
    _ = ENNReal.ofReal (C₀ * ρ ^ α) := by rw [ENNReal.ofReal_mul hC₀_pos.le]; simp [C₀]

/-- Under strong regularity, normality, geometric doubling, the open set condition, and a
contracting surjective similitude system with $\sum_{j=1}^\ell r_j^\alpha = 1$ ($\alpha > 0$),
there exist $C_0 > 0$ and $\delta_0 > 0$ such that $\mu_{\mathbf{p}}(U) \le C_0 \rho^\alpha$ for
every $\rho \in (0, \delta_0)$ and every open set $U$ with $\mathrm{diam}(U) \le \rho$. -/
theorem exists_invariantMeasure_open_bound {c : X → X → ℝ}
    (hstrong : IsStronglyRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) (hdoub : IsSemimetricDoubling c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hosc : OpenSetCondition c f)
    (hsim : IsContractingSimilitudeSystem c f r) {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1) :
    ∃ C₀ > 0, ∃ δ₀ > 0, ∀ {ρ : ℝ}, 0 < ρ → ρ < δ₀ → ∀ {U : Set X},
      @IsOpen X (semimetricTopology c) U → semimetricDiam c U ≤ ENNReal.ofReal ρ →
      invariantMeasure hstrong.isRegularSemimetric hnorm
        (fun j ↦ hsim.isRightContinuousComparisonFunction j)
        (fun j ↦ hsim.isSemimetricPhiContraction j) hK (fun j ↦ r j ^ α) U ≤
        ENNReal.ofReal (C₀ * ρ ^ α) :=
  exists_invariantMeasure_open_bound_of_local_doubling hstrong hnorm
    (IsSemimetricDoubling.isLocallySemimetricDoubling hdoub) hosc hsim hK hα_pos hα_sum

/-- Under the hypotheses of the open-set mass bound, every singleton has
$\mu_{\mathbf{p}}$-measure zero. -/
theorem invariantMeasure_singleton_eq_zero {c : X → X → ℝ}
    (hstrong : IsStronglyRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) (hdoub : IsSemimetricDoubling c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hosc : OpenSetCondition c f)
    (hsim : IsContractingSimilitudeSystem c f r) {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1) (x : X) :
    invariantMeasure hstrong.isRegularSemimetric hnorm
      (fun j ↦ hsim.isRightContinuousComparisonFunction j)
      (fun j ↦ hsim.isSemimetricPhiContraction j) hK (fun j ↦ r j ^ α) {x} = 0 := by
  let hc := hstrong.isRegularSemimetric
  let μ := invariantMeasure hc hnorm (fun j ↦ hsim.isRightContinuousComparisonFunction j)
    (fun j ↦ hsim.isSemimetricPhiContraction j) hK (fun j ↦ r j ^ α)
  obtain ⟨C₀, _, δ₀, hδ₀_pos, hbound⟩ :=
    exists_invariantMeasure_open_bound hstrong hnorm hdoub hosc hsim hK hα_pos hα_sum
  obtain ⟨hc_semi, C₁, hC₁_pos, R₁, hR₁_pos, hmod⟩ := isStronglyRegularSemimetric_iff.mp hstrong
  let δ₁ : ℝ := min R₁ (δ₀ / (C₁ + 1))
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, μ {x} ≤ ENNReal.ofReal (C₀ * (C₁ * δ) ^ α) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hR₁_pos (div_pos hδ₀_pos (by positivity)) : 0 < δ₁)]
      with δ ⟨hδ_pos, hδ_lt⟩
    obtain ⟨η, hη_pos, hball_sub⟩ := exists_semimetricBall_subset_semimetricInterior hc hδ_pos
    have hxU := hball_sub x (mem_semimetricBall_self hc_semi x hη_pos)
    have hU_diam : semimetricDiam c (semimetricInterior c (semimetricBall c x δ)) ≤
        ENNReal.ofReal (C₁ * δ) :=
      (semimetricDiam_le_triangleModulus_of_subset_ball hc_semi.comm
        (semimetricInterior_subset c _)).trans (hmod δ hδ_pos (hδ_lt.trans_le (min_le_left _ _)))
    have h1 : δ < δ₀ / (C₁ + 1) := hδ_lt.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    exact (measure_mono (singleton_subset_iff.mpr hxU)).trans
      (hbound (mul_pos hC₁_pos hδ_pos) (by nlinarith) (isOpen_semimetricInterior hc _) hU_diam)
  have hcont : Continuous fun δ : ℝ ↦ ENNReal.ofReal (C₀ * (C₁ * δ) ^ α) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul
      ((continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr hα_pos.le))
  have htend : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (C₀ * (C₁ * δ) ^ α)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα_pos.ne'] using
      hcont.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend hev)

/-- Under the hypotheses of the open-set mass bound, the invariant measure $\mu_{\mathbf{p}}$ is
non-atomic (`NullSingletonClass`). -/
theorem nullSingletonClass_invariantMeasure {c : X → X → ℝ}
    (hstrong : IsStronglyRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) (hdoub : IsSemimetricDoubling c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hosc : OpenSetCondition c f)
    (hsim : IsContractingSimilitudeSystem c f r) {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1) :
    @MeasureTheory.NullSingletonClass X (@borel X (semimetricTopology c))
      (invariantMeasure hstrong.isRegularSemimetric hnorm
        (fun j ↦ hsim.isRightContinuousComparisonFunction j)
        (fun j ↦ hsim.isSemimetricPhiContraction j) hK (fun j ↦ r j ^ α)) :=
  let _ : MeasurableSpace X := @borel X (semimetricTopology c)
  ⟨fun x ↦ invariantMeasure_singleton_eq_zero hstrong hnorm hdoub hosc hsim hK hα_pos hα_sum x⟩

/-! ### Open supersets of linear diameter and the Moran--Hutchinson theorem -/

/-- Under strong regularity, for every $\delta_1 > 0$ there exist $C_2 > 0$ and
$\delta_2 \in (0, \delta_1)$ such that every subset $A \subseteq X$ with
$0 < \mathrm{diam}(A) < \delta_2$ is contained in an open set $U$ satisfying
$\mathrm{diam}(U) \le C_2 \mathrm{diam}(A)$. -/
theorem exists_open_superset_diam_le {c : X → X → ℝ}
    (hstrong : IsStronglyRegularSemimetric c) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ C₂ > 0, ∃ δ₂ > 0, δ₂ < δ₁ ∧
      ∀ {A : Set X}, 0 < semimetricDiam c A → semimetricDiam c A < ENNReal.ofReal δ₂ →
        ∃ U : Set X, @IsOpen X (semimetricTopology c) U ∧ A ⊆ U ∧
          semimetricDiam c U ≤ ENNReal.ofReal C₂ * semimetricDiam c A := by
  obtain ⟨hc_semi, C₀, hC₀_pos, R₀, hR₀_pos, hmod⟩ := isStronglyRegularSemimetric_iff.mp hstrong
  let C₁ : ℝ := C₀ + 1
  have hC₁_gt_one : 1 < C₁ := by dsimp [C₁]; linarith
  let δ₁' : ℝ := min δ₁ R₀
  have hδ₁'_pos : 0 < δ₁' := lt_min hδ₁ hR₀_pos
  let C₂ : ℝ := 4 * C₁ ^ 2
  have hC₂_pos : 0 < C₂ := by positivity
  let δ₂ : ℝ := δ₁' / (4 * (C₁ + 1))
  have hδ₂_pos : 0 < δ₂ := div_pos hδ₁'_pos (by positivity)
  refine ⟨C₂, hC₂_pos, δ₂, hδ₂_pos,
    (div_lt_self hδ₁'_pos (by linarith)).trans_le (min_le_left _ _), fun {A} hA_pos hA_lt ↦ ?_⟩
  have hA_ne_top : semimetricDiam c A ≠ ⊤ := ne_top_of_lt hA_lt
  let dA : ℝ := (semimetricDiam c A).toReal
  have hdA_pos : 0 < dA := ENNReal.toReal_pos hA_pos.ne' hA_ne_top
  have hdA_eq : ENNReal.ofReal dA = semimetricDiam c A := ENNReal.ofReal_toReal hA_ne_top
  have hdA_lt_δ₂ : dA < δ₂ := (ENNReal.ofReal_lt_ofReal_iff hδ₂_pos).mp (hdA_eq.symm ▸ hA_lt)
  obtain ⟨x, hxA⟩ : A.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hA_pos
  have hA_sub_2dA : A ⊆ semimetricBall c x (2 * dA) := fun y hyA ↦ by
    have h1 := hdA_eq ▸ ofReal_le_semimetricDiam (c := c) hxA hyA
    rw [mem_semimetricBall_iff]; linarith [(ENNReal.ofReal_le_ofReal_iff hdA_pos.le).mp h1]
  have h4C₁_lt_R₀ : 4 * C₁ * dA < R₀ := by
    have hdiv := hdA_lt_δ₂; dsimp [δ₂] at hdiv; rw [lt_div_iff₀ (by positivity), mul_comm] at hdiv
    exact (by nlinarith : 4 * C₁ * dA < 4 * (C₁ + 1) * dA).trans
      (hdiv.trans_le (min_le_right _ _))
  let B₄ := semimetricBall c x (4 * C₁ * dA)
  refine ⟨semimetricInterior c B₄, isOpen_semimetricInterior hstrong.isRegularSemimetric B₄,
    hA_sub_2dA.trans fun y hy ↦ mem_semimetricInterior_iff.mpr
      ⟨by rw [mem_semimetricBall_iff] at hy ⊢; nlinarith, 2 * dA, by positivity, fun z hz ↦ ?_⟩,
    ?_⟩
  · rw [mem_semimetricBall_iff] at hy hz ⊢
    have h1 := (ofReal_le_semimetricTriangleModulus hy.le hz.le).trans
      (hmod (2 * dA) (by positivity) ((by nlinarith : 2 * dA < 4 * C₁ * dA).trans h4C₁_lt_R₀))
    have h2 : c x z ≤ C₀ * (2 * dA) := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    dsimp [C₁]; nlinarith
  · refine ((semimetricDiam_le_triangleModulus_of_subset_ball hc_semi.comm
      (semimetricInterior_subset c B₄)).trans
        (hmod (4 * C₁ * dA) (by positivity) h4C₁_lt_R₀)).trans
      ((ENNReal.ofReal_le_ofReal (by dsimp [C₁, C₂]; nlinarith :
        C₀ * (4 * C₁ * dA) ≤ C₂ * dA)).trans_eq ?_)
    rw [ENNReal.ofReal_mul hC₂_pos.le, hdA_eq]

private lemma semimetricHausdorffPremeasure_single_le {c : X → X → ℝ} (α : ℝ) {δ : ℝ≥0∞}
    {E : Set X} (hE : semimetricDiam c E ≤ δ) :
    semimetricHausdorffPremeasure c α δ E ≤ ⨆ _ : E.Nonempty, semimetricDiam c E ^ α := by
  rw [semimetricHausdorffPremeasure_apply]
  let u : ℕ → Set X := fun k ↦ if k = 0 then E else ∅
  refine (iInf₂_le_of_le u (fun x hx ↦ mem_iUnion.mpr ⟨0, by simp [u, hx]⟩)
    (iInf_le_of_le (fun k ↦ by dsimp [u]; split_ifs <;> simp [hE]) le_rfl)).trans ?_
  rw [tsum_eq_single 0 (fun k hk ↦ by simp [u, hk])]; simp [u]

private lemma semimetricHausdorffMeasure_eq_iSup (c : X → X → ℝ) (α : ℝ) (s : Set X) :
    semimetricHausdorffMeasure c α s =
      ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), semimetricHausdorffPremeasure c α δ s := by
  change (⨆ (δ : ℝ≥0∞) (_ : 0 < δ), semimetricHausdorffPremeasure c α δ) s = _
  simp only [OuterMeasure.iSup_apply]

/-- For a contracting surjective similitude system with $\sum_{j=1}^\ell r_j^\alpha = 1$
($\alpha > 0$), the $\alpha$-dimensional Hausdorff measure of $K = \bigcup_j f_j(K)$ equals its
scale-$\infty$ Hausdorff premeasure $\mathcal{H}^\alpha_\infty(K)$. -/
theorem semimetricHausdorffMeasure_attractor_eq_premeasure_top {c : X → X → ℝ} {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    {K : Set X} (hK : K = ⋃ j : Fin ℓ, f j '' K) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1) :
    semimetricHausdorffMeasure c α K = semimetricHausdorffPremeasure c α ⊤ K := by
  rw [semimetricHausdorffMeasure_eq_iSup]
  refine le_antisymm (iSup₂_le fun δ hδ ↦ ?_) (le_iSup₂_of_le ⊤ ENNReal.zero_lt_top le_rfl)
  by_cases hδ_top : δ = ⊤; · subst hδ_top; exact le_rfl
  rw [semimetricHausdorffPremeasure_apply c α ⊤ K]
  refine le_iInf fun t ↦ le_iInf fun ht_cov ↦ le_iInf fun _ ↦ ?_
  set S : ℝ≥0∞ := ∑' i, ⨆ _ : (t i).Nonempty, semimetricDiam c (t i) ^ α
  by_cases hS_top : S = ⊤; · rw [hS_top]; exact le_top
  have hS_rpow_lt : S ^ α⁻¹ < ⊤ := ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hα_pos.le) hS_top
  have hti_le (i : ℕ) : semimetricDiam c (t i) ≤ S ^ α⁻¹ := by
    rcases (t i).eq_empty_or_nonempty with hempty | hne; · simp [hempty]
    have hle : semimetricDiam c (t i) ^ α ≤ S := by
      simpa [hne] using le_tsum (fun j ↦ ⨆ _ : (t j).Nonempty, semimetricDiam c (t j) ^ α) i
    simpa [← ENNReal.rpow_mul, mul_inv_cancel₀ hα_pos.ne'] using
      ENNReal.rpow_le_rpow hle (inv_nonneg.mpr hα_pos.le)
  let B : ℝ := (S ^ α⁻¹).toReal + 1
  have htend : Tendsto (fun n : ℕ ↦ maxRatio r ^ n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (maxRatio_pos hsim.ratio_pos).le
      (maxRatio_lt_one hsim.ratio_lt_one)).mul_const B
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Iio_mem_nhds (ENNReal.toReal_pos hδ.ne' hδ_top)))
  have hcov_n : K ⊆ ⋃ i : ℕ, ⋃ w : Fin n → Fin ℓ, wordMap f (List.ofFn w) '' t i := fun x hxK ↦ by
    rw [attractor_eq_iUnion_length hK n, mem_iUnion] at hxK; obtain ⟨w, y, hyK, rfl⟩ := hxK
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (ht_cov hyK)
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨w, mem_image_of_mem _ hyi⟩⟩
  let m := semimetricHausdorffPremeasure c α δ
  calc m K ≤ m (⋃ i : ℕ, ⋃ w : Fin n → Fin ℓ, wordMap f (List.ofFn w) '' t i) := m.mono hcov_n
    _ ≤ ∑' i : ℕ, ∑ w : Fin n → Fin ℓ, m (wordMap f (List.ofFn w) '' t i) :=
        (measure_iUnion_le _).trans (tsum_le_tsum fun i ↦ measure_iUnion_fintype_le m _)
    _ ≤ ∑' i : ℕ, ⨆ _ : (t i).Nonempty, semimetricDiam c (t i) ^ α := tsum_le_tsum fun i ↦ by
        rcases (t i).eq_empty_or_nonempty with hempty | hne; · simp [hempty]
        have hterm_le (w : Fin n → Fin ℓ) : m (wordMap f (List.ofFn w) '' t i) ≤
            ENNReal.ofReal (wordProd r (List.ofFn w) ^ α) * semimetricDiam c (t i) ^ α := by
          have hdiam_eq := semimetricDiam_wordMap_of_similitude hsim (List.ofFn w) (t i)
          have hw_le : wordProd r (List.ofFn w) ≤ maxRatio r ^ n := by
            simpa using wordProd_le_pow_maxRatio (fun j ↦ (hsim.ratio_pos j).le) (List.ofFn w)
          have hdiam_le_δ : semimetricDiam c (wordMap f (List.ofFn w) '' t i) ≤ δ := by
            rw [hdiam_eq, ← ENNReal.ofReal_toReal hδ_top]
            have h1 : semimetricDiam c (t i) ≤ ENNReal.ofReal B :=
              (hti_le i).trans ((ENNReal.ofReal_toReal hS_rpow_lt.ne).symm ▸
                ENNReal.ofReal_le_ofReal (by dsimp [B]; linarith))
            refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hw_le) h1).trans ?_
            rw [← ENNReal.ofReal_mul (pow_nonneg (maxRatio_pos hsim.ratio_pos).le n)]
            exact ENNReal.ofReal_le_ofReal (hn n le_rfl).le
          refine (semimetricHausdorffPremeasure_single_le α hdiam_le_δ).trans_eq ?_
          simp only [hne.image _, ciSup_unique, hdiam_eq,
            ENNReal.mul_rpow_of_nonneg _ _ hα_pos.le,
            ENNReal.ofReal_rpow_of_pos (wordProd_pos hsim.ratio_pos _)]
        refine (Finset.sum_le_sum fun w _ ↦ hterm_le w).trans_eq ?_
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun w _ ↦
          Real.rpow_nonneg (wordProd_pos hsim.ratio_pos _).le α,
          sum_wordProd_rpow_length_eq_one hsim.ratio_pos hα_sum n, ENNReal.ofReal_one, one_mul]
        simp [hne]

/-- Upper Hausdorff bound $\mathcal{H}^\alpha(K) \le \mathrm{diam}(K)^\alpha$ for the attractor of
a contracting surjective similitude system with $\sum_{j=1}^\ell r_j^\alpha = 1$
($\alpha > 0$). -/
theorem semimetricHausdorffMeasure_attractor_le_diam_rpow {c : X → X → ℝ} {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    {K : Set X} (hK : K = ⋃ j : Fin ℓ, f j '' K) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1) :
    semimetricHausdorffMeasure c α K ≤ semimetricDiam c K ^ α := by
  rw [semimetricHausdorffMeasure_attractor_eq_premeasure_top hsim hK hα_pos hα_sum]
  refine (semimetricHausdorffPremeasure_single_le α le_top).trans ?_
  by_cases hne : K.Nonempty <;> simp [hne]

/-- Finiteness $\mathcal{H}^\alpha(K) < \infty$ of the $\alpha$-dimensional Hausdorff measure of
the compact attractor $K$ on a regular normal semimetric space. -/
theorem semimetricHausdorffMeasure_attractor_lt_top {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ] {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ}
    (hsim : IsContractingSimilitudeSystem c f r) {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1) :
    semimetricHausdorffMeasure c α (K : Set X) < ⊤ :=
  let _ : TopologicalSpace X := semimetricTopology c
  (semimetricHausdorffMeasure_attractor_le_diam_rpow hsim hK hα_pos hα_sum).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg hα_pos.le
      (semimetricDiam_lt_top_of_isCompact hc hnorm K.isCompact).ne)

/-- Upper Minkowski dimension bound $\overline{\dim}_{\mathrm{M}}(K) \le \alpha$ for the compact
attractor $K$ (with $\mathrm{diam}(K) > 0$) of a contracting surjective similitude system on a
regular normal semimetric space when $\sum_{j=1}^\ell r_j^\alpha = 1$ ($\alpha > 0$). -/
theorem semimetricUpperMinkowskiDim_attractor_le {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ] {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ}
    (hsim : IsContractingSimilitudeSystem c f r) {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1) (hdiam_pos : 0 < semimetricDiam c (K : Set X)) :
    semimetricUpperMinkowskiDim c (K : Set X) ≤ (α : EReal) := by
  let _ : TopologicalSpace X := semimetricTopology c
  have hdiam_lt : semimetricDiam c (K : Set X) < ⊤ :=
    semimetricDiam_lt_top_of_isCompact hc hnorm K.isCompact
  let D : ℝ := (semimetricDiam c (K : Set X)).toReal
  have hD_pos : 0 < D := ENNReal.toReal_pos hdiam_pos.ne' hdiam_lt.ne
  have hD_eq : ENNReal.ofReal D = semimetricDiam c (K : Set X) :=
    ENNReal.ofReal_toReal hdiam_lt.ne
  have hrmin_pos : 0 < minRatio r := minRatio_pos hsim.ratio_pos
  let M : ℝ := max ((2 * D / minRatio r) ^ α) 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg (le_max_right _ _)
  have h_forall_η (η : ℝ) (hη_pos : 0 < η) :
      semimetricUpperMinkowskiDim c (K : Set X) ≤ ((α + η : ℝ) : EReal) := by
    change Filter.limsup _ (𝓝[>] 0) ≤ ((α + η : ℝ) : EReal)
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    let ε₀ : ℝ := min (min 1 (2 * D)) (Real.exp (-(Real.log M / η)))
    filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min zero_lt_one (by positivity))
      (Real.exp_pos _) : 0 < ε₀)] with ε ⟨hε_pos, hε_lt_ε₀⟩
    have hε_lt_one : ε < 1 := (hε_lt_ε₀.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    have hε_lt_2D : ε < 2 * D := (hε_lt_ε₀.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
    let θ : ℝ := ε / 2 / D
    have hθ_pos : 0 < θ := div_pos (half_pos hε_pos) hD_pos
    let P := scaleCutFinset hsim.ratio_pos hsim.ratio_lt_one θ
    have hP_min : IsMinimalCutSet (P : Set (List (Fin ℓ))) := by
      rw [coe_scaleCutFinset]
      exact isMinimalCutSet_scaleCutSet hsim.ratio_pos hsim.ratio_lt_one hθ_pos
        ((div_lt_one hD_pos).mpr (by linarith))
    let e : Fin P.card ≃ {σ // σ ∈ P} := P.equivFin.symm
    let U : Fin P.card → Set X := fun i ↦ wordMap f (e i).1 '' (K : Set X)
    have hU_cov : (K : Set X) ⊆ ⋃ i : Fin P.card, U i := fun x hxK ↦ by
      rw [attractor_eq_biUnion_of_isCutSet hc hnorm
        (fun j ↦ hsim.isRightContinuousComparisonFunction j)
        (fun j ↦ hsim.isSemimetricPhiContraction j) hK (isMinimalCutSet_iff.mp hP_min).1,
        mem_iUnion₂] at hxK
      obtain ⟨σ, hσP, hxσ⟩ := hxK; exact mem_iUnion.mpr ⟨e.symm ⟨σ, hσP⟩, by simpa [U] using hxσ⟩
    have hU_diam (i : Fin P.card) : semimetricDiam c (U i) < ENNReal.ofReal ε := by
      have hσ_le := (mem_scaleCutSet_iff.mp (mem_scaleCutFinset_iff.mp (e i).2)).2.1
      dsimp [U]; rw [semimetricDiam_wordMap_of_similitude hsim (e i).1 (K : Set X), ← hD_eq,
        ← ENNReal.ofReal_mul (wordProd_pos hsim.ratio_pos (e i).1).le]
      exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr
        (by linarith [(le_div_iff₀ hD_pos).mp hσ_le])
    have hcov_le : semimetricCoveringNumber c (K : Set X) ε ≤ (P.card : ℕ∞) := by
      change ⨅ (n : ℕ) (_ : ∃ V : Fin n → Set X, _), (n : ℕ∞) ≤ (P.card : ℕ∞)
      exact iInf₂_le P.card ⟨U, hU_cov, hU_diam⟩
    have hcov_ne_top : semimetricCoveringNumber c (K : Set X) ε ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top P.card) hcov_le
    have htoNat_le : (semimetricCoveringNumber c (K : Set X) ε).toNat ≤ P.card := by
      simpa using ENat.toNat_le_toNat hcov_le (ENat.natCast_ne_top P.card)
    have hP_card_le : (P.card : ℝ) ≤ M * (1 / ε) ^ α := by
      have hp_pos : ∀ j, 0 < r j ^ α := fun j ↦ Real.rpow_pos_of_pos (hsim.ratio_pos j) α
      have hcard_mul : (P.card : ℝ) * (θ * minRatio r) ^ α ≤ 1 := by
        calc (P.card : ℝ) * (θ * minRatio r) ^ α = ∑ _ ∈ P, (θ * minRatio r) ^ α := by simp
          _ ≤ ∑ σ ∈ P, wordProd (fun j ↦ r j ^ α) σ := Finset.sum_le_sum fun σ hσP ↦ by
              rw [wordProd_rpow hsim.ratio_pos α σ]
              exact Real.rpow_le_rpow (mul_pos hθ_pos hrmin_pos).le
                (mul_minRatio_lt_wordProd_of_mem_scaleCutSet hsim.ratio_pos hθ_pos
                  (mem_scaleCutFinset_iff.mp hσP)).le hα_pos.le
          _ = 1 := sum_wordProd_of_isMinimalCutSet hp_pos hα_sum hP_min
      have hdiv : (P.card : ℝ) ≤ ((θ * minRatio r) ^ α)⁻¹ := by
        simpa [one_div] using
          (le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos hθ_pos hrmin_pos) α)).mpr hcard_mul
      rw [← Real.inv_rpow (by positivity),
        show (θ * minRatio r)⁻¹ = 2 * D / minRatio r * (1 / ε) by
          dsimp [θ]; field_simp [hε_pos.ne', hD_pos.ne', hrmin_pos.ne'],
        Real.mul_rpow (by positivity) (by positivity)] at hdiv
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hlog1_pos : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε_pos hε_lt_one)
    have hlog_div_le_η : Real.log M / Real.log (1 / ε) ≤ η := by
      have hlog_ε := Real.log_lt_log hε_pos (hε_lt_ε₀.trans_le (min_le_right _ _))
      rw [Real.log_exp] at hlog_ε
      have hlt_log : Real.log M / η < Real.log (1 / ε) := by rw [one_div, Real.log_inv]; linarith
      rw [div_le_iff₀ hlog1_pos]; linarith [(div_lt_iff₀ hη_pos).mp hlt_log]
    simp only [hcov_ne_top, ↓reduceIte, EReal.coe_le_coe_iff]
    set n := (semimetricCoveringNumber c (K : Set X) ε).toNat
    by_cases hn0 : n = 0
    · rw [hn0, Nat.cast_zero, Real.log_zero, zero_div]; linarith
    · have hn_pos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hlog_n : Real.log (n : ℝ) ≤ Real.log M + α * Real.log (1 / ε) :=
        (Real.log_le_log hn_pos ((Nat.cast_le.mpr htoNat_le).trans hP_card_le)).trans_eq
          (by rw [Real.log_mul hM_pos.ne' (by positivity),
            Real.log_rpow (one_div_pos.mpr hε_pos)])
      have hdiv_le : Real.log (n : ℝ) / Real.log (1 / ε) ≤ Real.log M / Real.log (1 / ε) + α := by
        rw [div_le_iff₀ hlog1_pos, add_mul, div_mul_cancel₀ _ hlog1_pos.ne']; exact hlog_n
      linarith
  cases hdim : semimetricUpperMinkowskiDim c (K : Set X) with
  | bot => exact bot_le
  | top => exact absurd (hdim ▸ h_forall_η 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top _))
  | coe b =>
    exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun η hη ↦
      EReal.coe_le_coe_iff.mp (hdim ▸ h_forall_η η hη))

/-- Positivity $\mathcal{H}^\alpha(K) > 0$ of the $\alpha$-dimensional Hausdorff measure of the
attractor $K$ under strong regularity, normality, geometric doubling, the open set condition, and
contracting surjective similitudes with $\sum_{j=1}^\ell r_j^\alpha = 1$ ($\alpha > 0$). -/
theorem semimetricHausdorffMeasure_attractor_pos {c : X → X → ℝ}
    (hstrong : IsStronglyRegularSemimetric c) (hnorm : IsNormalSemimetric c)
    (hdoub : IsSemimetricDoubling c) {ℓ : ℕ} [NeZero ℓ] {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ}
    (hosc : OpenSetCondition c f) (hsim : IsContractingSimilitudeSystem c f r)
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1) :
    0 < semimetricHausdorffMeasure c α (K : Set X) := by
  classical
  let hc := hstrong.isRegularSemimetric
  let hφ := fun j : Fin ℓ ↦ hsim.isRightContinuousComparisonFunction j
  let hf := fun j : Fin ℓ ↦ hsim.isSemimetricPhiContraction j
  let p : Fin ℓ → ℝ := fun j ↦ r j ^ α
  have hp_pos : ∀ j, 0 < p j := fun j ↦ Real.rpow_pos_of_pos (hsim.ratio_pos j) α
  let _ : TopologicalSpace X := semimetricTopology c
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have _ : T2Space X := t2Space_semimetricTopology hc
  let μ := invariantMeasure hc hnorm hφ hf hK p
  obtain ⟨hμ_prob, hμ_supp, _, _⟩ :=
    exists_invariant_borel_probMeasure hc hnorm hφ hf hK p hp_pos hα_sum
  have hμK_eq_one : μ (K : Set X) = 1 :=
    (prob_compl_eq_zero_iff K.isCompact.isClosed.measurableSet).mp hμ_supp
  obtain ⟨C₀, hC₀_pos, δ₀, hδ₀_pos, hμ_open⟩ :=
    exists_invariantMeasure_open_bound hstrong hnorm hdoub hosc hsim hK hα_pos hα_sum
  obtain ⟨C₂, hC₂_pos, δ₂, hδ₂_pos, hδ₂_lt_δ₀, hopen_sup⟩ :=
    exists_open_superset_diam_le hstrong hδ₀_pos
  let δ : ℝ := δ₂ / (2 * (C₂ + 1))
  have hδ_pos : 0 < δ := div_pos hδ₂_pos (by positivity)
  have hδ_lt_δ₂ : δ < δ₂ := div_lt_self hδ₂_pos (by linarith)
  let C : ℝ := C₀ * C₂ ^ α
  have hC_pos : 0 < C := mul_pos hC₀_pos (Real.rpow_pos_of_pos hC₂_pos α)
  have hpre_ge : (ENNReal.ofReal C)⁻¹ ≤
      semimetricHausdorffPremeasure c α (ENNReal.ofReal δ) (K : Set X) := by
    rw [semimetricHausdorffPremeasure_apply]
    refine le_iInf fun A ↦ le_iInf fun hA_cov ↦ le_iInf fun hA_diam ↦ ?_
    have h_cov_bound (i : ℕ) : ∃ V : Set X,
        A i ⊆ V ∧ μ V ≤ ENNReal.ofReal C *
          (⨆ _ : (A i).Nonempty, semimetricDiam c (A i) ^ α) := by
      by_cases hi : semimetricDiam c (A i) = 0
      · have hsub : (A i).Subsingleton := fun x hx y hy ↦ hc.isSemimetric.eq_of_eq_zero
          (le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp
            ((ofReal_le_semimetricDiam (c := c) hx hy).trans_eq hi)))
            (hc.isSemimetric.nonneg x y))
        refine ⟨A i, Subset.rfl, ?_⟩
        rcases hsub.eq_empty_or_singleton with hempty | ⟨x, hsing⟩
        · rw [hempty, measure_empty]; exact zero_le
        · rw [hsing,
            invariantMeasure_singleton_eq_zero hstrong hnorm hdoub hosc hsim hK hα_pos hα_sum x]
          exact zero_le
      · have hi_lt_δ₂ : semimetricDiam c (A i) < ENNReal.ofReal δ₂ :=
          (hA_diam i).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ₂_pos).mpr hδ_lt_δ₂)
        obtain ⟨U, hU_open, hAi_sub, hU_diam⟩ := hopen_sup (pos_iff_ne_zero.mpr hi) hi_lt_δ₂
        have hAi_ne_top : semimetricDiam c (A i) ≠ ⊤ := ne_top_of_lt hi_lt_δ₂
        let d_i : ℝ := (semimetricDiam c (A i)).toReal
        have hd_i_pos : 0 < d_i := ENNReal.toReal_pos hi hAi_ne_top
        have hd_i_eq : ENNReal.ofReal d_i = semimetricDiam c (A i) :=
          ENNReal.ofReal_toReal hAi_ne_top
        have hd_i_le_δ : d_i ≤ δ :=
          (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).mp (hd_i_eq.symm ▸ hA_diam i)
        have hρ_lt_δ₀ : C₂ * d_i < δ₀ := by
          refine ((mul_le_mul_of_nonneg_left hd_i_le_δ hC₂_pos.le).trans_lt ?_).trans hδ₂_lt_δ₀
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
        have hU_diam_ρ : semimetricDiam c U ≤ ENNReal.ofReal (C₂ * d_i) :=
          hU_diam.trans_eq (by rw [← hd_i_eq, ← ENNReal.ofReal_mul hC₂_pos.le])
        have hne : (A i).Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ hi (by simp [h])
        refine ⟨U, hAi_sub, ?_⟩
        simp only [hne, ciSup_unique]
        refine (hμ_open (mul_pos hC₂_pos hd_i_pos) hρ_lt_δ₀ hU_open hU_diam_ρ).trans_eq ?_
        dsimp [C]; rw [Real.mul_rpow hC₂_pos.le hd_i_pos.le, ← mul_assoc,
          ENNReal.ofReal_mul hC_pos.le, ← ENNReal.ofReal_rpow_of_pos hd_i_pos, hd_i_eq]
    choose V_cov hAi_sub_V hμV_le using h_cov_bound
    have h1_le_mul : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C *
        ∑' i : ℕ, ⨆ _ : (A i).Nonempty, semimetricDiam c (A i) ^ α := by
      calc (1 : ℝ≥0∞) = μ (K : Set X) := hμK_eq_one.symm
        _ ≤ ∑' i : ℕ, μ (V_cov i) :=
            (measure_mono (hA_cov.trans (iUnion_mono hAi_sub_V))).trans (measure_iUnion_le _)
        _ ≤ ∑' i : ℕ, ENNReal.ofReal C * (⨆ _ : (A i).Nonempty, semimetricDiam c (A i) ^ α) :=
            tsum_le_tsum hμV_le
        _ = ENNReal.ofReal C * ∑' i : ℕ, ⨆ _ : (A i).Nonempty, semimetricDiam c (A i) ^ α :=
            ENNReal.tsum_mul_left
    calc (ENNReal.ofReal C)⁻¹ = (ENNReal.ofReal C)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal C *
            ∑' i : ℕ, ⨆ _ : (A i).Nonempty, semimetricDiam c (A i) ^ α) := by gcongr
      _ = ∑' i : ℕ, ⨆ _ : (A i).Nonempty, semimetricDiam c (A i) ^ α := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hC_pos).ne'
            ENNReal.ofReal_ne_top, one_mul]
  refine (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).trans_le (hpre_ge.trans ?_)
  rw [semimetricHausdorffMeasure_eq_iSup]
  exact le_iSup₂_of_le (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos) le_rfl

/-- **Moran--Hutchinson formula in semimetric spaces**: under strong regularity, normality,
geometric doubling, the open set condition, and contracting surjective similitudes with
$\sum_{j=1}^\ell r_j^\alpha = 1$ ($\alpha > 0$), the compact attractor $K$ satisfies
$0 < \mathcal{H}^\alpha(K) < \infty$ and
$\dim_{\mathrm{H}} K = \underline{\dim}_{\mathrm{M}} K = \overline{\dim}_{\mathrm{M}} K = \alpha$.
-/
theorem moran_hutchinson_formula {c : X → X → ℝ} (hstrong : IsStronglyRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) (hdoub : IsSemimetricDoubling c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hosc : OpenSetCondition c f)
    (hsim : IsContractingSimilitudeSystem c f r) {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1) :
    0 < semimetricHausdorffMeasure c α (K : Set X) ∧
      semimetricHausdorffMeasure c α (K : Set X) < ⊤ ∧
      semimetricHausdorffDim c (K : Set X) = ENNReal.ofReal α ∧
      semimetricLowerMinkowskiDim c (K : Set X) = (α : EReal) ∧
      semimetricUpperMinkowskiDim c (K : Set X) = (α : EReal) := by
  let hc := hstrong.isRegularSemimetric
  have hpos := semimetricHausdorffMeasure_attractor_pos hstrong hnorm hdoub hosc hsim hK
    hα_pos hα_sum
  have hfin := semimetricHausdorffMeasure_attractor_lt_top hc hnorm hsim hK hα_pos hα_sum
  have hdiam_pos : 0 < semimetricDiam c (K : Set X) := pos_iff_ne_zero.mpr fun h0 ↦ by
    have hle := semimetricHausdorffMeasure_attractor_le_diam_rpow hsim hK hα_pos hα_sum
    rw [h0, ENNReal.zero_rpow_of_pos hα_pos] at hle; exact not_lt_of_ge hle hpos
  have hdimH : semimetricHausdorffDim c (K : Set X) = ENNReal.ofReal α := by
    rw [ENNReal.ofReal_eq_coe_nnreal hα_pos.le]
    exact semimetricHausdorffDim_eq_of_pos_of_lt_top (α := ⟨α, hα_pos.le⟩) hpos hfin
  have hH_le_low : (α : EReal) ≤ semimetricLowerMinkowskiDim c (K : Set X) := by
    have h1 := semimetricHausdorffDim_le_semimetricLowerMinkowskiDim c (K : Set X)
    rwa [hdimH, ENNReal.ofReal_eq_coe_nnreal hα_pos.le] at h1
  have hlow_le_up := semimetricLowerMinkowskiDim_le_semimetricUpperMinkowskiDim c (K : Set X)
  have hup_le_α :=
    semimetricUpperMinkowskiDim_attractor_le hc hnorm hsim hK hα_pos hα_sum hdiam_pos
  exact ⟨hpos, hfin, hdimH, le_antisymm (hlow_le_up.trans hup_le_α) hH_le_low,
    le_antisymm hup_le_α (hH_le_low.trans hlow_le_up)⟩

/-! ### Converse exponent inequalities from positive finite Hausdorff measure -/

/-- If $K = \bigcup_{j=1}^\ell f_j(K)$ for a contracting surjective similitude system and
$0 < \mathcal{H}^\beta(K) < \infty$ with $\beta > 0$, then $\sum_{j=1}^\ell r_j^\beta \ge 1$. -/
theorem one_le_sum_rpow_of_hausdorffMeasure_pos_lt_top {c : X → X → ℝ} {ℓ : ℕ}
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    {K : Set X} (hK : K = ⋃ j : Fin ℓ, f j '' K) {β : ℝ} (hβ : 0 < β)
    (hpos : 0 < semimetricHausdorffMeasure c β K) (hfin : semimetricHausdorffMeasure c β K < ⊤) :
    1 ≤ ∑ j : Fin ℓ, r j ^ β := by
  let H := semimetricHausdorffMeasure c β
  have hle : 1 * H K ≤ ENNReal.ofReal (∑ j : Fin ℓ, r j ^ β) * H K := by
    calc 1 * H K = H K := one_mul _
      _ ≤ ∑ j : Fin ℓ, H (f j '' K) := by
          conv_lhs => rw [hK]
          exact measure_iUnion_fintype_le H fun j : Fin ℓ ↦ f j '' K
      _ = ∑ j : Fin ℓ, ENNReal.ofReal (r j ^ β) * H K := Finset.sum_congr rfl fun j _ ↦ by
          change semimetricHausdorffMeasure c β (f j '' K) = _
          rw [semimetricHausdorffMeasure_image_of_similitude (hsim.ratio_pos j) hβ.le
            (hsim.surjective j) (hsim.similitude j) K,
            ENNReal.ofReal_rpow_of_pos (hsim.ratio_pos j)]
      _ = ENNReal.ofReal (∑ j : Fin ℓ, r j ^ β) * H K := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
            Real.rpow_nonneg (hsim.ratio_pos j).le β]
  have h1_le : ENNReal.ofReal 1 ≤ ENNReal.ofReal (∑ j : Fin ℓ, r j ^ β) := by
    simpa using (ENNReal.mul_le_mul_iff_left hpos.ne' hfin.ne).mp hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hsim.ratio_pos j).le β)).mp h1_le

private lemma measure_biUnion_finset_of_inter_eq_zero {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) {A : ι → Set α} (hmeas : ∀ i ∈ s, MeasurableSet (A i))
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (A i ∩ A j) = 0) :
    μ (⋃ i ∈ s, A i) = ∑ i ∈ s, μ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h0 : μ (A a ∩ ⋃ i ∈ t, A i) = 0 := by
      rw [inter_iUnion₂]
      exact (measure_biUnion_null_iff t.countable_toSet).mpr fun i hi ↦
        hinter a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have hadd := measure_union_add_inter (μ := μ) (A a)
      (t.measurableSet_biUnion fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
    rw [h0, add_zero] at hadd
    rw [Finset.set_biUnion_insert, hadd, Finset.sum_insert ha,
      ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)) (fun i hi j hj ↦
        hinter i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]

/-- If $K$ is the compact attractor of a contracting surjective similitude system on a regular
semimetric space with $0 < \mathcal{H}^\beta(K) < \infty$ ($\beta > 0$) and
$\mathcal{H}^\beta(f_i(K) \cap f_j(K)) = 0$ for all $i \ne j$, then
$\sum_{j=1}^\ell r_j^\beta = 1$. -/
theorem sum_rpow_eq_one_of_hausdorffMeasure_inter_eq_zero {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) {ℓ : ℕ} {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ}
    (hsim : IsContractingSimilitudeSystem c f r) {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {β : ℝ} (hβ : 0 < β)
    (hpos : 0 < semimetricHausdorffMeasure c β (K : Set X))
    (hfin : semimetricHausdorffMeasure c β (K : Set X) < ⊤)
    (hinter : Pairwise fun i j : Fin ℓ ↦
      semimetricHausdorffMeasure c β (f i '' (K : Set X) ∩ f j '' (K : Set X)) = 0) :
    ∑ j : Fin ℓ, r j ^ β = 1 := by
  let _ : TopologicalSpace X := semimetricTopology c
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have _ : T2Space X := t2Space_semimetricTopology hc
  let μ : Measure X :=
    (semimetricHausdorffMeasure c β).toMeasure (borel_le_caratheodory_semimetricHausdorff hc β)
  have hfK_meas (j : Fin ℓ) : MeasurableSet (f j '' (K : Set X)) :=
    (K.isCompact.image ((hsim.isSemimetricPhiContraction j).continuous hc.isSemimetric)).isClosed
      |>.measurableSet
  have hμ_apply {B : Set X} (hB : MeasurableSet B) : μ B = semimetricHausdorffMeasure c β B :=
    MeasureTheory.toMeasure_apply _ _ hB
  have hadd := measure_biUnion_finset_of_inter_eq_zero μ Finset.univ (fun j _ ↦ hfK_meas j)
    (fun i _ j _ hij ↦ by rw [hμ_apply ((hfK_meas i).inter (hfK_meas j))]; exact hinter hij)
  rw [show (⋃ j ∈ (Finset.univ : Finset (Fin ℓ)), f j '' (K : Set X)) = (K : Set X) by
    simpa using hK.symm, hμ_apply K.isCompact.isClosed.measurableSet] at hadd
  have hsum_eq : ∑ j : Fin ℓ, μ (f j '' (K : Set X)) =
      semimetricHausdorffMeasure c β (K : Set X) * ENNReal.ofReal (∑ j : Fin ℓ, r j ^ β) := by
    calc ∑ j : Fin ℓ, μ (f j '' (K : Set X))
        = ∑ j : Fin ℓ, ENNReal.ofReal (r j ^ β) * semimetricHausdorffMeasure c β (K : Set X) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [hμ_apply (hfK_meas j),
              semimetricHausdorffMeasure_image_of_similitude (hsim.ratio_pos j) hβ.le
                (hsim.surjective j) (hsim.similitude j) (K : Set X),
              ENNReal.ofReal_rpow_of_pos (hsim.ratio_pos j)]
      _ = semimetricHausdorffMeasure c β (K : Set X) *
            ENNReal.ofReal (∑ j : Fin ℓ, r j ^ β) := by
          rw [← Finset.sum_mul, mul_comm, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
            Real.rpow_nonneg (hsim.ratio_pos j).le β]
  have hmul_eq : semimetricHausdorffMeasure c β (K : Set X) * 1 =
      semimetricHausdorffMeasure c β (K : Set X) * ENNReal.ofReal (∑ j : Fin ℓ, r j ^ β) := by
    simpa [hsum_eq] using hadd
  have h1_eq := (ENNReal.mul_right_inj hpos.ne' hfin.ne).mp hmul_eq
  have hnn : 0 ≤ ∑ j : Fin ℓ, r j ^ β :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hsim.ratio_pos j).le β
  simpa [ENNReal.toReal_ofReal hnn] using (congrArg ENNReal.toReal h1_eq).symm

end Papers.arxiv_2608_16817
