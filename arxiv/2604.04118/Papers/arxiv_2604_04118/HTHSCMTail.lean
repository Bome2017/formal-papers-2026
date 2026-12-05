module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Routh, Shuyang Bai, "Heavy Tailed
   Homogeneous Structural Causal Models", arXiv:2604.04118, https://arxiv.org/abs/2604.04118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04118.MultivariateTail

/-!
# HT-HSCM Tail Equivalence and Single Big Jump Principle

Formalization of Lemmas  and  of
`main.tex` (Supplementary Material, lines 573–642), proving exact
tail ratio equivalence for Heavy-Tailed Homogeneous Structural Causal Models (`HTHSCM`) and
asymptotic negligibility of simultaneous extreme jumps.

## Main declarations

- `Papers.arxiv_2604_04118.HTHSCM.eventually_tail_X_pos`,
  `Papers.arxiv_2604_04118.HTHSCM.tendsto_tailRatio_eq_sum_airMatrix_rpow`,
  `Papers.arxiv_2604_04118.HTHSCM.tendsto_maxTailRatio_eq_sum_airMatrix_rpow`:
  Lemma  equating the tail ratios of `X_i` and `max_{h ∈ An(i)} F_{hi} ε_h`
  to `∑_{h ∈ An(i)} F_{hi}^α`.
- `Papers.arxiv_2604_04118.HTHSCM.tendsto_excess_without_singleJump_div_eq_zero`,
  `Papers.arxiv_2604_04118.HTHSCM.tendsto_singleJump_div_tail_X`,
  `Papers.arxiv_2604_04118.HTHSCM.tendsto_pairJump_div_tail_X_eq_zero`:
  Lemma  and single-jump / pair-jump tail corollaries.

## Source correspondence

- `main.tex` (Supplementary Material, lines 573–642):
  - Lemma : `HTHSCM.tendsto_tailRatio_eq_sum_airMatrix_rpow`,
    `HTHSCM.tendsto_maxTailRatio_eq_sum_airMatrix_rpow`, `HTHSCM.eventually_tail_X_pos`.
  - Lemma : `HTHSCM.tendsto_excess_without_singleJump_div_eq_zero`,
    `HTHSCM.tendsto_singleJump_div_tail_X`, `HTHSCM.tendsto_pairJump_div_tail_X_eq_zero`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2604_04118

/-! ### HT-HSCM Tail Equivalence and Single-Jump Dominance -/

namespace HTHSCM

section TailAsymptotics

variable {V : Type*} [Fintype V] [DecidableEq V] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω}

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_of_ub_of_lb {f : ℝ → ℝ} {L : ℝ}
    (hub : ∀ ε > 0, ∃ g : ℝ → ℝ, ∃ L_hi : ℝ, L_hi ≤ L + ε ∧
      Tendsto g atTop (𝓝 L_hi) ∧ ∀ᶠ x in atTop, f x ≤ g x)
    (hlb : ∀ ε > 0, ∃ h : ℝ → ℝ, ∃ L_lo : ℝ, L - ε ≤ L_lo ∧
      Tendsto h atTop (𝓝 L_lo) ∧ ∀ᶠ x in atTop, h x ≤ f x) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, L_hi, hL_hi, hg, hfg⟩ := hub (ε / 2) (half_pos hε)
  obtain ⟨h, L_lo, hL_lo, hh, hhf⟩ := hlb (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hh (ε / 2) (half_pos hε)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hfg
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp hhf
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun x hx ↦ ?_⟩
  have hx1 : N₁ ≤ x := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hx
  have hx2 : N₂ ≤ x := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hx
  have hx3 : N₃ ≤ x := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hx
  have hx4 : N₄ ≤ x := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hx
  have h1 : g x - L_hi < ε / 2 := (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN₁ x hx1)
  have h2 : L_lo - h x < ε / 2 := by
    have := hN₂ x hx2
    rw [Real.dist_eq, abs_sub_comm] at this
    exact (le_abs_self _).trans_lt this
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hN₃ x hx3, hN₄ x hx4]

private lemma tendsto_measureReal_Ioi_atTop_zero_of_meas
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) :
    Tendsto (fun x : ℝ ↦ μ.real {ω | x < X ω}) atTop (𝓝 0) := by
  have hseq : Tendsto (fun n : ℕ ↦ μ.real {ω | (n : ℝ) < X ω}) atTop (𝓝 0) := by
    have hinter : (⋂ n : ℕ, {ω | (n : ℝ) < X ω}) = ∅ := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      obtain ⟨n, hn⟩ := exists_nat_gt (X ω); exact ⟨n, hn.le⟩
    have hanti : Antitone fun n : ℕ ↦ {ω | (n : ℝ) < X ω} := fun m n hmn ω hω ↦ by
      dsimp only [mem_ofPred_eq] at hω ⊢
      exact (Nat.cast_le.mpr hmn).trans_lt hω
    have ht := tendsto_measure_iInter_atTop
      (fun n ↦ (measurableSet_lt measurable_const hX).nullMeasurableSet)
      hanti ⟨0, measure_ne_top μ _⟩
    rw [hinter, measure_empty] at ht
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  refine tendsto_of_ub_of_lb ?_ ?_
  · intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq ε hε
    refine ⟨fun _ ↦ μ.real {ω | (N : ℝ) < X ω}, μ.real {ω | (N : ℝ) < X ω}, ?_,
      tendsto_const_nhds,
      eventually_ge_atTop (N : ℝ) |>.mono fun x hx ↦ measureReal_mono fun ω hω ↦ hx.trans_lt hω⟩
    have := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this; linarith
  · intro ε hε
    exact ⟨fun _ ↦ 0, 0, by linarith, tendsto_const_nhds,
      Eventually.of_forall fun _ ↦ measureReal_nonneg⟩

private lemma IsIIDSample.measureReal_Ioi_eq_aux {ι : Type*}
    {μ : Measure Ω} {noiseLaw : Measure ℝ} {ε : ι → Ω → ℝ}
    (hε : IsIIDSample ε noiseLaw μ) (i j : ι) (c : ℝ) :
    μ.real {ω | c < ε i ω} = μ.real {ω | c < ε j ω} := by
  simp only [Measure.real]
  have h1 : ∀ u : ι, μ {ω | c < ε u ω} = noiseLaw (Set.Ioi c) := fun u ↦ by
    rw [← hε.map_eq u, Measure.map_apply (hε.measurable u) measurableSet_Ioi]; rfl
  rw [h1 i, h1 j]

private lemma measureReal_biUnion_sub_offDiag_le {α : Type*}
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Finset α) (E : α → Set Ω)
    (hmeas : ∀ a ∈ S, MeasurableSet (E a)) :
    ∑ a ∈ S, μ.real (E a) - ∑ p ∈ S.offDiag, μ.real (E p.1 ∩ E p.2) ≤
      μ.real (⋃ a ∈ S, E a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.offDiag_insert, Finset.sum_union, Finset.sum_union]
    · simp only [Finset.singleton_product, Finset.product_singleton, Finset.sum_map,
        Function.Embedding.sectR_apply, Function.Embedding.sectL_apply]
      have hbiUnion : (⋃ b ∈ insert a S, E b) = E a ∪ ⋃ b ∈ S, E b := by ext ω; simp
      have hmeas_U : MeasurableSet (⋃ b ∈ S, E b) :=
        Finset.measurableSet_biUnion S fun b hb ↦ hmeas b (Finset.mem_insert_of_mem hb)
      have hunion_eq : μ.real (E a ∪ ⋃ b ∈ S, E b) =
          μ.real (E a) + μ.real (⋃ b ∈ S, E b) - μ.real (E a ∩ ⋃ b ∈ S, E b) := by
        have h := measureReal_union_add_inter (μ := μ) (s := E a)
          hmeas_U (measure_ne_top μ _) (measure_ne_top μ _)
        linarith
      have hinter_le : μ.real (E a ∩ ⋃ b ∈ S, E b) ≤ ∑ b ∈ S, μ.real (E a ∩ E b) := by
        rw [show (E a ∩ ⋃ b ∈ S, E b) = ⋃ b ∈ S, (E a ∩ E b) from by ext ω; simp]
        exact measureReal_biUnion_finset_le S fun b ↦ E a ∩ E b
      have hcomm : ∑ b ∈ S, μ.real (E b ∩ E a) = ∑ b ∈ S, μ.real (E a ∩ E b) :=
        Finset.sum_congr rfl fun b _ ↦ by rw [inter_comm]
      have ih' := ih fun b hb ↦ hmeas b (Finset.mem_insert_of_mem hb)
      rw [hbiUnion, hunion_eq]
      simp only [sub_add_eq_sub_sub] at *
      have hnonneg_sum : 0 ≤ ∑ b ∈ S, μ.real (E a ∩ E b) :=
        Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      rw [hcomm]
      linarith
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_product.mp hp2 with ⟨hp2a, _⟩
      rw [Finset.mem_singleton] at hp2a
      exact ha (hp2a ▸ (Finset.mem_offDiag.mp hp1).1)
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_union.mp hp1 with hp1a | hp1b
      · exact ha ((Finset.mem_singleton.mp (Finset.mem_product.mp hp2).2) ▸
          (Finset.mem_offDiag.mp hp1a).2.1)
      · exact ha ((Finset.mem_singleton.mp (Finset.mem_product.mp hp1b).1) ▸
          (Finset.mem_product.mp hp2).1)
    · exact ha

/-- Lemma  (first equality): for any node `i` and reference noise `ε_{i₀}`,
`ℙ(X_i > x) / ℙ(ε_{i₀} > x) → ∑_{h ∈ An(i)} F_{hi}^α` as `x → ∞`. -/
theorem tendsto_tailRatio_eq_sum_airMatrix_rpow (M : HTHSCM V Ω μ) (i i₀ : V) :
    Tendsto (fun x ↦ μ.real {ω | x < (M.X i ω : ℝ)} / μ.real {ω | x < (M.ε i₀ ω : ℝ)})
      atTop (𝓝 (∑ h ∈ AnFinset M.D i, M.airMatrix h i ^ M.α)) := by
  classical
  have : IsProbabilityMeasure μ := M.isProbabilityMeasure
  have : Fintype (An M.D i) := Subtype.fintype (· ∈ An M.D i)
  let F_i : (An M.D i → ℝ) → ℝ :=
    fun y ↦ (ancestralAgg M.acyclic M.f i (fun h ↦ Real.toNNReal (y h)) : ℝ)
  have hF_cont : Continuous F_i :=
    NNReal.continuous_coe.comp ((ancestralAgg_continuous M.acyclic M.local_fn i).comp
      (continuous_pi fun h ↦ continuous_real_toNNReal.comp (continuous_apply h)))
  have hF_zero : F_i 0 = 0 := by
    dsimp [F_i]
    rw [NNReal.coe_eq_zero, ancestralAgg_vanish_iff_zero M.acyclic M.local_fn]
    funext h; simp
  have hF_scale : ∀ {x : ℝ} (hx : 0 < x) (ω : Ω),
      F_i (fun h : An M.D i ↦ x⁻¹ * (M.ε h.1 ω : ℝ)) = x⁻¹ * (M.X i ω : ℝ) := by
    intro x hx ω
    dsimp [F_i]
    rw [M.X_eq_ancestralAgg i ω]
    have hvec : (fun h : An M.D i ↦ Real.toNNReal (x⁻¹ * (M.ε h.1 ω : ℝ))) =
        Real.toNNReal x⁻¹ • (fun h : An M.D i ↦ M.ε h.1 ω) := by
      funext h; ext
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
      rw [Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hx.le) (NNReal.coe_nonneg _)),
        Real.coe_toNNReal _ (inv_nonneg.mpr hx.le)]
    rw [hvec, ancestralAgg_homogeneous M.acyclic M.local_fn i, NNReal.coe_mul,
      Real.coe_toNNReal _ (inv_nonneg.mpr hx.le)]
  have hF_unit : ∀ (h : An M.D i) {t : ℝ} (ht : 0 < t),
      F_i (Function.update (0 : An M.D i → ℝ) h t) = t * M.airMatrix h.1 i := by
    intro h t ht
    dsimp [F_i]
    rw [M.airMatrix_of_mem_An h.2]
    have hvec : (fun k : An M.D i ↦ Real.toNNReal (Function.update (0 : An M.D i → ℝ) h t k)) =
        Real.toNNReal t • Pi.single h 1 := by
      funext k
      by_cases hkh : k = h
      · subst hkh; simp
      · simp [hkh, Pi.single_eq_of_ne]
    rw [hvec, ancestralAgg_homogeneous M.acyclic M.local_fn i, NNReal.coe_mul,
      Real.coe_toNNReal _ ht.le]
  let B : Set (An M.D i → ℝ) := F_i ⁻¹' Set.Ioi 1
  have hB_meas : MeasurableSet B := (isOpen_Ioi.preimage hF_cont).measurableSet
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp (hF_cont.tendsto 0) 1 zero_lt_one
  have hB_sep : ∀ y ∈ B, ∃ h : An M.D i, r ≤ |y h| := by
    intro y hy; by_contra hnot; push Not at hnot
    have hdist : dist y 0 < r := dist_pi_lt_iff hr_pos |>.mpr fun h ↦ by
      simpa [Real.dist_eq] using hnot h
    have hlt1 : F_i y < 1 := by
      have := hr_ball hdist; rw [hF_zero, Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans_lt this
    exact lt_irrefl 1 (hy.trans hlt1)
  have hB_front : iidAxisTailMeasure (An M.D i) M.α (frontier B) = 0 := by
    have hsub_fr : frontier B ⊆ F_i ⁻¹' {1} :=
      (hF_cont.frontier_preimage_subset (Set.Ioi 1)).trans_eq (by rw [frontier_Ioi])
    refine measure_mono_null hsub_fr ?_
    rw [iidAxisTailMeasure_apply M.α (isClosed_singleton.measurableSet.preimage hF_cont.measurable)]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    have hsub_sing : {t : ℝ | 0 < t ∧ Function.update (0 : An M.D i → ℝ) h t ∈ F_i ⁻¹' {1}} ⊆
        {(M.airMatrix h.1 i)⁻¹} := by
      intro t ht
      have heq1 : t * M.airMatrix h.1 i = 1 := by
        have := ht.2
        simp only [mem_preimage, mem_singleton_iff, hF_unit h ht.1] at this
        exact this
      simp only [mem_singleton_iff]
      exact eq_inv_of_mul_eq_one_left heq1
    exact measure_mono_null hsub_sing (paretoTailMeasure_singleton M.α _)
  have hvague := vagueTendsto_iidAxisTailMeasure (M.iid_ε.comp_injective Subtype.val_injective)
    (fun h ↦ M.rv_ε h.1) ⟨i, self_mem_An M.D i⟩ hr_pos hB_sep hB_meas hB_front
  have hlim_val : (iidAxisTailMeasure (An M.D i) M.α).real B =
      ∑ h ∈ AnFinset M.D i, M.airMatrix h i ^ M.α := by
    rw [iidAxisTailMeasure_real_eq M.α_pos hr_pos hB_sep hB_meas]
    have hterm : ∀ h : An M.D i,
        (paretoTailMeasure M.α).real {t : ℝ | 0 < t ∧ Function.update (0 : An M.D i → ℝ) h t ∈ B} =
        M.airMatrix h.1 i ^ M.α := by
      intro h
      have hpos_air : 0 < M.airMatrix h.1 i := M.airMatrix_pos_of_mem_An h.2
      have hset_eq : {t : ℝ | 0 < t ∧ Function.update (0 : An M.D i → ℝ) h t ∈ B} =
          Set.Ioi ((M.airMatrix h.1 i)⁻¹) := by
        ext t; simp only [mem_ofPred_eq, B, mem_preimage, mem_Ioi]
        constructor
        · rintro ⟨ht, hgt⟩
          rw [hF_unit h ht, mul_comm] at hgt
          rwa [inv_lt_iff_one_lt_mul₀' hpos_air]
        · intro hgt; have ht : 0 < t := (inv_pos.mpr hpos_air).trans hgt
          refine ⟨ht, ?_⟩
          rw [hF_unit h ht, mul_comm]
          rwa [inv_lt_iff_one_lt_mul₀' hpos_air] at hgt
      rw [hset_eq, paretoTailMeasure_real_Ioi M.α_pos (inv_pos.mpr hpos_air),
        Real.inv_rpow hpos_air.le, ← Real.rpow_neg hpos_air.le, neg_neg]
    simp_rw [hterm]
    exact (Finset.sum_subtype (AnFinset M.D i) (fun _ ↦ mem_AnFinset_iff)
      (fun h ↦ M.airMatrix h i ^ M.α)).symm
  rw [hlim_val] at hvague
  refine hvague.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hnum_eq : {ω | (fun h : An M.D i ↦ x⁻¹ * (M.ε h.1 ω : ℝ)) ∈ B} =
      {ω | x < (M.X i ω : ℝ)} := by
    ext ω; simp only [mem_ofPred_eq, B, mem_preimage, mem_Ioi, hF_scale hx ω]
    rw [lt_inv_mul_iff₀ hx, mul_one]
  rw [hnum_eq, IsIIDSample.measureReal_Ioi_eq_aux M.iid_ε i i₀ x]

/-- For every node `i`, the upper tail probability `ℙ(X_i > x)` is eventually strictly positive. -/
theorem eventually_tail_X_pos (M : HTHSCM V Ω μ) (i : V) :
    ∀ᶠ x in atTop, 0 < μ.real {ω | x < (M.X i ω : ℝ)} := by
  have hsum_pos : 0 < ∑ h ∈ AnFinset M.D i, M.airMatrix h i ^ M.α := by
    rw [← M.sum_airMatrix_rpow_eq_finset_An i]; exact M.sum_airMatrix_rpow_pos i
  filter_upwards [(M.rv_ε i).eventually_tail_pos,
    (M.tendsto_tailRatio_eq_sum_airMatrix_rpow i i).eventually (Ioi_mem_nhds hsum_pos)] with
    x hε_pos hrat
  have hmul := mul_pos hrat hε_pos
  rwa [div_mul_cancel₀ _ hε_pos.ne'] at hmul

/-- Lemma  (second equality): for any node `i` and reference noise
`ε_{i₀}`, `ℙ(max_{h ∈ An(i)} F_{hi} ε_h > x) / ℙ(ε_{i₀} > x) → ∑_{h ∈ An(i)} F_{hi}^α`
as `x → ∞`. -/
theorem tendsto_maxTailRatio_eq_sum_airMatrix_rpow (M : HTHSCM V Ω μ) (i i₀ : V) :
    Tendsto (fun x ↦
        μ.real {ω | ∃ h ∈ AnFinset M.D i, x < M.airMatrix h i * (M.ε h ω : ℝ)} /
          μ.real {ω | x < (M.ε i₀ ω : ℝ)})
      atTop (𝓝 (∑ h ∈ AnFinset M.D i, M.airMatrix h i ^ M.α)) := by
  have : IsProbabilityMeasure μ := M.isProbabilityMeasure
  let E_jump : V → ℝ → Set Ω := fun h x ↦ {ω | x < M.airMatrix h i * (M.ε h ω : ℝ)}
  have hsingle : ∀ h ∈ AnFinset M.D i,
      Tendsto (fun x ↦ μ.real (E_jump h x) / μ.real {ω | x < (M.ε i₀ ω : ℝ)})
        atTop (𝓝 (M.airMatrix h i ^ M.α)) := by
    intro h hh
    rw [mem_AnFinset_iff] at hh
    have hpos_air : 0 < M.airMatrix h i := M.airMatrix_pos_of_mem_An hh
    have hlim := (M.rv_ε h).tendsto_tail_Ioi_div (inv_pos.mpr hpos_air)
    rw [Real.inv_rpow hpos_air.le, ← Real.rpow_neg hpos_air.le, neg_neg] at hlim
    refine hlim.congr fun x ↦ ?_
    have hset : E_jump h x = {ω | (M.airMatrix h i)⁻¹ * x < (M.ε h ω : ℝ)} := by
      ext ω; simp only [E_jump, mem_ofPred_eq]; rw [inv_mul_lt_iff₀ hpos_air]
    rw [hset, IsIIDSample.measureReal_Ioi_eq_aux M.iid_ε h i₀ x]
  have hpair : ∀ p ∈ (AnFinset M.D i).offDiag,
      Tendsto (fun x ↦ μ.real (E_jump p.1 x ∩ E_jump p.2 x) / μ.real {ω | x < (M.ε i₀ ω : ℝ)})
        atTop (𝓝 0) := by
    intro p hp
    obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
    rw [mem_AnFinset_iff] at hp1 hp2
    have hpos1 : 0 < M.airMatrix p.1 i := M.airMatrix_pos_of_mem_An hp1
    have hpos2 : 0 < M.airMatrix p.2 i := M.airMatrix_pos_of_mem_An hp2
    have hlim2 : Tendsto (fun x ↦ μ.real (E_jump p.2 x)) atTop (𝓝 0) := by
      have h0 := (tendsto_measureReal_Ioi_atTop_zero_of_meas (μ := μ) (M.measurable_ε p.2)).comp
        (tendsto_id.const_mul_atTop (inv_pos.mpr hpos2))
      refine h0.congr fun x ↦ ?_
      have hset : {ω | (M.airMatrix p.2 i)⁻¹ * x < (M.ε p.2 ω : ℝ)} = E_jump p.2 x := by
        ext ω; simp only [E_jump, mem_ofPred_eq]; rw [inv_mul_lt_iff₀ hpos2]
      rw [Function.comp_apply, id_eq, hset]
    have hprod := (hsingle p.1 (mem_AnFinset_iff.mpr hp1)).mul hlim2
    rw [mul_zero] at hprod
    refine hprod.congr fun x ↦ ?_
    have hset1 :
        E_jump p.1 x = (fun ω ↦ (M.ε p.1 ω : ℝ)) ⁻¹' Set.Ioi ((M.airMatrix p.1 i)⁻¹ * x) := by
      ext ω; simp only [E_jump, mem_ofPred_eq, mem_preimage, mem_Ioi]; rw [inv_mul_lt_iff₀ hpos1]
    have hset2 :
        E_jump p.2 x = (fun ω ↦ (M.ε p.2 ω : ℝ)) ⁻¹' Set.Ioi ((M.airMatrix p.2 i)⁻¹ * x) := by
      ext ω; simp only [E_jump, mem_ofPred_eq, mem_preimage, mem_Ioi]; rw [inv_mul_lt_iff₀ hpos2]
    have hmeas_inter : μ.real (E_jump p.1 x ∩ E_jump p.2 x) =
        μ.real (E_jump p.1 x) * μ.real (E_jump p.2 x) := by
      simp only [Measure.real, hset1, hset2,
        (M.iid_ε.iIndepFun.indepFun hne).measure_inter_preimage_eq_mul
          (Set.Ioi ((M.airMatrix p.1 i)⁻¹ * x)) (Set.Ioi ((M.airMatrix p.2 i)⁻¹ * x))
          measurableSet_Ioi measurableSet_Ioi, ENNReal.toReal_mul]
    rw [hmeas_inter, mul_div_right_comm]
  have hunion_eq : ∀ x : ℝ,
      {ω | ∃ h ∈ AnFinset M.D i, x < M.airMatrix h i * (M.ε h ω : ℝ)} =
      ⋃ h ∈ AnFinset M.D i, E_jump h x := fun x ↦ by ext ω; simp [E_jump]
  simp_rw [hunion_eq]
  refine tendsto_of_ub_of_lb ?_ ?_
  · intro ε hε
    refine ⟨fun x ↦ ∑ h ∈ AnFinset M.D i, μ.real (E_jump h x) / μ.real {ω | x < (M.ε i₀ ω : ℝ)},
      ∑ h ∈ AnFinset M.D i, M.airMatrix h i ^ M.α, by linarith,
      tendsto_finset_sum_atTop (AnFinset M.D i) hsingle, Eventually.of_forall fun x ↦ ?_⟩
    dsimp only; rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (measureReal_biUnion_finset_le _ _) measureReal_nonneg
  · intro ε hε
    have hlim_sub : Tendsto (fun x ↦
        (∑ h ∈ AnFinset M.D i, μ.real (E_jump h x) / μ.real {ω | x < (M.ε i₀ ω : ℝ)}) -
        ∑ p ∈ (AnFinset M.D i).offDiag,
          μ.real (E_jump p.1 x ∩ E_jump p.2 x) / μ.real {ω | x < (M.ε i₀ ω : ℝ)})
        atTop (𝓝 ((∑ h ∈ AnFinset M.D i, M.airMatrix h i ^ M.α) - 0)) := by
      have h0 := tendsto_finset_sum_atTop (AnFinset M.D i).offDiag hpair
      rw [Finset.sum_const_zero] at h0
      exact (tendsto_finset_sum_atTop (AnFinset M.D i) hsingle).sub h0
    rw [sub_zero] at hlim_sub
    refine ⟨_, ∑ h ∈ AnFinset M.D i, M.airMatrix h i ^ M.α, by linarith, hlim_sub,
      Eventually.of_forall fun x ↦ ?_⟩
    rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div]
    exact div_le_div_of_nonneg_right (measureReal_biUnion_sub_offDiag_le μ (AnFinset M.D i)
      (fun h ↦ E_jump h x) fun h _ ↦
        measurableSet_lt measurable_const ((M.measurable_ε h).const_mul _))
      measureReal_nonneg

/-- Lemma : the event `{X_i > x, max_{h ∈ An(i)} F_{hi} ε_h ≤ x}`
where `X_i` exceeds `x` without any single ancestral shock `F_{hi} ε_h` exceeding `x` has
asymptotically negligible probability `o(ℙ(ε_i > x))` as `x → ∞`. -/
theorem tendsto_excess_without_singleJump_div_eq_zero (M : HTHSCM V Ω μ) (i : V) :
    Tendsto (fun x ↦
        μ.real {ω | x < (M.X i ω : ℝ) ∧
            ∀ h ∈ AnFinset M.D i, M.airMatrix h i * (M.ε h ω : ℝ) ≤ x} /
          μ.real {ω | x < (M.ε i ω : ℝ)})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := M.isProbabilityMeasure
  have hlim := (M.tendsto_tailRatio_eq_sum_airMatrix_rpow i i).sub
    (M.tendsto_maxTailRatio_eq_sum_airMatrix_rpow i i)
  rw [sub_self] at hlim
  refine hlim.congr fun x ↦ ?_
  have hsub : {ω | ∃ h ∈ AnFinset M.D i, x < M.airMatrix h i * (M.ε h ω : ℝ)} ⊆
      {ω | x < (M.X i ω : ℝ)} := by
    rintro ω ⟨h, hh, hgt⟩
    rw [mem_AnFinset_iff] at hh
    exact hgt.trans_le (M.airMatrix_mul_le_X hh ω)
  have hdiff : {ω | x < (M.X i ω : ℝ) ∧
        ∀ h ∈ AnFinset M.D i, M.airMatrix h i * (M.ε h ω : ℝ) ≤ x} =
      {ω | x < (M.X i ω : ℝ)} \
        {ω | ∃ h ∈ AnFinset M.D i, x < M.airMatrix h i * (M.ε h ω : ℝ)} := by
    ext ω; simp [not_lt]
  have hmeas_max : MeasurableSet
      {ω | ∃ h ∈ AnFinset M.D i, x < M.airMatrix h i * (M.ε h ω : ℝ)} := by
    rw [show {ω | ∃ h ∈ AnFinset M.D i, x < M.airMatrix h i * (M.ε h ω : ℝ)} =
        ⋃ h ∈ AnFinset M.D i, {ω | x < M.airMatrix h i * (M.ε h ω : ℝ)} from by ext ω; simp]
    exact Finset.measurableSet_biUnion _ fun h _ ↦
      measurableSet_lt measurable_const ((M.measurable_ε h).const_mul _)
  rw [hdiff, measureReal_sdiff hsub hmeas_max (measure_ne_top μ _), sub_div]

/-- Corollary for causal tail coefficients: for `h ∈ An(j)`,
`ℙ(F_{hj} ε_h > x) / ℙ(X_j > x) → \widetilde{F}_{hj}^α` as `x → ∞`. -/
theorem tendsto_singleJump_div_tail_X (M : HTHSCM V Ω μ) {h j : V} (hh : h ∈ An M.D j) :
    Tendsto (fun x ↦
        μ.real {ω | x < M.airMatrix h j * (M.ε h ω : ℝ)} / μ.real {ω | x < (M.X j ω : ℝ)})
      atTop (𝓝 (M.stdAirMatrix h j ^ M.α)) := by
  have hpos_air : 0 < M.airMatrix h j := M.airMatrix_pos_of_mem_An hh
  have hnum : Tendsto (fun x ↦
      μ.real {ω | x < M.airMatrix h j * (M.ε h ω : ℝ)} / μ.real {ω | x < (M.ε j ω : ℝ)})
      atTop (𝓝 (M.airMatrix h j ^ M.α)) := by
    have hlim := (M.rv_ε h).tendsto_tail_Ioi_div (inv_pos.mpr hpos_air)
    rw [Real.inv_rpow hpos_air.le, ← Real.rpow_neg hpos_air.le, neg_neg] at hlim
    refine hlim.congr fun x ↦ ?_
    have hset : {ω | x < M.airMatrix h j * (M.ε h ω : ℝ)} =
        {ω | (M.airMatrix h j)⁻¹ * x < (M.ε h ω : ℝ)} := by
      ext ω; simp only [mem_ofPred_eq]; rw [inv_mul_lt_iff₀ hpos_air]
    rw [hset, IsIIDSample.measureReal_Ioi_eq_aux M.iid_ε h j x]
  have hden := M.tendsto_tailRatio_eq_sum_airMatrix_rpow j j
  have hden_pos : ∑ k ∈ AnFinset M.D j, M.airMatrix k j ^ M.α ≠ 0 := by
    rw [← M.sum_airMatrix_rpow_eq_finset_An j]; exact (M.sum_airMatrix_rpow_pos j).ne'
  have hquot := hnum.div hden hden_pos
  have htarget : M.airMatrix h j ^ M.α / ∑ k ∈ AnFinset M.D j, M.airMatrix k j ^ M.α =
      M.stdAirMatrix h j ^ M.α := by
    rw [← M.sum_airMatrix_rpow_eq_finset_An j, M.stdAirMatrix_rpow_eq_div]
  rw [htarget] at hquot
  refine hquot.congr' ?_
  filter_upwards [(M.rv_ε j).eventually_tail_pos] with x hε_pos
  exact div_div_div_cancel_right₀ hε_pos.ne' _ _

/-- Corollary for causal tail coefficients: for `h₁ ≠ h₂`, simultaneous exceedance
`ℙ(F_{h₁ j} ε_{h₁} > x, F_{h₂ j} ε_{h₂} > x) / ℙ(X_j > x) → 0` as `x → ∞`. -/
theorem tendsto_pairJump_div_tail_X_eq_zero (M : HTHSCM V Ω μ) {h₁ h₂ j : V} (hne : h₁ ≠ h₂) :
    Tendsto (fun x ↦
        μ.real {ω | x < M.airMatrix h₁ j * (M.ε h₁ ω : ℝ) ∧
            x < M.airMatrix h₂ j * (M.ε h₂ ω : ℝ)} /
          μ.real {ω | x < (M.X j ω : ℝ)})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := M.isProbabilityMeasure
  by_cases hh₁ : h₁ ∈ An M.D j
  · by_cases hh₂ : h₂ ∈ An M.D j
    · have hpos1 : 0 < M.airMatrix h₁ j := M.airMatrix_pos_of_mem_An hh₁
      have hpos2 : 0 < M.airMatrix h₂ j := M.airMatrix_pos_of_mem_An hh₂
      have hlim2 : Tendsto (fun x ↦ μ.real {ω | x < M.airMatrix h₂ j * (M.ε h₂ ω : ℝ)})
          atTop (𝓝 0) := by
        have h0 := (tendsto_measureReal_Ioi_atTop_zero_of_meas (μ := μ) (M.measurable_ε h₂)).comp
          (tendsto_id.const_mul_atTop (inv_pos.mpr hpos2))
        refine h0.congr fun x ↦ ?_
        have hset : {ω | (M.airMatrix h₂ j)⁻¹ * x < (M.ε h₂ ω : ℝ)} =
            {ω | x < M.airMatrix h₂ j * (M.ε h₂ ω : ℝ)} := by
          ext ω; simp only [mem_ofPred_eq]; rw [inv_mul_lt_iff₀ hpos2]
        rw [Function.comp_apply, id_eq, hset]
      have hprod := (M.tendsto_singleJump_div_tail_X hh₁).mul hlim2
      rw [mul_zero] at hprod
      refine hprod.congr fun x ↦ ?_
      have hset1 : {ω | x < M.airMatrix h₁ j * (M.ε h₁ ω : ℝ)} =
          (fun ω ↦ (M.ε h₁ ω : ℝ)) ⁻¹' Set.Ioi ((M.airMatrix h₁ j)⁻¹ * x) := by
        ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_Ioi]; rw [inv_mul_lt_iff₀ hpos1]
      have hset2 : {ω | x < M.airMatrix h₂ j * (M.ε h₂ ω : ℝ)} =
          (fun ω ↦ (M.ε h₂ ω : ℝ)) ⁻¹' Set.Ioi ((M.airMatrix h₂ j)⁻¹ * x) := by
        ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_Ioi]; rw [inv_mul_lt_iff₀ hpos2]
      have hmeas_inter : μ.real {ω | x < M.airMatrix h₁ j * (M.ε h₁ ω : ℝ) ∧
          x < M.airMatrix h₂ j * (M.ε h₂ ω : ℝ)} =
          μ.real {ω | x < M.airMatrix h₁ j * (M.ε h₁ ω : ℝ)} *
            μ.real {ω | x < M.airMatrix h₂ j * (M.ε h₂ ω : ℝ)} := by
        have hinter : {ω | x < M.airMatrix h₁ j * (M.ε h₁ ω : ℝ) ∧
            x < M.airMatrix h₂ j * (M.ε h₂ ω : ℝ)} =
            {ω | x < M.airMatrix h₁ j * (M.ε h₁ ω : ℝ)} ∩
              {ω | x < M.airMatrix h₂ j * (M.ε h₂ ω : ℝ)} := rfl
        simp only [Measure.real, hinter, hset1, hset2,
          (M.iid_ε.iIndepFun.indepFun hne).measure_inter_preimage_eq_mul
            (Set.Ioi ((M.airMatrix h₁ j)⁻¹ * x)) (Set.Ioi ((M.airMatrix h₂ j)⁻¹ * x))
            measurableSet_Ioi measurableSet_Ioi, ENNReal.toReal_mul]
      rw [hmeas_inter, mul_div_right_comm]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp [M.airMatrix_of_not_mem_An hh₂, hx.not_gt]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp [M.airMatrix_of_not_mem_An hh₁, hx.not_gt]

end TailAsymptotics

end HTHSCM

end Papers.arxiv_2604_04118
