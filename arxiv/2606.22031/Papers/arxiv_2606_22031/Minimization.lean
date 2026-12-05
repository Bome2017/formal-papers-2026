module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J.S. Isneri, Piero Montecchiari,
   "Prescribed–energy connecting orbits for quasilinear conservative systems", arXiv:2606.22031,
   https://arxiv.org/abs/2606.22031, DOI: https://doi.org/10.1016/j.jde.2026.114667. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22031.Action

import PaperLib.Analysis.OrliczSobolev.IntervalCompactness

/-!
# Segment Extraction, Positivity, Asymptotic Decay, Concentration, and Minimizers

Direct-method existence of minimizers and supporting estimates for Section 3.1 of
`Piero-Renan_2026_.tex`: segment extraction, positivity and finiteness of `m_c`, asymptotic decay
to `VcMinus` and `VcPlus`, concentration estimates,
and extraction of a normalized minimizer.

## Main declarations

* `Papers.arxiv_2606_22031.exists_crossing_up_Icc`,
  `Papers.arxiv_2606_22031.exists_crossing_down_Icc`.
* `Papers.arxiv_2606_22031.exists_mem_open_segment_gt`,
  `Papers.arxiv_2606_22031.exists_nearest_sublevel_segment`.
* `Papers.arxiv_2606_22031.minAction_symm`, `Papers.arxiv_2606_22031.minAction_lt_top`,
  `Papers.arxiv_2606_22031.minAction_pos`.
* `Papers.arxiv_2606_22031.tendsto_infDist_atBot_zero`,
  `Papers.arxiv_2606_22031.tendsto_infDist_atTop_zero`.
* `Papers.arxiv_2606_22031.exists_concentration_constants`.
* `Papers.arxiv_2606_22031.exists_minimizer_admissibleSet`.

## Source correspondence

* `\label{eq:segment}`, `\label{l7}`: Section 3.1.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2606_22031

/-! ### Continuous crossings, distance inequalities, and action-splitting helpers -/

section GeometryHelpers

/-- Extract a maximal ascending sub-crossing `(σ, τ) ⊆ [s₀, t₀]` between levels `a < b`. -/
theorem exists_crossing_up_Icc {g : ℝ → ℝ} {s₀ t₀ a b : ℝ} (hst : s₀ ≤ t₀)
    (hg : ContinuousOn g (Icc s₀ t₀)) (ha : g s₀ ≤ a) (hb : b ≤ g t₀) (hab : a < b) :
    ∃ σ τ : ℝ, s₀ ≤ σ ∧ σ < τ ∧ τ ≤ t₀ ∧ g σ = a ∧ g τ = b ∧
      ∀ t ∈ Ioo σ τ, a < g t ∧ g t < b := by
  let T : Set ℝ := {t ∈ Icc s₀ t₀ | b ≤ g t}
  have hT_ne : T.Nonempty := ⟨t₀, right_mem_Icc.2 hst, hb⟩
  have hT_bdd : BddBelow T := ⟨s₀, fun _ hx ↦ hx.1.1⟩
  have hT_closed : IsClosed T := by
    rw [show T = Icc s₀ t₀ ∩ g ⁻¹' Ici b by ext; rfl]
    exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let τ := sInf T
  have hτ_mem : τ ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
  have hsτ : s₀ < τ := lt_of_le_of_ne hτ_mem.1.1 fun h ↦ by linarith [h ▸ hτ_mem.2]
  have hlt_τ : ∀ t ∈ Ico s₀ τ, g t < b := fun t ht ↦ by
    by_contra hge; push Not at hge
    exact (csInf_le hT_bdd ⟨⟨ht.1, ht.2.le.trans hτ_mem.1.2⟩, hge⟩).not_gt ht.2
  have hgτ : g τ = b := by
    have hne : (𝓝[Ico s₀ τ] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ico hsτ.ne]; exact right_mem_Icc.2 hsτ.le
    have htend : Tendsto g (𝓝[Ico s₀ τ] τ) (𝓝 (g τ)) :=
      (hg.continuousWithinAt hτ_mem.1).mono_left
        (nhdsWithin_mono _ (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hτ_mem.1.2)))
    exact le_antisymm
      (le_of_tendsto htend (Eventually.mono self_mem_nhdsWithin fun _ ht ↦ (hlt_τ _ ht).le))
      hτ_mem.2
  let S : Set ℝ := {t ∈ Icc s₀ τ | g t ≤ a}
  have hS_ne : S.Nonempty := ⟨s₀, left_mem_Icc.2 hsτ.le, ha⟩
  have hS_bdd : BddAbove S := ⟨τ, fun _ hx ↦ hx.1.2⟩
  have hS_closed : IsClosed S := by
    rw [show S = Icc s₀ τ ∩ g ⁻¹' Iic a by ext; rfl]
    exact (hg.mono (Icc_subset_Icc_right hτ_mem.1.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  let σ := sSup S
  have hσ_mem : σ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hστ : σ < τ := lt_of_le_of_ne hσ_mem.1.2 fun h ↦ by linarith [h ▸ hσ_mem.2]
  have hgt_σ : ∀ t ∈ Ioc σ τ, a < g t := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact (le_csSup hS_bdd ⟨⟨hσ_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩).not_gt ht.1
  have hgσ : g σ = a := by
    have hne : (𝓝[Ioc σ τ] σ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioc hστ.ne]; exact left_mem_Icc.2 hστ.le
    have htend : Tendsto g (𝓝[Ioc σ τ] σ) (𝓝 (g σ)) :=
      (hg.continuousWithinAt ⟨(mem_Icc.1 hσ_mem.1).1,
        (mem_Icc.1 hσ_mem.1).2.trans (mem_Icc.1 hτ_mem.1).2⟩).mono_left
        (nhdsWithin_mono _ fun _ ht ↦
          ⟨(mem_Icc.1 hσ_mem.1).1.trans ht.1.le, ht.2.trans (mem_Icc.1 hτ_mem.1).2⟩)
    exact le_antisymm hσ_mem.2
      (ge_of_tendsto htend (Eventually.mono self_mem_nhdsWithin fun _ ht ↦ (hgt_σ _ ht).le))
  exact ⟨σ, τ, (mem_Icc.1 hσ_mem.1).1, hστ, (mem_Icc.1 hτ_mem.1).2, hgσ, hgτ, fun t ht ↦
    ⟨hgt_σ t ⟨ht.1, ht.2.le⟩, hlt_τ t ⟨le_trans (mem_Icc.1 hσ_mem.1).1 ht.1.le, ht.2⟩⟩⟩

/-- Extract a maximal descending sub-crossing `(σ, τ) ⊆ [s₀, t₀]` between levels `b > a`. -/
theorem exists_crossing_down_Icc {g : ℝ → ℝ} {s₀ t₀ a b : ℝ} (hst : s₀ ≤ t₀)
    (hg : ContinuousOn g (Icc s₀ t₀)) (hb : b ≤ g s₀) (ha : g t₀ ≤ a) (hab : a < b) :
    ∃ σ τ : ℝ, s₀ ≤ σ ∧ σ < τ ∧ τ ≤ t₀ ∧ g σ = b ∧ g τ = a ∧
      ∀ t ∈ Ioo σ τ, a < g t ∧ g t < b := by
  have hg_neg : ContinuousOn (fun t ↦ g (-t)) (Icc (-t₀) (-s₀)) :=
    hg.comp continuous_neg.continuousOn fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨σ', τ', hs', hστ', ht', hgσ', hgτ', hmid⟩ :=
    exists_crossing_up_Icc (by linarith) hg_neg (by simpa using ha) (by simpa using hb) hab
  refine ⟨-τ', -σ', by linarith, by linarith, by linarith, by simpa using hgτ',
    by simpa using hgσ', fun t ht ↦ ?_⟩
  simpa using hmid (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem abs_infDist_sub_le_dist {X : Type*} [PseudoMetricSpace X] (s : Set X) (x y : X) :
    |Metric.infDist x s - Metric.infDist y s| ≤ dist x y :=
  abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 Metric.infDist_le_infDist_add_dist,
    sub_le_iff_le_add'.2 <| calc
      Metric.infDist y s ≤ Metric.infDist x s + dist y x := Metric.infDist_le_infDist_add_dist
      _ = Metric.infDist x s + dist x y := by rw [dist_comm]⟩

theorem setDist_le_infDist_add_infDist {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) (x : X) :
    setDist A B ≤ Metric.infDist x A + Metric.infDist x B := by
  rw [← sub_le_iff_le_add']
  refine (Metric.le_infDist hB).2 fun z hz ↦ ?_
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  refine (Metric.le_infDist hA).2 fun y hy ↦ ?_
  rw [sub_le_iff_le_add, dist_comm x y]
  exact (setDist_le_dist hy hz).trans (dist_triangle y x z)

private lemma actionFun_eq_add_Iio_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ϕ : ℝ → ℝ) (V : E → ℝ) (c a : ℝ) (q : ℝ → E) :
    actionFun ϕ V c q = actionOn ϕ V c (Iio a) q + actionOn ϕ V c (Ioi a) q := by
  have hunion : Iio a ∪ Ioi a =ᵐ[volume] (univ : Set ℝ) := by
    filter_upwards [Measure.ae_ne volume a] with t ht
    simp [ht]
  rw [← actionOn_univ, ← actionOn_congr_set hunion,
    actionOn_union_of_disjoint (Set.disjoint_left.2 fun _ h1 h2 ↦ lt_asymm h1 h2)
      measurableSet_Ioi]

private lemma exists_lt_of_actionOn_Ioi_lt_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ϕ : ℝ → ℝ} (hΦ_nn : ∀ r, 0 ≤ nFunctionOfDensity ϕ r)
    {V : E → ℝ} {c a : ℝ} {q : ℝ → E} (hfin : actionOn ϕ V c (Ioi a) q < ⊤) :
    ∀ ε > 0, ∀ M : ℝ, ∃ t ≥ M, V (q t) - c < ε := by
  intro ε hε M
  by_contra hno; push Not at hno
  let K := max (a + 1) M
  have hsub : Ici K ⊆ Ioi a := fun t ht ↦
    lt_of_lt_of_le (by linarith) ((le_max_left (a + 1) M).trans (mem_Ici.1 ht))
  have hmono : ∫⁻ _ in Ici K, ENNReal.ofReal ε ∂volume ≤ actionOn ϕ V c (Ici K) q := by
    refine setLIntegral_mono' measurableSet_Ici fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
    have htM : M ≤ t := (le_max_right (a + 1) M).trans (mem_Ici.1 ht)
    linarith [hΦ_nn ‖deriv q t‖, hno t htM]
  have hinf : ∫⁻ _ in Ici K, ENNReal.ofReal ε ∂volume = ⊤ := by
    rw [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top (ENNReal.ofReal_pos.2 hε).ne']
  have hlt : ⊤ ≤ actionOn ϕ V c (Ioi a) q := hinf ▸ hmono.trans (actionOn_mono hsub q)
  exact hlt.not_gt hfin

private lemma exists_lt_of_actionOn_Iio_lt_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ϕ : ℝ → ℝ} (hΦ_nn : ∀ r, 0 ≤ nFunctionOfDensity ϕ r)
    {V : E → ℝ} {c a : ℝ} {q : ℝ → E} (hfin : actionOn ϕ V c (Iio a) q < ⊤) :
    ∀ ε > 0, ∀ M : ℝ, ∃ t ≤ M, V (q t) - c < ε := by
  intro ε hε M
  by_contra hno; push Not at hno
  let K := min (a - 1) M
  have hsub : Iic K ⊆ Iio a := fun t ht ↦
    lt_of_le_of_lt ((mem_Iic.1 ht).trans (min_le_left (a - 1) M)) (by linarith)
  have hmono : ∫⁻ _ in Iic K, ENNReal.ofReal ε ∂volume ≤ actionOn ϕ V c (Iic K) q := by
    refine setLIntegral_mono' measurableSet_Iic fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
    have htM : t ≤ M := (mem_Iic.1 ht).trans (min_le_right (a - 1) M)
    linarith [hΦ_nn ‖deriv q t‖, hno t htM]
  have hinf : ∫⁻ _ in Iic K, ENNReal.ofReal ε ∂volume = ⊤ := by
    rw [setLIntegral_const, Real.volume_Iic, ENNReal.mul_top (ENNReal.ofReal_pos.2 hε).ne']
  have hlt : ⊤ ≤ actionOn ϕ V c (Iio a) q := hinf ▸ hmono.trans (actionOn_mono hsub q)
  exact hlt.not_gt hfin

end GeometryHelpers

/-! ### Section 3.1d: Segment extraction, `m_c ∈ (0, ∞)`, decay, concentration, and minimizers -/

section Minimization

/-- Extract `xMinus ∈ VcMinus` and `xPlus ∈ VcPlus` spanning an open segment strictly above `c`. -/
theorem exists_mem_open_segment_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} (hV : Continuous V) {c : ℝ} {VcMinus VcPlus : Set E}
    (hsep : IsSublevelSeparated V c VcMinus VcPlus) :
    ∃ xMinus ∈ VcMinus, ∃ xPlus ∈ VcPlus, V xMinus = c ∧ V xPlus = c ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, c < V ((1 - t) • xMinus + t • xPlus) := by
  obtain ⟨ξm, hξm⟩ := hsep.nonempty_left
  obtain ⟨ξp, hξp⟩ := hsep.nonempty_right
  let γ : ℝ → E := fun s ↦ (1 - s) • ξm + s • ξp
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let S₁ : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | γ s ∈ VcMinus}
  have hS₁_ne : S₁.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ, hξm]⟩
  have hS₁_bdd : BddAbove S₁ := ⟨1, fun _ hx ↦ hx.1.2⟩
  have hS₁_closed : IsClosed S₁ := isClosed_Icc.inter (hsep.isClosed_left.preimage hγ_cont)
  let sMinus := sSup S₁
  have hsMinus_mem : sMinus ∈ S₁ := hS₁_closed.csSup_mem hS₁_ne hS₁_bdd
  let S₂ : Set ℝ := {s ∈ Icc sMinus 1 | γ s ∈ VcPlus}
  have hS₂_ne : S₂.Nonempty := ⟨1, ⟨hsMinus_mem.1.2, le_rfl⟩, by simp [γ, hξp]⟩
  have hS₂_bdd : BddBelow S₂ := ⟨sMinus, fun _ hx ↦ hx.1.1⟩
  have hS₂_closed : IsClosed S₂ := isClosed_Icc.inter (hsep.isClosed_right.preimage hγ_cont)
  let sPlus := sInf S₂
  have hsPlus_mem : sPlus ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
  have hsp : sMinus < sPlus := lt_of_le_of_ne hsPlus_mem.1.1 fun h ↦
    hsep.disjoint.ne_of_mem hsMinus_mem.2 hsPlus_mem.2 (congrArg γ h)
  let xMinus := γ sMinus
  let xPlus := γ sPlus
  have hseg : ∀ t ∈ Ioo (0 : ℝ) 1, c < V ((1 - t) • xMinus + t • xPlus) := fun t ht ↦ by
    let s := (1 - t) * sMinus + t * sPlus
    have hsm : sMinus < s := by nlinarith [ht.1, ht.2, hsp]
    have hsp' : s < sPlus := by nlinarith [ht.1, ht.2, hsp]
    have hs_eq : (1 - t) • xMinus + t • xPlus = γ s := by dsimp [xMinus, xPlus, γ, s]; module
    rw [hs_eq]
    have hnot₁ : γ s ∉ VcMinus := fun hm ↦
      (le_csSup hS₁_bdd ⟨⟨hsMinus_mem.1.1.trans hsm.le,
        hsp'.le.trans hsPlus_mem.1.2⟩, hm⟩).not_gt hsm
    have hnot₂ : γ s ∉ VcPlus := fun hp ↦
      (csInf_le hS₂_bdd ⟨⟨hsm.le, hsp'.le.trans hsPlus_mem.1.2⟩, hp⟩).not_gt hsp'
    have hnot : γ s ∉ sublevel V c := by rw [← hsep.union_eq]; exact fun h ↦ h.elim hnot₁ hnot₂
    exact lt_of_not_ge hnot
  have hcont_seg : Continuous (fun t : ℝ ↦ V ((1 - t) • xMinus + t • xPlus)) :=
    hV.comp (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have hxMinus_c : V xMinus = c := by
    have hne : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.2 zero_le_one
    have htend : Tendsto (fun t : ℝ ↦ V ((1 - t) • xMinus + t • xPlus))
        (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (V xMinus)) := by
      simpa using (hcont_seg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioo (0 : ℝ) 1))
    have hc : c ≤ V xMinus :=
      ge_of_tendsto htend (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hseg t ht).le)
    exact le_antisymm (hsep.subset_sublevel_left hsMinus_mem.2) hc
  have hxPlus_c : V xPlus = c := by
    have hne : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one
    have htend : Tendsto (fun t : ℝ ↦ V ((1 - t) • xMinus + t • xPlus))
        (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (V xPlus)) := by
      simpa using (hcont_seg.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioo (0 : ℝ) 1))
    have hc : c ≤ V xPlus :=
      ge_of_tendsto htend (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hseg t ht).le)
    exact le_antisymm (hsep.subset_sublevel_right hsPlus_mem.2) hc
  exact ⟨xMinus, hsMinus_mem.2, xPlus, hsPlus_mem.2, hxMinus_c, hxPlus_c, hseg⟩

/-- Nearest point `ξ ∈ VcMinus` to `x` inside `0 < infDist x VcMinus < setDist VcMinus VcPlus`,
yielding an open segment strictly above `c`. -/
theorem exists_nearest_sublevel_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {V : E → ℝ} (hV : Continuous V) {c : ℝ} {VcMinus VcPlus : Set E}
    (hsep : IsSublevelSeparated V c VcMinus VcPlus) {x : E}
    (hpos : 0 < Metric.infDist x VcMinus)
    (hlt : Metric.infDist x VcMinus < setDist VcMinus VcPlus) :
    ∃ ξ ∈ VcMinus, V ξ = c ∧ dist x ξ = Metric.infDist x VcMinus ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, c < V ((1 - s) • x + s • ξ) := by
  obtain ⟨ξ, hξ_mem, hdist⟩ := hsep.isClosed_left.exists_infDist_eq_dist hsep.nonempty_left x
  have hseg : ∀ s ∈ Ioo (0 : ℝ) 1, c < V ((1 - s) • x + s • ξ) := fun s hs ↦ by
    let y := (1 - s) • x + s • ξ
    have hxy : dist x y = s * dist x ξ := by
      rw [dist_eq_norm, show x - y = s • (x - ξ) by dsimp [y]; module, norm_smul,
        Real.norm_of_nonneg hs.1.le, dist_eq_norm]
    have hξy : dist ξ y = (1 - s) * dist x ξ := by
      rw [dist_eq_norm, show ξ - y = (1 - s) • (ξ - x) by dsimp [y]; module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 hs.2.le), ← dist_eq_norm ξ x, dist_comm ξ x]
    have hnot₁ : y ∉ VcMinus := fun hy ↦ by
      have hle : Metric.infDist x VcMinus ≤ dist x y := Metric.infDist_le_dist_of_mem hy
      rw [hdist, hxy, ← hdist] at hle
      nlinarith [hs.2, hpos]
    have hnot₂ : y ∉ VcPlus := fun hy ↦ by
      have hle := setDist_le_dist hξ_mem hy
      rw [hξy, ← hdist] at hle
      have h1s : 1 - s < 1 := by linarith [hs.1]
      nlinarith [le_trans hle (mul_le_of_le_one_left (hdist ▸ hpos.le) h1s.le)]
    exact lt_of_not_ge fun hle ↦ by
      have hsub : y ∈ sublevel V c := hle
      rw [← hsep.union_eq] at hsub
      exact hsub.elim hnot₁ hnot₂
  have hcont : Continuous (fun s : ℝ ↦ V ((1 - s) • x + s • ξ)) :=
    hV.comp (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have hVc : V ξ = c := by
    have hne : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one
    have htend : Tendsto (fun s : ℝ ↦ V ((1 - s) • x + s • ξ))
        (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (V ξ)) := by
      simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioo (0 : ℝ) 1))
    have hc : c ≤ V ξ :=
      ge_of_tendsto htend (Eventually.mono self_mem_nhdsWithin fun s hs ↦ (hseg s hs).le)
    exact le_antisymm (hsep.subset_sublevel_left hξ_mem) hc
  exact ⟨ξ, hξ_mem, hVc, hdist.symm, hseg⟩

private lemma isW1PhiCurve_leftClamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {a : ℝ} {ξ : E} {q : ℝ → E} (hq : IsW1PhiCurve ϕ q) :
    IsW1PhiCurve ϕ
      (fun t ↦ if t ≤ a - 1 then ξ else if t ≤ a then (1 - (t - (a - 1))) • ξ +
        (t - (a - 1)) • q a else q t) := by
  have htr := (isW1PhiCurve_segment hϕ ξ (q a)).translate hϕ (-(a - 1))
  have hseg : IsW1PhiCurve ϕ (fun t ↦ (1 - (t - (a - 1))) • ξ + (t - (a - 1)) • q a) := by
    convert htr using 2 with t
  have hleft := hseg.clampLeft hϕ (a - 1)
  have hjoin := hleft.piecewise hϕ hq (t₀ := a) (by
    have hlt : ¬ a ≤ a - 1 := by linarith
    simp [hlt])
  have heq : (fun t ↦ if t ≤ a then
      (if t ≤ a - 1 then (1 - (a - 1 - (a - 1))) • ξ + (a - 1 - (a - 1)) • q a
        else (1 - (t - (a - 1))) • ξ + (t - (a - 1)) • q a) else q t) =
      fun t ↦ if t ≤ a - 1 then ξ else if t ≤ a then (1 - (t - (a - 1))) • ξ +
        (t - (a - 1)) • q a else q t := by
    ext t; by_cases h1 : t ≤ a - 1
    · have h2 : t ≤ a := by linarith
      simp [h1, h2]
    · simp [h1]
  exact heq ▸ hjoin

private lemma actionOn_Iio_leftClamp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ϕ : ℝ → ℝ} (hΦ : IsNFunction (nFunctionOfDensity ϕ)) {V : E → ℝ} {c a ν : ℝ}
    {ξ : E} {q q1 : ℝ → E}
    (hq1_eq : q1 = fun t ↦ if t ≤ a - 1 then ξ else if t ≤ a then
      (1 - (t - (a - 1))) • ξ + (t - (a - 1)) • q a else q t)
    (hVξ : V ξ = c)
    (hbd : ∀ t ∈ Ioo (a - 1) a, nFunctionOfDensity ϕ (dist (q a) ξ) + (V (q1 t) - c) ≤ ν) :
    actionOn ϕ V c (Iio a) q1 ≤ ENNReal.ofReal ν := by
  have hsplit : Iio (a - 1) ∪ Ioo (a - 1) a =ᵐ[volume] Iio a := by
    filter_upwards [Measure.ae_ne volume (a - 1)] with t ht
    simp only [mem_union, mem_Iio, mem_Ioo]
    constructor
    · rintro (h | ⟨_, h⟩) <;> linarith
    · intro h; rcases lt_or_gt_of_ne ht with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', h⟩
  rw [← actionOn_congr_set hsplit,
    actionOn_union_of_disjoint (Set.disjoint_left.2 fun _ h1 h2 ↦
      (not_lt_of_ge (Set.mem_Ioo.1 h2).1.le) h1) measurableSet_Ioo]
  have hzero : actionOn ϕ V c (Iio (a - 1)) q1 = 0 := by
    rw [actionOn_def, ← lintegral_zero (μ := (volume : Measure ℝ).restrict (Iio (a - 1)))]
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Iio).mono fun t (ht : t < a - 1) ↦ ?_)
    have hev : q1 =ᶠ[𝓝 t] fun _ ↦ ξ :=
      Filter.Eventually.mono (Iio_mem_nhds ht) fun s (hs : s < a - 1) ↦ by simp [hq1_eq, hs.le]
    have hd : deriv q1 t = 0 := by rw [hev.deriv_eq, deriv_const']
    have hqt : q1 t = ξ := hev.eq_of_nhds
    dsimp only; rw [hd, norm_zero, hΦ.map_zero, hqt, hVξ, sub_self, add_zero, ENNReal.ofReal_zero]
  rw [hzero, zero_add, actionOn_def]
  have hmid : ∫⁻ t in Ioo (a - 1) a,
      ENNReal.ofReal (nFunctionOfDensity ϕ ‖deriv q1 t‖ + (V (q1 t) - c)) ∂volume ≤
      ∫⁻ _ in Ioo (a - 1) a, ENNReal.ofReal ν ∂volume := by
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have hev : q1 =ᶠ[𝓝 t] fun s ↦ (1 - (s - (a - 1))) • ξ + (s - (a - 1)) • q a :=
      Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
        have h1 : ¬ s ≤ a - 1 := not_le.2 hs.1
        have h2 : s ≤ a := hs.2.le
        simp [hq1_eq, h1, h2]
    have hd1 : HasDerivAt (fun s ↦ (1 - (s - (a - 1))) • ξ + (s - (a - 1)) • q a)
        (q a - ξ) t := by
      have h1 : HasDerivAt (fun s ↦ (1 - (s - (a - 1))) • ξ) (-ξ) t := by
        simpa using (((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_id t).sub_const (a - 1))).smul_const ξ)
      have h2 : HasDerivAt (fun s ↦ (s - (a - 1)) • q a) (q a) t := by
        simpa using (((hasDerivAt_id t).sub_const (a - 1)).smul_const (q a))
      exact (h1.add h2).congr_deriv (by abel)
    have hd : deriv q1 t = q a - ξ := by rw [hev.deriv_eq, hd1.deriv]
    rw [hd, ← dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (hbd t ht)
  refine hmid.trans ?_
  rw [setLIntegral_const, Real.volume_Ioo]
  simp

/-- Minimal action is symmetric under exchanging `VcMinus` and `VcPlus`. -/
theorem minAction_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    (V : E → ℝ) (c : ℝ) (VcMinus VcPlus : Set E) :
    minAction ϕ V c VcPlus VcMinus = minAction ϕ V c VcMinus VcPlus := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun q hq ↦ ?_
    exact (iInf₂_le (fun t ↦ q (-t)) (admissibleSet_symm hϕ hq)).trans_eq actionFun_neg_comp
  · refine le_iInf₂ fun q hq ↦ ?_
    exact (iInf₂_le (fun t ↦ q (-t)) (admissibleSet_symm hϕ hq)).trans_eq actionFun_neg_comp

/-- Finiteness of the minimal action: `m_c < ∞`. -/
theorem minAction_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} (hV : Continuous V) {c : ℝ} {VcMinus VcPlus : Set E}
    (hsep : IsSublevelSeparated V c VcMinus VcPlus) :
    minAction ϕ V c VcMinus VcPlus < ⊤ := by
  obtain ⟨xMinus, hxM, xPlus, hxP, hVM, hVP, hseg⟩ := exists_mem_open_segment_gt hV hsep
  let q : ℝ → E :=
    fun t ↦ if t ≤ 0 then xMinus else if t ≤ 1 then (1 - t) • xMinus + t • xPlus else xPlus
  have hcurve : IsW1PhiCurve ϕ q := by
    have hq_eq : (fun t ↦ if t ≤ 1 - 1 then xMinus else if t ≤ 1 then
        (1 - (t - (1 - 1))) • xMinus + (t - (1 - 1)) • xPlus else xPlus) = q := by
      ext t; simp only [sub_self, sub_zero]; rfl
    exact hq_eq ▸ isW1PhiCurve_leftClamp hϕ (a := 1) (ξ := xMinus) (IsW1PhiCurve.const hϕ xPlus)
  have hpot : ∀ t, c ≤ V (q t) := fun t ↦ by
    dsimp [q]; split_ifs with h0 h1
    · exact hVM.ge
    · by_cases hlt1 : t < 1
      · exact (hseg t ⟨lt_of_not_ge h0, hlt1⟩).le
      · have heq : t = 1 := le_antisymm h1 (le_of_not_gt hlt1)
        simp [heq, hVP]
    · exact hVP.ge
  have hmem : q ∈ admissibleSet ϕ V c VcMinus VcPlus :=
    admissibleSet_tendsto ⟨hcurve, hpot⟩
      (tendsto_const_nhds.congr' <| Filter.Eventually.mono (Iic_mem_atBot 0) fun t (ht : t ≤ 0) ↦ by
        simp [q, ht, Metric.infDist_zero_of_mem hxM])
      (tendsto_const_nhds.congr' <| Filter.Eventually.mono (Ioi_mem_atTop 1) fun t (ht : 1 < t) ↦ by
        have h0 : ¬ t ≤ 0 := by linarith
        simp [q, h0, not_le.2 ht, Metric.infDist_zero_of_mem hxP])
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hV.comp hcurve.continuous).continuousOn
  let ν : ℝ := max 0 (nFunctionOfDensity ϕ (dist xPlus xMinus) + (M - c))
  have hle_left : actionOn ϕ V c (Iio 1) q ≤ ENNReal.ofReal ν := by
    refine actionOn_Iio_leftClamp_le hϕ.isNFunction (a := 1) (ξ := xMinus) (q := fun _ ↦ xPlus)
      (q1 := q) (by ext t; simp [q]) hVM fun t ht ↦ ?_
    refine le_trans ?_ (le_max_right _ _)
    have hq_norm : V (q t) ≤ M := (Real.le_norm_self _).trans (hM t ⟨ht.1.le, ht.2.le⟩)
    linarith
  have hzero_right : actionOn ϕ V c (Ioi 1) q = 0 := by
    rw [actionOn_def, ← lintegral_zero (μ := (volume : Measure ℝ).restrict (Ioi 1))]
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 1 < t) ↦ ?_)
    have hev : q =ᶠ[𝓝 t] fun _ ↦ xPlus :=
      Filter.Eventually.mono (Ioi_mem_nhds ht) fun s (hs : 1 < s) ↦ by
        have h0 : ¬ s ≤ 0 := by linarith
        dsimp [q]; rw [ite_eq_right h0, ite_eq_right (not_le.2 hs)]
    dsimp only; rw [hev.deriv_eq, deriv_const', norm_zero, hϕ.isNFunction.map_zero,
      hev.eq_of_nhds, hVP, sub_self, add_zero, ENNReal.ofReal_zero]
  have hfin : actionFun ϕ V c q ≤ ENNReal.ofReal ν := by
    rw [actionFun_eq_add_Iio_Ioi ϕ V c 1 q, hzero_right, add_zero]; exact hle_left
  exact lt_of_le_of_lt ((iInf₂_le q hmem).trans hfin) ENNReal.ofReal_lt_top

/-- Positivity of the minimal action: `0 < m_c`. -/
theorem minAction_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} (hV : Continuous V) {c R : ℝ} {VcMinus VcPlus : Set E}
    (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    (hJ : HasBoundedMinimization (actionFun ϕ V c) (admissibleSet ϕ V c VcMinus VcPlus) R) :
    0 < minAction ϕ V c VcMinus VcPlus := by
  let ρ₀ := setDist VcMinus VcPlus
  have hρ₀ : 0 < ρ₀ := hsep.setDist_pos
  obtain ⟨d, hd, hshell⟩ := exists_pos_add_le_on_separatedShell hV c R (by linarith : 0 < ρ₀ / 4)
  let c₀ : ℝ≥0∞ := ENNReal.ofReal
    (actionCoercivityCoeff ℓ m d * actionCoercivityFunc ϕ ℓ m (ρ₀ / 4))
  have hc₀_pos : 0 < c₀ := ENNReal.ofReal_pos.2 <|
    mul_pos (actionCoercivityCoeff_pos hd) (actionCoercivityFunc_pos hϕ (by positivity))
  refine lt_of_lt_of_le hc₀_pos ?_
  rw [minAction_def, hJ.iInf_eq]
  refine le_iInf₂ fun q ⟨hq, hbdd⟩ ↦ ?_
  have hfreq := mem_admissibleSet_iff_frequently.1 hq
  obtain ⟨s₀, hs₀⟩ := hfreq.2.1 (ρ₀ / 8) (by positivity) |>.exists
  obtain ⟨t₀, ht₀s, ht₀⟩ := frequently_atTop.1 (hfreq.2.2 (ρ₀ / 4) (by positivity)) (s₀ + 1)
  have ht₀m : ρ₀ / 2 ≤ Metric.infDist (q t₀) VcMinus := by
    have htri := setDist_le_infDist_add_infDist hsep.nonempty_left hsep.nonempty_right (q t₀)
    linarith
  have hg_cont : Continuous (fun t ↦ Metric.infDist (q t) VcMinus) :=
    (Metric.continuous_infDist_pt VcMinus).comp hq.1.1.continuous
  obtain ⟨σ, τ, _, hστ, _, hσ_eq, hτ_eq, hmid⟩ :=
    exists_crossing_up_Icc (by linarith : s₀ ≤ t₀) hg_cont.continuousOn (by linarith) ht₀m
      (by linarith : ρ₀ / 4 < ρ₀ / 2)
  have hpot_mid : ∀ t ∈ Ioo σ τ, d ≤ V (q t) - c := fun t ht ↦ by
    have hm1 : ρ₀ / 4 < Metric.infDist (q t) VcMinus := (hmid t ht).1
    have hm2 : Metric.infDist (q t) VcMinus < ρ₀ / 2 := (hmid t ht).2
    have hp : ρ₀ / 4 ≤ Metric.infDist (q t) VcPlus := by
      have htri := setDist_le_infDist_add_infDist hsep.nonempty_left hsep.nonempty_right (q t)
      linarith
    have hsub : ρ₀ / 4 ≤ Metric.infDist (q t) (sublevel V c) := by
      rw [hsep.infDist_sublevel_eq_min]; exact le_min hm1.le hp
    have hmem : q t ∈ separatedShell V c (ρ₀ / 4) R := ⟨hbdd t, hsub⟩
    linarith [hshell (q t) hmem]
  have hdisp : ρ₀ / 4 ≤ ‖q τ - q σ‖ := by
    have h1 := abs_infDist_sub_le_dist VcMinus (q τ) (q σ)
    rw [hτ_eq, hσ_eq, dist_eq_norm] at h1
    rw [abs_of_pos (by linarith : 0 < ρ₀ / 2 - ρ₀ / 4)] at h1
    linarith
  have hcoerc := (actionOn_Ioo_ge_of_sub_potential_ge hϕ hq.1.1 hστ hd hpot_mid).2
  have hmono : c₀ ≤ ENNReal.ofReal
      (actionCoercivityCoeff ℓ m d * actionCoercivityFunc ϕ ℓ m ‖q τ - q σ‖) :=
    ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
      ((actionCoercivityFunc_monoOn hϕ) (div_nonneg hρ₀.le (by norm_num)) (norm_nonneg _) hdisp)
      (actionCoercivityCoeff_pos hd).le
  exact (hmono.trans hcoerc).trans (actionOn_le_actionFun _ _)

/-- Asymptotic convergence `infDist (q t) VcMinus → 0` as `t → -∞`. -/
theorem tendsto_infDist_atBot_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} (hV : Continuous V) {c R : ℝ} {VcMinus VcPlus : Set E}
    (hsep : IsSublevelSeparated V c VcMinus VcPlus) {q : ℝ → E}
    (hq : q ∈ admissibleSet ϕ V c VcMinus VcPlus) (hfin : actionFun ϕ V c q < ⊤)
    (hbdd : ∀ t, ‖q t‖ ≤ R) :
    Tendsto (fun t ↦ Metric.infDist (q t) VcMinus) atBot (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq_ge⟩ := hnot
  have hge_all : ∀ b, ∃ t ≤ b, ε ≤ Metric.infDist (q t) VcMinus := fun b ↦ by
    obtain ⟨t, ht, hdist⟩ := frequently_atBot.1 hfreq_ge b
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hdist
    exact ⟨t, ht, hdist⟩
  let ρ₀ := setDist VcMinus VcPlus
  have hρ₀ : 0 < ρ₀ := hsep.setDist_pos
  let r := min (ε / 3) (ρ₀ / 8)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have h2r_lt_ε : 2 * r < ε := by linarith [min_le_left (ε / 3) (ρ₀ / 8)]
  have hr_lt_ρ : r < ρ₀ / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hfreq_lt : ∀ b, ∃ s ≤ b, Metric.infDist (q s) VcMinus < r := fun b ↦
    frequently_atBot.1 ((mem_admissibleSet_iff_frequently.1 hq).2.1 r hr) b
  have hstep : ∀ b : ℝ, ∃ p : ℝ × ℝ, p.2 ≤ b ∧ p.1 < p.2 ∧
      Metric.infDist (q p.1) VcMinus < r ∧ 2 * r < Metric.infDist (q p.2) VcMinus := fun b ↦ by
    obtain ⟨t', ht'b, ht'⟩ := hge_all b
    obtain ⟨s', hs't, hs'⟩ := hfreq_lt (t' - 1)
    exact ⟨(s', t'), ht'b, by linarith, hs', h2r_lt_ε.trans_le ht'⟩
  choose next hnext_b hnext_lt hnext_s hnext_t using hstep
  let seq : ℕ → ℝ × ℝ := Nat.rec (next 0) (fun _ p ↦ next (p.1 - 1))
  have hseq_lt : ∀ n, (seq n).1 < (seq n).2 := fun n ↦ by
    induction n with
    | zero => exact hnext_lt 0
    | succ n _ => exact hnext_lt _
  have hseq_s : ∀ n, Metric.infDist (q (seq n).1) VcMinus < r := fun n ↦ by
    induction n with
    | zero => exact hnext_s 0
    | succ n _ => exact hnext_s _
  have hseq_t : ∀ n, 2 * r < Metric.infDist (q (seq n).2) VcMinus := fun n ↦ by
    induction n with
    | zero => exact hnext_t 0
    | succ n _ => exact hnext_t _
  have hseq_succ : ∀ n, (seq (n + 1)).2 < (seq n).1 := fun n ↦
    (hnext_b ((seq n).1 - 1)).trans_lt (by linarith)
  have hseq_mono : ∀ {i j}, i < j → (seq j).2 < (seq i).1 := fun {i j} hij ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    clear hij
    induction k with
    | zero => exact hseq_succ i
    | succ k ih =>
      have hidx : i + (k + 1) + 1 = (i + k + 1) + 1 := by omega
      rw [hidx]
      exact (hseq_succ (i + k + 1)).trans ((hseq_lt (i + k + 1)).trans ih)
  have hg_cont : Continuous (fun t ↦ Metric.infDist (q t) VcMinus) :=
    (Metric.continuous_infDist_pt VcMinus).comp hq.1.1.continuous
  have hcross : ∀ n, ∃ σ τ : ℝ, (seq n).1 ≤ σ ∧ σ < τ ∧ τ ≤ (seq n).2 ∧
      Metric.infDist (q σ) VcMinus = r ∧ Metric.infDist (q τ) VcMinus = 2 * r ∧
      ∀ t ∈ Ioo σ τ, r < Metric.infDist (q t) VcMinus ∧ Metric.infDist (q t) VcMinus < 2 * r :=
    fun n ↦ exists_crossing_up_Icc (hseq_lt n).le hg_cont.continuousOn (hseq_s n).le
      (hseq_t n).le (by linarith)
  choose σ τ hσ_ge hστ hτ_le hσ_eq hτ_eq hmid using hcross
  obtain ⟨d, hd, hshell⟩ := exists_pos_add_le_on_separatedShell hV c R hr
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (actionCoercivityCoeff ℓ m d * actionCoercivityFunc ϕ ℓ m r)
  have hc₀ : c₀ ≠ 0 := (ENNReal.ofReal_pos.2 <|
    mul_pos (actionCoercivityCoeff_pos hd) (actionCoercivityFunc_pos hϕ hr.ne')).ne'
  have hlower : ∀ n, c₀ ≤ actionOn ϕ V c (Ioo (σ n) (τ n)) q := fun n ↦ by
    have hpot : ∀ t ∈ Ioo (σ n) (τ n), d ≤ V (q t) - c := fun t ht ↦ by
      have hm := hmid n t ht
      have hp : r ≤ Metric.infDist (q t) VcPlus := by
        have htri := setDist_le_infDist_add_infDist hsep.nonempty_left hsep.nonempty_right (q t)
        linarith
      have hsub : r ≤ Metric.infDist (q t) (sublevel V c) := by
        rw [hsep.infDist_sublevel_eq_min]; exact le_min hm.1.le hp
      linarith [hshell (q t) ⟨hbdd t, hsub⟩]
    have hdisp : r ≤ ‖q (τ n) - q (σ n)‖ := by
      have h1 := abs_infDist_sub_le_dist VcMinus (q (τ n)) (q (σ n))
      rw [hτ_eq n, hσ_eq n, dist_eq_norm, abs_of_pos (by linarith : 0 < 2 * r - r)] at h1
      linarith
    have hcoerc := (actionOn_Ioo_ge_of_sub_potential_ge hϕ hq.1.1 (hστ n) hd hpot).2
    have hmono : c₀ ≤ ENNReal.ofReal
        (actionCoercivityCoeff ℓ m d * actionCoercivityFunc ϕ ℓ m ‖q (τ n) - q (σ n)‖) :=
      ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
        ((actionCoercivityFunc_monoOn hϕ) hr.le (norm_nonneg _) hdisp)
        (actionCoercivityCoeff_pos hd).le
    exact hmono.trans hcoerc
  have hdisj : Pairwise fun i j ↦ Disjoint (Ioo (σ i) (τ i)) (Ioo (σ j) (τ j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · refine disjoint_left.2 fun t hti htj ↦ ?_
      have hlt : τ j < σ i := ((hτ_le j).trans_lt (hseq_mono h)).trans_le (hσ_ge i)
      linarith [hti.1, htj.2]
    · refine disjoint_left.2 fun t hti htj ↦ ?_
      have hlt : τ i < σ j := ((hτ_le i).trans_lt (hseq_mono h)).trans_le (hσ_ge j)
      linarith [hti.2, htj.1]
  have hsum_top : (⊤ : ℝ≥0∞) ≤ actionFun ϕ V c q := by
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, c₀ := (ENNReal.tsum_const_eq_top_of_ne_zero hc₀).symm
      _ ≤ ∑' n, actionOn ϕ V c (Ioo (σ n) (τ n)) q := tsum_le_tsum hlower
      _ = actionOn ϕ V c (⋃ n, Ioo (σ n) (τ n)) q :=
          (actionOn_iUnion_of_pairwise_disjoint hdisj (fun _ ↦ measurableSet_Ioo) q).symm
      _ ≤ actionFun ϕ V c q := actionOn_le_actionFun _ _
  exact hsum_top.not_gt hfin

/-- Asymptotic convergence `infDist (q t) VcPlus → 0` as `t → +∞`. -/
theorem tendsto_infDist_atTop_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} (hV : Continuous V) {c R : ℝ} {VcMinus VcPlus : Set E}
    (hsep : IsSublevelSeparated V c VcMinus VcPlus) {q : ℝ → E}
    (hq : q ∈ admissibleSet ϕ V c VcMinus VcPlus) (hfin : actionFun ϕ V c q < ⊤)
    (hbdd : ∀ t, ‖q t‖ ≤ R) :
    Tendsto (fun t ↦ Metric.infDist (q t) VcPlus) atTop (𝓝 0) := by
  have hbot := tendsto_infDist_atBot_zero hϕ hV hsep.symm (admissibleSet_symm hϕ hq)
    (by simpa only [actionFun_neg_comp] using hfin) (fun t ↦ hbdd (-t))
  simpa only [Function.comp_def, neg_neg] using hbot.comp tendsto_neg_atTop_atBot

private lemma infDist_lt_eighth_of_anchor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} (hV : Continuous V) {c R dρ₀ r₀ ν₀ : ℝ} {VcMinus VcPlus : Set E}
    (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    (hr₀ : 0 < r₀) (hr₀_lt : r₀ < setDist VcMinus VcPlus / 16)
    (hshell : ∀ x ∈ separatedShell V c (setDist VcMinus VcPlus / 16)
        (R + setDist VcMinus VcPlus / 8),
      c + dρ₀ ≤ V x)
    (hdρ₀ : 0 < dρ₀) (hν₀ : 0 ≤ ν₀)
    (hν_small : 2 * ν₀ < actionCoercivityCoeff ℓ m dρ₀ *
      actionCoercivityFunc ϕ ℓ m (setDist VcMinus VcPlus / 16))
    (hν_clamp : ∀ x y : E, x ∈ Metric.closedBall (0 : E) (R + setDist VcMinus VcPlus / 8) →
      y ∈ Metric.closedBall (0 : E) (R + setDist VcMinus VcPlus / 8) →
      dist x y ≤ r₀ → nFunctionOfDensity ϕ r₀ + |V x - V y| ≤ ν₀)
    {q : ℝ → E} (hq : q ∈ admissibleSet ϕ V c VcMinus VcPlus) (hbdd : ∀ t, ‖q t‖ ≤ R)
    (hact : actionFun ϕ V c q ≤ minAction ϕ V c VcMinus VcPlus + ENNReal.ofReal ν₀)
    {a : ℝ} (ha : Metric.infDist (q a) VcMinus = r₀) :
    ∀ t ≤ a, Metric.infDist (q t) VcMinus < setDist VcMinus VcPlus / 8 := by
  let ρ₀ := setDist VcMinus VcPlus
  have hρ₀ : 0 < ρ₀ := hsep.setDist_pos
  have ha_pos : 0 < Metric.infDist (q a) VcMinus := ha.symm ▸ hr₀
  have ha_lt : Metric.infDist (q a) VcMinus < ρ₀ := ha.symm ▸ (hr₀_lt.trans (by linarith))
  obtain ⟨ξ, hξ_mem, hVξ, hdist_ξ, hseg⟩ :=
    exists_nearest_sublevel_segment hV hsep ha_pos ha_lt
  rw [ha] at hdist_ξ
  let q1 : ℝ → E := fun t ↦ if t ≤ a - 1 then ξ else if t ≤ a then
    (1 - (t - (a - 1))) • ξ + (t - (a - 1)) • q a else q t
  have hq1_curve : IsW1PhiCurve ϕ q1 := isW1PhiCurve_leftClamp hϕ hq.1.1
  have hq1_pot : ∀ t, c ≤ V (q1 t) := fun t ↦ by
    dsimp [q1]; split_ifs with h1 h2
    · exact hVξ.ge
    · by_cases hlt2 : t < a
      · have hs : a - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hlt2, by linarith [not_le.1 h1]⟩
        have hrel : (1 - (t - (a - 1))) • ξ + (t - (a - 1)) • q a =
            (1 - (a - t)) • q a + (a - t) • ξ := by module
        rw [hrel]; exact (hseg (a - t) hs).le
      · have heq : t = a := le_antisymm h2 (le_of_not_gt hlt2)
        subst heq; simpa using hq.1.2 t
    · exact hq.1.2 t
  have hq1_mem : q1 ∈ admissibleSet ϕ V c VcMinus VcPlus := by
    rw [mem_admissibleSet_iff_frequently]
    refine ⟨⟨hq1_curve, hq1_pot⟩, fun ε hε ↦ frequently_atBot.2 fun b ↦ ?_,
      fun ε hε ↦ frequently_atTop.2 fun b ↦ ?_⟩
    · refine ⟨min b (a - 1), min_le_left _ _, ?_⟩
      simp [q1, Metric.infDist_zero_of_mem hξ_mem, hε]
    · obtain ⟨t, ht, hdt⟩ := frequently_atTop.1
        ((mem_admissibleSet_iff_frequently.1 hq).2.2 ε hε) (max b (a + 1))
      have ha1 : a < t := lt_of_lt_of_le (by linarith) ((le_max_right b (a + 1)).trans ht)
      have ha_n1 : ¬ t ≤ a - 1 := by linarith
      have ha_n2 : ¬ t ≤ a := by linarith
      exact ⟨t, (le_max_left b (a + 1)).trans ht, by simpa [q1, ha_n1, ha_n2] using hdt⟩
  have hξ_ball : ξ ∈ Metric.closedBall (0 : E) (R + ρ₀ / 8) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖ξ‖ ≤ ‖q a‖ + dist (q a) ξ := by
      rw [dist_comm, dist_eq_norm]
      calc ‖ξ‖ = ‖(ξ - q a) + q a‖ := by congr 1; abel
        _ ≤ ‖ξ - q a‖ + ‖q a‖ := norm_add_le _ _
        _ = ‖q a‖ + ‖ξ - q a‖ := add_comm _ _
    linarith [hbdd a, hdist_ξ, hr₀_lt]
  have hq1_Iio : actionOn ϕ V c (Iio a) q1 ≤ ENNReal.ofReal ν₀ := by
    refine actionOn_Iio_leftClamp_le hϕ.isNFunction (a := a) (ξ := ξ) (q := q) (q1 := q1) rfl hVξ
      fun t ht ↦ ?_
    have ht1 : ¬ t ≤ a - 1 := not_le.2 ht.1
    have ht2 : t ≤ a := ht.2.le
    have hdist_qt : dist (q1 t) ξ ≤ r₀ := by
      have hqt : q1 t = (1 - (t - (a - 1))) • ξ + (t - (a - 1)) • q a := by simp [q1, ht1, ht2]
      rw [hqt, dist_eq_norm,
        show (1 - (t - (a - 1))) • ξ + (t - (a - 1)) • q a - ξ = (t - (a - 1)) • (q a - ξ) by
          module,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.1.le), ← dist_eq_norm, hdist_ξ]
      exact mul_le_of_le_one_left hr₀.le (by linarith [ht.2])
    have hqt_ball : q1 t ∈ Metric.closedBall (0 : E) (R + ρ₀ / 8) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hqt : q1 t = (1 - (t - (a - 1))) • ξ + (t - (a - 1)) • q a := by simp [q1, ht1, ht2]
      have hda : dist (q1 t) (q a) ≤ r₀ := by
        rw [hqt, dist_eq_norm,
          show (1 - (t - (a - 1))) • ξ + (t - (a - 1)) • q a - q a = (a - t) • (ξ - q a) by
            module,
          norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2.le), ← dist_eq_norm, dist_comm,
          hdist_ξ]
        exact mul_le_of_le_one_left hr₀.le (by linarith [ht.1])
      have htri2 : ‖q1 t‖ ≤ ‖q a‖ + r₀ := by
        calc ‖q1 t‖ = ‖(q1 t - q a) + q a‖ := by congr 1; abel
          _ ≤ ‖q1 t - q a‖ + ‖q a‖ := norm_add_le _ _
          _ = dist (q1 t) (q a) + ‖q a‖ := by rw [dist_eq_norm]
          _ ≤ ‖q a‖ + r₀ := by linarith
      linarith [hbdd a, hr₀_lt]
    rw [hdist_ξ, ← hVξ]
    exact (add_le_add le_rfl (le_abs_self _)).trans (hν_clamp (q1 t) ξ hqt_ball hξ_ball hdist_qt)
  have hq1_Ioi : actionOn ϕ V c (Ioi a) q1 = actionOn ϕ V c (Ioi a) q := by
    refine actionOn_congr_on_ae measurableSet_Ioi (fun t (ht : a < t) ↦ ?_) ?_
    · have h1 : ¬ t ≤ a - 1 := by linarith
      simp [q1, h1, not_le.2 ht]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : a < t)
      have hev : q1 =ᶠ[𝓝 t] q := Filter.Eventually.mono (Ioi_mem_nhds ht) fun s (hs : a < s) ↦ by
        have h1 : ¬ s ≤ a - 1 := by linarith
        dsimp [q1]
        rw [ite_eq_right h1, ite_eq_right (not_le.2 hs)]
      exact hev.deriv_eq
  have hm_lt : minAction ϕ V c VcMinus VcPlus ≠ ⊤ :=
    (minAction_lt_top hϕ hV hsep).ne
  have hm_le : minAction ϕ V c VcMinus VcPlus ≤
      ENNReal.ofReal ν₀ + actionOn ϕ V c (Ioi a) q := by
    calc minAction ϕ V c VcMinus VcPlus ≤ actionFun ϕ V c q1 := iInf₂_le q1 hq1_mem
      _ = actionOn ϕ V c (Iio a) q1 + actionOn ϕ V c (Ioi a) q1 :=
          actionFun_eq_add_Iio_Ioi _ _ _ a q1
      _ ≤ ENNReal.ofReal ν₀ + actionOn ϕ V c (Ioi a) q := add_le_add hq1_Iio hq1_Ioi.le
  have hIio_le : actionOn ϕ V c (Iio a) q ≤ ENNReal.ofReal (2 * ν₀) := by
    have h1 : actionOn ϕ V c (Iio a) q + minAction ϕ V c VcMinus VcPlus ≤
        ENNReal.ofReal (2 * ν₀) + minAction ϕ V c VcMinus VcPlus := by
      calc actionOn ϕ V c (Iio a) q + minAction ϕ V c VcMinus VcPlus
          ≤ actionOn ϕ V c (Iio a) q + (ENNReal.ofReal ν₀ + actionOn ϕ V c (Ioi a) q) :=
            add_le_add le_rfl hm_le
        _ = ENNReal.ofReal ν₀ + (actionOn ϕ V c (Iio a) q + actionOn ϕ V c (Ioi a) q) := by ac_rfl
        _ = ENNReal.ofReal ν₀ + actionFun ϕ V c q := by rw [← actionFun_eq_add_Iio_Ioi]
        _ ≤ ENNReal.ofReal ν₀ + (minAction ϕ V c VcMinus VcPlus + ENNReal.ofReal ν₀) :=
            add_le_add le_rfl hact
        _ = ENNReal.ofReal (2 * ν₀) + minAction ϕ V c VcMinus VcPlus := by
            rw [two_mul, ENNReal.ofReal_add hν₀ hν₀]; ac_rfl
    exact (ENNReal.add_le_add_iff_right hm_lt).1 h1
  intro t ht_le
  by_contra hge; push Not at hge
  have ht_lt : t < a := lt_of_le_of_ne ht_le fun h ↦ by subst h; linarith
  have hg_cont : Continuous (fun s ↦ Metric.infDist (q s) VcMinus) :=
    (Metric.continuous_infDist_pt VcMinus).comp hq.1.1.continuous
  obtain ⟨σ, τ, _, hστ, hτ_le, hσ_eq, hτ_eq, hmid⟩ :=
    exists_crossing_down_Icc ht_lt.le hg_cont.continuousOn hge (by linarith [ha])
      (by linarith : ρ₀ / 16 < ρ₀ / 8)
  have hpot_mid : ∀ s ∈ Ioo σ τ, dρ₀ ≤ V (q s) - c := fun s hs ↦ by
    have hm1 : ρ₀ / 16 < Metric.infDist (q s) VcMinus := (hmid s hs).1
    have hm2 : Metric.infDist (q s) VcMinus < ρ₀ / 8 := (hmid s hs).2
    have hp : ρ₀ / 16 ≤ Metric.infDist (q s) VcPlus := by
      have htri := setDist_le_infDist_add_infDist hsep.nonempty_left hsep.nonempty_right (q s)
      linarith
    have hsub : ρ₀ / 16 ≤ Metric.infDist (q s) (sublevel V c) := by
      rw [hsep.infDist_sublevel_eq_min]; exact le_min hm1.le hp
    have hmem : q s ∈ separatedShell V c (ρ₀ / 16) (R + ρ₀ / 8) :=
      ⟨(hbdd s).trans (by linarith), hsub⟩
    linarith [hshell (q s) hmem]
  have hdisp : ρ₀ / 16 ≤ ‖q τ - q σ‖ := by
    have h1 := abs_infDist_sub_le_dist VcMinus (q τ) (q σ)
    rw [hτ_eq, hσ_eq, dist_eq_norm, abs_of_neg (by linarith : ρ₀ / 16 - ρ₀ / 8 < 0)] at h1
    linarith
  have hcoerc := (actionOn_Ioo_ge_of_sub_potential_ge hϕ hq.1.1 hστ hdρ₀ hpot_mid).2
  have hmono : ENNReal.ofReal
      (actionCoercivityCoeff ℓ m dρ₀ * actionCoercivityFunc ϕ ℓ m (ρ₀ / 16)) ≤
      actionOn ϕ V c (Ioo σ τ) q := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hcoerc
    exact mul_le_mul_of_nonneg_left
      ((actionCoercivityFunc_monoOn hϕ) (div_nonneg hρ₀.le (by norm_num)) (norm_nonneg _) hdisp)
      (actionCoercivityCoeff_pos hdρ₀).le
  have hIoo_sub : Ioo σ τ ⊆ Iio a := fun _ hs ↦ hs.2.trans_le hτ_le
  have hbad := hmono.trans ((actionOn_mono hIoo_sub q).trans hIio_le)
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (two_pos.le) hν₀)] at hbad
  linarith

/-- Concentration of low-action admissible curves away from asymptotic wells. -/
theorem exists_concentration_constants {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} (hV : Continuous V) {c : ℝ} (R : ℝ) {VcMinus VcPlus : Set E}
    (hsep : IsSublevelSeparated V c VcMinus VcPlus) :
    ∃ ν₀ > 0, ∃ L₀ > 0, ∀ q ∈ admissibleSet ϕ V c VcMinus VcPlus,
      setDist VcMinus VcPlus / 8 ≤ Metric.infDist (q 0) (sublevel V c) →
      (∀ t, ‖q t‖ ≤ R) →
      actionFun ϕ V c q ≤ minAction ϕ V c VcMinus VcPlus + ENNReal.ofReal ν₀ →
      (∀ t > L₀, Metric.infDist (q t) VcPlus < setDist VcMinus VcPlus / 8) ∧
      (∀ t < -L₀, Metric.infDist (q t) VcMinus < setDist VcMinus VcPlus / 8) := by
  let ρ₀ := setDist VcMinus VcPlus
  have hρ₀ : 0 < ρ₀ := hsep.setDist_pos
  obtain ⟨dρ₀, hdρ₀, hshell_ρ₀⟩ :=
    exists_pos_add_le_on_separatedShell hV c (R + ρ₀ / 8) (by positivity : 0 < ρ₀ / 16)
  let rhs : ℝ := actionCoercivityCoeff ℓ m dρ₀ * actionCoercivityFunc ϕ ℓ m (ρ₀ / 16)
  have hrhs : 0 < rhs :=
    mul_pos (actionCoercivityCoeff_pos hdρ₀) (actionCoercivityFunc_pos hϕ (by positivity))
  have hΦ_tend : ContinuousAt (nFunctionOfDensity ϕ) 0 :=
    hϕ.isNFunction.continuous.continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.tendsto_nhds_nhds.1 hΦ_tend.tendsto (rhs / 6)
    (by positivity)
  rw [hϕ.isNFunction.map_zero] at hδ₁_spec
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : E) (R + ρ₀ / 8)).uniformContinuousOn_of_continuous hV.continuousOn)
    (rhs / 6) (by positivity)
  let r₀ : ℝ := min (ρ₀ / 32) (min (δ₁ / 2) (δ₂ / 2))
  have hr₀ : 0 < r₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr₀_lt : r₀ < ρ₀ / 16 := (min_le_left _ _).trans_lt (by linarith)
  have hr₀_δ₁ : r₀ < δ₁ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hr₀_δ₂ : r₀ < δ₂ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  let ν₀ : ℝ := rhs / 3
  have hν₀ : 0 < ν₀ := by positivity
  have hν_small : 2 * ν₀ < rhs := by dsimp [ν₀]; linarith
  have hν_clamp : ∀ x y : E, x ∈ Metric.closedBall (0 : E) (R + ρ₀ / 8) →
      y ∈ Metric.closedBall (0 : E) (R + ρ₀ / 8) →
      dist x y ≤ r₀ → nFunctionOfDensity ϕ r₀ + |V x - V y| ≤ ν₀ := fun x y hx hy hxy ↦ by
    have hΦ_le : nFunctionOfDensity ϕ r₀ < rhs / 6 := by
      have h1 := hδ₁_spec (x := r₀) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hr₀])
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hϕ.isNFunction.nonneg _)] at h1
    have hV_le : |V x - V y| < rhs / 6 := by
      simpa only [Real.dist_eq] using hδ₂_spec x hx y hy (hxy.trans_lt hr₀_δ₂)
    dsimp [ν₀]; linarith
  obtain ⟨dr₀, hdr₀, hshell_r₀⟩ := exists_pos_add_le_on_separatedShell hV c (R + ρ₀ / 8) hr₀
  have hm_lt : minAction ϕ V c VcMinus VcPlus + ENNReal.ofReal ν₀ < ⊤ :=
    ENNReal.add_lt_top.2 ⟨minAction_lt_top hϕ hV hsep, ENNReal.ofReal_lt_top⟩
  let M : ℝ := (minAction ϕ V c VcMinus VcPlus + ENNReal.ofReal ν₀).toReal
  have hM_eq : ENNReal.ofReal M = minAction ϕ V c VcMinus VcPlus + ENNReal.ofReal ν₀ :=
    ENNReal.ofReal_toReal hm_lt.ne
  let L₀ : ℝ := (M + 1) / dr₀
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hL₀ : 0 < L₀ := div_pos (by linarith) hdr₀
  refine ⟨ν₀, hν₀, L₀, hL₀, fun q hq hq0 hbdd hact ↦ ?_⟩
  have hq_cont : Continuous q := hq.1.1.continuous
  have hfin_q : actionFun ϕ V c q < ⊤ := hact.trans_lt hm_lt
  have htend_bot := tendsto_infDist_atBot_zero hϕ hV hsep hq hfin_q hbdd
  have htend_top := tendsto_infDist_atTop_zero hϕ hV hsep hq hfin_q hbdd
  let S₁ : Set ℝ := {t : ℝ | Metric.infDist (q t) VcMinus ≤ r₀}
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨t, ht⟩ := (htend_bot.eventually (Iio_mem_nhds hr₀)).exists
    exact ⟨t, ht.le⟩
  have hS₁_bdd : BddAbove S₁ := by
    obtain ⟨B, hB⟩ := eventually_atTop.1
      (htend_top.eventually (Iio_mem_nhds (by linarith : 0 < ρ₀ / 2)))
    refine ⟨B, fun t ht ↦ by_contra fun hgt ↦ ?_⟩
    push Not at hgt
    have htri := setDist_le_infDist_add_infDist hsep.nonempty_left hsep.nonempty_right (q t)
    have hp : Metric.infDist (q t) VcPlus < ρ₀ / 2 := hB t hgt.le
    have hm : Metric.infDist (q t) VcMinus ≤ r₀ := ht
    linarith [hr₀_lt]
  have hS₁_closed : IsClosed S₁ :=
    isClosed_Iic.preimage ((Metric.continuous_infDist_pt VcMinus).comp hq_cont)
  let σ₀ := sSup S₁
  have hσ₀_mem : σ₀ ∈ S₁ := hS₁_closed.csSup_mem hS₁_ne hS₁_bdd
  have hσ₀_gt : ∀ t > σ₀, r₀ < Metric.infDist (q t) VcMinus := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact (le_csSup hS₁_bdd hle).not_gt ht
  have hσ₀_eq : Metric.infDist (q σ₀) VcMinus = r₀ := by
    refine le_antisymm hσ₀_mem ?_
    have hne : (𝓝[Ioi σ₀] σ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioi]; exact (le_rfl : σ₀ ∈ Ici σ₀)
    exact ge_of_tendsto ((Metric.continuous_infDist_pt VcMinus).comp hq_cont |>.continuousAt.tendsto
      |>.mono_left (nhdsWithin_le_nhds (s := Ioi σ₀)))
      (Eventually.mono self_mem_nhdsWithin fun t (ht : t ∈ Ioi σ₀) ↦ (hσ₀_gt t ht).le)
  let S₂ : Set ℝ := {t : ℝ | σ₀ < t ∧ Metric.infDist (q t) VcPlus ≤ r₀}
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨B, hB⟩ := eventually_atTop.1 (htend_top.eventually (Iio_mem_nhds hr₀))
    exact ⟨max (σ₀ + 1) B, ⟨by linarith [le_max_left (σ₀ + 1) B],
      (hB _ (le_max_right (σ₀ + 1) B)).le⟩⟩
  have hS₂_bdd : BddBelow S₂ := ⟨σ₀, fun _ hx ↦ hx.1.le⟩
  let τ₀ := sInf S₂
  have hτ₀_ge : σ₀ ≤ τ₀ := le_csInf hS₂_ne fun _ hx ↦ hx.1.le
  have hσ₀_plus_gt : r₀ < Metric.infDist (q σ₀) VcPlus := by
    have htri := setDist_le_infDist_add_infDist hsep.nonempty_left hsep.nonempty_right (q σ₀)
    linarith [hσ₀_eq, hr₀_lt]
  have hσ₀_τ₀ : σ₀ < τ₀ := by
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhds_nhds.1
      ((Metric.continuous_infDist_pt VcPlus).comp hq_cont |>.continuousAt.tendsto)
      ((Metric.infDist (q σ₀) VcPlus - r₀) / 2) (by linarith)
    refine lt_of_lt_of_le (by linarith : σ₀ < σ₀ + δ) (le_csInf hS₂_ne fun t ht ↦ ?_)
    by_contra hlt; push Not at hlt
    have h1 := hδ_ball (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
      linarith)
    rw [Real.dist_eq, abs_lt] at h1
    dsimp at h1
    linarith [ht.2]
  have hτ₀_mem : Metric.infDist (q τ₀) VcPlus ≤ r₀ := by
    have hcont := ((Metric.continuous_infDist_pt VcPlus).comp hq_cont).continuousAt (x := τ₀)
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhds_nhds.1 hcont.tendsto
      ((Metric.infDist (q τ₀) VcPlus - r₀) / 2) (by linarith)
    have hex : ∃ t ∈ S₂, t < τ₀ + δ := by
      have hlt' : τ₀ < τ₀ + δ := by linarith
      obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt hS₂_ne hlt'
      exact ⟨t, ht_mem, ht_lt⟩
    obtain ⟨t, ht_mem, ht_lt⟩ := hex
    have hge_t : τ₀ ≤ t := csInf_le hS₂_bdd ht_mem
    have h1 := hδ_ball (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hge_t)]
      linarith)
    rw [Real.dist_eq, abs_lt] at h1
    dsimp at h1
    linarith [ht_mem.2]
  have hτ₀_gt : ∀ t ∈ Ioo σ₀ τ₀, r₀ < Metric.infDist (q t) VcPlus := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact (csInf_le hS₂_bdd ⟨ht.1, hle⟩).not_gt ht.2
  have hτ₀_eq : Metric.infDist (q τ₀) VcPlus = r₀ := by
    refine le_antisymm hτ₀_mem ?_
    have hne : (𝓝[Ioo σ₀ τ₀] τ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo hσ₀_τ₀.ne]; exact right_mem_Icc.2 hσ₀_τ₀.le
    exact ge_of_tendsto ((Metric.continuous_infDist_pt VcPlus).comp hq_cont |>.continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds) (Eventually.mono self_mem_nhdsWithin fun t ht ↦
        (hτ₀_gt t ht).le)
  have hleft_lt : ∀ t ≤ σ₀, Metric.infDist (q t) VcMinus < ρ₀ / 8 :=
    infDist_lt_eighth_of_anchor hϕ hV hsep hr₀ hr₀_lt hshell_ρ₀ hdρ₀ hν₀.le hν_small hν_clamp
      hq hbdd hact hσ₀_eq
  have hright_lt : ∀ t ≥ τ₀, Metric.infDist (q t) VcPlus < ρ₀ / 8 := by
    have hrev := infDist_lt_eighth_of_anchor hϕ hV hsep.symm hr₀
      (by simpa [setDist_comm] using hr₀_lt)
      (by simpa [setDist_comm] using hshell_ρ₀) hdρ₀ hν₀.le
      (by simpa [setDist_comm] using hν_small)
      (fun x y hx hy hxy ↦ hν_clamp x y (by simpa [setDist_comm] using hx)
        (by simpa [setDist_comm] using hy) hxy)
      (admissibleSet_symm hϕ hq) (fun t ↦ hbdd (-t))
      (by simpa [actionFun_neg_comp, minAction_symm hϕ] using hact)
      (a := -τ₀) (by simpa using hτ₀_eq)
    intro t ht
    simpa [setDist_comm] using hrev (-t) (by linarith)
  have hσ₀_neg : σ₀ < 0 := by
    by_contra hle; push Not at hle
    have hm := hleft_lt 0 hle
    have h0' : ρ₀ / 8 ≤ Metric.infDist (q 0) VcMinus := by
      rw [hsep.infDist_sublevel_eq_min] at hq0
      exact hq0.trans (min_le_left _ _)
    linarith
  have hτ₀_pos : 0 < τ₀ := by
    by_contra hle; push Not at hle
    have hp := hright_lt 0 hle
    have h0' : ρ₀ / 8 ≤ Metric.infDist (q 0) VcPlus := by
      rw [hsep.infDist_sublevel_eq_min] at hq0
      exact hq0.trans (min_le_right _ _)
    linarith
  have hpot_mid : ∀ t ∈ Ioo σ₀ τ₀, dr₀ ≤ V (q t) - c := fun t ht ↦ by
    have hsub : r₀ ≤ Metric.infDist (q t) (sublevel V c) := by
      rw [hsep.infDist_sublevel_eq_min]
      exact le_min (hσ₀_gt t ht.1).le (hτ₀_gt t ht).le
    have hmem : q t ∈ separatedShell V c r₀ (R + ρ₀ / 8) := ⟨(hbdd t).trans (by linarith), hsub⟩
    linarith [hshell_r₀ (q t) hmem]
  have hτ₀_lt_L₀ : τ₀ < L₀ := by
    have hconst : ENNReal.ofReal (dr₀ * τ₀) = ∫⁻ _ in Ioo 0 τ₀, ENNReal.ofReal dr₀ ∂volume := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul hdr₀.le]
    have hlow : ENNReal.ofReal (dr₀ * τ₀) ≤ actionFun ϕ V c q := by
      refine hconst.trans_le ?_
      refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal ?_).trans
        (actionOn_le_actionFun _ _)
      linarith [hϕ.isNFunction.nonneg ‖deriv q t‖, hpot_mid t ⟨hσ₀_neg.trans ht.1, ht.2⟩]
    have hleM : dr₀ * τ₀ ≤ M := by
      rw [← ENNReal.ofReal_le_ofReal_iff hM_nn]
      exact hlow.trans (hact.trans_eq hM_eq.symm)
    rw [lt_div_iff₀ hdr₀]; linarith
  have hσ₀_gt_L₀ : -L₀ < σ₀ := by
    have hconst : ENNReal.ofReal (dr₀ * (-σ₀)) =
        ∫⁻ _ in Ioo σ₀ 0, ENNReal.ofReal dr₀ ∂volume := by
      rw [setLIntegral_const, Real.volume_Ioo, zero_sub, ENNReal.ofReal_mul hdr₀.le]
    have hlow : ENNReal.ofReal (dr₀ * (-σ₀)) ≤ actionFun ϕ V c q := by
      refine hconst.trans_le ?_
      refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal ?_).trans
        (actionOn_le_actionFun _ _)
      linarith [hϕ.isNFunction.nonneg ‖deriv q t‖, hpot_mid t ⟨ht.1, ht.2.trans hτ₀_pos⟩]
    have hleM : dr₀ * (-σ₀) ≤ M := by
      rw [← ENNReal.ofReal_le_ofReal_iff hM_nn]
      exact hlow.trans (hact.trans_eq hM_eq.symm)
    rw [neg_lt, lt_div_iff₀ hdr₀, mul_comm (-σ₀) dr₀]
    linarith [div_pos (by linarith : (0 : ℝ) < 1) hdr₀]
  exact ⟨fun t ht ↦ hright_lt t (hτ₀_lt_L₀.trans ht).le,
    fun t ht ↦ hleft_lt t (ht.trans hσ₀_gt_L₀).le⟩

/-- Direct-method existence of a normalized minimizer `q₀ ∈ Γ_c`. -/
theorem exists_minimizer_admissibleSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : Continuous V) {c R : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    (hJ : HasBoundedMinimization (actionFun ϕ V c) (admissibleSet ϕ V c VcMinus VcPlus) R) :
    ∃ q₀ ∈ admissibleSet ϕ V c VcMinus VcPlus,
      actionFun ϕ V c q₀ = minAction ϕ V c VcMinus VcPlus ∧
      setDist VcMinus VcPlus / 8 ≤ Metric.infDist (q₀ 0) (sublevel V c) ∧
      ∀ t : ℝ, ‖q₀ t‖ ≤ R := by
  let ρ₀ := setDist VcMinus VcPlus
  have hρ₀ : 0 < ρ₀ := hsep.setDist_pos
  obtain ⟨ν₀, hν₀, L₀, hL₀, hconc⟩ := exists_concentration_constants hϕ hV R hsep
  let mc := minAction ϕ V c VcMinus VcPlus
  have hmc_lt : mc < ⊤ := minAction_lt_top hϕ hV hsep
  have hseq_exists : ∀ n : ℕ, ∃ p ∈ admissibleSet ϕ V c VcMinus VcPlus,
      (∀ t, ‖p t‖ ≤ R) ∧ actionFun ϕ V c p < mc + ENNReal.ofReal (min ν₀ ((n + 1 : ℝ)⁻¹)) :=
    fun n ↦ hJ.exists_lt_of_lt (ENNReal.lt_add_right hmc_lt.ne
      (ENNReal.ofReal_pos.2 (lt_min hν₀ (by positivity))).ne')
  choose p hp_mem hp_bdd hp_act using hseq_exists
  have hshift_exists : ∀ n : ℕ, ∃ τ : ℝ, Metric.infDist (p n τ) VcMinus = ρ₀ / 8 := fun n ↦ by
    have hfreq := mem_admissibleSet_iff_frequently.1 (hp_mem n)
    obtain ⟨s, hs⟩ := (hfreq.2.1 (ρ₀ / 8) (by positivity)).exists
    obtain ⟨t, hts, ht⟩ := frequently_atTop.1 (hfreq.2.2 (ρ₀ / 4) (by positivity)) (s + 1)
    have htm : ρ₀ / 2 ≤ Metric.infDist (p n t) VcMinus := by
      have htri := setDist_le_infDist_add_infDist hsep.nonempty_left hsep.nonempty_right (p n t)
      linarith
    have hg_cont : Continuous (fun u ↦ Metric.infDist (p n u) VcMinus) :=
      (Metric.continuous_infDist_pt VcMinus).comp (hp_mem n).1.1.continuous
    obtain ⟨τ, _, _, _, _, hτ_eq, _⟩ := exists_crossing_up_Icc (by linarith : s ≤ t)
      hg_cont.continuousOn hs.le htm (by linarith : ρ₀ / 8 < ρ₀ / 2)
    exact ⟨τ, hτ_eq⟩
  choose τ hτ_eq using hshift_exists
  let q : ℕ → ℝ → E := fun n u ↦ p n (u + τ n)
  have hq_mem : ∀ n, q n ∈ admissibleSet ϕ V c VcMinus VcPlus := fun n ↦
    admissibleSet_translate hϕ (hp_mem n) (τ n)
  have hq_bdd : ∀ n u, ‖q n u‖ ≤ R := fun n u ↦ hp_bdd n (u + τ n)
  have hq_act_le : ∀ n, actionFun ϕ V c (q n) ≤ mc + ENNReal.ofReal ν₀ := fun n ↦ by
    rw [actionFun_translate]
    exact (hp_act n).le.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have hq_act_tend : Tendsto (fun n ↦ actionFun ϕ V c (q n)) atTop (𝓝 mc) := by
    have h1 : Tendsto (fun n : ℕ ↦ mc + ENNReal.ofReal ((n + 1 : ℝ)⁻¹)) atTop (𝓝 mc) := by
      have ht0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
        simpa only [inv_eq_one_div, ENNReal.ofReal_zero] using
          ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using tendsto_const_nhds.add ht0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun n ↦ iInf₂_le (q n) (hq_mem n)) (fun n ↦ ?_)
    rw [actionFun_translate]
    exact (hp_act n).le.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  have hq_zero : ∀ n, ρ₀ / 8 ≤ Metric.infDist (q n 0) (sublevel V c) := fun n ↦ by
    have hm : Metric.infDist (q n 0) VcMinus = ρ₀ / 8 := by simpa [q] using hτ_eq n
    have hp : ρ₀ / 8 ≤ Metric.infDist (q n 0) VcPlus := by
      have htri := setDist_le_infDist_add_infDist hsep.nonempty_left hsep.nonempty_right (q n 0)
      linarith
    rw [hsep.infDist_sublevel_eq_min]; exact le_min hm.ge hp
  have hq_tail : ∀ n, (∀ t > L₀, Metric.infDist (q n t) VcPlus < ρ₀ / 8) ∧
      (∀ t < -L₀, Metric.infDist (q n t) VcMinus < ρ₀ / 8) :=
    fun n ↦ hconc (q n) (hq_mem n) (hq_zero n) (hq_bdd n) (hq_act_le n)
  have hC_lt : mc + ENNReal.ofReal ν₀ < ⊤ := ENNReal.add_lt_top.2 ⟨hmc_lt, ENNReal.ofReal_lt_top⟩
  let C : ℝ := (mc + ENNReal.ofReal ν₀).toReal
  have hC_eq : ENNReal.ofReal C = mc + ENNReal.ofReal ν₀ := ENNReal.ofReal_toReal hC_lt.ne
  have : Fact (IsNFunction (nFunctionOfDensity ϕ)) := ⟨hϕ.isNFunction⟩
  have hq_mod : ∀ k : ℕ, ∃ Ck : ℝ, ∀ n,
      ∫⁻ t in Ioo (-(k + 1 : ℝ)) (k + 1),
        toYoungFunction (nFunctionOfDensity ϕ) ‖deriv (q n) t‖₊ ∂volume ≤
          ENNReal.ofReal Ck := fun _ ↦ ⟨C, fun n ↦ by
    calc ∫⁻ t in Ioo _ _, toYoungFunction (nFunctionOfDensity ϕ) ‖deriv (q n) t‖₊ ∂volume
        ≤ ∫⁻ t, toYoungFunction (nFunctionOfDensity ϕ) ‖deriv (q n) t‖₊ ∂volume :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ ≤ actionFun ϕ V c (q n) := by
          rw [actionFun_eq_add_lintegral hϕ.isNFunction (hq_mem n).1.1 (hq_mem n).1.2]
          exact le_self_add
      _ ≤ ENNReal.ofReal C := (hq_act_le n).trans_eq hC_eq.symm⟩
  obtain ⟨φ, q₀, q₀', hφ_mono, hq₀_cont, hq₀_loc, hq_unif, _, hlsc⟩ :=
    exists_subseq_tendstoLocallyUniformly_weakStar_of_memW1PhiLoc
      (fun n ↦ (hq_mem n).1.1.continuous) (fun n ↦ (hq_mem n).1.1.memW1PhiLoc)
      (fun _ ↦ ⟨R, fun n t _ ↦ hq_bdd n t⟩) hq_mod
  have hq₀_curve : IsW1PhiCurve ϕ q₀ := IsW1PhiCurve.of_memW1PhiLoc hq₀_cont hq₀_loc
  have hderiv_ae : deriv q₀ =ᵐ[volume] q₀' :=
    (hq₀_loc.ae_hasDerivAt hq₀_cont).mono fun _ ht ↦ ht.deriv
  have hlsc_deriv : ∀ s : Set ℝ, MeasurableSet s →
      ∫⁻ t in s, toYoungFunction (nFunctionOfDensity ϕ) ‖deriv q₀ t‖₊ ∂volume ≤
        liminf (fun n ↦ ∫⁻ t in s,
          toYoungFunction (nFunctionOfDensity ϕ) ‖deriv (q (φ n)) t‖₊ ∂volume) atTop :=
    fun s hs ↦ by
      have heq : ∫⁻ t in s, toYoungFunction (nFunctionOfDensity ϕ) ‖deriv q₀ t‖₊ ∂volume =
          ∫⁻ t in s, toYoungFunction (nFunctionOfDensity ϕ) ‖q₀' t‖₊ ∂volume :=
        lintegral_congr_ae ((ae_restrict_of_ae hderiv_ae).mono fun t ht ↦ by
          dsimp only; rw [ht])
      exact heq.trans_le (hlsc s hs)
  have hpt : ∀ t : ℝ, Tendsto (fun n ↦ q (φ n) t) atTop (𝓝 (q₀ t)) := fun t ↦
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_singleton).1
      hq_unif.tendstoLocallyUniformlyOn).tendsto_at (mem_singleton t)
  have hq₀_pot : ∀ t, c ≤ V (q₀ t) := fun t ↦
    ge_of_tendsto (hV.continuousAt.tendsto.comp (hpt t))
      (Eventually.of_forall fun n ↦ (hq_mem (φ n)).1.2 t)
  have hq₀_bdd : ∀ t, ‖q₀ t‖ ≤ R := fun t ↦
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hpt t))
      (Eventually.of_forall fun n ↦ hq_bdd (φ n) t)
  have hq₀_zero : ρ₀ / 8 ≤ Metric.infDist (q₀ 0) (sublevel V c) :=
    ge_of_tendsto ((Metric.continuous_infDist_pt (sublevel V c)).continuousAt.tendsto.comp (hpt 0))
      (Eventually.of_forall fun n ↦ hq_zero (φ n))
  have hq₀_act_le : actionFun ϕ V c q₀ ≤ mc := by
    have hact_lsc := actionOn_le_liminf_of_tendstoLocallyUniformly_weakStar hϕ.isNFunction hV
      (I := univ) (fun n ↦ (hq_mem (φ n)).1) hq₀_curve hq_unif hlsc_deriv
    simp only [actionOn_univ] at hact_lsc
    exact hact_lsc.trans_eq (hq_act_tend.comp hφ_mono.tendsto_atTop).liminf_eq
  have hq₀_fin : actionFun ϕ V c q₀ < ⊤ := hq₀_act_le.trans_lt hmc_lt
  have hq₀_top : ∀ ε > 0, ∃ᶠ t in atTop, Metric.infDist (q₀ t) VcPlus < ε := fun ε hε ↦ by
    rw [frequently_atTop]; intro B
    have hIoi_fin : actionOn ϕ V c (Ioi (L₀ + 1)) q₀ < ⊤ :=
      (actionOn_le_actionFun _ _).trans_lt hq₀_fin
    have hseq : ∀ k : ℕ, ∃ t ≥ max (L₀ + 1) (max B k), V (q₀ t) - c < (k + 1 : ℝ)⁻¹ := fun k ↦
      exists_lt_of_actionOn_Ioi_lt_top hϕ.isNFunction.nonneg hIoi_fin (k + 1 : ℝ)⁻¹
        (by positivity) (max (L₀ + 1) (max B k))
    choose ts hts_ge hts_pot using hseq
    have hcompact : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
    obtain ⟨w, _, ψ, hψ_mono, hψ_tend⟩ := hcompact.tendsto_subseq (x := fun k ↦ q₀ (ts k))
      fun k ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hq₀_bdd (ts k)
    have hVw : V w = c := by
      have hsub_tend : Tendsto (fun k ↦ V (q₀ (ts (ψ k))) - c) atTop (𝓝 0) :=
        squeeze_zero (fun k ↦ sub_nonneg.2 (hq₀_pot _)) (fun k ↦ (hts_pot (ψ k)).le)
          (by simpa only [inv_eq_one_div, Function.comp_def] using
            tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
      have hc_eq : V w - c = 0 :=
        tendsto_nhds_unique ((hV.continuousAt.tendsto.comp hψ_tend).sub_const c) hsub_tend
      linarith
    have hw_tail : Metric.infDist w VcPlus ≤ ρ₀ / 8 := by
      refine le_of_tendsto ((Metric.continuous_infDist_pt VcPlus).continuousAt.tendsto.comp
        hψ_tend) (Eventually.of_forall fun k ↦ ?_)
      have hgeL : L₀ < ts (ψ k) :=
        lt_of_lt_of_le (lt_add_one L₀) ((le_max_left _ _).trans (hts_ge (ψ k)))
      exact le_of_tendsto ((Metric.continuous_infDist_pt VcPlus).continuousAt.tendsto.comp
        (hpt (ts (ψ k)))) (Eventually.of_forall fun n ↦ ((hq_tail (φ n)).1 _ hgeL).le)
    have hw_not_minus : w ∉ VcMinus := fun hm ↦ by
      have h1 := (Metric.le_infDist hsep.nonempty_right).2 fun z hz ↦ setDist_le_dist hm hz
      linarith
    have hw_plus : w ∈ VcPlus := by
      have hsub : w ∈ sublevel V c := hVw.le
      rw [← hsep.union_eq] at hsub
      exact hsub.elim (fun hm ↦ (hw_not_minus hm).elim) id
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hψ_tend ε hε).exists
    refine ⟨ts (ψ k), (le_max_left B ↑(ψ k)).trans
      ((le_max_right (L₀ + 1) _).trans (hts_ge (ψ k))), ?_⟩
    exact (Metric.infDist_le_dist_of_mem hw_plus).trans_lt hk
  have hq₀_bot : ∀ ε > 0, ∃ᶠ t in atBot, Metric.infDist (q₀ t) VcMinus < ε := fun ε hε ↦ by
    rw [frequently_atBot]; intro B
    have hIio_fin : actionOn ϕ V c (Iio (-(L₀ + 1))) q₀ < ⊤ :=
      (actionOn_le_actionFun _ _).trans_lt hq₀_fin
    have hseq : ∀ k : ℕ, ∃ t ≤ min (-(L₀ + 1)) (min B (-k)),
        V (q₀ t) - c < (k + 1 : ℝ)⁻¹ := fun k ↦
      exists_lt_of_actionOn_Iio_lt_top hϕ.isNFunction.nonneg hIio_fin (k + 1 : ℝ)⁻¹
        (by positivity) (min (-(L₀ + 1)) (min B (-k)))
    choose ts hts_le hts_pot using hseq
    have hcompact : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
    obtain ⟨w, _, ψ, hψ_mono, hψ_tend⟩ := hcompact.tendsto_subseq (x := fun k ↦ q₀ (ts k))
      fun k ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hq₀_bdd (ts k)
    have hVw : V w = c := by
      have hsub_tend : Tendsto (fun k ↦ V (q₀ (ts (ψ k))) - c) atTop (𝓝 0) :=
        squeeze_zero (fun k ↦ sub_nonneg.2 (hq₀_pot _)) (fun k ↦ (hts_pot (ψ k)).le)
          (by simpa only [inv_eq_one_div, Function.comp_def] using
            tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
      have hc_eq : V w - c = 0 :=
        tendsto_nhds_unique ((hV.continuousAt.tendsto.comp hψ_tend).sub_const c) hsub_tend
      linarith
    have hw_tail : Metric.infDist w VcMinus ≤ ρ₀ / 8 := by
      refine le_of_tendsto ((Metric.continuous_infDist_pt VcMinus).continuousAt.tendsto.comp
        hψ_tend) (Eventually.of_forall fun k ↦ ?_)
      have hltL : ts (ψ k) < -L₀ :=
        lt_of_le_of_lt ((hts_le (ψ k)).trans (min_le_left _ _)) (by linarith)
      exact le_of_tendsto ((Metric.continuous_infDist_pt VcMinus).continuousAt.tendsto.comp
        (hpt (ts (ψ k)))) (Eventually.of_forall fun n ↦ ((hq_tail (φ n)).2 _ hltL).le)
    have hw_not_plus : w ∉ VcPlus := fun hp ↦ by
      have h1 := (Metric.le_infDist hsep.nonempty_left).2 fun z hz ↦ by
        rw [dist_comm]; exact setDist_le_dist hz hp
      linarith
    have hw_minus : w ∈ VcMinus := by
      have hsub : w ∈ sublevel V c := hVw.le
      rw [← hsep.union_eq] at hsub
      exact hsub.elim id (fun hp ↦ (hw_not_plus hp).elim)
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hψ_tend ε hε).exists
    refine ⟨ts (ψ k), (hts_le (ψ k)).trans ((min_le_right _ _).trans (min_le_left B _)), ?_⟩
    exact (Metric.infDist_le_dist_of_mem hw_minus).trans_lt hk
  have hq₀_mem : q₀ ∈ admissibleSet ϕ V c VcMinus VcPlus :=
    mem_admissibleSet_iff_frequently.2 ⟨⟨hq₀_curve, hq₀_pot⟩, hq₀_bot, hq₀_top⟩
  exact ⟨q₀, hq₀_mem, le_antisymm hq₀_act_le (iInf₂_le q₀ hq₀_mem), hq₀_zero, hq₀_bdd⟩

end Minimization

/-! ### Section 3.1e: Positive and negative witnesses -/

section Witnesses

/-- Positive witness: double-well `V(x) = ‖x - e₀‖² ‖x + e₀‖²` has `0 < m_0 < ∞`. -/
theorem minAction_doubleWell_witness (d : ℕ) [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2
    0 < minAction (fun s ↦ 1 + s ^ 2) V 0 {-e₀} {e₀} ∧
      minAction (fun s ↦ 1 + s ^ 2) V 0 {-e₀} {e₀} < ⊤ := by
  intro e₀ V
  have hsep : IsSublevelSeparated V 0 {-e₀} {e₀} := isSublevelSeparated_doubleWell
  have hV : Continuous V :=
    ((continuous_id.sub continuous_const).norm.pow 2).mul
      ((continuous_id.add continuous_const).norm.pow 2)
  have hfin : minAction (fun s ↦ 1 + s ^ 2) V 0 {-e₀} {e₀} < ⊤ :=
    minAction_lt_top isQuasilinearProfile_one_add_sq hV hsep
  refine ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.2 (mul_pos
    (actionCoercivityCoeff_pos (ℓ := 2) (m := 4) (d := 1 / 4) (by norm_num))
    (actionCoercivityFunc_pos isQuasilinearProfile_one_add_sq (s := 1 / 2) (by norm_num)))) ?_,
    hfin⟩
  rw [minAction_def]
  refine le_iInf₂ fun q hq ↦ ?_
  have hn : ‖e₀‖ = 1 := by simp [e₀]
  have hfreq := mem_admissibleSet_iff_frequently.1 hq
  obtain ⟨s₀, hs₀⟩ := (hfreq.2.1 (1 / 2) (by norm_num)).exists
  obtain ⟨t₀, _, ht₀⟩ := frequently_atTop.1 (hfreq.2.2 (1 / 2) (by norm_num)) (s₀ + 1)
  have htm : (1 : ℝ) ≤ Metric.infDist (q t₀) {-e₀} := by
    rw [Metric.infDist_singleton]
    have h2 : dist (-e₀) e₀ = 2 := by
      rw [dist_eq_norm, show -e₀ - e₀ = (-2 : ℝ) • e₀ by module, norm_smul, hn]; norm_num
    rw [Metric.infDist_singleton] at ht₀
    linarith [dist_triangle (-e₀) (q t₀) e₀, dist_comm (-e₀) (q t₀)]
  have hg_cont : Continuous (fun t ↦ Metric.infDist (q t) {-e₀}) :=
    (Metric.continuous_infDist_pt {-e₀}).comp hq.1.1.continuous
  obtain ⟨σ, τ, _, hστ, _, hσ_eq, hτ_eq, hmid⟩ := exists_crossing_up_Icc (by linarith : s₀ ≤ t₀)
    hg_cont.continuousOn (by linarith) htm (by norm_num : (1 / 2 : ℝ) < 1)
  have hpot : ∀ t ∈ Ioo σ τ, (1 / 4 : ℝ) ≤ V (q t) - 0 := fun t ht ↦ by
    have hm := hmid t ht
    rw [Metric.infDist_singleton, dist_eq_norm] at hm
    have hnorm1 : 1 / 2 ≤ ‖q t + e₀‖ := by
      rw [show q t + e₀ = q t - (-e₀) by abel]; exact hm.1.le
    have hnorm2 : 1 ≤ ‖q t - e₀‖ := by
      have htri : ‖(2 : ℝ) • e₀‖ ≤ ‖q t + e₀‖ + ‖q t - e₀‖ := by
        rw [show (2 : ℝ) • e₀ = (q t + e₀) - (q t - e₀) by module]
        exact norm_sub_le _ _
      rw [norm_smul, hn, Real.norm_of_nonneg zero_le_two] at htri
      have hnorm1_lt : ‖q t + e₀‖ < 1 := by simpa [sub_neg_eq_add] using hm.2
      linarith
    have hsq1 : (1 / 4 : ℝ) ≤ ‖q t + e₀‖ ^ 2 := by nlinarith
    have hsq2 : (1 : ℝ) ≤ ‖q t - e₀‖ ^ 2 := by nlinarith
    dsimp [V]; nlinarith
  have hdisp : (1 / 2 : ℝ) ≤ ‖q τ - q σ‖ := by
    have h1 := abs_infDist_sub_le_dist {-e₀} (q τ) (q σ)
    rw [hτ_eq, hσ_eq, dist_eq_norm, abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)] at h1
    linarith
  have hcoerc := (actionOn_Ioo_ge_of_sub_potential_ge isQuasilinearProfile_one_add_sq hq.1.1 hστ
    (by norm_num : (0 : ℝ) < 1 / 4) hpot).2
  have hmono : ENNReal.ofReal (actionCoercivityCoeff 2 4 (1 / 4) *
      actionCoercivityFunc (fun s ↦ 1 + s ^ 2) 2 4 (1 / 2)) ≤
      ENNReal.ofReal (actionCoercivityCoeff 2 4 (1 / 4) *
        actionCoercivityFunc (fun s ↦ 1 + s ^ 2) 2 4 ‖q τ - q σ‖) :=
    ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
      ((actionCoercivityFunc_monoOn isQuasilinearProfile_one_add_sq)
        (by norm_num) (norm_nonneg _) hdisp)
      (actionCoercivityCoeff_pos (by norm_num)).le
  exact (hmono.trans hcoerc).trans (actionOn_le_actionFun _ _)

/-- Negative witness: without well separation `(V_c)`, `m_0` degenerates to `0`. -/
theorem minAction_unseparated_eq_zero_witness (d : ℕ) :
    minAction (fun s ↦ 1 + s ^ 2) (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖x‖ ^ 2)
      0 {0} {0} = 0 := by
  refine le_antisymm ?_ zero_le
  have h0_mem : (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin (d + 1)))) ∈
      admissibleSet (fun s ↦ 1 + s ^ 2) (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖x‖ ^ 2)
        0 {0} {0} :=
    admissibleSet_tendsto
      ⟨IsW1PhiCurve.const isQuasilinearProfile_one_add_sq 0, fun _ ↦ sq_nonneg _⟩
      (by simp) (by simp)
  refine (iInf₂_le _ h0_mem).trans_eq ?_
  rw [actionFun_def, actionOn_def, Measure.restrict_univ]
  have hconst : ∀ t : ℝ, ENNReal.ofReal (nFunctionOfDensity (fun s ↦ 1 + s ^ 2)
      ‖deriv (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin (d + 1)))) t‖ + (‖(0 : EuclideanSpace ℝ
        (Fin (d + 1)))‖ ^ 2 - 0)) = 0 := fun t ↦ by
    have hdz : deriv (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin (d + 1)))) t = 0 :=
      (hasDerivAt_const t _).deriv
    rw [hdz, norm_zero, nFunctionOfDensity_zero]; simp
  simp_rw [hconst]; simp

end Witnesses

end Papers.arxiv_2606_22031
