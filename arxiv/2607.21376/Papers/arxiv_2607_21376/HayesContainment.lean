module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xianqiang Li and Zhuowei Liu, "Equivalence of Sofic p-Metric Mean Dimensions and a Tame-Metric
Variational Formula", arXiv:2607.21376 (2026-07-23), https://arxiv.org/abs/2607.21376.
Original paper copyright (c) 2026 Xianqiang Li and Zhuowei Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_21376.Defs
public import Papers.arxiv_2607_21376.ScaleChange
public import Mathlib.Topology.Metrizable.Uniformity

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.Lattice

/-!
# Hayes Microstate Containment, Empty-Model Dichotomy, and Metric Monotonicity

Establishes Hayes's microstate-space containment lemma for dynamically generating continuous
pseudometrics, the metric independence and $\{-\infty\} \cup [0, +\infty]$ dichotomy of the
empty-model alternative, monotonicity of fixed-metric sofic $p$-metric mean dimensions under
decreasing the phase-space pseudometric, and reduction of `soficMetricMeanDim` to compatible
metrics.

## Main declarations

- `Papers.arxiv_2607_21376.hayes_microstate_containment`
- `Papers.arxiv_2607_21376.HasEmptySoficModels`,
  `Papers.arxiv_2607_21376.hasEmptySoficModels_iff_of_isDynamicallyGenerating`
- `Papers.arxiv_2607_21376.soficScaleEntropy_eq_bot_of_hasEmptySoficModels`,
  `Papers.arxiv_2607_21376.zero_le_soficScaleEntropy_of_not_hasEmptySoficModels`,
  `Papers.arxiv_2607_21376.soficScaleEntropy_bot_or_nonneg`
- `Papers.arxiv_2607_21376.soficScaleEntropy_two_mul_le_of_dist_le`,
  `Papers.arxiv_2607_21376.lowerSoficMetricMeanDim_le_of_dist_le`,
  `Papers.arxiv_2607_21376.upperSoficMetricMeanDim_le_of_dist_le`
- `Papers.arxiv_2607_21376.soficMetricMeanDim_eq_iInf_compatible_metric`

## Source correspondence

Corresponds to `main.tex` (Section 2, Remark 2.6, Lemma 2.7,
Lemma 2.8, Remark 2.9; Section 3, Proposition 3.1).

## Formalization Notes

None.
-/

public section

open Filter Set Topology PaperLib
open scoped ENNReal Pointwise

namespace Papers.arxiv_2607_21376

/-! ### Compact Orbit-Separation Uniform Continuity and Hayes Containment -/

section HayesContainment

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) Filter.atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha, add_zero] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_finset_pos_of_isDynamicallyGenerating
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X]
    {ρ ρ' : PseudoMetricSpace X}
    (hρ : IsDynamicallyGenerating Γ ρ) (hρ' : IsDynamicallyGenerating Γ ρ')
    {η : ℝ} (hη : 0 < η) :
    ∃ (K : Finset Γ) (η₁ : ℝ), K.Nonempty ∧ 0 < η₁ ∧
      ∀ x y : X, (∀ g ∈ K, @dist X ρ'.toDist (g • x) (g • y) < η₁) →
        @dist X ρ.toDist x y < η := by
  classical
  have hcont_ρ : Continuous (fun p : X × X ↦ @dist X ρ.toDist p.1 p.2) :=
    TopologicalSpace.isContinuousPseudometric_iff.mp hρ.isContinuousPseudometric
  have hcont_ρ' : Continuous (fun p : X × X ↦ @dist X ρ'.toDist p.1 p.2) :=
    TopologicalSpace.isContinuousPseudometric_iff.mp hρ'.isContinuousPseudometric
  let C : Set (X × X) := {p : X × X | η ≤ @dist X ρ.toDist p.1 p.2}
  have hC_compact : IsCompact C := (isClosed_le continuous_const hcont_ρ).isCompact
  let U : Γ → Set (X × X) := fun g ↦ {p : X × X | 0 < @dist X ρ'.toDist (g • p.1) (g • p.2)}
  have hcont_g : ∀ g : Γ, Continuous (fun p : X × X ↦ @dist X ρ'.toDist (g • p.1) (g • p.2)) :=
    fun g ↦ hcont_ρ'.comp (((continuous_const_smul g).comp continuous_fst).prodMk
      ((continuous_const_smul g).comp continuous_snd))
  have hcover : C ⊆ ⋃ g : Γ, U g := by
    intro p hp
    have hp_ne : p.1 ≠ p.2 := fun heq ↦ by
      have h0 : @dist X ρ.toDist p.1 p.2 = 0 := heq ▸ @dist_self X ρ p.2
      linarith [show η ≤ @dist X ρ.toDist p.1 p.2 from hp]
    obtain ⟨g, hg⟩ := hρ'.exists_dist_smul_pos hp_ne; exact Set.mem_iUnion.mpr ⟨g, hg⟩
  obtain ⟨K₀, hK₀⟩ := hC_compact.elim_finite_subcover U
    (fun g ↦ isOpen_lt continuous_const (hcont_g g)) hcover
  let K : Finset Γ := insert 1 K₀
  have hK : K.Nonempty := Finset.insert_nonempty 1 K₀
  have hcover_K : C ⊆ ⋃ g ∈ K, U g := fun p hp ↦ by
    rcases Set.mem_iUnion₂.mp (hK₀ hp) with ⟨g, hgK₀, hpg⟩
    exact Set.mem_iUnion₂.mpr ⟨g, Finset.mem_insert_of_mem hgK₀, hpg⟩
  rcases C.eq_empty_or_nonempty with hC_empty | hC_ne
  · refine ⟨K, 1, hK, zero_lt_one, fun x y _ ↦ ?_⟩
    by_contra hle; push Not at hle
    have hmem : (x, y) ∈ C := hle; rw [hC_empty] at hmem; exact Set.notMem_empty (x, y) hmem
  · let f : X × X → ℝ := fun p ↦ K.sup' hK (fun g ↦ @dist X ρ'.toDist (g • p.1) (g • p.2))
    obtain ⟨p₀, hp₀C, hp₀_min⟩ := hC_compact.exists_isMinOn hC_ne
      (Continuous.finset_sup'_apply hK (fun g _ ↦ hcont_g g)).continuousOn
    have hη₁_pos : 0 < f p₀ := by
      rcases Set.mem_iUnion₂.mp (hcover_K hp₀C) with ⟨g₀, hg₀K, hpg₀⟩
      exact lt_of_lt_of_le hpg₀
        (Finset.le_sup' (fun g ↦ @dist X ρ'.toDist (g • p₀.1) (g • p₀.2)) hg₀K)
    refine ⟨K, f p₀, hK, hη₁_pos, fun x y hxy ↦ ?_⟩
    by_contra hle; push Not at hle
    have hlt : f (x, y) < f p₀ := (Finset.sup'_lt_iff hK).mpr hxy
    exact not_lt_of_ge (hp₀_min (hle : (x, y) ∈ C)) hlt

private lemma exists_upper_dist_bound_of_compact
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ρ : PseudoMetricSpace X} (hρ : TopologicalSpace.IsContinuousPseudometric ρ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x y : X, @dist X ρ.toDist x y ≤ M := by
  rcases isEmpty_or_nonempty X with hEmpty | _
  · exact ⟨1, le_rfl, fun x _ ↦ IsEmpty.elim hEmpty x⟩
  · obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (TopologicalSpace.isContinuousPseudometric_iff.mp hρ).continuousOn
    exact ⟨max 1 (@dist X ρ.toDist p₀.1 p₀.2), le_max_left _ _,
      fun x y ↦ (hp₀ (Set.mem_univ (x, y))).trans (le_max_right _ _)⟩

private lemma card_filter_ge_div_le_of_sum_sq_lt
    {d : ℕ} (hd : 0 < d) {f : Fin d → ℝ} {η δ' : ℝ}
    (hη : 0 < η) (hsum : ∑ v : Fin d, f v ^ 2 < (d : ℝ) * δ' ^ 2) :
    ((Finset.univ.filter fun v : Fin d ↦ η ≤ f v).card : ℝ) / (d : ℝ) ≤ δ' ^ 2 / η ^ 2 := by
  classical
  let E : Finset (Fin d) := Finset.univ.filter fun v : Fin d ↦ η ≤ f v
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hE_sum : (E.card : ℝ) * η ^ 2 ≤ ∑ v : Fin d, f v ^ 2 := by
    calc
      (E.card : ℝ) * η ^ 2 = ∑ _v ∈ E, η ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ E, f v ^ 2 := Finset.sum_le_sum fun v hv ↦ by
        have hfv : η ≤ f v := (Finset.mem_filter.mp hv).2; nlinarith [hη.le]
      _ ≤ ∑ v : Fin d, f v ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun _ _ _ ↦ sq_nonneg _)
  have hmul : (E.card : ℝ) * η ^ 2 ≤ (d : ℝ) * δ' ^ 2 := hE_sum.trans hsum.le
  rw [div_le_div_iff₀ hd_pos (sq_pos_of_pos hη)]; nlinarith

/-- Hayes's microstate containment lemma: for dynamically generating continuous pseudometrics
$\rho, \rho'$ on a compact space $X$, any finite window $F \subseteq \Gamma$, and any $\delta > 0$,
there exist a nonempty finite window $F' \subseteq \Gamma$ and $\delta' > 0$ such that
$\mathrm{Map}(\rho', F', \delta', \sigma_i) \subseteq \mathrm{Map}(\rho, F, \delta, \sigma_i)$
for all sufficiently large $i$. -/
theorem hayes_microstate_containment
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X]
    (S : Group.SoficApproxSeq Γ) {ρ ρ' : PseudoMetricSpace X}
    (hρ : IsDynamicallyGenerating Γ ρ) (hρ' : IsDynamicallyGenerating Γ ρ')
    (F : Finset Γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F' : Finset Γ) (δ' : ℝ), F'.Nonempty ∧ 0 < δ' ∧
      ∀ᶠ i in Filter.atTop,
        soficMicrostateSet ρ' F' δ' (S.map i) ⊆ soficMicrostateSet ρ F δ (S.map i) := by
  classical
  obtain ⟨M, hM1, hM⟩ := exists_upper_dist_bound_of_compact hρ.isContinuousPseudometric
  obtain ⟨K, η₁, hK, hη₁, huc⟩ := exists_finset_pos_of_isDynamicallyGenerating hρ hρ' (half_pos hδ)
  let F' : Finset Γ := K ∪ K * F
  have hF' : F'.Nonempty := hK.mono Finset.subset_union_left
  have hK_card_pos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr hK.card_pos
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let C₀ : ℝ := (δ ^ 2 / 4) * η₁ ^ 2 / (8 * (K.card : ℝ) * M ^ 2)
  have hC₀ : 0 < C₀ := by positivity
  let δ' : ℝ := min 1 (C₀ / 2)
  have hδ' : 0 < δ' := lt_min zero_lt_one (half_pos hC₀)
  have hδ'_bound : (K.card : ℝ) * (8 * δ' ^ 2 / η₁ ^ 2) * M ^ 2 < δ ^ 2 / 4 := by
    have hδ'_le_one : δ' ≤ 1 := min_le_left _ _
    have hδ'_lt_C₀ : δ' < C₀ := (min_le_right _ _).trans_lt (half_lt_self hC₀)
    have hsq : δ' ^ 2 < C₀ := by nlinarith [hδ'.le]
    have hmul := mul_lt_mul_of_pos_left hsq (by positivity : 0 < 8 * (K.card : ℝ) * M ^ 2 / η₁ ^ 2)
    have hC₀_eq : (8 * (K.card : ℝ) * M ^ 2 / η₁ ^ 2) * C₀ = δ ^ 2 / 4 := by
      dsimp [C₀]; field_simp [hη₁.ne', hK_card_pos.ne', hM_pos.ne']
    have hrew : (8 * (K.card : ℝ) * M ^ 2 / η₁ ^ 2) * δ' ^ 2 =
        (K.card : ℝ) * (8 * δ' ^ 2 / η₁ ^ 2) * M ^ 2 := by ring
    linarith
  have hbad_tendsto : Tendsto (fun i : ℕ ↦ ∑ s ∈ F, ∑ g ∈ K,
      (((Finset.univ.filter fun v : Fin (S.deg i) ↦
        S.map i g (S.map i s v) ≠ S.map i (g * s) v).card : ℝ) / (S.deg i : ℝ)) * M ^ 2)
      Filter.atTop (nhds 0) := by
    refine tendsto_finset_sum_zero F fun s _ ↦ tendsto_finset_sum_zero K fun g _ ↦ ?_
    have hsub : Tendsto (fun i : ℕ ↦ 1 - ((Finset.univ.filter fun v : Fin (S.deg i) ↦
        S.map i g (S.map i s v) = S.map i (g * s) v).card : ℝ) / (S.deg i : ℝ))
        Filter.atTop (nhds 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (S.tendsto_mul g s)
    have hsub' : Tendsto (fun i : ℕ ↦ ((Finset.univ.filter fun v : Fin (S.deg i) ↦
        S.map i g (S.map i s v) ≠ S.map i (g * s) v).card : ℝ) / (S.deg i : ℝ))
        Filter.atTop (nhds 0) := by
      refine hsub.congr' ?_; filter_upwards [S.eventually_deg_pos] with i hi
      have hd_pos : (0 : ℝ) < (S.deg i : ℝ) := Nat.cast_pos.mpr hi
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (S.deg i))))
        (p := fun v : Fin (S.deg i) ↦ S.map i g (S.map i s v) = S.map i (g * s) v)
      simp only [Finset.card_univ, Fintype.card_fin] at hpart
      have hcast : (((Finset.univ.filter fun v : Fin (S.deg i) ↦
            S.map i g (S.map i s v) = S.map i (g * s) v).card : ℝ) +
          ((Finset.univ.filter fun v : Fin (S.deg i) ↦
            S.map i g (S.map i s v) ≠ S.map i (g * s) v).card : ℝ)) = (S.deg i : ℝ) := by
        exact_mod_cast hpart
      field_simp [hd_pos.ne']; linarith
    simpa only [zero_mul] using hsub'.mul_const (M ^ 2)
  refine ⟨F', δ', hF', hδ', ?_⟩
  have hbad_ev := hbad_tendsto.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ ^ 2 / 4))
  filter_upwards [S.eventually_deg_pos, hbad_ev] with i hi_deg hi_bad φ hφ
  rw [mem_soficMicrostateSet_iff] at hφ ⊢; intro s hsF
  let d : ℕ := S.deg i
  let σ : Γ → Equiv.Perm (Fin d) := S.map i
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hi_deg
  have hlp_sq : ∀ γ ∈ F',
      (∑ w : Fin d, @dist X ρ'.toDist (φ (σ γ w)) (γ • φ w) ^ 2) < (d : ℝ) * δ' ^ 2 := by
    intro γ hγ; have hlp := hφ γ hγ
    rw [@Metric.lpAvgDist_of_one_le_ne_top X ρ' d hi_deg 2 (by norm_num) (by norm_num)] at hlp
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_def] at hlp
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hlp zero_lt_two
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel two_ne_zero,
      Real.rpow_one, Real.rpow_two] at hpow
    simpa only [mul_comm] using (div_lt_iff₀ hd_pos).mp hpow
  let B : Γ → Finset (Fin d) := fun g ↦ Finset.univ.filter fun v : Fin d ↦ σ g (σ s v) ≠ σ (g * s) v
  let E_g : Γ → Finset (Fin d) := fun g ↦
    Finset.univ.filter fun v : Fin d ↦ η₁ ≤ @dist X ρ'.toDist (g • φ (σ s v)) ((g * s) • φ v)
  have hEg_bound : ∀ g ∈ K, ((E_g g).card : ℝ) / (d : ℝ) ≤
      ((B g).card : ℝ) / (d : ℝ) + 8 * δ' ^ 2 / η₁ ^ 2 := by
    intro g hgK
    let C₁ : Finset (Fin d) := Finset.univ.filter fun v : Fin d ↦
      η₁ / 2 ≤ @dist X ρ'.toDist (φ (σ g (σ s v))) (g • φ (σ s v))
    let C₂ : Finset (Fin d) := Finset.univ.filter fun v : Fin d ↦
      η₁ / 2 ≤ @dist X ρ'.toDist (φ (σ (g * s) v)) ((g * s) • φ v)
    have hsub_union : E_g g ⊆ B g ∪ (C₁ ∪ C₂) := by
      intro v hv; have hdist_ge : η₁ ≤ _ := (Finset.mem_filter.mp hv).2
      by_cases hvB : v ∈ B g
      · exact Finset.mem_union_left _ hvB
      · refine Finset.mem_union_right _ ?_
        have hperm_eq : σ g (σ s v) = σ (g * s) v := by simpa [B] using hvB
        have htri : @dist X ρ'.toDist (g • φ (σ s v)) ((g * s) • φ v) ≤
            @dist X ρ'.toDist (φ (σ g (σ s v))) (g • φ (σ s v)) +
            @dist X ρ'.toDist (φ (σ (g * s) v)) ((g * s) • φ v) := by
          rw [@dist_comm X ρ' (φ (σ g (σ s v))) (g • φ (σ s v)), hperm_eq]
          exact @dist_triangle X ρ' _ _ _
        by_cases h1 : η₁ / 2 ≤ @dist X ρ'.toDist (φ (σ g (σ s v))) (g • φ (σ s v))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
        · push Not at h1
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by linarith⟩)
    have hC₁_sum : (∑ v : Fin d, @dist X ρ'.toDist (φ (σ g (σ s v))) (g • φ (σ s v)) ^ 2) <
        (d : ℝ) * δ' ^ 2 := by
      rw [Equiv.sum_comp (σ s) (fun w : Fin d ↦ @dist X ρ'.toDist (φ (σ g w)) (g • φ w) ^ 2)]
      exact hlp_sq g (Finset.mem_union_left _ hgK)
    have hrew : δ' ^ 2 / (η₁ / 2) ^ 2 = 4 * δ' ^ 2 / η₁ ^ 2 := by field_simp [hη₁.ne']; norm_num
    have hC₁_le : ((C₁.card : ℝ) / (d : ℝ)) ≤ 4 * δ' ^ 2 / η₁ ^ 2 := by
      have h := card_filter_ge_div_le_of_sum_sq_lt hi_deg (half_pos hη₁) hC₁_sum; rwa [hrew] at h
    have hC₂_le : ((C₂.card : ℝ) / (d : ℝ)) ≤ 4 * δ' ^ 2 / η₁ ^ 2 := by
      have h := card_filter_ge_div_le_of_sum_sq_lt hi_deg (half_pos hη₁)
        (hlp_sq (g * s) (Finset.mem_union_right _ (Finset.mul_mem_mul hgK hsF)))
      rwa [hrew] at h
    have hcard_le : ((E_g g).card : ℝ) ≤ ((B g).card : ℝ) + ((C₁.card : ℝ) + (C₂.card : ℝ)) := by
      exact_mod_cast (Finset.card_le_card hsub_union).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hdiv := div_le_div_of_nonneg_right hcard_le hd_pos.le
    have hsplit_div : (((B g).card : ℝ) + ((C₁.card : ℝ) + (C₂.card : ℝ))) / (d : ℝ) =
        ((B g).card : ℝ) / (d : ℝ) + ((C₁.card : ℝ) / (d : ℝ) + (C₂.card : ℝ) / (d : ℝ)) := by ring
    have h8 : 4 * δ' ^ 2 / η₁ ^ 2 + 4 * δ' ^ 2 / η₁ ^ 2 = 8 * δ' ^ 2 / η₁ ^ 2 := by ring
    linarith
  let E : Finset (Fin d) := K.biUnion E_g
  have hE_frac : ((E.card : ℝ) / (d : ℝ)) * M ^ 2 ≤
      (∑ g ∈ K, (((B g).card : ℝ) / (d : ℝ)) * M ^ 2) +
        (K.card : ℝ) * (8 * δ' ^ 2 / η₁ ^ 2) * M ^ 2 := by
    have hcard_biUnion : (E.card : ℝ) ≤ ∑ g ∈ K, ((E_g g).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h1 : ((E.card : ℝ) / (d : ℝ)) * M ^ 2 ≤
        ∑ g ∈ K, (((E_g g).card : ℝ) / (d : ℝ)) * M ^ 2 := by
      have h : ((E.card : ℝ) / (d : ℝ)) * M ^ 2 ≤
          ((∑ g ∈ K, ((E_g g).card : ℝ)) / (d : ℝ)) * M ^ 2 := by gcongr
      simpa only [div_eq_mul_inv, Finset.sum_mul] using h
    have h2 : ∑ g ∈ K, (((E_g g).card : ℝ) / (d : ℝ)) * M ^ 2 ≤
        ∑ g ∈ K, (((B g).card : ℝ) / (d : ℝ) + 8 * δ' ^ 2 / η₁ ^ 2) * M ^ 2 :=
      Finset.sum_le_sum fun g hgK ↦ mul_le_mul_of_nonneg_right (hEg_bound g hgK) (sq_nonneg M)
    have h3 : ∑ g ∈ K, (((B g).card : ℝ) / (d : ℝ) + 8 * δ' ^ 2 / η₁ ^ 2) * M ^ 2 =
        (∑ g ∈ K, (((B g).card : ℝ) / (d : ℝ)) * M ^ 2) +
          (K.card : ℝ) * (8 * δ' ^ 2 / η₁ ^ 2) * M ^ 2 := by
      simp_rw [add_mul]; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hsum_sq_lt :
      (∑ v : Fin d, @dist X ρ.toDist (φ (σ s v)) (s • φ v) ^ 2) / (d : ℝ) < δ ^ 2 := by
    have hsplit := Finset.sum_add_sum_compl E
      (fun v : Fin d ↦ @dist X ρ.toDist (φ (σ s v)) (s • φ v) ^ 2)
    have hE_sum : (∑ v ∈ E, @dist X ρ.toDist (φ (σ s v)) (s • φ v) ^ 2) ≤ (E.card : ℝ) * M ^ 2 := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul E _ (M ^ 2) fun v _ ↦ by
        have := hM (φ (σ s v)) (s • φ v); have := @dist_nonneg X ρ (φ (σ s v)) (s • φ v); nlinarith
    have hEc_sum :
        (∑ v ∈ Eᶜ, @dist X ρ.toDist (φ (σ s v)) (s • φ v) ^ 2) ≤ (d : ℝ) * (δ ^ 2 / 4) := by
      have hcard_le : (Eᶜ.card : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (by simpa only [Fintype.card_fin] using Finset.card_le_univ Eᶜ : Eᶜ.card ≤ d)
      have h0 : (∑ v ∈ Eᶜ, @dist X ρ.toDist (φ (σ s v)) (s • φ v) ^ 2) ≤
          (Eᶜ.card : ℝ) * (δ ^ 2 / 4) := by
        refine (Finset.sum_le_card_nsmul Eᶜ _ (δ ^ 2 / 4) fun v hv ↦ ?_).trans_eq
          (nsmul_eq_mul _ _)
        have hvE : v ∉ E := Finset.mem_compl.mp hv
        have hlt_half : @dist X ρ.toDist (φ (σ s v)) (s • φ v) < δ / 2 := by
          refine huc (φ (σ s v)) (s • φ v) fun g hgK ↦ ?_
          have hlt_η₁ : @dist X ρ'.toDist (g • φ (σ s v)) ((g * s) • φ v) < η₁ := by
            by_contra hge; push Not at hge
            exact hvE (Finset.mem_biUnion.mpr
              ⟨g, hgK, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hge⟩⟩)
          rwa [mul_smul] at hlt_η₁
        have := @dist_nonneg X ρ (φ (σ s v)) (s • φ v); nlinarith
      exact h0.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
    have hB_single : (∑ g ∈ K, (((B g).card : ℝ) / (d : ℝ)) * M ^ 2) < δ ^ 2 / 4 :=
      (Finset.single_le_sum (f := fun s' ↦ ∑ g ∈ K,
        (((Finset.univ.filter fun v : Fin (S.deg i) ↦
          S.map i g (S.map i s' v) ≠ S.map i (g * s') v).card : ℝ) / (S.deg i : ℝ)) * M ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hsF).trans_lt hi_bad
    have htot_le : (∑ v : Fin d, @dist X ρ.toDist (φ (σ s v)) (s • φ v) ^ 2) / (d : ℝ) ≤
        ((E.card : ℝ) / (d : ℝ)) * M ^ 2 + δ ^ 2 / 4 := by
      rw [← hsplit]; rw [div_le_iff₀ hd_pos]
      have hmul_d : (((E.card : ℝ) / (d : ℝ)) * M ^ 2 + δ ^ 2 / 4) * (d : ℝ) =
          (E.card : ℝ) * M ^ 2 + (d : ℝ) * (δ ^ 2 / 4) := by field_simp [hd_pos.ne']
      linarith
    have hE_lt : ((E.card : ℝ) / (d : ℝ)) * M ^ 2 + δ ^ 2 / 4 < δ ^ 2 := by
      have h1 : ((E.card : ℝ) / (d : ℝ)) * M ^ 2 < δ ^ 2 / 4 + δ ^ 2 / 4 := by
        linarith [hE_frac, hB_single, hδ'_bound]
      have h2 : δ ^ 2 / 4 + δ ^ 2 / 4 + δ ^ 2 / 4 ≤ δ ^ 2 := by ring_nf; nlinarith [sq_nonneg δ]
      linarith
    exact htot_le.trans_lt hE_lt
  rw [@Metric.lpAvgDist_of_one_le_ne_top X ρ d hi_deg 2 (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hpow := Real.rpow_lt_rpow (by positivity) hsum_sq_lt (by norm_num : (0 : ℝ) < 1 / 2)
  rwa [← Real.rpow_two, ← Real.rpow_mul hδ.le, mul_one_div_cancel two_ne_zero,
    Real.rpow_one] at hpow

end HayesContainment

/-! ### Empty-Model Alternative and Global Dichotomy -/

section EmptyModels

/-- Eventual emptiness of sofic microstate spaces $\mathrm{Map}(\rho, F, \delta, \sigma_i)$ for
some nonempty finite $F \subseteq \Gamma$ and $\delta > 0$. -/
@[expose] def HasEmptySoficModels {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) : Prop :=
  ∃ (F : Finset Γ) (δ : ℝ), F.Nonempty ∧ 0 < δ ∧
    ∀ᶠ i in Filter.atTop, soficMicrostateSet ρ F δ (S.map i) = ∅

/-- Definitional unfolding of `HasEmptySoficModels`. -/
theorem hasEmptySoficModels_def {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) :
    HasEmptySoficModels S ρ =
      ∃ (F : Finset Γ) (δ : ℝ), F.Nonempty ∧ 0 < δ ∧
        ∀ᶠ i in Filter.atTop, soficMicrostateSet ρ F δ (S.map i) = ∅ := rfl

/-- Logical characterization of `HasEmptySoficModels`. -/
@[simp, grind =]
theorem hasEmptySoficModels_iff {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    {S : Group.SoficApproxSeq Γ} {ρ : PseudoMetricSpace X} :
    HasEmptySoficModels S ρ ↔ ∃ (F : Finset Γ) (δ : ℝ), F.Nonempty ∧ 0 < δ ∧
      ∀ᶠ i in Filter.atTop, soficMicrostateSet ρ F δ (S.map i) = ∅ := Iff.rfl

/-- Metric independence of the empty-model alternative across dynamically generating continuous
pseudometrics. -/
theorem hasEmptySoficModels_iff_of_isDynamicallyGenerating
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X]
    (S : Group.SoficApproxSeq Γ) {ρ ρ' : PseudoMetricSpace X}
    (hρ : IsDynamicallyGenerating Γ ρ) (hρ' : IsDynamicallyGenerating Γ ρ') :
    HasEmptySoficModels S ρ ↔ HasEmptySoficModels S ρ' := by
  have hdir : ∀ {r r' : PseudoMetricSpace X}, IsDynamicallyGenerating Γ r →
      IsDynamicallyGenerating Γ r' → HasEmptySoficModels S r → HasEmptySoficModels S r' := by
    rintro r r' hr hr' ⟨F, δ, hF, hδ, hempty⟩
    obtain ⟨F', δ', hF', hδ', hsub⟩ := hayes_microstate_containment S hr hr' F hδ
    exact ⟨F', δ', hF', hδ',
      (hempty.and hsub).mono fun _ hi ↦ Set.eq_empty_of_subset hi.2 hi.1⟩
  exact ⟨hdir hρ hρ', hdir hρ' hρ⟩

/-- Under the empty-model alternative, `soficScaleEntropy` equals `⊥` (`-∞`). -/
theorem soficScaleEntropy_eq_bot_of_hasEmptySoficModels
    {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (ε : ℝ) (hempty : HasEmptySoficModels S ρ) : soficScaleEntropy S ρ p hp ε = ⊥ := by
  obtain ⟨F, δ, hF, hδ, hev⟩ := hempty
  have hle := soficScaleEntropy_le_limsup S ρ p hp ε hF hδ
  have hcongr : (fun i : ℕ ↦ @logOpenSpanNumber (Fin (S.deg i) → X)
      (@Metric.lpAvgPseudoMetricSpace X ρ (S.deg i) p hp)
      ε (soficMicrostateSet ρ F δ (S.map i)) / ((S.deg i : ℕ) : EReal))
      =ᶠ[Filter.atTop] (fun _ : ℕ ↦ (⊥ : EReal)) := by
    filter_upwards [hev, S.eventually_deg_pos] with i hi hdeg
    rw [hi, @logOpenSpanNumber_empty (Fin (S.deg i) → X)
      (@Metric.lpAvgPseudoMetricSpace X ρ (S.deg i) p hp)]
    exact EReal.bot_div_of_pos_ne_top (by exact_mod_cast hdeg) (EReal.coe_ne_top _)
  rw [Filter.limsup_congr hcongr, limsup_const] at hle; exact le_bot_iff.mp hle

private lemma scaleEntropy_div_log_eventually_bot
    {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hempty : HasEmptySoficModels S ρ) :
    (fun ε : ℝ ↦ soficScaleEntropy S ρ p hp ε / (Real.log (1 / ε) : EReal))
      =ᶠ[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (⊥ : EReal)) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [soficScaleEntropy_eq_bot_of_hasEmptySoficModels S ρ p hp ε hempty]
  exact EReal.bot_div_of_pos_ne_top
    (EReal.coe_pos.mpr (Real.log_pos ((one_lt_div hε.1).mpr hε.2))) (EReal.coe_ne_top _)

/-- Under the empty-model alternative, `lowerSoficMetricMeanDim` equals `⊥` (`-∞`). -/
theorem lowerSoficMetricMeanDim_eq_bot_of_hasEmptySoficModels
    {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hempty : HasEmptySoficModels S ρ) : lowerSoficMetricMeanDim S ρ p hp = ⊥ := by
  rw [lowerSoficMetricMeanDim_def,
    Filter.liminf_congr (scaleEntropy_div_log_eventually_bot S ρ p hp hempty), liminf_const]

/-- Under the empty-model alternative, `upperSoficMetricMeanDim` equals `⊥` (`-∞`). -/
theorem upperSoficMetricMeanDim_eq_bot_of_hasEmptySoficModels
    {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hempty : HasEmptySoficModels S ρ) : upperSoficMetricMeanDim S ρ p hp = ⊥ := by
  rw [upperSoficMetricMeanDim_def,
    Filter.limsup_congr (scaleEntropy_div_log_eventually_bot S ρ p hp hempty), limsup_const]

/-- Under the empty-model alternative, `soficMetricMeanDim` equals `⊥` (`-∞`). -/
theorem soficMetricMeanDim_eq_bot_of_hasEmptySoficModels
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) {ρ : PseudoMetricSpace X}
    (hρ : IsDynamicallyGenerating Γ ρ) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hempty : HasEmptySoficModels S ρ) : soficMetricMeanDim X S p hp = ⊥ := by
  have hle := soficMetricMeanDim_le S hρ p hp
  rw [lowerSoficMetricMeanDim_eq_bot_of_hasEmptySoficModels S ρ p hp hempty] at hle
  exact le_bot_iff.mp hle

/-- In the nonempty-model alternative, `soficScaleEntropy` is nonnegative for every `ε > 0`. -/
theorem zero_le_soficScaleEntropy_of_not_hasEmptySoficModels
    {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    {ε : ℝ} (hε : 0 < ε) (hne : ¬ HasEmptySoficModels S ρ) :
    (0 : EReal) ≤ soficScaleEntropy S ρ p hp ε := by
  rw [soficScaleEntropy_def]; refine le_iInf₂ fun F hF ↦ le_iInf₂ fun δ hδ ↦ ?_
  have hfreq : ∃ᶠ i in Filter.atTop, (soficMicrostateSet ρ F δ (S.map i)).Nonempty :=
    (Filter.not_eventually.mp fun hev ↦ hne ⟨F, δ, hF, hδ, hev⟩).mono fun _ h ↦
      Set.nonempty_iff_ne_empty.mpr h
  refine Filter.le_limsup_of_frequently_le
    ((S.eventually_deg_pos.and_frequently hfreq).mono fun i hi ↦ ?_)
  simpa only [EReal.zero_div] using EReal.div_le_div_right_of_nonneg (by exact_mod_cast hi.1.le)
    (@zero_le_logOpenSpanNumber (Fin (S.deg i) → X)
      (@Metric.lpAvgPseudoMetricSpace X ρ (S.deg i) p hp) ε _ hi.2 hε)

/-- In the nonempty-model alternative, `lowerSoficMetricMeanDim` is nonnegative. -/
theorem zero_le_lowerSoficMetricMeanDim_of_not_hasEmptySoficModels
    {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hne : ¬ HasEmptySoficModels S ρ) :
    (0 : EReal) ≤ lowerSoficMetricMeanDim S ρ p hp := by
  rw [lowerSoficMetricMeanDim_def]; refine Filter.le_liminf_of_le (h := ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hlog_pos : (0 : EReal) < (Real.log (1 / ε) : EReal) :=
    EReal.coe_pos.mpr (Real.log_pos ((one_lt_div hε.1).mpr hε.2))
  simpa only [EReal.zero_div] using EReal.div_le_div_right_of_nonneg hlog_pos.le
    (zero_le_soficScaleEntropy_of_not_hasEmptySoficModels S ρ p hp hε.1 hne)

/-- In the nonempty-model alternative, `upperSoficMetricMeanDim` is nonnegative. -/
theorem zero_le_upperSoficMetricMeanDim_of_not_hasEmptySoficModels
    {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hne : ¬ HasEmptySoficModels S ρ) : (0 : EReal) ≤ upperSoficMetricMeanDim S ρ p hp := by
  have hle := zero_le_lowerSoficMetricMeanDim_of_not_hasEmptySoficModels S ρ p hp hne
  rw [lowerSoficMetricMeanDim_def] at hle; rw [upperSoficMetricMeanDim_def]
  exact hle.trans (Filter.liminf_le_limsup (f := 𝓝[>] (0 : ℝ)))

/-- In the nonempty-model alternative, `soficMetricMeanDim` is nonnegative. -/
theorem zero_le_soficMetricMeanDim_of_not_hasEmptySoficModels
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X]
    (S : Group.SoficApproxSeq Γ) {ρ₀ : PseudoMetricSpace X}
    (hρ₀ : IsDynamicallyGenerating Γ ρ₀) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hne : ¬ HasEmptySoficModels S ρ₀) : (0 : EReal) ≤ soficMetricMeanDim X S p hp := by
  rw [soficMetricMeanDim_def]
  exact le_iInf₂ fun ρ hρ ↦ zero_le_lowerSoficMetricMeanDim_of_not_hasEmptySoficModels S ρ p hp
    fun hempty ↦ hne ((hasEmptySoficModels_iff_of_isDynamicallyGenerating S hρ hρ₀).mp hempty)

/-- Unconditional dichotomy for `soficScaleEntropy`: for `ε > 0`, it is either `⊥` or `≥ 0`. -/
theorem soficScaleEntropy_bot_or_nonneg
    {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    soficScaleEntropy S ρ p hp ε = ⊥ ∨ (0 : EReal) ≤ soficScaleEntropy S ρ p hp ε :=
  by_cases (fun h ↦ Or.inl (soficScaleEntropy_eq_bot_of_hasEmptySoficModels S ρ p hp ε h))
    (fun h ↦ Or.inr (zero_le_soficScaleEntropy_of_not_hasEmptySoficModels S ρ p hp hε h))

end EmptyModels

/-! ### Monotonicity Under Decreasing the Phase-Space Pseudometric -/

section MetricMonotonicity

/-- Scale-entropy comparison under pointwise pseudometric domination `ρ₀ ≤ ρ₁`:
$h_{\Sigma, p}(2\varepsilon, \rho_0) \le h_{\Sigma, p}(\varepsilon, \rho_1)$. -/
theorem soficScaleEntropy_two_mul_le_of_dist_le
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X]
    (S : Group.SoficApproxSeq Γ) {ρ₀ ρ₁ : PseudoMetricSpace X}
    (hρ₀ : IsDynamicallyGenerating Γ ρ₀) (hρ₁ : IsDynamicallyGenerating Γ ρ₁)
    (hd : ∀ x y : X, @dist X ρ₀.toDist x y ≤ @dist X ρ₁.toDist x y)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (ε : ℝ) :
    soficScaleEntropy S ρ₀ p hp (2 * ε) ≤ soficScaleEntropy S ρ₁ p hp ε := by
  conv_rhs => rw [soficScaleEntropy_def]
  simp only [le_iInf_iff]; intro F hF δ hδ
  obtain ⟨F', δ', hF', hδ', hsub⟩ := hayes_microstate_containment S hρ₁ hρ₀ F hδ
  refine (soficScaleEntropy_le_limsup S ρ₀ p hp (2 * ε) hF' hδ').trans (Filter.limsup_le_limsup ?_)
  filter_upwards [S.eventually_deg_pos, hsub] with i hi_deg hi_sub
  exact EReal.div_le_div_right_of_nonneg (by exact_mod_cast hi_deg.le)
    (logOpenSpanNumber_two_mul_le_of_subset_of_dist_le
      (@Metric.lpAvgPseudoMetricSpace X ρ₀ (S.deg i) p hp)
      (@Metric.lpAvgPseudoMetricSpace X ρ₁ (S.deg i) p hp)
      (fun φ ψ ↦ @Metric.lpAvgDist_le_of_dist_le X ρ₀ ρ₁ hd (S.deg i) p φ ψ) hi_sub ε)

/-- Monotonicity of `lowerSoficMetricMeanDim` under pointwise pseudometric domination `ρ₀ ≤ ρ₁`. -/
theorem lowerSoficMetricMeanDim_le_of_dist_le
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X]
    (S : Group.SoficApproxSeq Γ) {ρ₀ ρ₁ : PseudoMetricSpace X}
    (hρ₀ : IsDynamicallyGenerating Γ ρ₀) (hρ₁ : IsDynamicallyGenerating Γ ρ₁)
    (hd : ∀ x y : X, @dist X ρ₀.toDist x y ≤ @dist X ρ₁.toDist x y)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    lowerSoficMetricMeanDim S ρ₀ p hp ≤ lowerSoficMetricMeanDim S ρ₁ p hp := by
  by_cases hempty₀ : HasEmptySoficModels S ρ₀
  · rw [lowerSoficMetricMeanDim_eq_bot_of_hasEmptySoficModels S ρ₀ p hp hempty₀]; exact bot_le
  · have hempty₁ : ¬ HasEmptySoficModels S ρ₁ :=
      fun h ↦ hempty₀ ((hasEmptySoficModels_iff_of_isDynamicallyGenerating S hρ₀ hρ₁).mpr h)
    rw [lowerSoficMetricMeanDim_def, lowerSoficMetricMeanDim_def]
    exact liminf_div_log_inv_le_of_eventually_le_const_mul zero_lt_one zero_lt_two
      (fun r hr ↦ zero_le_soficScaleEntropy_of_not_hasEmptySoficModels S ρ₀ p hp hr.1 hempty₀)
      (fun t ht ↦ zero_le_soficScaleEntropy_of_not_hasEmptySoficModels S ρ₁ p hp ht.1 hempty₁)
      (Filter.Eventually.of_forall fun t ↦
        soficScaleEntropy_two_mul_le_of_dist_le S hρ₀ hρ₁ hd p hp t)

/-- Monotonicity of `upperSoficMetricMeanDim` under pointwise pseudometric domination `ρ₀ ≤ ρ₁`. -/
theorem upperSoficMetricMeanDim_le_of_dist_le
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X]
    (S : Group.SoficApproxSeq Γ) {ρ₀ ρ₁ : PseudoMetricSpace X}
    (hρ₀ : IsDynamicallyGenerating Γ ρ₀) (hρ₁ : IsDynamicallyGenerating Γ ρ₁)
    (hd : ∀ x y : X, @dist X ρ₀.toDist x y ≤ @dist X ρ₁.toDist x y)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    upperSoficMetricMeanDim S ρ₀ p hp ≤ upperSoficMetricMeanDim S ρ₁ p hp := by
  by_cases hempty₀ : HasEmptySoficModels S ρ₀
  · rw [upperSoficMetricMeanDim_eq_bot_of_hasEmptySoficModels S ρ₀ p hp hempty₀]; exact bot_le
  · have hempty₁ : ¬ HasEmptySoficModels S ρ₁ :=
      fun h ↦ hempty₀ ((hasEmptySoficModels_iff_of_isDynamicallyGenerating S hρ₀ hρ₁).mpr h)
    rw [upperSoficMetricMeanDim_def, upperSoficMetricMeanDim_def]
    exact limsup_div_log_inv_le_of_eventually_le_const_mul zero_lt_one zero_lt_two
      (fun r hr ↦ zero_le_soficScaleEntropy_of_not_hasEmptySoficModels S ρ₀ p hp hr.1 hempty₀)
      (fun t ht ↦ zero_le_soficScaleEntropy_of_not_hasEmptySoficModels S ρ₁ p hp ht.1 hempty₁)
      (Filter.Eventually.of_forall fun t ↦
        soficScaleEntropy_two_mul_le_of_dist_le S hρ₀ hρ₁ hd p hp t)

end MetricMonotonicity

/-! ### Reduction of the Infimum to Compatible Metrics -/

section CompatibleMetrics

private lemma min_one_dist_triangle (a b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a ≤ b + c) :
    min 1 a ≤ min 1 b + min 1 c := by
  by_cases hb1 : 1 ≤ b
  · rw [min_eq_left hb1]; linarith [min_le_left 1 a, le_min zero_le_one hc]
  · by_cases hc1 : 1 ≤ c
    · rw [min_eq_left hc1]; linarith [min_le_left 1 a, le_min zero_le_one hb]
    · push Not at hb1 hc1; rw [min_eq_right hb1.le, min_eq_right hc1.le]
      exact (min_le_right 1 a).trans habc

private lemma ereal_le_add_coe_iff {a b : EReal} {r : ℝ} :
    a ≤ b + (r : EReal) ↔ a + ((-r : ℝ) : EReal) ≤ b :=
  ⟨fun h ↦ by
     have h1 := add_le_add_left h ((-r : ℝ) : EReal)
     rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at h1,
   fun h ↦ by
     have h1 := add_le_add_left h (r : EReal)
     rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at h1⟩

private lemma tendsto_rpow_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ ↦ r ^ a) (𝓝[>] 0) (nhds 0) :=
  (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero ha

private lemma tendsto_rpow_mul_log_div_nhdsGT_zero {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    Tendsto (fun r : ℝ ↦ r ^ a * Real.log (C / r)) (𝓝[>] 0) (nhds 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ Real.log y / y) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ a) Filter.atTop (nhds 0) := by
    have hcomp := (h1.comp (tendsto_rpow_atTop ha)).const_mul a⁻¹; rw [mul_zero] at hcomp
    refine hcomp.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [Function.comp_def]; rw [Real.log_rpow hx, mul_div_assoc, inv_mul_cancel_left₀ ha.ne']
  have hlogr : Tendsto (fun r : ℝ ↦ r ^ a * Real.log r) (𝓝[>] 0) (nhds 0) := by
    have hcomp := (h2.comp tendsto_inv_nhdsGT_zero).neg; rw [neg_zero] at hcomp
    refine hcomp.congr' ?_; filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    dsimp [Function.comp_def]
    rw [Real.log_inv, Real.inv_rpow hr.le, neg_div, div_inv_eq_mul, neg_neg, mul_comm]
  have hcomb := ((tendsto_rpow_nhdsGT_zero ha).const_mul (Real.log C)).sub hlogr
  rw [mul_zero, sub_zero] at hcomb; refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [Real.log_div hC.ne' hr.ne', mul_sub, mul_comm (r ^ a) (Real.log C)]

private noncomputable def compatibleMetricOfDist
    {X : Type*} [tX : TopologicalSpace X] [CompactSpace X]
    (d : X → X → ℝ) (hd_self : ∀ x, d x x = 0) (hd_comm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (hd_eq_zero : ∀ {x y}, d x y = 0 → x = y)
    (hd_cont : Continuous (fun p : X × X ↦ d p.1 p.2)) :
    { m : MetricSpace X // m.toUniformSpace.toTopologicalSpace = tX ∧
      ∀ x y : X, @dist X m.toDist x y = d x y } := by
  have hd_nn : ∀ x y : X, 0 ≤ d x y := fun x y ↦ by
    have h := hd_tri x y x; rw [hd_self, hd_comm y x] at h; linarith
  have hm_induces : ∀ s : Set X, IsOpen[tX] s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s := by
    intro s; refine ⟨fun hs x hxs ↦ ?_, fun hball ↦ ?_⟩
    · have hcomp : IsCompact sᶜ := (isClosed_compl_iff.mpr hs).isCompact
      rcases sᶜ.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, zero_lt_one, fun y _ ↦ by
          by_contra hys; have : y ∈ (∅ : Set X) := hemp ▸ hys; exact this⟩
      · obtain ⟨y₀, hy₀, hmin⟩ := hcomp.exists_isMinOn hne
          (hd_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        have hpos : 0 < d x y₀ :=
          lt_of_le_of_ne (hd_nn x y₀) fun h ↦ hy₀ ((hd_eq_zero h.symm) ▸ hxs)
        exact ⟨d x y₀, hpos, fun y hy ↦ by_contra fun hys ↦ not_lt_of_ge (hmin hys) hy⟩
    · rw [isOpen_iff_mem_nhds]; intro x hxs; obtain ⟨ε, hε, hsub⟩ := hball x hxs
      have hopen_b : IsOpen {y : X | d x y < ε} :=
        isOpen_lt (hd_cont.comp (continuous_const.prodMk continuous_id)) continuous_const
      exact Filter.mem_of_superset (hopen_b.mem_nhds (by simpa [hd_self] using hε)) hsub
  exact ⟨MetricSpace.ofDistTopology d hd_self hd_comm hd_tri hm_induces
    (fun _ _ h ↦ hd_eq_zero h), rfl, fun _ _ ↦ rfl⟩

private lemma tsum_half_pow_mul_le_sum_range_add
    {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k) (hf_le1 : ∀ k, f k ≤ 1) (N : ℕ) :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * f k) ≤
      (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * f k) + (1 / 2 : ℝ) ^ N := by
  have hgeom_half : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
    summable_geometric_two.comp_injective (add_left_injective 1)
  have hsumm : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * f k) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (hf_nn k))
      (fun k ↦ (mul_le_mul_of_nonneg_left (hf_le1 k) (by positivity)).trans (mul_one _).le)
      hgeom_half
  rw [← Summable.sum_add_tsum_nat_add N hsumm]; refine add_le_add_right ?_ _
  have htail : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N + 1) * f (j + N)) ≤
      ∑' j : ℕ, (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (N + 1) :=
    Summable.tsum_le_tsum (fun j ↦ by
      rw [add_assoc, pow_add]; nth_rw 2 [← mul_one ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (N + 1))]
      exact mul_le_mul_of_nonneg_left (hf_le1 (j + N)) (by positivity))
      (hsumm.comp_injective (add_left_injective N)) (summable_geometric_two.mul_right _)
  rw [tsum_mul_right, tsum_geometric_two, pow_succ'] at htail; linarith

private noncomputable def compatibleMetricOfSeries
    {X : Type*} [tX : TopologicalSpace X] [CompactSpace X]
    (f : ℕ → X → X → ℝ)
    (hf_nn : ∀ k x y, 0 ≤ f k x y) (hf_le1 : ∀ k x y, f k x y ≤ 1)
    (hf_self : ∀ k x, f k x x = 0) (hf_comm : ∀ k x y, f k x y = f k y x)
    (hf_tri : ∀ k x y z, f k x z ≤ f k x y + f k y z)
    (hf_sep : ∀ {x y}, x ≠ y → ∃ k, 0 < f k x y)
    (hf_cont : ∀ k, Continuous (fun p : X × X ↦ f k p.1 p.2)) :
    { m : MetricSpace X // m.toUniformSpace.toTopologicalSpace = tX ∧
      ∀ x y : X, @dist X m.toDist x y = ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * f k x y } := by
  have hgeom_half : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
    summable_geometric_two.comp_injective (add_left_injective 1)
  let term : ℕ → X → X → ℝ := fun k x y ↦ (1 / 2 : ℝ) ^ (k + 1) * f k x y
  have hterm_nn : ∀ k x y, 0 ≤ term k x y := fun k x y ↦ mul_nonneg (by positivity) (hf_nn k x y)
  have hterm_le : ∀ k x y, term k x y ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k x y ↦
    (mul_le_mul_of_nonneg_left (hf_le1 k x y) (by positivity)).trans (mul_one _).le
  have hsumm : ∀ x y : X, Summable (fun k ↦ term k x y) := fun x y ↦
    Summable.of_nonneg_of_le (fun k ↦ hterm_nn k x y) (fun k ↦ hterm_le k x y) hgeom_half
  refine compatibleMetricOfDist (fun x y ↦ ∑' k : ℕ, term k x y)
    (fun x ↦ by simp [term, hf_self]) (fun x y ↦ by simp only [term, hf_comm])
    (fun x y z ↦ by
      rw [← (hsumm x y).tsum_add (hsumm y z)]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsumm x z) ((hsumm x y).add (hsumm y z))
      dsimp [term]; rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hf_tri k x y z) (by positivity))
    (fun {x y} hxy ↦ by
      by_contra hne; obtain ⟨k, hk⟩ := hf_sep hne
      have hpos : 0 < term k x y := mul_pos (by positivity) hk
      linarith [Summable.le_tsum (hsumm x y) k (fun j _ ↦ hterm_nn j x y)])
    (continuous_tsum (fun k ↦ continuous_const.mul (hf_cont k)) hgeom_half fun k p ↦ by
      rw [Real.norm_of_nonneg (hterm_nn k p.1 p.2)]; exact hterm_le k p.1 p.2)

private lemma exists_tame_compatible_metric_le
    (X : Type*) [tX : TopologicalSpace X] [CompactSpace X]
    (m : MetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = tX) :
    ∃ (m' : MetricSpace X) (_ : m'.toUniformSpace.toTopologicalSpace = tX),
      (∀ x y : X, @dist X m'.toDist x y ≤ @dist X m.toDist x y) ∧
      (∀ a : ℝ, 0 < a → Tendsto (fun r : ℝ ↦ r ^ a * Real.log
        ((@Metric.openSpanNumber X m'.toPseudoMetricSpace r Set.univ).toNat : ℝ))
        (𝓝[>] 0) (nhds 0)) := by
  classical
  subst hm
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · refine ⟨m, rfl, fun x _ ↦ IsEmpty.elim hEmpty x, fun a _ ↦ ?_⟩
    have hzero : (fun r : ℝ ↦ r ^ a * Real.log
        ((@Metric.openSpanNumber X m.toPseudoMetricSpace r Set.univ).toNat : ℝ)) =
        fun _ ↦ 0 := by
      ext r; rw [Set.univ_eq_empty_iff.mpr hEmpty, @Metric.openSpanNumber_empty X _]; simp
    rw [hzero]; exact tendsto_const_nhds
  · have hm_cont : TopologicalSpace.IsContinuousPseudometric m.toPseudoMetricSpace :=
      TopologicalSpace.isContinuousPseudometric_iff.mpr (@continuous_dist X m.toPseudoMetricSpace)
    obtain ⟨M, hM1, hM⟩ := exists_upper_dist_bound_of_compact hm_cont
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    let d_norm : X → X → ℝ := fun x y ↦ @dist X m.toDist x y / M
    have hd_nn : ∀ x y, 0 ≤ d_norm x y := fun x y ↦ div_nonneg (@dist_nonneg X _ x y) hM_pos.le
    have hd_le1 : ∀ x y, d_norm x y ≤ 1 := fun x y ↦ (div_le_one hM_pos).mpr (hM x y)
    have hSep : @TopologicalSpace.SeparableSpace X m.toUniformSpace.toTopologicalSpace := by
      let _ := m; infer_instance
    obtain ⟨x_seq, hx_dense⟩ := TopologicalSpace.exists_dense_seq X
    have hgeom_half : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
      summable_geometric_two.comp_injective (add_left_injective 1)
    have htsum_half_one : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
      have hshift : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
        simp_rw [pow_succ']; exact tsum_mul_left
      linarith [tsum_geometric_two]
    let f : ℕ → X → X → ℝ := fun n x y ↦ |d_norm x (x_seq n) - d_norm y (x_seq n)|
    have hf_le : ∀ n x y, f n x y ≤ d_norm x y := fun n x y ↦ by
      have hsub : d_norm x (x_seq n) - d_norm y (x_seq n) =
          (@dist X m.toDist x (x_seq n) - @dist X m.toDist y (x_seq n)) / M := by
        dsimp [d_norm]; ring
      dsimp [f]; rw [hsub, abs_div, abs_of_pos hM_pos]
      exact div_le_div_of_nonneg_right (@abs_dist_sub_le X _ x y (x_seq n)) hM_pos.le
    obtain ⟨m', hm', hm'_eq⟩ := compatibleMetricOfSeries f
      (fun _ _ _ ↦ abs_nonneg _) (fun n x y ↦ (hf_le n x y).trans (hd_le1 x y))
      (fun _ _ ↦ by simp [f]) (fun _ _ _ ↦ abs_sub_comm _ _) (fun _ _ _ _ ↦ abs_sub_le _ _ _)
      (fun {x y} hne_xy ↦ by
        have ha_pos : 0 < d_norm x y := div_pos ((@dist_pos X m x y).mpr hne_xy) hM_pos
        have hball : IsOpen {z : X | @dist X m.toDist x z < M * (d_norm x y / 3)} :=
          isOpen_lt ((@continuous_dist X _).comp (continuous_const.prodMk continuous_id))
            continuous_const
        obtain ⟨n, hn⟩ := hx_dense.exists_mem_open hball
          ⟨x, by simpa [@dist_self X _] using mul_pos hM_pos (by positivity)⟩
        have hxn : d_norm x (x_seq n) < d_norm x y / 3 := by
          dsimp [d_norm]; rw [div_lt_iff₀ hM_pos]
          linarith [show @dist X m.toDist x (x_seq n) < M * (d_norm x y / 3) from hn]
        have htri : d_norm x y ≤ d_norm x (x_seq n) + d_norm y (x_seq n) := by
          dsimp [d_norm]; rw [← add_div, @dist_comm X _ y]
          exact div_le_div_of_nonneg_right (@dist_triangle X _ x (x_seq n) y) hM_pos.le
        exact ⟨n, abs_pos.mpr (by linarith)⟩)
      (fun n ↦
        ((((@continuous_dist X _).comp (continuous_fst.prodMk continuous_const)).div_const M).sub
          (((@continuous_dist X _).comp (continuous_snd.prodMk continuous_const)).div_const M)).abs)
    have hm'_le : ∀ x y : X, @dist X m'.toDist x y ≤ @dist X m.toDist x y := fun x y ↦ by
      rw [hm'_eq x y]
      have hsumm : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * f n x y) :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _))
          (fun n ↦ (mul_le_mul_of_nonneg_left ((hf_le n x y).trans (hd_le1 x y))
            (by positivity)).trans (mul_one _).le) hgeom_half
      have htsum := Summable.tsum_le_tsum
        (fun n ↦ mul_le_mul_of_nonneg_left (hf_le n x y) (by positivity))
        hsumm (hgeom_half.mul_right _)
      rw [tsum_mul_right, htsum_half_one, one_mul] at htsum
      exact htsum.trans (div_le_self (@dist_nonneg X m.toPseudoMetricSpace x y) hM1)
    have hcomp_m' : @IsCompact X m'.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace univ := by
      rw [hm']; exact @isCompact_univ X m.toUniformSpace.toTopologicalSpace _
    refine ⟨m', hm', hm'_le, fun a ha ↦ ?_⟩
    let upper : ℝ → ℝ := fun r ↦ r ^ a * ((Real.log (4 / r) / Real.log 2 + 1) * Real.log (5 / r))
    have hupper_tend : Tendsto upper (𝓝[>] 0) (nhds 0) := by
      have ha2 : 0 < a / 2 := half_pos ha
      have hfirst : Tendsto (fun r : ℝ ↦ r ^ (a / 2) * (Real.log (4 / r) / Real.log 2 + 1))
          (𝓝[>] 0) (nhds 0) := by
        have hmul_div :=
          ((tendsto_rpow_mul_log_div_nhdsGT_zero ha2 (by norm_num : (0 : ℝ) < 4)).div_const
            (Real.log 2)).add (tendsto_rpow_nhdsGT_zero ha2)
        rw [zero_div, add_zero] at hmul_div
        exact hmul_div.congr' (Filter.Eventually.of_forall fun r ↦ by ring)
      have hprod := hfirst.mul
        (tendsto_rpow_mul_log_div_nhdsGT_zero ha2 (by norm_num : (0 : ℝ) < 5))
      rw [mul_zero] at hprod; refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r); dsimp [upper]
      rw [show r ^ a = r ^ (a / 2) * r ^ (a / 2) by rw [← Real.rpow_add hr, add_halves]]; ring
    have hspan_bounds : ∀ r : ℝ, 0 < r →
        (1 : ℕ∞) ≤ @Metric.openSpanNumber X m'.toPseudoMetricSpace r univ ∧
        @Metric.openSpanNumber X m'.toPseudoMetricSpace r univ ≠ ⊤ := fun r hr ↦
      ⟨@Metric.one_le_openSpanNumber X _ r univ Set.univ_nonempty hr,
       @Metric.openSpanNumber_ne_top_of_totallyBounded X _ r _ hr
         (@IsCompact.totallyBounded X m'.toPseudoMetricSpace.toUniformSpace univ hcomp_m')⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      obtain ⟨h1, hne_top⟩ := hspan_bounds r hr.1
      have hpos : 1 ≤ (@Metric.openSpanNumber X m'.toPseudoMetricSpace r univ).toNat :=
        ENat.toNat_pos (zero_lt_one.trans_le h1).ne' hne_top
      exact mul_nonneg (Real.rpow_nonneg hr.1.le a) (Real.log_nonneg (by exact_mod_cast hpos))
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hr_pos : 0 < r := hr.1
      let n_r := @Metric.openSpanNumber X m'.toPseudoMetricSpace r univ
      have hex_N : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < r / 4 :=
        exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < r / 4) (by norm_num)
      let N : ℕ := Nat.find hex_N
      have hN_spec : (1 / 2 : ℝ) ^ N < r / 4 := Nat.find_spec hex_N
      have hN_ge1 : 1 ≤ N := by
        by_contra hlt1; push Not at hlt1
        have h0 := hN_spec; rw [show N = 0 by omega, pow_zero] at h0; linarith [hr.2]
      have hN_prev : r / 4 ≤ (1 / 2 : ℝ) ^ (N - 1) :=
        not_lt.mp (Nat.find_min hex_N (Nat.sub_lt hN_ge1 zero_lt_one))
      let K_bins : ℕ := Nat.floor (4 / r) + 1
      let bin : X → (Fin N → Fin K_bins) := fun x k ↦
        ⟨min (K_bins - 1) (Nat.floor (d_norm x (x_seq k.1) * (4 / r))), by omega⟩
      let E_r : Finset X := Finset.univ.biUnion fun c : Fin N → Fin K_bins ↦
        if h : {x : X | bin x = c}.Nonempty then {h.choose} else ∅
      have hEr_span : @Metric.IsOpenSpanning X m'.toPseudoMetricSpace r univ (E_r : Set X) := by
        intro x _; have hne_c : {z : X | bin z = bin x}.Nonempty := ⟨x, rfl⟩
        refine ⟨hne_c.choose, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨bin x, Finset.mem_univ _,
            by rw [dite_eq_left hne_c]; exact Finset.mem_singleton_self _⟩
        rw [hm'_eq x hne_c.choose]
        have htail_le := tsum_half_pow_mul_le_sum_range_add
          (fun _ ↦ abs_nonneg _) (fun k ↦ (hf_le k x hne_c.choose).trans (hd_le1 _ _)) N
        have hhead : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * f n x hne_c.choose ≤ r / 4 := by
          have hterm_r : ∀ n ∈ Finset.range N, f n x hne_c.choose ≤ r / 4 := by
            intro n hn
            have hval := congrArg (fun g : Fin N → Fin K_bins ↦ (g ⟨n, Finset.mem_range.mp hn⟩).1)
              hne_c.choose_spec
            dsimp [bin] at hval
            have hbound : ∀ z : X, Nat.floor (d_norm z (x_seq n) * (4 / r)) ≤ K_bins - 1 :=
              fun z ↦ by
                have hfl := Nat.floor_mono
                  (mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ 4 / r) (hd_le1 z (x_seq n)))
                dsimp [K_bins]; omega
            rw [min_eq_right (hbound hne_c.choose), min_eq_right (hbound x)] at hval
            have hx1 := Nat.floor_le
              (mul_nonneg (hd_nn x (x_seq n)) (by positivity : (0 : ℝ) ≤ 4 / r))
            have hx2 := Nat.lt_floor_add_one (d_norm x (x_seq n) * (4 / r))
            have hy1 := Nat.floor_le
              (mul_nonneg (hd_nn hne_c.choose (x_seq n)) (by positivity : (0 : ℝ) ≤ 4 / r))
            have hy2 := Nat.lt_floor_add_one (d_norm hne_c.choose (x_seq n) * (4 / r))
            rw [hval] at hy1 hy2
            have habs_scaled :
                |d_norm x (x_seq n) * (4 / r) - d_norm hne_c.choose (x_seq n) * (4 / r)| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith
            have habs_eq : f n x hne_c.choose * (4 / r) =
                |d_norm x (x_seq n) * (4 / r) - d_norm hne_c.choose (x_seq n) * (4 / r)| := by
              dsimp [f]; rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / r)]
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
            have hmul_r := mul_le_mul_of_nonneg_right (habs_eq.trans_le habs_scaled) hr_pos.le
            have hmul_eq : f n x hne_c.choose * (4 / r) * r = f n x hne_c.choose * 4 := by
              field_simp [hr_pos.ne']
            linarith
          have hsum1 : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) ≤ 1 :=
            (Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
              hgeom_half).trans_eq htsum_half_one
          have hsum2 : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * f n x hne_c.choose ≤
              (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1)) * (r / 4) := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun n hn ↦
              mul_le_mul_of_nonneg_left (hterm_r n hn) (by positivity)
          linarith [mul_le_mul_of_nonneg_right hsum1 (by positivity : (0 : ℝ) ≤ r / 4)]
        linarith [hr_pos]
      have hcard_Er : E_r.card ≤ K_bins ^ N := Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> simp).trans_eq (by simp))
      have hspan_le : n_r.toNat ≤ K_bins ^ N := by
        have h1 : n_r ≤ (E_r : Set X).encard :=
          @Metric.IsOpenSpanning.openSpanNumber_le_encard X _ r univ _ (Set.subset_univ _) hEr_span
        have h2 := ENat.toNat_le_toNat h1 (by simp)
        simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast] at h2
        exact h2.trans hcard_Er
      have hK_le : (K_bins : ℝ) ≤ 5 / r := by
        have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ 4 / r)
        have h1_le : (1 : ℝ) ≤ 1 / r := (one_le_div hr_pos).mpr hr.2.le
        dsimp [K_bins]; push_cast; linarith [show 4 / r + 1 / r = 5 / r by ring]
      have hN_le : (N : ℝ) ≤ Real.log (4 / r) / Real.log 2 + 1 := by
        have hpow_le : (2 : ℝ) ^ (N - 1) ≤ 4 / r := by
          rw [one_div_pow, (inv_eq_one_div _).symm] at hN_prev
          have h2 := inv_anti₀ (by positivity : (0 : ℝ) < r / 4) hN_prev
          rw [inv_inv] at h2; linarith [show (r / 4)⁻¹ = 4 / r by field_simp [hr_pos.ne']]
        have hlog_pow := Real.log_le_log (by positivity) hpow_le
        rw [Real.log_pow, show ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 by
          simpa only [Nat.cast_one] using Nat.cast_sub hN_ge1] at hlog_pow
        rw [← sub_le_iff_le_add, le_div_iff₀ (Real.log_pos one_lt_two)]; exact hlog_pow
      obtain ⟨h1, hne_top⟩ := hspan_bounds r hr_pos
      have hpos : (0 : ℝ) < (n_r.toNat : ℝ) :=
        Nat.cast_pos.mpr (ENat.toNat_pos (zero_lt_one.trans_le h1).ne' hne_top)
      have hcast_pow : (n_r.toNat : ℝ) ≤ (5 / r) ^ N :=
        (by exact_mod_cast hspan_le : (n_r.toNat : ℝ) ≤ (K_bins : ℝ) ^ N).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le N)
      have hlog5_nn : 0 ≤ Real.log (5 / r) :=
        Real.log_nonneg ((one_le_div hr_pos).mpr (by linarith [hr.2]))
      have hlog_span_le : Real.log (n_r.toNat : ℝ) ≤
          (Real.log (4 / r) / Real.log 2 + 1) * Real.log (5 / r) :=
        ((Real.log_le_log hpos hcast_pow).trans_eq (Real.log_pow _ _)).trans
          (mul_le_mul_of_nonneg_right hN_le hlog5_nn)
      exact mul_le_mul_of_nonneg_left hlog_span_le (Real.rpow_nonneg hr_pos.le a)

private lemma openSpanNumber_le_of_subset_of_dist_add
    {Y : Type*} (d₀ d₁ : PseudoMetricSpace Y) {A B : Set Y} (hAB : A ⊆ B)
    (r₀ r₁ : ℝ) (hdist : ∀ x ∈ B, ∀ y ∈ B, @dist Y d₀.toDist x y ≤ @dist Y d₁.toDist x y + r₁) :
    @Metric.openSpanNumber Y d₀ (2 * (r₀ + r₁)) A ≤ @Metric.openSpanNumber Y d₁ r₀ B := by
  classical
  rw [@Metric.openSpanNumber_def Y d₁]; simp only [le_iInf_iff]; intro E hEB hE_span
  let P : Set Y := {z ∈ E | ∃ a ∈ A, @dist Y d₁.toDist a z < r₀}
  let witness : P → Y := fun z ↦ z.2.2.choose
  let E' : Set Y := Set.range witness
  have hE'_sub : E' ⊆ A := by rintro _ ⟨z, rfl⟩; exact z.2.2.choose_spec.1
  have hE'_span : @Metric.IsOpenSpanning Y d₀ (2 * (r₀ + r₁)) A E' := by
    intro φ hφA; obtain ⟨z, hzE, hφz⟩ := hE_span φ (hAB hφA)
    let zp : P := ⟨z, hzE, φ, hφA, hφz⟩; refine ⟨witness zp, ⟨zp, rfl⟩, ?_⟩
    have h1 := hdist φ (hAB hφA) z (hEB hzE)
    have h2 := hdist (witness zp) (hAB zp.2.2.choose_spec.1) z (hEB hzE)
    have htri := @dist_triangle Y d₀ φ z (witness zp)
    have hcomm : @dist Y d₀.toDist z (witness zp) = @dist Y d₀.toDist (witness zp) z :=
      @dist_comm Y d₀ _ _
    have hw : @dist Y d₁.toDist (witness zp) z < r₀ := zp.2.2.choose_spec.2
    linarith
  calc
    @Metric.openSpanNumber Y d₀ (2 * (r₀ + r₁)) A ≤ E'.encard :=
      @Metric.IsOpenSpanning.openSpanNumber_le_encard Y d₀ (2 * (r₀ + r₁)) A E' hE'_sub hE'_span
    _ ≤ P.encard := by
      change (Set.range witness).encard ≤ P.encard; rw [← Set.image_univ]
      exact (Set.encard_image_le witness Set.univ).trans (by simp)
    _ ≤ E.encard := Set.encard_le_encard (fun _ hz ↦ hz.1)

private lemma logOpenSpanNumber_le_of_openSpanNumber_le'
    {Y : Type*} (d₀ d₁ : PseudoMetricSpace Y) {r₀ r₁ : ℝ} {A B : Set Y}
    (h : @Metric.openSpanNumber Y d₀ r₀ A ≤ @Metric.openSpanNumber Y d₁ r₁ B) :
    @logOpenSpanNumber Y d₀ r₀ A ≤ @logOpenSpanNumber Y d₁ r₁ B := by
  rw [@logOpenSpanNumber_def Y d₀, @logOpenSpanNumber_def Y d₁]; dsimp only
  split_ifs with h0 h1 h2 htop h3 h4 h5 h6
  · exact le_rfl
  · exact bot_le
  · exact bot_le
  · exfalso; rw [h3] at h; exact h0 (le_bot_iff.mp h)
  · exact le_rfl
  · exfalso; rw [htop] at h; exact h4 (top_le_iff.mp h)
  · exfalso; rw [h5] at h; exact h0 (le_bot_iff.mp h)
  · exact le_top
  · exact EReal.coe_le_coe (Real.log_le_log
      (Nat.cast_pos.mpr (ENat.toNat_pos h0 htop)) (Nat.cast_le.mpr (ENat.toNat_le_toNat h h6)))

@[instance_reducible] private noncomputable def truncOrbitPseudoMetric
    {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (ρ : PseudoMetricSpace X) (g : ℕ → Γ) (M : ℕ) : PseudoMetricSpace X where
  dist x y := ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) * @dist X ρ.toDist (g k • x) (g k • y)
  dist_self x := by simp
  dist_comm x y := by simp [@dist_comm X ρ]
  dist_triangle x y z := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (@dist_triangle X ρ _ _ _) (by positivity)

private lemma lpAvgDist_sum_orbit_le
    {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (ρ : PseudoMetricSpace X) (g : ℕ → Γ) (d : ℕ) {q : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ⊤)
    (φ ψ : Fin d → X) (M : ℕ) :
    @Metric.lpAvgDist X (truncOrbitPseudoMetric ρ g M) d q φ ψ ≤
      ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) *
        @Metric.lpAvgDist X ρ d q (fun v ↦ g k • φ v) (fun v ↦ g k • ψ v) := by
  have hq_real_pos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one (ENNReal.toReal_mono hq_top hq)
  induction M with
  | zero =>
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · rw [@Metric.lpAvgDist_zero_dim X (truncOrbitPseudoMetric ρ g 0)]; simp
    · rw [@Metric.lpAvgDist_of_one_le_ne_top X (truncOrbitPseudoMetric ρ g 0) d hd_pos q hq hq_top]
      change ((∑ v : Fin d, (∑ k ∈ Finset.range 0, _) ^ q.toReal) / (d : ℝ)) ^ (1 / q.toReal) ≤ 0
      simp [Real.zero_rpow hq_real_pos.ne', Real.zero_rpow (inv_ne_zero hq_real_pos.ne')]
  | succ M ih =>
    let d_term : PseudoMetricSpace X :=
      { dist := fun x y : X ↦ (1 / 2 : ℝ) ^ (M + 1) * @dist X ρ.toDist (g M • x) (g M • y)
        dist_self := fun x ↦ by simp
        dist_comm := fun x y ↦ by simp [@dist_comm X ρ]
        dist_triangle := fun x y z ↦ by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (@dist_triangle X ρ _ _ _) (by positivity) }
    have hsplit_d : ∀ x y : X, @dist X (truncOrbitPseudoMetric ρ g (M + 1)).toDist x y ≤
        @dist X (truncOrbitPseudoMetric ρ g M).toDist x y + @dist X d_term.toDist x y :=
      fun x y ↦ by
        change (∑ k ∈ Finset.range (M + 1), _) ≤
          (∑ k ∈ Finset.range M, _) + (1 / 2 : ℝ) ^ (M + 1) * @dist X ρ.toDist (g M • x) (g M • y)
        rw [Finset.sum_range_succ]
    have hterm_scale : @Metric.lpAvgDist X d_term d q φ ψ ≤ (1 / 2 : ℝ) ^ (M + 1) *
        @Metric.lpAvgDist X ρ d q (fun v ↦ g M • φ v) (fun v ↦ g M • ψ v) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · rw [@Metric.lpAvgDist_zero_dim X d_term, @Metric.lpAvgDist_zero_dim X ρ, mul_zero]
      · rw [@Metric.lpAvgDist_of_one_le_ne_top X d_term d hd_pos q hq hq_top,
          @Metric.lpAvgDist_of_one_le_ne_top X ρ d hd_pos q hq hq_top]
        change ((∑ v : Fin d, ((1 / 2 : ℝ) ^ (M + 1) *
          @dist X ρ.toDist (g M • φ v) (g M • ψ v)) ^ q.toReal) / (d : ℝ)) ^ (1 / q.toReal) ≤ _
        have hc_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
        have hsum_nn : 0 ≤ ∑ v : Fin d, @dist X ρ.toDist (g M • φ v) (g M • ψ v) ^ q.toReal :=
          Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (@dist_nonneg X ρ _ _) _
        simp_rw [Real.mul_rpow hc_nn (@dist_nonneg X ρ _ _)]
        rw [← Finset.mul_sum, mul_div_assoc,
          Real.mul_rpow (Real.rpow_nonneg hc_nn _) (div_nonneg hsum_nn (Nat.cast_nonneg d)),
          ← Real.rpow_mul hc_nn, mul_one_div_cancel hq_real_pos.ne', Real.rpow_one]
    have hadd := @Metric.lpAvgDist_le_add_of_dist_le_add X (truncOrbitPseudoMetric ρ g (M + 1))
      (truncOrbitPseudoMetric ρ g M) d_term hsplit_d d q hq φ ψ
    rw [Finset.sum_range_succ]; linarith

private lemma soficScaleEntropy_top_rpow_le_one_add_binEntropy
    {Γ : Type*} [Group Γ] {X : Type*} [tX : TopologicalSpace X] [CompactSpace X] [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (m' : MetricSpace X)
    (hm' : m'.toUniformSpace.toTopologicalSpace = tX)
    {α ε : ℝ} (hε : 0 < ε) (hθ_le : ε ^ (1 - α) ≤ 1 / 2) :
    soficScaleEntropy S m'.toPseudoMetricSpace ⊤ le_top (ε ^ α) ≤
      soficScaleEntropy S m'.toPseudoMetricSpace 1 le_rfl (ε / 2) +
        (((Real.binEntropy (ε ^ (1 - α)) + (ε ^ (1 - α)) *
          Real.log ((@Metric.openSpanNumber X m'.toPseudoMetricSpace
            (ε ^ α / 2) Set.univ).toNat : ℝ)) : ℝ) : EReal) := by
  let pm' := m'.toPseudoMetricSpace
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · refine (soficScaleEntropy_le_limsup S pm' ⊤ le_top (ε ^ α)
      (Finset.singleton_nonempty 1) zero_lt_one).trans ?_
    have hcongr : (fun i : ℕ ↦ @logOpenSpanNumber (Fin (S.deg i) → X)
        (@Metric.lpAvgPseudoMetricSpace X pm' (S.deg i) ⊤ le_top)
        (ε ^ α) (soficMicrostateSet pm' {1} 1 (S.map i)) / ((S.deg i : ℕ) : EReal))
        =ᶠ[Filter.atTop] (fun _ : ℕ ↦ (⊥ : EReal)) := by
      filter_upwards [S.eventually_deg_pos] with i hdeg
      have hemp : soficMicrostateSet pm' {1} 1 (S.map i) = ∅ :=
        Set.eq_empty_of_forall_notMem fun φ _ ↦ IsEmpty.elim hEmpty (φ ⟨0, hdeg⟩)
      rw [hemp, @logOpenSpanNumber_empty (Fin (S.deg i) → X)
        (@Metric.lpAvgPseudoMetricSpace X pm' (S.deg i) ⊤ le_top)]
      exact EReal.bot_div_of_pos_ne_top (by exact_mod_cast hdeg) (EReal.coe_ne_top _)
    rw [Filter.limsup_congr hcongr, limsup_const]; exact bot_le
  · let θ : ℝ := ε ^ (1 - α)
    have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hε _
    have hεα_pos : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
    have hcomp_m' : @IsCompact X pm'.toUniformSpace.toTopologicalSpace Set.univ := by
      change @IsCompact X m'.toUniformSpace.toTopologicalSpace Set.univ
      rw [hm']; exact @isCompact_univ X tX _
    have hcov_ne_top : @Metric.openSpanNumber X pm' (ε ^ α / 2) (Set.univ : Set X) ≠ ⊤ :=
      @Metric.openSpanNumber_ne_top_of_totallyBounded X pm' (ε ^ α / 2) _ (half_pos hεα_pos)
        (@IsCompact.totallyBounded X pm'.toUniformSpace Set.univ hcomp_m')
    let cov : ℕ := (@Metric.openSpanNumber X pm' (ε ^ α / 2) Set.univ).toNat
    have hcov_ge1 : (1 : ℝ) ≤ (cov : ℝ) := by
      have h1 : (1 : ℕ∞) ≤ @Metric.openSpanNumber X pm' (ε ^ α / 2) Set.univ :=
        @Metric.one_le_openSpanNumber X pm' (ε ^ α / 2) _ Set.univ_nonempty (half_pos hεα_pos)
      exact_mod_cast ENat.toNat_pos (zero_lt_one.trans_le h1).ne' hcov_ne_top
    have hcov_pos : (0 : ℝ) < (cov : ℝ) := zero_lt_one.trans_le hcov_ge1
    let c_err : ℝ := Real.binEntropy θ + θ * Real.log (cov : ℝ)
    have hdeg_err : Tendsto (fun i : ℕ ↦ Real.log ((S.deg i : ℝ) + 1) / (S.deg i : ℝ))
        Filter.atTop (nhds 0) := by
      have h_real : Tendsto (fun x : ℝ ↦ Real.log (x + 1) / x) Filter.atTop (nhds 0) := by
        have hbase : Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have h1 := hbase.comp (tendsto_atTop_add_const_right Filter.atTop 1 tendsto_id)
        have h2 : Tendsto (fun x : ℝ ↦ (x + 1) / x) Filter.atTop (nhds 1) := by
          have hinv : Tendsto (fun x : ℝ ↦ 1 + x⁻¹) Filter.atTop (nhds (1 + 0)) :=
            tendsto_const_nhds.add tendsto_inv_atTop_zero
          rw [add_zero] at hinv; refine hinv.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']
        have hprod := h1.mul h2; rw [zero_mul] at hprod; refine hprod.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        dsimp [Function.comp_def]; field_simp [hx.ne', (show x + 1 ≠ 0 by linarith)]
      exact h_real.comp (tendsto_natCast_atTop_atTop.comp S.tendsto_deg)
    have h_each : ∀ (F : Finset Γ) (_ : F.Nonempty) (δ : ℝ) (_ : 0 < δ),
        soficScaleEntropy S pm' ⊤ le_top (ε ^ α) ≤ Filter.limsup (fun i : ℕ ↦
          @logOpenSpanNumber (Fin (S.deg i) → X)
            (@Metric.lpAvgPseudoMetricSpace X pm' (S.deg i) 1 le_rfl)
            (ε / 2) (soficMicrostateSet pm' F δ (S.map i)) / ((S.deg i : ℕ) : EReal))
          Filter.atTop + (c_err : EReal) := by
      intro F hF δ hδ
      let u : ℕ → EReal := fun i ↦ @logOpenSpanNumber (Fin (S.deg i) → X)
        (@Metric.lpAvgPseudoMetricSpace X pm' (S.deg i) 1 le_rfl)
        (ε / 2) (soficMicrostateSet pm' F δ (S.map i)) / ((S.deg i : ℕ) : EReal)
      let e : ℕ → EReal := fun i ↦
        ((Real.log ((S.deg i : ℝ) + 1) / (S.deg i : ℝ) + c_err : ℝ) : EReal)
      have he_tend : Tendsto e Filter.atTop (nhds (c_err : EReal)) :=
        EReal.tendsto_coe.mpr (by simpa using hdeg_err.add (tendsto_const_nhds (x := c_err)))
      have hpt : ∀ᶠ i in Filter.atTop, @logOpenSpanNumber (Fin (S.deg i) → X)
          (@Metric.lpAvgPseudoMetricSpace X pm' (S.deg i) ⊤ le_top)
          (ε ^ α) (soficMicrostateSet pm' F δ (S.map i)) / ((S.deg i : ℕ) : EReal) ≤
          u i + e i := by
        filter_upwards [S.eventually_deg_pos] with i hi_deg
        let mu1 := @Metric.lpAvgPseudoMetricSpace X pm' (S.deg i) 1 le_rfl
        let muInf := @Metric.lpAvgPseudoMetricSpace X pm' (S.deg i) ⊤ le_top
        let A_i := soficMicrostateSet pm' F δ (S.map i)
        let n1 := @Metric.openSpanNumber (Fin (S.deg i) → X) mu1 (ε / 2) A_i
        let nInf := @Metric.openSpanNumber (Fin (S.deg i) → X) muInf (ε ^ α) A_i
        let cU := @Metric.openSpanNumber X pm' (ε ^ α / 2) Set.univ
        have hd_pos : (0 : ℝ) < (S.deg i : ℝ) := Nat.cast_pos.mpr hi_deg
        have hd_epos : (0 : EReal) < ((S.deg i : ℕ) : EReal) := by exact_mod_cast hi_deg
        rcases A_i.eq_empty_or_nonempty with hA_empty | hA_ne
        · change @logOpenSpanNumber (Fin (S.deg i) → X) muInf (ε ^ α) A_i /
            ((S.deg i : ℕ) : EReal) ≤ u i + e i
          rw [hA_empty, @logOpenSpanNumber_empty (Fin (S.deg i) → X) muInf (ε ^ α),
            EReal.bot_div_of_pos_ne_top hd_epos (EReal.coe_ne_top _)]; exact bot_le
        · by_cases h1_top : n1 = ⊤
          · have hu_top : u i = ⊤ := by
              change @logOpenSpanNumber (Fin (S.deg i) → X) mu1 (ε / 2) A_i /
                ((S.deg i : ℕ) : EReal) = ⊤
              rw [@logOpenSpanNumber_def (Fin (S.deg i) → X) mu1]; dsimp only
              rw [ite_eq_right_iff.mpr
                  (fun h0 ↦ absurd h1_top (by dsimp [n1]; rw [h0]; exact ENat.zero_ne_top)),
                ite_eq_left_iff.mpr (fun hnt ↦ absurd h1_top hnt)]
              exact EReal.top_div_of_pos_ne_top hd_epos (EReal.coe_ne_top _)
            rw [hu_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
          · have hθ_eta : ε / 2 ≤ θ * (ε ^ α / 2) := by
              have hprod : θ * ε ^ α = ε := by
                dsimp [θ]; rw [← Real.rpow_add hε, sub_add_cancel, Real.rpow_one]
              linarith [show θ * (ε ^ α / 2) = (θ * ε ^ α) / 2 by ring]
            have hsp : nInf ≤ n1 *
                ∑ j ∈ Finset.range (Nat.floor (θ * ((S.deg i : ℕ) : ℝ)) + 1),
                  ((S.deg i).choose j : ℕ∞) * cU ^ j := by
              have h := @Metric.openSpanNumber_lpAvg_top_le_sparse X pm'
                (S.deg i) A_i (ε / 2) (ε ^ α / 2) θ (half_pos hεα_pos) hθ_pos.le hθ_eta
              rwa [show 2 * (ε ^ α / 2) = ε ^ α by ring] at h
            have hpow_ne_top : ∀ j : ℕ, cU ^ j ≠ ⊤ := fun j ↦ WithTop.pow_ne_top hcov_ne_top
            have hpow_toNat : ∀ j : ℕ, (cU ^ j).toNat = cov ^ j := fun j ↦
              Nat.recOn j (by simp) fun j ih ↦ by rw [pow_succ, ENat.toNat_mul, ih, pow_succ]
            have hsum_ne_top : ∀ s : Finset ℕ,
                (∑ j ∈ s, ((S.deg i).choose j : ℕ∞) * cU ^ j) ≠ ⊤ := fun s ↦
              Finset.induction_on s (by simp) fun a s ha ih ↦ by
                rw [Finset.sum_insert ha]; exact WithTop.add_ne_top.mpr
                  ⟨WithTop.mul_ne_top (ENat.natCast_ne_top _) (hpow_ne_top a), ih⟩
            have hS_toNat : ∀ s : Finset ℕ,
                (∑ j ∈ s, ((S.deg i).choose j : ℕ∞) * cU ^ j).toNat =
                ∑ j ∈ s, (S.deg i).choose j * cov ^ j := fun s ↦
              Finset.induction_on s (by simp) fun a s ha ih ↦ by
                simp only [Finset.sum_insert ha]
                have h1 : (((S.deg i).choose a : ℕ∞) * cU ^ a) ≠ ⊤ :=
                  WithTop.mul_ne_top (ENat.natCast_ne_top _) (hpow_ne_top a)
                rw [ENat.toNat_add h1 (hsum_ne_top s), ih, ENat.toNat_mul, ENat.toNat_natCast,
                  hpow_toNat]
            have htoNat : nInf.toNat ≤ n1.toNat *
                ∑ j ∈ Finset.range (Nat.floor (θ * ((S.deg i : ℕ) : ℝ)) + 1),
                  (S.deg i).choose j * cov ^ j := by
              have h := ENat.toNat_le_toNat hsp (WithTop.mul_ne_top h1_top (hsum_ne_top _))
              rwa [ENat.toNat_mul, hS_toNat] at h
            have hinf_ne0 : nInf ≠ 0 := (zero_lt_one.trans_le
              (@Metric.one_le_openSpanNumber (Fin (S.deg i) → X) muInf
                (ε ^ α) A_i hA_ne hεα_pos)).ne'
            have hinf_ne_top : nInf ≠ ⊤ :=
              ne_top_of_le_ne_top (WithTop.mul_ne_top h1_top (hsum_ne_top _)) hsp
            have h1_ne0 : n1 ≠ 0 := (zero_lt_one.trans_le
              (@Metric.one_le_openSpanNumber (Fin (S.deg i) → X) mu1
                (ε / 2) A_i hA_ne (half_pos hε))).ne'
            have h1_pos : (0 : ℝ) < (n1.toNat : ℝ) :=
              Nat.cast_pos.mpr (ENat.toNat_pos h1_ne0 h1_top)
            have hinf_pos : (0 : ℝ) < (nInf.toNat : ℝ) :=
              Nat.cast_pos.mpr (ENat.toNat_pos hinf_ne0 hinf_ne_top)
            have hcast_le : (nInf.toNat : ℝ) ≤ (n1.toNat : ℝ) *
                (((S.deg i : ℝ) + 1) * Real.exp ((S.deg i : ℝ) * Real.binEntropy θ) *
                  (cov : ℝ) ^ (θ * (S.deg i : ℝ))) :=
              (by exact_mod_cast htoNat : (nInf.toNat : ℝ) ≤ (n1.toNat : ℝ) *
                  ∑ j ∈ Finset.range (Nat.floor (θ * ((S.deg i : ℕ) : ℝ)) + 1),
                    ((S.deg i).choose j : ℝ) * (cov : ℝ) ^ j).trans
                (mul_le_mul_of_nonneg_left
                  (Metric.sum_choose_mul_pow_le_of_binEntropy hi_deg hθ_pos.le hθ_le hcov_ge1)
                  h1_pos.le)
            have hlog_real : Real.log (nInf.toNat : ℝ) / (S.deg i : ℝ) ≤
                Real.log (n1.toNat : ℝ) / (S.deg i : ℝ) +
                (Real.log ((S.deg i : ℝ) + 1) / (S.deg i : ℝ) + c_err) := by
              have hlog_mono := Real.log_le_log hinf_pos hcast_le
              rw [Real.log_mul h1_pos.ne' (by positivity),
                Real.log_mul (by positivity) (Real.rpow_pos_of_pos hcov_pos _).ne',
                Real.log_mul (by positivity) (Real.exp_ne_zero _),
                Real.log_exp, Real.log_rpow hcov_pos] at hlog_mono
              have hdiv := div_le_div_of_nonneg_right hlog_mono hd_pos.le; dsimp [c_err]
              have heq : (Real.log (n1.toNat : ℝ) +
                  (Real.log ((S.deg i : ℝ) + 1) + (S.deg i : ℝ) * Real.binEntropy θ +
                    θ * (S.deg i : ℝ) * Real.log (cov : ℝ))) / (S.deg i : ℝ) =
                  Real.log (n1.toNat : ℝ) / (S.deg i : ℝ) +
                  (Real.log ((S.deg i : ℝ) + 1) / (S.deg i : ℝ) +
                    (Real.binEntropy θ + θ * Real.log (cov : ℝ))) := by
                field_simp [hd_pos.ne']; ring
              linarith
            have hlhs_eq : @logOpenSpanNumber (Fin (S.deg i) → X) muInf (ε ^ α) A_i /
                ((S.deg i : ℕ) : EReal) =
                ((Real.log (nInf.toNat : ℝ) / (S.deg i : ℝ) : ℝ) : EReal) := by
              rw [@logOpenSpanNumber_eq_coe_toNat _ muInf (ε ^ α) A_i hinf_ne0 hinf_ne_top,
                ← EReal.coe_natCast, ← EReal.coe_div]
            have hu_eq : u i = ((Real.log (n1.toNat : ℝ) / (S.deg i : ℝ) : ℝ) : EReal) := by
              change @logOpenSpanNumber (Fin (S.deg i) → X) mu1 (ε / 2) A_i /
                ((S.deg i : ℕ) : EReal) = _
              rw [@logOpenSpanNumber_eq_coe_toNat _ mu1 (ε / 2) A_i h1_ne0 h1_top,
                ← EReal.coe_natCast, ← EReal.coe_div]
            change @logOpenSpanNumber (Fin (S.deg i) → X) muInf (ε ^ α) A_i /
              ((S.deg i : ℕ) : EReal) ≤ u i + e i
            rw [hlhs_eq, hu_eq]; dsimp [e]; rw [← EReal.coe_add]; exact EReal.coe_le_coe hlog_real
      have hlim1 := (soficScaleEntropy_le_limsup S pm' ⊤ le_top (ε ^ α) hF hδ).trans
        (Filter.limsup_le_limsup hpt)
      have hlim2 := EReal.limsup_add_le (u := u) (v := e)
        (Or.inr (by rw [he_tend.limsup_eq]; exact EReal.coe_ne_top _))
        (Or.inr (by rw [he_tend.limsup_eq]; exact EReal.coe_ne_bot _))
      rw [he_tend.limsup_eq] at hlim2; exact hlim1.trans hlim2
    rw [ereal_le_add_coe_iff]; conv_rhs => rw [soficScaleEntropy_def]
    simp only [le_iInf_iff]; intro F hF δ hδ
    exact ereal_le_add_coe_iff.mp (h_each F hF δ hδ)

private lemma exists_compatible_metric_le_lowerSoficMetricMeanDim
    {Γ : Type*} [Group Γ] (X : Type*) [tX : TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (S : Group.SoficApproxSeq Γ) {ρ : PseudoMetricSpace X}
    (hρ : IsDynamicallyGenerating Γ ρ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ∃ (m : MetricSpace X) (_ : m.toUniformSpace.toTopologicalSpace = tX),
      lowerSoficMetricMeanDim S m.toPseudoMetricSpace p hp ≤
        lowerSoficMetricMeanDim S ρ p hp := by
  classical
  let m₀ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let pm0 := m₀.toPseudoMetricSpace
  have hm₀ : m₀.toUniformSpace.toTopologicalSpace = tX := rfl
  have hm₀_gen : IsDynamicallyGenerating Γ pm0 :=
    isDynamicallyGenerating_of_compatible_metric Γ m₀ hm₀
  rcases subsingleton_or_nontrivial X with hSub | hNon
  · have hd : ∀ x y : X, @dist X pm0.toDist x y ≤ @dist X ρ.toDist x y := fun x y ↦ by
      rw [Subsingleton.elim x y, @dist_self X pm0, @dist_self X ρ]
    exact ⟨m₀, hm₀, lowerSoficMetricMeanDim_le_of_dist_le S hm₀_gen hρ hd p hp⟩
  · choose K η hK_ne hη_pos hK_uc using
      fun n : ℕ ↦ exists_finset_pos_of_isDynamicallyGenerating hm₀_gen hρ
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    obtain ⟨g, hg_range⟩ := (Set.countable_iUnion fun n ↦ (K n).countable_toSet).exists_eq_range
      ⟨(hK_ne 0).choose, Set.mem_iUnion.mpr ⟨0, (hK_ne 0).choose_spec⟩⟩
    have hcont_ρ : Continuous (fun p : X × X ↦ @dist X ρ.toDist p.1 p.2) :=
      TopologicalSpace.isContinuousPseudometric_iff.mp hρ.isContinuousPseudometric
    let f : ℕ → X → X → ℝ := fun k x y ↦ min 1 (@dist X ρ.toDist (g k • x) (g k • y))
    obtain ⟨m, hm, hm_eq⟩ := compatibleMetricOfSeries f
      (fun _ _ _ ↦ le_min zero_le_one (@dist_nonneg X ρ _ _)) (fun _ _ _ ↦ min_le_left _ _)
      (fun _ _ ↦ by simp only [f, @dist_self X ρ, min_eq_right zero_le_one])
      (fun _ _ _ ↦ by simp only [f, @dist_comm X ρ])
      (fun k x y z ↦ min_one_dist_triangle _ _ _
        (@dist_nonneg X ρ _ _) (@dist_nonneg X ρ _ _) (@dist_triangle X ρ _ _ _))
      (fun {x y} hxy ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt ((@dist_pos X m₀ x y).mpr hxy)
        have hex : ∃ γ ∈ K n, η n ≤ @dist X ρ.toDist (γ • x) (γ • y) := by
          by_contra hall; push Not at hall; linarith [hK_uc n x y hall]
        obtain ⟨γ, hγK, hγ_ge⟩ := hex
        obtain ⟨k, rfl⟩ := hg_range ▸ Set.mem_iUnion.mpr ⟨n, hγK⟩
        exact ⟨k, lt_min zero_lt_one (lt_of_lt_of_le (hη_pos n) hγ_ge)⟩)
      (fun k ↦ continuous_const.min (hcont_ρ.comp
        (((continuous_const_smul (g k)).comp continuous_fst).prodMk
          ((continuous_const_smul (g k)).comp continuous_snd))))
    let pm := m.toPseudoMetricSpace
    have hm_gen : IsDynamicallyGenerating Γ pm :=
      isDynamicallyGenerating_of_compatible_metric Γ m hm
    by_cases hempty_ρ : HasEmptySoficModels S ρ
    · have hempty_m : HasEmptySoficModels S pm :=
        (hasEmptySoficModels_iff_of_isDynamicallyGenerating S hm_gen hρ).mpr hempty_ρ
      exact ⟨m, hm, by rw [lowerSoficMetricMeanDim_eq_bot_of_hasEmptySoficModels S pm p hp hempty_m,
        lowerSoficMetricMeanDim_eq_bot_of_hasEmptySoficModels S ρ p hp hempty_ρ]⟩
    · have hempty_m : ¬ HasEmptySoficModels S pm :=
        fun h ↦ hempty_ρ ((hasEmptySoficModels_iff_of_isDynamicallyGenerating S hm_gen hρ).mp h)
      obtain ⟨M_ρ, hM1, hM_ρ⟩ := exists_upper_dist_bound_of_compact hρ.isContinuousPseudometric
      have hM_pos : 0 < M_ρ := lt_of_lt_of_le zero_lt_one hM1
      have hgeom_half : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
        summable_geometric_two.comp_injective (add_left_injective 1)
      have htsum_half_one : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
        have hshift : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) =
            (1 / 2 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by simp_rw [pow_succ']; exact tsum_mul_left
        linarith [tsum_geometric_two]
      have hscale_fin : ∀ {q : ℝ≥0∞} (hq : 1 ≤ q) (_ : q ≠ ⊤) {ε : ℝ}, 0 < ε →
          soficScaleEntropy S pm q hq ε ≤ soficScaleEntropy S ρ q hq (ε / 16) := by
        intro q hq hq_top ε hε; conv_rhs => rw [soficScaleEntropy_def]
        simp only [le_iInf_iff]; intro F hF δ hδ
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ε / 8)
          (by norm_num : (1 / 2 : ℝ) < 1)
        let K_N : Finset Γ := (Finset.range (N + 1)).image g
        let F' : Finset Γ := F ∪ K_N ∪ K_N * F
        have hF' : F'.Nonempty := hF.mono (Finset.subset_union_left.trans Finset.subset_union_left)
        have hq_real_pos : 0 < q.toReal :=
          lt_of_lt_of_le zero_lt_one (ENNReal.toReal_mono hq_top hq)
        let δ' : ℝ :=
          min (min 1 (δ / 2)) (min (ε / (16 * M_ρ)) ((ε / (16 * M_ρ)) ^ (q.toReal / 2)))
        have hδ' : 0 < δ' := lt_min (lt_min zero_lt_one (half_pos hδ))
          (lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
        have hδ'_err : ∀ {d : ℕ} {φ ψ : Fin d → X},
            @Metric.lpAvgDist X ρ d 2 φ ψ < δ' → @Metric.lpAvgDist X ρ d q φ ψ < ε / 16 := by
          intro d φ ψ hlp2
          have hεM_le : ε / (16 * M_ρ) ≤ ε / 16 :=
            div_le_div_of_nonneg_left hε.le (by positivity) (by nlinarith)
          by_cases hq2 : q ≤ 2
          · refine (@Metric.lpAvgDist_le_two_of_le_two X ρ d q hq hq2 φ ψ).trans_lt ?_
            exact hlp2.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans hεM_le)
          · push Not at hq2
            have hbound := @Metric.lpAvgDist_le_rpow_two_of_bounded X ρ d q hq2.le hq_top M_ρ
              hM_pos.le hM_ρ φ ψ
            have hpow_le := Real.rpow_lt_rpow (@Metric.lpAvgDist_nonneg X ρ d 2 φ ψ) hlp2
              (by positivity : 0 < 2 / q.toReal)
            have hδ'_rpow := Real.rpow_le_rpow hδ'.le
              ((min_le_right _ _).trans (min_le_right _ _)) (by positivity : 0 ≤ 2 / q.toReal)
            rw [← Real.rpow_mul (by positivity),
              show (q.toReal / 2) * (2 / q.toReal) = 1 by field_simp [hq_real_pos.ne'],
              Real.rpow_one] at hδ'_rpow
            have hM_rpow_le : M_ρ ^ (1 - 2 / q.toReal) ≤ M_ρ :=
              (Real.rpow_le_rpow_of_exponent_le hM1 (sub_le_self 1 (by positivity))).trans_eq
                (Real.rpow_one M_ρ)
            have hmul := mul_le_mul hM_rpow_le hδ'_rpow (by positivity) hM_pos.le
            have hlt := mul_lt_mul_of_pos_left hpow_le
              (Real.rpow_pos_of_pos hM_pos (1 - 2 / q.toReal))
            have heq : M_ρ * (ε / (16 * M_ρ)) = ε / 16 := by field_simp [hM_pos.ne']
            linarith
        obtain ⟨F'', δ'', hF'', hδ'', hsub⟩ := hayes_microstate_containment S hρ hm_gen F' hδ'
        refine (soficScaleEntropy_le_limsup S pm q hq ε hF'' hδ'').trans
          (Filter.limsup_le_limsup ?_)
        filter_upwards [S.eventually_deg_pos, hsub] with i hi_deg hi_sub
        let mu_m := @Metric.lpAvgPseudoMetricSpace X pm (S.deg i) q hq
        let mu_rho := @Metric.lpAvgPseudoMetricSpace X ρ (S.deg i) q hq
        let A_i := soficMicrostateSet pm F'' δ'' (S.map i)
        let B_i := soficMicrostateSet ρ F' δ' (S.map i)
        let d_trunc := truncOrbitPseudoMetric ρ g (N + 1)
        have hm_pt : ∀ x y : X, @dist X pm.toDist x y ≤ @dist X d_trunc.toDist x y + ε / 8 := by
          intro x y
          change @dist X m.toDist x y ≤ (∑ k ∈ Finset.range (N + 1),
            (1 / 2 : ℝ) ^ (k + 1) * @dist X ρ.toDist (g k • x) (g k • y)) + ε / 8
          rw [hm_eq x y]
          have htail := tsum_half_pow_mul_le_sum_range_add (f := fun k ↦ f k x y)
            (fun k ↦ le_min zero_le_one (@dist_nonneg X ρ _ _))
            (fun k ↦ min_le_left _ _) (N + 1)
          have hhead_le : (∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (k + 1) * f k x y) ≤
              ∑ k ∈ Finset.range (N + 1),
                (1 / 2 : ℝ) ^ (k + 1) * @dist X ρ.toDist (g k • x) (g k • y) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          have hpow_le : (1 / 2 : ℝ) ^ (N + 1) ≤ ε / 8 := by
            have : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N := by
              rw [pow_succ']; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) N]
            linarith
          linarith
        have hpair_dist : ∀ φ ∈ B_i, ∀ ψ ∈ B_i,
            @Metric.lpAvgDist X pm (S.deg i) q φ ψ ≤
              @Metric.lpAvgDist X ρ (S.deg i) q φ ψ + 3 * ε / 8 := by
          intro φ hφB ψ hψB; rw [mem_soficMicrostateSet_iff] at hφB hψB
          have hk_dist : ∀ k ∈ Finset.range (N + 1),
              @Metric.lpAvgDist X ρ (S.deg i) q (fun v ↦ g k • φ v) (fun v ↦ g k • ψ v) ≤
                @Metric.lpAvgDist X ρ (S.deg i) q φ ψ + ε / 8 := by
            intro k hk
            have hgkF' : g k ∈ F' :=
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g hk))
            have hφ_err : @Metric.lpAvgDist X ρ (S.deg i) q
                (fun v ↦ g k • φ v) (φ ∘ S.map i (g k)) < ε / 16 := by
              rw [@Metric.lpAvgDist_comm X ρ]; exact hδ'_err (hφB (g k) hgkF')
            have hψ_err : @Metric.lpAvgDist X ρ (S.deg i) q
                (ψ ∘ S.map i (g k)) (fun v ↦ g k • ψ v) < ε / 16 := hδ'_err (hψB (g k) hgkF')
            have htri1 := @Metric.lpAvgDist_triangle X ρ (S.deg i) q hq
              (fun v ↦ g k • φ v) (φ ∘ S.map i (g k)) (fun v ↦ g k • ψ v)
            have htri2 := @Metric.lpAvgDist_triangle X ρ (S.deg i) q hq
              (φ ∘ S.map i (g k)) (ψ ∘ S.map i (g k)) (fun v ↦ g k • ψ v)
            have hperm := @Metric.lpAvgDist_comp_perm X ρ (S.deg i) q φ ψ (S.map i (g k))
            linarith
          have hsum_weights : ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (k + 1) ≤ 1 :=
            (Summable.sum_le_tsum (Finset.range (N + 1)) (fun _ _ ↦ by positivity)
              hgeom_half).trans_eq htsum_half_one
          have hnn : 0 ≤ @Metric.lpAvgDist X ρ (S.deg i) q φ ψ + ε / 8 := by
            have := @Metric.lpAvgDist_nonneg X ρ (S.deg i) q φ ψ; linarith
          have h1 := @Metric.lpAvgDist_le_add_const X pm d_trunc (ε / 8)
            (by positivity) hm_pt (S.deg i) q hq φ ψ
          have h2 := add_le_add_left
            (lpAvgDist_sum_orbit_le ρ g (S.deg i) hq hq_top φ ψ (N + 1)) (ε / 8)
          have h3 : (∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (k + 1) *
              @Metric.lpAvgDist X ρ (S.deg i) q (fun v ↦ g k • φ v) (fun v ↦ g k • ψ v)) ≤
              (∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (k + 1)) *
                (@Metric.lpAvgDist X ρ (S.deg i) q φ ψ + ε / 8) := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun k hk ↦
              mul_le_mul_of_nonneg_left (hk_dist k hk) (by positivity)
          have h4 := mul_le_mul_of_nonneg_right hsum_weights hnn
          linarith
        have hspan_le : @Metric.openSpanNumber (Fin (S.deg i) → X) mu_m ε A_i ≤
            @Metric.openSpanNumber (Fin (S.deg i) → X) mu_rho (ε / 8) B_i := by
          have h := openSpanNumber_le_of_subset_of_dist_add mu_m mu_rho hi_sub (ε / 8)
            (3 * ε / 8) hpair_dist
          rwa [show 2 * (ε / 8 + 3 * ε / 8) = ε by ring] at h
        have hsub_Fδ : B_i ⊆ soficMicrostateSet ρ F δ (S.map i) := by
          intro φ hφ; rw [mem_soficMicrostateSet_iff] at hφ ⊢; intro s hs
          exact (hφ s (Finset.subset_union_left.trans Finset.subset_union_left hs)).trans
            (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ))
        have hspan_Fδ : @Metric.openSpanNumber (Fin (S.deg i) → X) mu_rho (ε / 8) B_i ≤
            @Metric.openSpanNumber (Fin (S.deg i) → X) mu_rho (ε / 16)
              (soficMicrostateSet ρ F δ (S.map i)) := by
          have h := openSpanNumber_le_of_subset_of_dist_add mu_rho mu_rho hsub_Fδ (ε / 16) 0
            (fun x _ y _ ↦ by simp)
          rwa [show 2 * (ε / 16 + 0) = ε / 8 by ring] at h
        exact EReal.div_le_div_right_of_nonneg (by exact_mod_cast hi_deg.le)
          (logOpenSpanNumber_le_of_openSpanNumber_le' mu_m mu_rho (hspan_le.trans hspan_Fδ))
      by_cases hp_top : p = ⊤
      · subst hp_top
        obtain ⟨m', hm', hm'_le, hm'_tame⟩ := exists_tame_compatible_metric_le X m hm
        let pm' := m'.toPseudoMetricSpace
        have hm'_gen : IsDynamicallyGenerating Γ pm' :=
          isDynamicallyGenerating_of_compatible_metric Γ m' hm'
        have hempty_m' : ¬ HasEmptySoficModels S pm' :=
          fun h ↦ hempty_ρ ((hasEmptySoficModels_iff_of_isDynamicallyGenerating S hm'_gen hρ).mp h)
        have h_alpha_bound : ∀ {α : ℝ}, 0 < α → α < 1 →
            lowerSoficMetricMeanDim S pm' ⊤ le_top ≤
              ((α⁻¹ : ℝ) : EReal) * lowerSoficMetricMeanDim S ρ ⊤ le_top := by
          intro α hα0 hα1; have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
          have h64_nhds : Tendsto (fun t : ℝ ↦ 64 * t) (𝓝[>] 0) (𝓝[>] 0) := by
            have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (nhds 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
            rw [tendsto_nhdsWithin_iff]
            exact ⟨by simpa only [mul_zero] using ht0.const_mul (64 : ℝ),
              eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ mul_pos (by norm_num) ht⟩
          have hθ_tend : Tendsto (fun t : ℝ ↦ (64 * t) ^ (1 - α)) (𝓝[>] 0) (nhds 0) :=
            (tendsto_rpow_nhdsGT_zero h1α_pos).comp h64_nhds
          let e_fn : ℝ → ℝ := fun t ↦ Real.binEntropy ((64 * t) ^ (1 - α)) +
            (64 * t) ^ (1 - α) *
              Real.log ((@Metric.openSpanNumber X pm' ((64 * t) ^ α / 2) Set.univ).toNat : ℝ)
          have he_tend : Tendsto e_fn (𝓝[>] 0) (nhds 0) := by
            have hbin : Tendsto (fun t : ℝ ↦ Real.binEntropy ((64 * t) ^ (1 - α)))
                (𝓝[>] 0) (nhds 0) := by
              simpa [Function.comp_def] using (Real.binEntropy_continuous.tendsto 0).comp hθ_tend
            have hr_half : Tendsto (fun t : ℝ ↦ (64 * t) ^ α / 2) (𝓝[>] 0) (𝓝[>] 0) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨by simpa [Function.comp_def] using
                  ((tendsto_rpow_nhdsGT_zero hα0).comp h64_nhds).div_const 2,
                eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
                  half_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) ht) α)⟩
            have hcov : Tendsto (fun t : ℝ ↦ (64 * t) ^ (1 - α) *
                Real.log ((@Metric.openSpanNumber X pm' ((64 * t) ^ α / 2) Set.univ).toNat : ℝ))
                (𝓝[>] 0) (nhds 0) := by
              have hsc := ((hm'_tame ((1 - α) / α) (div_pos h1α_pos hα0)).comp hr_half).const_mul
                ((2 : ℝ) ^ ((1 - α) / α))
              rw [mul_zero] at hsc; refine hsc.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
              have h64t : 0 < 64 * t := mul_pos (by norm_num) ht
              have h64tα : 0 < (64 * t) ^ α := Real.rpow_pos_of_pos h64t α
              dsimp [Function.comp_def]
              rw [Real.div_rpow h64tα.le zero_le_two, ← mul_assoc,
                mul_div_cancel₀ _ (Real.rpow_pos_of_pos zero_lt_two _).ne',
                ← Real.rpow_mul h64t.le, mul_div_cancel₀ _ hα0.ne']
            simpa using hbin.add hcov
          rw [lowerSoficMetricMeanDim_def, lowerSoficMetricMeanDim_def]
          refine liminf_div_log_inv_le_of_eventually_le zero_lt_one
            (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 64) α) hα0
            (fun r hr ↦
              zero_le_soficScaleEntropy_of_not_hasEmptySoficModels S pm' ⊤ le_top hr.1 hempty_m')
            (fun t ht ↦
              zero_le_soficScaleEntropy_of_not_hasEmptySoficModels S ρ ⊤ le_top ht.1 hempty_ρ)
            he_tend ?_
          have hsmall := (hθ_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
            fun _ h ↦ h.le
          filter_upwards [self_mem_nhdsWithin, hsmall] with t (ht : 0 < t) hθ_le
          have h64t : 0 < 64 * t := mul_pos (by norm_num) ht
          rw [(Real.mul_rpow (by norm_num) ht.le).symm]
          have h1 := soficScaleEntropy_top_rpow_le_one_add_binEntropy S m' hm' h64t hθ_le
          have h2 : soficScaleEntropy S pm' 1 le_rfl (64 * t / 2) ≤
              soficScaleEntropy S pm 1 le_rfl (16 * t) := by
            rw [show 64 * t / 2 = 2 * (16 * t) by ring]
            exact soficScaleEntropy_two_mul_le_of_dist_le S hm'_gen hm_gen hm'_le 1 le_rfl _
          have h3 := hscale_fin (q := 1) le_rfl (by norm_num) (by positivity : 0 < 16 * t)
          rw [show 16 * t / 16 = t by ring] at h3
          exact h1.trans (add_le_add_left
            (h2.trans (h3.trans (soficScaleEntropy_le_of_le S ρ le_rfl le_top t))) _)
        refine ⟨m', hm', ?_⟩
        let L_m' := lowerSoficMetricMeanDim S pm' ⊤ le_top
        let L_ρ := lowerSoficMetricMeanDim S ρ ⊤ le_top
        rcases eq_top_or_lt_top L_ρ with htop_ρ | hlt_top_ρ
        · change L_m' ≤ L_ρ; rw [htop_ρ]; exact le_top
        · have hL_ρ_nn := zero_le_lowerSoficMetricMeanDim_of_not_hasEmptySoficModels
            S ρ ⊤ le_top hempty_ρ
          have hL_ρ_eq : L_ρ = (L_ρ.toReal : EReal) :=
            (EReal.coe_toReal hlt_top_ρ.ne (ne_bot_of_le_ne_bot EReal.zero_ne_bot hL_ρ_nn)).symm
          have hlim_seq :
              Tendsto (fun n : ℕ ↦ (((1 - 1 / ((n : ℝ) + 2))⁻¹ * L_ρ.toReal : ℝ) : EReal))
                Filter.atTop (nhds L_ρ) := by
            have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
                fun n ↦ by dsimp [Function.comp_def]; push_cast; ring
            have h2 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
              simpa using tendsto_const_nhds.sub h1
            rw [hL_ρ_eq]
            exact EReal.tendsto_coe.mpr
              (by simpa using (h2.inv₀ one_ne_zero).mul_const L_ρ.toReal)
          refine ge_of_tendsto' hlim_seq fun n ↦ ?_
          have hα0 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
            rw [sub_pos, div_lt_one (by positivity)]; linarith [show (0 : ℝ) ≤ n by positivity]
          have hb := h_alpha_bound hα0 (sub_lt_self 1 (by positivity))
          change L_m' ≤ (((1 - 1 / ((n : ℝ) + 2))⁻¹ : ℝ) : EReal) * L_ρ at hb
          rwa [hL_ρ_eq, ← EReal.coe_mul] at hb
      · refine ⟨m, hm, ?_⟩
        rw [lowerSoficMetricMeanDim_def, lowerSoficMetricMeanDim_def]
        refine liminf_div_log_inv_le_of_eventually_le_const_mul
          zero_lt_one (by norm_num : (0 : ℝ) < 16)
          (fun r hr ↦ zero_le_soficScaleEntropy_of_not_hasEmptySoficModels S pm p hp hr.1 hempty_m)
          (fun t ht ↦ zero_le_soficScaleEntropy_of_not_hasEmptySoficModels S ρ p hp ht.1 hempty_ρ)
          ?_
        filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
        have h := hscale_fin (q := p) hp hp_top (by positivity : 0 < 16 * t)
        rwa [show 16 * t / 16 = t by ring] at h

/-- In `soficMetricMeanDim`, the infimum over dynamically generating continuous pseudometrics
coincides with the infimum over compatible metrics. -/
theorem soficMetricMeanDim_eq_iInf_compatible_metric
    {Γ : Type*} [Group Γ] (X : Type*) [tX : TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (S : Group.SoficApproxSeq Γ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    soficMetricMeanDim X S p hp =
      ⨅ (m : MetricSpace X) (_ : m.toUniformSpace.toTopologicalSpace = tX),
        lowerSoficMetricMeanDim S m.toPseudoMetricSpace p hp := by
  refine le_antisymm (le_iInf₂ fun m hm ↦
    soficMetricMeanDim_le S (isDynamicallyGenerating_of_compatible_metric Γ m hm) p hp) ?_
  rw [soficMetricMeanDim_def]; refine le_iInf₂ fun ρ hρ ↦ ?_
  obtain ⟨m, hm, hle⟩ := exists_compatible_metric_le_lowerSoficMetricMeanDim X S hρ p hp
  exact (iInf₂_le m hm).trans hle

end CompatibleMetrics

end Papers.arxiv_2607_21376
