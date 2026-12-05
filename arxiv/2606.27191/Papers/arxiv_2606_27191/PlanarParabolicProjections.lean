module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27191.GeneralPlaneProjections
public import Papers.arxiv_2606_27191.PlanarDyadicSummation

import PaperLib.MeasureTheory.Geometric.SymbolicFrostman
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Parabolic Orthogonal Projections in $\mathbb{P}^2$ (Theorem 1.2) and Non-Vacuity Witnesses

Complete formalization of Theorem 1.2 (`\label{projn=2}`, `main.tex`, lines 162–168) of
Harris–Mattila under standard Lean axioms, together with joint intended-domain non-vacuity
witnesses in $\mathbb{P}^2$:

1. `projn2_part1_planar`: for Borel $A \subseteq \mathbb{P}^2$ with $\dim A \le 3$,
   $\dim P_V(A) \ge \dim A$ for $\gamma_{3, 2}$-almost every $V \in G(3, 2)$, combining
   `projplanesint_part1` ($\dim A \le 2$) with the Section 6 Fourier energy bound on
   collars $G_\epsilon(3, 2)$ ($2 < \dim A \le 3$).
2. `projn2_part1`, `projn2_part2`, `projn2`: full dichotomy for $m \in \{1, 2\}$ on
   $\mathbb{P}^2$: $\dim P_V(A) \ge \dim A$ a.e. when $\dim A \le m + 1$, and
   $\mathcal{L}^m(P_V(A)) > 0$ a.e. when $\dim A > m + 1$.
3. Non-vacuity witnesses: a compact fractal product in $\mathbb{P}^2$ with
   $2 < \dim A < 3$, and the unit closed ball in $\mathbb{P}^2$ with $\dim A = 4 > 3$.

## Main declarations

- `Papers.arxiv_2606_27191.projn2_part1_planar`: $m = 2$, $\dim A \le 3$ case of Theorem 1.2.
- `Papers.arxiv_2606_27191.projn2_part1`, `Papers.arxiv_2606_27191.projn2_part2`,
  `Papers.arxiv_2606_27191.projn2`: full Theorem 1.2 for $m \in \{1, 2\}$.
- `Papers.arxiv_2606_27191.projn2_part1_witness_fractal`,
  `Papers.arxiv_2606_27191.projn2_part2_witness_ball`: joint intended-domain non-vacuity
  witnesses in $\mathbb{P}^2$ for both branches of Theorem 1.2.

## Source correspondence

- `main.tex` (`arXiv:2606.27191`):
  - Section 1 (`lines 162–168`): Theorem 1.2.
  - Section 6 (`lines 622–631, 794–795`): scaling reduction, exhaustion over
    $G_{1/(m+2)}(3, 2)$, and energy conclusion of the proof of Theorem 1.2.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_27191

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal InnerProductSpace

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)
private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private abbrev Grass32 := projectionGrassmannian (EuclideanSpace ℝ (Fin 3)) 2

/-! ### 1. Proof of Theorem 1.2 -/

section PlanarProjectionTheorem

private lemma isSupportedFiniteMeasure_map_proj {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsSupportedFiniteMeasure B μ)
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsSupportedFiniteMeasure (T '' B) (μ.map T) := by
  obtain ⟨hK_comp, hKB, hμB_pos, hμ_top⟩ := isSupportedFiniteMeasure_iff.mp hμ
  have : IsFiniteMeasure μ := ⟨hμ_top⟩
  have hKc : μ (Measure.support μ)ᶜ = 0 := Measure.measure_compl_support
  have hK_pos : 0 < μ (Measure.support μ) := by
    have heq : μ (Measure.support μ) = μ Set.univ := by
      conv_rhs => rw [← measure_add_measure_compl hK_comp.isClosed.measurableSet]
      rw [hKc, add_zero]
    exact hμB_pos.trans_le ((measure_mono (subset_univ B)).trans_eq heq.symm)
  let K' := T '' Measure.support μ
  have hK'_comp : IsCompact K' := hK_comp.image T.continuous
  have hK'c : (μ.map T) K'ᶜ = 0 := by
    rw [Measure.map_apply T.continuous.measurable hK'_comp.isClosed.measurableSet.compl]
    exact measure_mono_null
      (show T ⁻¹' K'ᶜ ⊆ (Measure.support μ)ᶜ from fun x hx hxm ↦ hx ⟨x, hxm, rfl⟩) hKc
  have hK'_pos : 0 < (μ.map T) K' := by
    rw [Measure.map_apply T.continuous.measurable hK'_comp.isClosed.measurableSet]
    exact hK_pos.trans_le (measure_mono (subset_preimage_image T _))
  have hsupp : Measure.support (μ.map T) ⊆ K' :=
    Measure.support_subset_of_isClosed hK'_comp.isClosed (mem_ae_iff.mpr hK'c)
  exact isSupportedFiniteMeasure_iff.mpr
    ⟨hK'_comp.of_isClosed_subset Measure.isClosed_support hsupp, hsupp.trans (image_mono hKB),
      hK'_pos.trans_le (measure_mono (image_mono hKB)), measure_lt_top (μ.map T) Set.univ⟩

private lemma measurable_parabolicEnergy_map_proj_ppp (s : ℝ)
    (μ : Measure Euc3) [IsFiniteMeasure μ] :
    Measurable fun P : Grass32 ↦ parabolicEnergy s (μ.map P.1) := by
  have hker : Continuous (parabolicKernel (n := 2) s) := by
    rw [show parabolicKernel (n := 2) s = fun u ↦ ENNReal.ofReal (parabolicNorm u) ^ (-s) from
      funext (parabolicKernel_def s)]
    exact ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp (continuous_parabolicNorm 2))
  have hev : Continuous fun p : Grass32 × Euc3 ↦ p.1.1 p.2 :=
    isBoundedBilinearMap_apply.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hmap : Continuous fun p : (Grass32 × Euc3) × Euc3 ↦ p.1.1.1 (p.1.2 - p.2) :=
    hev.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).sub continuous_snd))
  have hm_out : Measurable fun P : Grass32 ↦
      ∫⁻ x, ∫⁻ y, parabolicKernel s (P.1 (x - y)) ∂μ ∂μ :=
    (hker.comp hmap).measurable.lintegral_prod_right'.lintegral_prod_right'
  have heq : (fun P : Grass32 ↦ parabolicEnergy s (μ.map P.1)) =
      fun P : Grass32 ↦ ∫⁻ x, ∫⁻ y, parabolicKernel s (P.1 (x - y)) ∂μ ∂μ := by
    ext P; rw [parabolicEnergy_def]
    have hm_map : ∀ p : Euc3, (∫⁻ q, parabolicKernel s (p - q) ∂(μ.map P.1)) =
        ∫⁻ y, parabolicKernel s (p - P.1 y) ∂μ := fun p ↦
      lintegral_map (hker.measurable.comp (continuous_const.sub continuous_id).measurable)
        P.1.continuous.measurable
    simp_rw [hm_map]
    have hm_x : Measurable fun p : Euc3 ↦ ∫⁻ y, parabolicKernel s (p - P.1 y) ∂μ :=
      (hker.measurable.comp (continuous_fst.sub
        (P.1.continuous.comp continuous_snd)).measurable).lintegral_prod_right'
    rw [lintegral_map hm_x P.1.continuous.measurable]
    exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by rw [← P.1.map_sub]
  rw [heq]; exact hm_out

/-- Parabolic projection lower bound in $\mathbb{P}^2$ for $m = 2$ and $\dim A \le 3$:
if $A \subseteq \mathbb{R}^3$ is Borel with $\dim A \le 3$, then $\dim P_V(A) \ge \dim A$ for
$\gamma_{3, 2}$-almost every $V \in G(3, 2)$. -/
theorem projn2_part1_planar {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A)
    (hdim : parabolicDim A ≤ 3) :
    ∀ᵐ V ∂(grassmannianMeasure 3 2 (by decide)),
      parabolicDim A ≤ parabolicDim (V.1 '' A) := by
  rcases le_or_gt (parabolicDim A) 2 with hle2 | hgt2
  · exact projplanesint_part1 (n := 2) (m := 2) (by decide) (by decide) hA hle2
  have hA_top : parabolicDim A ≠ ⊤ :=
    (lt_of_le_of_lt hdim (by norm_num : (3 : ℝ≥0∞) < ⊤)).ne
  have hd_gt2 : 2 < (parabolicDim A).toReal := by
    have h1 := ENNReal.toReal_strict_mono hA_top hgt2
    simpa using h1
  have hd_le3 : (parabolicDim A).toReal ≤ 3 := by
    simpa using ENNReal.toReal_mono (by norm_num : (3 : ℝ≥0∞) ≠ ⊤) hdim
  have hae_rat : ∀ᵐ V ∂(grassmannianMeasure 3 2 (by decide)),
      ∀ s : ℚ, 2 < (s : ℝ) → ENNReal.ofReal (s : ℝ) < parabolicDim A →
        ENNReal.ofReal (s : ℝ) ≤ parabolicDim (V.1 '' A) := by
    rw [ae_all_iff]; intro s
    by_cases hs : 2 < (s : ℝ) ∧ ENNReal.ofReal (s : ℝ) < parabolicDim A
    · have hs_lt_d : (s : ℝ) < (parabolicDim A).toReal :=
        ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ s) ▸ ENNReal.toReal_strict_mono hA_top hs.2
      let α : ℝ := ((s : ℝ) + (parabolicDim A).toReal) / 2
      have hsα : (s : ℝ) < α := by dsimp [α]; linarith
      have hα3 : α < 3 := by dsimp [α]; linarith
      have hα_pos : 0 < α := by linarith
      have hα_lt : ENNReal.ofReal α < parabolicDim A := by
        rw [← ENNReal.ofReal_toReal hA_top]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by dsimp [α]; linarith)
      obtain ⟨r, μ, hr0, _, hμ_supp, hball, hgrowth⟩ :=
        exists_rescaled_frostman_measure hA hα_pos hα_lt
      have : IsFiniteMeasure μ := ⟨(isSupportedFiniteMeasure_iff.mp hμ_supp).2.2.2⟩
      have hm_E : Measurable fun V : Grass32 ↦ parabolicEnergy (s : ℝ) (μ.map V.1) :=
        measurable_parabolicEnergy_map_proj_ppp (s : ℝ) μ
      have hae_m : ∀ᵐ V ∂(grassmannianMeasure 3 2 (by decide)),
          ∀ m : ℕ, V ∈ planarGrassmannianCollar (1 / ((m : ℝ) + 2)) →
            ENNReal.ofReal (s : ℝ) ≤ parabolicDim (V.1 '' A) := by
        rw [ae_all_iff]; intro m
        have hlt_top := lintegral_planarGrassmannianCollar_parabolicEnergy_lt_top
          (ε := 1 / ((m : ℝ) + 2)) (s := (s : ℝ)) (α := α) (by positivity) hs.1 hsα hα3
          μ hball hgrowth
        have hae_res : ∀ᵐ V ∂((grassmannianMeasure 3 2 (by decide)).restrict
            (planarGrassmannianCollar (1 / ((m : ℝ) + 2)))),
            parabolicEnergy (s : ℝ) (μ.map V.1) < ⊤ :=
          ae_lt_top hm_E hlt_top.ne
        rw [ae_restrict_iff' (measurableSet_planarGrassmannianCollar _)] at hae_res
        filter_upwards [hae_res] with V hV_fin hV_col
        have hE_fin := hV_fin hV_col
        have hsupp_map := isSupportedFiniteMeasure_map_proj hμ_supp V.1
        have hdim_img := le_parabolicDim_of_parabolicEnergy_lt_top hsupp_map
          (by linarith : (0 : ℝ) ≤ s) hE_fin
        have himg_eq : V.1 '' ((r • ·) '' A) = (r • ·) '' (V.1 '' A) := by
          ext y; constructor
          · rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩; exact ⟨V.1 x, ⟨x, hxA, rfl⟩, (V.1.map_smul r x).symm⟩
          · rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩; exact ⟨r • x, ⟨x, hxA, rfl⟩, V.1.map_smul r x⟩
        rwa [himg_eq, parabolicDim_image_smul hr0.ne'] at hdim_img
      have hae_cov : ∀ᵐ V ∂(grassmannianMeasure 3 2 (by decide)),
          ∃ m : ℕ, V ∈ planarGrassmannianCollar (1 / ((m : ℝ) + 2)) := by
        have h0 := grassmannianMeasure_compl_iUnion_planarGrassmannianCollar_eq_zero
        rw [← compl_eq_univ_sdiff] at h0
        filter_upwards [mem_ae_iff.mpr h0] with V hV
        exact mem_iUnion.mp hV
      filter_upwards [hae_m, hae_cov] with V hVm ⟨m, hm⟩ _ _
      exact hVm m hm
    · exact Eventually.of_forall fun _ h1 h2 ↦ (hs ⟨h1, h2⟩).elim
  filter_upwards [hae_rat] with V hV
  by_contra hlt; push Not at hlt
  have hVA_top : parabolicDim (V.1 '' A) ≠ ⊤ := (hlt.trans (lt_top_iff_ne_top.mpr hA_top)).ne
  let lo : ℝ := max 2 (parabolicDim (V.1 '' A)).toReal
  have hlo_lt : lo < (parabolicDim A).toReal :=
    max_lt hd_gt2 (ENNReal.toReal_strict_mono hA_top hlt)
  obtain ⟨s, hs_lo, hs_hi⟩ := exists_rat_btwn hlo_lt
  have hs2 : 2 < (s : ℝ) := (le_max_left _ _).trans_lt hs_lo
  have hs_lt_A : ENNReal.ofReal (s : ℝ) < parabolicDim A :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hA_top).mpr hs_hi
  have hle := hV s hs2 hs_lt_A
  have hs_gt_VA : parabolicDim (V.1 '' A) < ENNReal.ofReal (s : ℝ) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hVA_top).mpr ((le_max_right _ _).trans_lt hs_lo)
  exact (hs_gt_VA.trans_le hle).false

/-- Theorem 1.2 (Part 1): for $m \in \{1, 2\}$ and any Borel set
$A \subseteq \mathbb{P}^2$ with $\dim A \le m + 1$, $\dim P_V(A) \ge \dim A$ for almost every
$V \in G(3, m)$. -/
theorem projn2_part1 {m : ℕ} (hm : m = 1 ∨ m = 2)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A)
    (hdim : parabolicDim A ≤ (m + 1 : ℝ≥0∞)) :
    ∀ᵐ V ∂(grassmannianMeasure 3 m (by omega)),
      parabolicDim A ≤ parabolicDim (V.1 '' A) := by
  rcases hm with rfl | rfl
  · exact projplanesint_part1 (n := 2) (m := 1) le_rfl (by decide) hA
      (by norm_num at hdim; exact hdim)
  · exact projn2_part1_planar hA (by norm_num at hdim; exact hdim)

/-- Theorem 1.2 (Part 2): for $m \in \{1, 2\}$ and any Borel set
$A \subseteq \mathbb{P}^2$ with $\dim A > m + 1$, $\mathcal{L}^m(P_V(A)) > 0$ for almost every
$V \in G(3, m)$. -/
theorem projn2_part2 {m : ℕ} (hm : m = 1 ∨ m = 2)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A)
    (hdim : (m + 1 : ℝ≥0∞) < parabolicDim A) :
    ∀ᵐ V ∂(grassmannianMeasure 3 m (by omega)),
      0 < (volume : Measure (LinearMap.range V.1.toLinearMap))
        (V.1.toLinearMap.rangeRestrict '' A) := by
  have hm2 : m ≤ 2 := by omega
  exact projplanesint_part3 hm2 hA hdim

/-- Theorem 1.2: full orthogonal projection dichotomy in $\mathbb{P}^2$
for $m \in \{1, 2\}$ and any Borel set $A \subseteq \mathbb{P}^2$. -/
theorem projn2 {m : ℕ} (hm : m = 1 ∨ m = 2)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A) :
    (parabolicDim A ≤ (m + 1 : ℝ≥0∞) →
      ∀ᵐ V ∂(grassmannianMeasure 3 m (by omega)),
        parabolicDim A ≤ parabolicDim (V.1 '' A)) ∧
    ((m + 1 : ℝ≥0∞) < parabolicDim A →
      ∀ᵐ V ∂(grassmannianMeasure 3 m (by omega)),
        0 < (volume : Measure (LinearMap.range V.1.toLinearMap))
          (V.1.toLinearMap.rangeRestrict '' A)) :=
  ⟨fun h ↦ projn2_part1 hm hA h, fun h ↦ projn2_part2 hm hA h⟩

end PlanarProjectionTheorem

/-! ### 2. Joint Intended-Domain Non-Vacuity Witnesses in $\mathbb{P}^2$ -/

section JointNonVacuityWitnesses

private def cantorEval3 (ω : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, if ω k then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k else 0

private lemma summable_cantorEval3 (ω : ℕ → Bool) :
    Summable fun k : ℕ ↦ if ω k then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k else 0 :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 / 3))

private lemma sum_add_tsum_nat_add_ppp {f : ℕ → ℝ} (hf : Summable f) (k : ℕ) :
    ∑' i, f i = (∑ i ∈ Finset.range k, f i) + ∑' i, f (i + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]; congr 1
    have hsplit := (hf.comp_injective (add_left_injective k)).tsum_eq_zero_add
    dsimp [Function.comp_def] at hsplit; rw [zero_add] at hsplit
    rw [hsplit]; congr 1; exact tsum_congr fun i ↦ by ring_nf

private lemma cantor3_tail_le (ω : ℕ → Bool) (k : ℕ) :
    0 ≤ (∑' i : ℕ, if ω (i + k) then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (i + k) else 0) ∧
      (∑' i : ℕ, if ω (i + k) then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (i + k) else 0) ≤
        (1 / 3 : ℝ) ^ k := by
  have hs := (summable_cantorEval3 ω).comp_injective (add_left_injective k)
  refine ⟨tsum_nonneg fun _ ↦ by split_ifs <;> positivity, ?_⟩
  have hgeom : (∑' i : ℕ, (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (i + k)) = (1 / 3 : ℝ) ^ k := by
    simp_rw [pow_add, ← mul_assoc]
    rw [tsum_mul_right, tsum_mul_left,
      tsum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  exact hgeom ▸ hs.tsum_le_tsum (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    (((summable_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).comp_injective
      (add_left_injective k)).mul_left _)

private lemma cantor3_set_props :
    IsCompact (Set.range cantorEval3) ∧ (Set.range cantorEval3).Nonempty ∧
      dimH (Set.range cantorEval3) = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  let C := Set.range cantorEval3
  have hcont : Continuous cantorEval3 :=
    continuous_tsum (fun j ↦ ((continuous_of_discreteTopology : Continuous fun b : Bool ↦
      if b then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ j else 0).comp (continuous_apply j)))
      ((summable_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (2 / 3))
      fun _ _ ↦ by
        rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
        split_ifs <;> [exact le_rfl; positivity]
  have hcomp : IsCompact C := by simpa [C] using isCompact_univ.image hcont
  let m3 := PiNat.weightedSymMetricSpace (fun _ : Bool ↦ (1 / 3 : ℝ))
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hdiff_bounds : ∀ ω ω' : ℕ → Bool, ω ≠ ω' →
      let k := PiNat.firstDiff ω ω'
      (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k ≤ |cantorEval3 ω - cantorEval3 ω'| ∧
        |cantorEval3 ω - cantorEval3 ω'| ≤ (1 / 3 : ℝ) ^ k := fun ω ω' hne ↦ by
    set k := PiNat.firstDiff ω ω'
    have hagree : ∀ j < k, ω j = ω' j := fun _ hj ↦ PiNat.apply_eq_of_lt_firstDiff hj
    have hne_k : ω k ≠ ω' k := PiNat.apply_firstDiff_ne hne
    have h1 := sum_add_tsum_nat_add_ppp (summable_cantorEval3 ω) (k + 1)
    have h2 := sum_add_tsum_nat_add_ppp (summable_cantorEval3 ω') (k + 1)
    have hpref : (∑ i ∈ Finset.range k, if ω i then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ i else 0) =
        ∑ i ∈ Finset.range k, if ω' i then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ i else 0 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hagree j (Finset.mem_range.mp hj)]
    rw [Finset.sum_range_succ, hpref] at h1; rw [Finset.sum_range_succ] at h2
    have hmain : |((if ω k then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k else 0) -
        (if ω' k then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k else 0))| = (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := by
      cases hω : ω k <;> cases hω' : ω' k <;> simp_all <;> norm_num
    have ht1 := cantor3_tail_le ω (k + 1)
    have ht2 := cantor3_tail_le ω' (k + 1)
    rw [pow_succ'] at ht1 ht2
    have htail : |(∑' i, if ω (i + (k + 1)) then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (i + (k + 1)) else 0) -
        (∑' i, if ω' (i + (k + 1)) then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (i + (k + 1)) else 0)| ≤
        (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := by
      rw [abs_le]; constructor <;> linarith
    have hdiff : cantorEval3 ω - cantorEval3 ω' =
        ((if ω k then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k else 0) -
          (if ω' k then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k else 0)) +
        ((∑' i, if ω (i + (k + 1)) then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (i + (k + 1)) else 0) -
          (∑' i, if ω' (i + (k + 1)) then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (i + (k + 1)) else 0)) := by
      dsimp only [cantorEval3]; linarith
    refine ⟨?_, ?_⟩
    · have htri := abs_sub_abs_le_abs_sub
        ((if ω k then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k else 0) -
          (if ω' k then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k else 0))
        (-((∑' i, if ω (i + (k + 1)) then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (i + (k + 1)) else 0) -
          (∑' i, if ω' (i + (k + 1)) then (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (i + (k + 1)) else 0)))
      rw [abs_neg, sub_neg_eq_add, ← hdiff, hmain] at htri; linarith
    · rw [hdiff]; exact (abs_add_le _ _).trans (by linarith)
  have hdist : ∀ ω ω' : ℕ → Bool, ω ≠ ω' →
      @dist (ℕ → Bool) m3.toDist ω ω' = (1 / 3 : ℝ) ^ PiNat.firstDiff ω ω' := fun ω ω' hne ↦ by
    rw [PiNat.weightedSymMetricSpace_dist_eq, PiNat.weightedSymDist_of_ne _ hne,
      Finset.prod_const, Finset.card_range]
  have hlip : @LipschitzWith (ℕ → Bool) ℝ m3.toPseudoEMetricSpace _ 1 cantorEval3 := by
    refine @LipschitzWith.of_dist_le_mul (ℕ → Bool) ℝ m3.toPseudoMetricSpace _ 1 cantorEval3
      fun ω ω' ↦ ?_
    rcases eq_or_ne ω ω' with rfl | hne; · simp
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hdist ω ω' hne]
    exact (hdiff_bounds ω ω' hne).2
  have hanti : @AntilipschitzWith (ℕ → Bool) ℝ m3.toPseudoEMetricSpace _ 3 cantorEval3 := by
    refine @AntilipschitzWith.of_le_mul_dist (ℕ → Bool) ℝ m3.toPseudoMetricSpace _ 3 cantorEval3
      fun ω ω' ↦ ?_
    rcases eq_or_ne ω ω' with rfl | hne; · simp
    rw [NNReal.coe_ofNat, Real.dist_eq, hdist ω ω' hne]
    linarith [(hdiff_bounds ω ω' hne).1]
  have hpi_dim : @dimH (ℕ → Bool) PiNat.metricSpace.toEMetricSpace Set.univ = 1 := by
    have h1 := MeasureTheory.dimH_univ_weightedSym_bool
    rw [PiNat.dimH_weightedSymMetricSpace_const (A := Bool) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) Set.univ, show Real.log 2 / (-Real.log (1 / 2)) = 1 by
      rw [one_div, Real.log_inv, neg_neg, div_self (Real.log_pos one_lt_two).ne']] at h1
    simpa using h1
  have hdim_m3 : @dimH (ℕ → Bool) m3.toEMetricSpace Set.univ =
      ENNReal.ofReal (Real.log 2 / Real.log 3) := by
    rw [show m3 = PiNat.weightedSymMetricSpace (fun _ : Bool ↦ (1 / 3 : ℝ))
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) from rfl,
      PiNat.dimH_weightedSymMetricSpace_const (A := Bool) (by norm_num : (0 : ℝ) < 1 / 3)
        (by norm_num) Set.univ, hpi_dim, mul_one, one_div, Real.log_inv, neg_neg]
  have hdim_eq : dimH C = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
    have hle := hlip.dimH_image_le (s := (Set.univ : Set (ℕ → Bool)))
    have hge := hanti.le_dimH_image (s := (Set.univ : Set (ℕ → Bool)))
    rw [image_univ, hdim_m3] at hle hge
    exact le_antisymm hle hge
  exact ⟨hcomp, ⟨cantorEval3 (fun _ ↦ false), fun _ ↦ false, rfl⟩, hdim_eq⟩

private def embEuc2ToEuc3 : Euc2 →ₗᵢ[ℝ] Euc3 where
  toFun q := WithLp.toLp 2 ![q.ofLp 0, 0, q.ofLp 1]
  map_add' q₁ q₂ := by ext i; fin_cases i <;> simp
  map_smul' c q := by ext i; fin_cases i <;> simp
  norm_map' q := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp

/-- Joint intended-domain non-vacuity witness for `projn2_part1` ($m = 2$, $2 < \dim A \le 3$):
there exists a compact Borel fractal $A \subseteq \mathbb{P}^2$ satisfying $2 < \dim A < 3$,
so `projn2_part1` holds non-vacuously with $\dim A \le \dim P_V(A)$ for $\gamma_{3, 2}$-almost
every $V \in G(3, 2)$. -/
theorem projn2_part1_witness_fractal :
    ∃ A : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompact A ∧ MeasurableSet A ∧ 2 < parabolicDim A ∧ parabolicDim A < 3 ∧
        ∀ᵐ V ∂(grassmannianMeasure 3 2 (by decide)),
          parabolicDim A ≤ parabolicDim (V.1 '' A) := by
  obtain ⟨hB_comp, hB_ne, hB_dim⟩ := cantor3_set_props
  let B := Set.range cantorEval3
  let S : Set Euc2 := {q : Euc2 | q.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 ∧ timePart q ∈ B}
  let A₀ : Set Euc2 := {q : Euc2 | timePart q ∈ B}
  have hS_closed : IsClosed S :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (hB_comp.isClosed.preimage timePart.continuous)
  have hB_sub01 : B ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨ω, rfl⟩; simpa [cantorEval3] using cantor3_tail_le ω 0
  have hS_bdd : S ⊆ Metric.closedBall 0 2 := by
    intro q ⟨hq0, hqt⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hq1 : q.ofLp 1 ∈ Set.Icc (0 : ℝ) 1 := hB_sub01 (by simpa [timePart_apply] using hqt)
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0sq : |q.ofLp 0| ^ 2 ≤ 1 := by
      have : |q.ofLp 0| ≤ 1 := abs_le.mpr ⟨by linarith [hq0.1], hq0.2⟩
      nlinarith [abs_nonneg (q.ofLp 0)]
    have h1sq : |q.ofLp 1| ^ 2 ≤ 1 := by
      have : |q.ofLp 1| ≤ 1 := abs_le.mpr ⟨by linarith [hq1.1], hq1.2⟩
      nlinarith [abs_nonneg (q.ofLp 1)]
    have hsum4 : ‖q.ofLp 0‖ ^ 2 + ‖q.ofLp 1‖ ^ 2 ≤ 4 := by
      simp only [Real.norm_eq_abs]; linarith
    exact (Real.sqrt_le_sqrt hsum4).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : Euc2) 2).of_isClosed_subset hS_closed hS_bdd
  let shift (z : ℤ) (s : Euc2) : Euc2 := mkSpaceTime (EuclideanSpace.single 0 (z : ℝ)) 0 + s
  have hA₀_eq : A₀ = ⋃ z : ℤ, shift z '' S := by
    ext q; simp only [A₀, S, mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · intro hqB
      let z : ℤ := ⌊q.ofLp 0⌋
      refine ⟨z, q - mkSpaceTime (EuclideanSpace.single 0 (z : ℝ)) 0, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · have hz1 : (z : ℝ) ≤ q.ofLp 0 := Int.floor_le _
          have hz2 : q.ofLp 0 < (z : ℝ) + 1 := Int.lt_floor_add_one _
          have hsub0 : (q - mkSpaceTime (EuclideanSpace.single (0 : Fin 1) (z : ℝ)) 0).ofLp 0 =
              q.ofLp 0 - (z : ℝ) := by
            have h0 : (mkSpaceTime (EuclideanSpace.single (0 : Fin 1) (z : ℝ)) 0).ofLp 0 =
                (z : ℝ) := by
              rw [show (0 : Fin 2) = Fin.castSucc (0 : Fin 1) from rfl,
                ← spatialPart_apply (n := 1), spatialPart_mkSpaceTime]
              simp
            rw [PiLp.sub_apply, h0]
          rw [hsub0]; exact ⟨by linarith, by linarith⟩
        · rw [map_sub, timePart_mkSpaceTime, sub_zero]; exact hqB
      · simp [shift]
    · rintro ⟨z, s, ⟨_, hst⟩, rfl⟩
      simp only [shift, map_add, timePart_mkSpaceTime, zero_add]; exact hst
  have hS_dim : parabolicDim S = parabolicDim A₀ := by
    have hshift_eq : ∀ z : ℤ, parabolicDim (shift z '' S) = parabolicDim S := fun z ↦ by
      let φ : ParabolicSpace 1 → ParabolicSpace 1 := fun p ↦ toParabolic 1 (shift z p.toEuclid)
      have hφ_iso : Isometry φ := Isometry.of_dist_eq fun p₁ p₂ ↦ by
        simp only [φ, shift, dist_parabolicSpace_def, toEuclid_toParabolic, add_sub_add_left_eq_sub]
      rw [parabolicDim_def, show toParabolic 1 '' (shift z '' S) = φ '' (toParabolic 1 '' S) by
        ext; simp [φ, toParabolic_def], hφ_iso.dimH_image, ← parabolicDim_def]
    rw [hA₀_eq, parabolicDim_iUnion]
    simp_rw [hshift_eq]
    exact ciSup_const.symm
  have hA₀_dim : parabolicDim A₀ = 1 + 2 * ENNReal.ofReal (Real.log 2 / Real.log 3) := by
    simpa only [A₀, hB_dim, Nat.cast_one] using
      parabolicDim_timeSet_eq 1 hB_comp.isClosed.measurableSet hB_ne
  let A : Set Euc3 := embEuc2ToEuc3 '' S
  have hA_comp : IsCompact A := hS_comp.image embEuc2ToEuc3.continuous
  have hA_meas : MeasurableSet A := hA_comp.isClosed.measurableSet
  have hA_dim : parabolicDim A = 1 + 2 * ENNReal.ofReal (Real.log 2 / Real.log 3) := by
    let ψ : ParabolicSpace 1 → ParabolicSpace 2 := fun p ↦ toParabolic 2 (embEuc2ToEuc3 p.toEuclid)
    have hψ_iso : Isometry ψ := Isometry.of_dist_eq fun p₁ p₂ ↦ by
      simp only [ψ, dist_parabolicSpace_def, toEuclid_toParabolic, ← map_sub, parabolicNorm_def]
      have heq1 : ‖spatialPart (embEuc2ToEuc3 (p₁.toEuclid - p₂.toEuclid))‖ =
          ‖spatialPart (p₁.toEuclid - p₂.toEuclid)‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_one]
        simp [embEuc2ToEuc3]
      have heq2 : timePart (embEuc2ToEuc3 (p₁.toEuclid - p₂.toEuclid)) =
          timePart (p₁.toEuclid - p₂.toEuclid) := by
        rw [timePart_apply, timePart_apply]; rfl
      rw [heq1, heq2]
    rw [parabolicDim_def, show toParabolic 2 '' A = ψ '' (toParabolic 1 '' S) by
      ext; simp [A, ψ, toParabolic_def], hψ_iso.dimH_image, ← parabolicDim_def, hS_dim, hA₀_dim]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hratio_lo : 1 / 2 < Real.log 2 / Real.log 3 := by
    have h34 : Real.log 3 < Real.log (2 ^ 2) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h34
    rw [lt_div_iff₀ hlog3]; norm_num at h34 ⊢; linarith
  have hratio_hi : Real.log 2 / Real.log 3 < 1 :=
    (div_lt_one hlog3).mpr (Real.log_lt_log zero_lt_two (by norm_num))
  have hA_gt2 : (2 : ℝ≥0∞) < parabolicDim A := by
    rw [hA_dim]
    have hlt_real : (2 : ℝ) < 1 + 2 * (Real.log 2 / Real.log 3) := by linarith
    have heq_rhs : (1 : ℝ≥0∞) + 2 * ENNReal.ofReal (Real.log 2 / Real.log 3) =
        ENNReal.ofReal (1 + 2 * (Real.log 2 / Real.log 3)) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (by positivity)]
    rw [heq_rhs, ← ENNReal.ofReal_ofNat 2]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt_real
  have hA_lt3 : parabolicDim A < 3 := by
    rw [hA_dim]
    have hlt_real : 1 + 2 * (Real.log 2 / Real.log 3) < 3 := by linarith
    have heq_lhs : (1 : ℝ≥0∞) + 2 * ENNReal.ofReal (Real.log 2 / Real.log 3) =
        ENNReal.ofReal (1 + 2 * (Real.log 2 / Real.log 3)) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (by positivity)]
    rw [heq_lhs, ← ENNReal.ofReal_ofNat 3]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt_real
  refine ⟨A, hA_comp, hA_meas, hA_gt2, hA_lt3, ?_⟩
  exact projn2_part1 (m := 2) (Or.inr rfl) hA_meas (by norm_num; exact hA_lt3.le)

/-- Joint intended-domain non-vacuity witness for `projn2_part2` ($m = 2$, $\dim A > 3$):
the unit closed Euclidean ball $A = \overline{B}_E(0, 1) \subseteq \mathbb{P}^2$ is compact,
satisfies $\dim A = 4 > 3$, and has $\mathcal{L}^2(P_V(A)) > 0$ for $\gamma_{3, 2}$-almost
every $V \in G(3, 2)$. -/
theorem projn2_part2_witness_ball :
    let A : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
    IsCompact A ∧ MeasurableSet A ∧ parabolicDim A = 4 ∧ (3 : ℝ≥0∞) < parabolicDim A ∧
      ∀ᵐ V ∂(grassmannianMeasure 3 2 (by decide)),
        0 < (volume : Measure (LinearMap.range V.1.toLinearMap))
          (V.1.toLinearMap.rangeRestrict '' A) := by
  let A : Set Euc3 := Metric.closedBall 0 1
  have hA_comp : IsCompact A := isCompact_closedBall 0 1
  have hA_meas : MeasurableSet A := measurableSet_closedBall
  have hvol_pos : 0 < volume A :=
    (Metric.measure_ball_pos volume (0 : Euc3) zero_lt_one).trans_le
      (measure_mono ball_subset_closedBall)
  have hμHE : (μHE[3] : Measure Euc3) A ≠ 0 := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]; exact hvol_pos.ne'
  have hμH : μH[(3 : ℝ)] A ≠ 0 := by
    intro h0
    apply hμHE
    rw [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
    simp [h0]
  have h3_le : (3 : ℝ≥0∞) ≤ dimH A := by
    simpa using le_dimH_of_hausdorffMeasure_ne_zero (d := (3 : ℝ≥0)) hμH
  have h4_le : (4 : ℝ≥0∞) ≤ parabolicDim A := by
    have hcomp := two_mul_dimH_le_parabolicDim_add (n := 2) A
    have hadd : (4 : ℝ≥0∞) + (2 : ℕ) ≤ parabolicDim A + (2 : ℕ) :=
      (show (4 : ℝ≥0∞) + (2 : ℕ) = 2 * 3 by norm_num).trans_le
        ((show (2 : ℝ≥0∞) * 3 ≤ 2 * dimH A by gcongr).trans hcomp)
    exact (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top 2)).mp hadd
  have h_le4 : parabolicDim A ≤ 4 :=
    (parabolicDim_mono (subset_univ A)).trans
      ((parabolicDim_univ 2).trans (by norm_num : ((2 : ℕ) : ℝ≥0∞) + 2 = 4)).le
  have hA_dim : parabolicDim A = 4 := le_antisymm h_le4 h4_le
  have h3_lt : (3 : ℝ≥0∞) < parabolicDim A := by rw [hA_dim]; norm_num
  exact ⟨hA_comp, hA_meas, hA_dim, h3_lt,
    projn2_part2 (m := 2) (Or.inr rfl) hA_meas (by norm_num; exact h3_lt)⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2606_27191
