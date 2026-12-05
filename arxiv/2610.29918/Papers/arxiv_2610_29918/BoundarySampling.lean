module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam N. Elmachtoub, Tianyi Lin, Wenxuan
   Liu, "Preventing Model Extraction in Contextual Linear Optimization", arXiv:2610.29918 (v1),
   https://arxiv.org/abs/2610.29918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv-2610.29918/README.md. -/

public import Papers.arxiv_2610_29918.AttackConvergence
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences

/-! # Boundary Sampling Geometry and Asymptotic Model-Extraction Recovery

Near-boundary query geometry, suboptimality-gap and representative-proximity estimates, facet-ray
alignment (`lem:sample-error-edge`), global matrix and prediction-loss recovery
(`lem:sample-global-error`), adaptive Boundary Sampling convergence (`thm:sample-global-error`),
and coupled proximity schedules of `arXiv:2610.29918v1`.

## Main declarations
- `nearBoundaryDir_mem_interior_and_ne_zero`, `nearBoundaryQuery_image_eq`,
  `nearBoundaryQuery_image_mem_interior_normalConeVertex`, `tendsto_nearBoundaryDir_unit`,
  `nearBoundaryQuery_gap_ge`, `norm_nearBoundaryQuery_sub_xBar_le`
- `lem_sample_error_edge`, `rank_eq_of_map_inwardNormal`, `lem_sample_global_error`
- `attackStoppingTime`, `attackOutput`, `attackStoppingTime_spec`,
  `lem_restricted_boundary_sampling_convergence`, `thm_sample_global_error`,
  `thm_sample_global_error_informal`, `eventually_stopping_of_tendsto_mul_zero`,
  `defaultProximitySchedule`, `defaultProximitySchedule_spec`

## Source correspondence
- `sec/{attacker,app,app-proof}.tex` (`arXiv:2610.29918v1`):
  `\label{thm:sample-global-error-informal}`, `\label{eq:stopping}`,
  `\label{thm:sample-global-error}`, `\label{lem:restricted-boundary-sampling-convergence}`,
  `\label{lem:sample-error-edge}`, `\label{lem:sample-global-error}`.

## Formalization notes
None. -/

public section

open Set Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_29918
private abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev Mat (p q : ℕ) := Matrix (Fin p) (Fin q) ℝ

/-! ### 1. Near-Boundary Query Geometry and Quantitative Bounds -/
section NearBoundaryGeometry
variable {n m d : ℕ}
private lemma one_le_dim_of_facet {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (i : Fin m) : 1 ≤ n := by
  by_contra h; obtain rfl : n = 0 := by omega
  exact hP.row_ne_zero i (by ext j; exact Fin.elim0 j)
private lemma sdiff_card_and_norm_le {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    {w : Vec n} (hw : w ∈ hP.vertices) {i : Fin m} (hi : i ∈ activeFacets P w) :
    ((activeFacets P w \ {i}).card : ℝ) ≤ (maxActiveCount hP : ℝ) - 1 ∧
      ‖∑ ℓ ∈ activeFacets P w \ {i}, P.inwardNormal ℓ‖ ≤ (maxActiveCount hP : ℝ) - 1 := by
  have hpos := Finset.one_le_card.mpr ⟨i, hi⟩; have hle := card_activeFacets_le_maxActiveCount hP hw
  have hsdiff : (activeFacets P w \ {i}).card + 1 = (activeFacets P w).card := by
    rw [Finset.sdiff_singleton_eq_erase]; exact Finset.card_erase_add_one hi
  have hcast : ((maxActiveCount hP - 1 : ℕ) : ℝ) = (maxActiveCount hP : ℝ) - 1 := by
    rw [Nat.cast_sub (le_trans hpos hle), Nat.cast_one]
  have hcard : ((activeFacets P w \ {i}).card : ℝ) ≤ (maxActiveCount hP : ℝ) - 1 :=
    hcast ▸ Nat.cast_le.mpr (by omega)
  refine ⟨hcard, (norm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_congr rfl fun ℓ _ ↦ P.norm_inwardNormal (hP.row_ne_zero ℓ), Finset.sum_const,
    nsmul_eq_mul, mul_one]; exact hcard
/-- For `0 < M` and `k ∈ facetVertices hP i`, $M r_i + \sum_{\ell \in I_k \setminus \{i\}} r_\ell$
lies in $\mathrm{int}(\mathrm{cone}(w_k))$ and is nonzero (`sec/app.tex:190`). -/
theorem nearBoundaryDir_mem_interior_and_ne_zero {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) {M : ℝ} (hM : 0 < M) (i : Fin m)
    (k : facetVertices hP i) :
    M • P.inwardNormal i + ∑ ℓ ∈ activeFacets P k.1 \ {i}, P.inwardNormal ℓ ∈
        interior (normalConeVertex P.carrier k.1) ∧
      M • P.inwardNormal i + ∑ ℓ ∈ activeFacets P k.1 \ {i}, P.inwardNormal ℓ ≠ 0 := by
  obtain ⟨hk_vert, hi_act⟩ := (mem_facetVertices_iff hP).mp k.2
  let μ : Fin m → ℝ := fun ℓ ↦ if ℓ = i then M else if ℓ ∈ activeFacets P k.1 then 1 else 0
  have hsum_eq : ∑ ℓ : Fin m, μ ℓ • P.inwardNormal ℓ =
      M • P.inwardNormal i + ∑ ℓ ∈ activeFacets P k.1 \ {i}, P.inwardNormal ℓ := by
    have hsub : ∑ ℓ : Fin m, μ ℓ • P.inwardNormal ℓ =
        ∑ ℓ ∈ activeFacets P k.1, μ ℓ • P.inwardNormal ℓ :=
      (Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hℓ ↦ by
        have hne : ℓ ≠ i := fun h ↦ hℓ (h ▸ hi_act); simp only [μ, hne, hℓ, ↓reduceIte, zero_smul]
      ).symm
    rw [hsub]; nth_rw 1 [← Finset.insert_erase hi_act]
    rw [Finset.sum_insert (Finset.notMem_erase i _), Finset.sdiff_singleton_eq_erase]
    refine congrArg₂ (· + ·) (by simp only [μ, ↓reduceIte]) (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
    obtain ⟨hℓ_ne, hℓ_act⟩ := Finset.mem_erase.mp hℓ
    simp only [μ, hℓ_ne, hℓ_act, ↓reduceIte, one_smul]
  have hint : M • P.inwardNormal i + ∑ ℓ ∈ activeFacets P k.1 \ {i}, P.inwardNormal ℓ ∈
      interior (normalConeVertex P.carrier k.1) := by
    rw [← hsum_eq]; refine sum_pos_inwardNormal_mem_interior hP hk_vert (fun ℓ hℓ ↦ ?_) ?_
    · by_cases hℓi : ℓ = i; · simpa only [μ, hℓi, ↓reduceIte] using hM
      · simp only [μ, hℓi, ↓reduceIte, hℓ, zero_lt_one]
    · intro ℓ hℓ; have hne : ℓ ≠ i := fun h ↦ hℓ (h ▸ hi_act); simp only [μ, hne, hℓ, ↓reduceIte]
  refine ⟨hint, fun h0 ↦ ?_⟩
  rw [h0, mem_interior_normalConeVertex_iff hP hk_vert, optSet_zero] at hint
  obtain ⟨v, hv, hvk⟩ := exists_ne_vertex hP (one_le_dim_of_facet hP i) k.1
  exact hvk (mem_singleton_iff.mp (hint ▸ hP.vertices_subset_carrier hv))
/-- Predicted cost vector of a near-boundary query under `P_a` (`sec/app.tex:192`). -/
theorem nearBoundaryQuery_image_eq {P : LinearPolytope n m} {hP : IsIrredundantCompactPolytope P}
    {P_a : Matrix (Fin n) (Fin d) ℝ} {M : ℝ} {r : ℕ} (call : BoundarySamplingCall P hP P_a M r)
    (i : Fin m) (k : facetVertices hP i) (j : Fin r) :
    P_a.toEuclideanLin (call.nearBoundaryQuery i k j) =
      (‖M • P.inwardNormal i + ∑ ℓ ∈ activeFacets P k.1 \ {i}, P.inwardNormal ℓ‖)⁻¹ •
        (M • P.inwardNormal i + ∑ ℓ ∈ activeFacets P k.1 \ {i}, P.inwardNormal ℓ) := by
  rw [call.nearBoundaryQuery_def, map_smul, map_add, map_smul, map_sum, call.map_xBar]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun ℓ _ ↦ call.map_xBar ℓ j))
/-- For `0 < M`, $P^a \tilde{x}_{ikj} \in \mathrm{int}(\mathrm{cone}(w_k))$ and uniquely selects
$w_k$ (`sec/app.tex:192-194`). -/
theorem nearBoundaryQuery_image_mem_interior_normalConeVertex {P : LinearPolytope n m}
    {hP : IsIrredundantCompactPolytope P} {P_a : Matrix (Fin n) (Fin d) ℝ} {M : ℝ} (hM : 0 < M)
    {r : ℕ} (call : BoundarySamplingCall P hP P_a M r) (i : Fin m) (k : facetVertices hP i)
    (j : Fin r) :
    P_a.toEuclideanLin (call.nearBoundaryQuery i k j) ∈ interior (normalConeVertex P.carrier k.1) ∧
      optSet P.carrier (P_a.toEuclideanLin (call.nearBoundaryQuery i k j)) = {k.1} := by
  obtain ⟨hk_vert, _⟩ := (mem_facetVertices_iff hP).mp k.2
  obtain ⟨hint, hne⟩ := nearBoundaryDir_mem_interior_and_ne_zero hP hM i k
  have hopt : optSet P.carrier (P_a.toEuclideanLin (call.nearBoundaryQuery i k j)) = {k.1} := by
    rw [nearBoundaryQuery_image_eq, optSet_smul_pos P.carrier (inv_pos.mpr (norm_pos_iff.mpr hne))]
    exact (mem_interior_normalConeVertex_iff hP hk_vert).mp hint
  exact ⟨(mem_interior_normalConeVertex_iff hP hk_vert).mpr hopt, hopt⟩
/-- Normalized near-boundary direction tends to $r_i$ as $M \to +\infty$ (`sec/app.tex:194`). -/
theorem tendsto_nearBoundaryDir_unit {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (i : Fin m) (k : facetVertices hP i) : Tendsto (fun M : ℝ ↦
      (‖M • P.inwardNormal i + ∑ ℓ ∈ activeFacets P k.1 \ {i}, P.inwardNormal ℓ‖)⁻¹ •
        (M • P.inwardNormal i + ∑ ℓ ∈ activeFacets P k.1 \ {i}, P.inwardNormal ℓ))
      atTop (𝓝 (P.inwardNormal i)) := by
  let s := ∑ ℓ ∈ activeFacets P k.1 \ {i}, P.inwardNormal ℓ
  have hvec : Tendsto (fun M : ℝ ↦ P.inwardNormal i + M⁻¹ • s) atTop (𝓝 (P.inwardNormal i)) := by
    simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const s)
  have hnorm : Tendsto (fun M : ℝ ↦ ‖P.inwardNormal i + M⁻¹ • s‖) atTop (𝓝 1) :=
    P.norm_inwardNormal (hP.row_ne_zero i) ▸ (continuous_norm.tendsto _).comp hvec
  have hlim : Tendsto (fun M : ℝ ↦ (‖P.inwardNormal i + M⁻¹ • s‖)⁻¹ • (P.inwardNormal i + M⁻¹ • s))
      atTop (𝓝 (P.inwardNormal i)) := by simpa using (hnorm.inv₀ one_ne_zero).smul hvec
  refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  have hdecomp : M • P.inwardNormal i + s = M • (P.inwardNormal i + M⁻¹ • s) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
  rw [hdecomp, norm_smul, Real.norm_of_nonneg hM.le, smul_smul]
  exact congrArg (· • (P.inwardNormal i + M⁻¹ • s)) (by field_simp)
/-- Suboptimality lower bound (`sec/app.tex:201-204`): for `1 ≤ M`, $k \in \mathcal{C}_i$, and
$v \in V \setminus \{w_k\}$, $(P^a \tilde{x}_{ikj})^\top (v - w_k) \ge \frac{\eta_S}{M + K - 1}$. -/
theorem nearBoundaryQuery_gap_ge {P : LinearPolytope n m} {hP : IsIrredundantCompactPolytope P}
    {P_a : Matrix (Fin n) (Fin d) ℝ} {M : ℝ} (hM : 1 ≤ M) {r : ℕ}
    (call : BoundarySamplingCall P hP P_a M r) (i : Fin m) (k : facetVertices hP i) (j : Fin r)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ hP.vertices) (hvk : v ≠ k.1) :
    etaS hP / (M + (maxActiveCount hP : ℝ) - 1) ≤
      ⟪P_a.toEuclideanLin (call.nearBoundaryQuery i k j), v - k.1⟫_ℝ := by
  obtain ⟨hk_vert, hi_act⟩ := (mem_facetVertices_iff hP).mp k.2
  let u := M • P.inwardNormal i + ∑ ℓ ∈ activeFacets P k.1 \ {i}, P.inwardNormal ℓ
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr
    (nearBoundaryDir_mem_interior_and_ne_zero hP (lt_of_lt_of_le zero_lt_one hM) i k).2
  have hu_split : u = (M - 1) • P.inwardNormal i + ∑ ℓ ∈ activeFacets P k.1, P.inwardNormal ℓ := by
    rw [show ∑ ℓ ∈ activeFacets P k.1, P.inwardNormal ℓ =
        P.inwardNormal i + ∑ ℓ ∈ activeFacets P k.1 \ {i}, P.inwardNormal ℓ by
      rw [Finset.sdiff_singleton_eq_erase, ← Finset.sum_insert (Finset.notMem_erase i _),
        Finset.insert_erase hi_act], ← add_assoc, sub_smul, one_smul, sub_add_cancel]
  have hri := (mem_optSet_iff.mp (mem_normalConeVertex_iff.mp
    (inwardNormal_mem_normalConeVertex (hP.vertices_subset_carrier hk_vert) hi_act))).2
  have hri_nn : 0 ≤ ⟪P.inwardNormal i, v - k.1⟫_ℝ := by
    rw [inner_sub_right]; linarith [hri v (hP.vertices_subset_carrier hv)]
  have hnum : etaS hP ≤ ⟪u, v - k.1⟫_ℝ := by
    rw [hu_split, inner_add_left, real_inner_smul_left, sum_inner]
    linarith [etaS_le_sum_activeFacets hP hk_vert hv hvk, mul_nonneg (sub_nonneg.mpr hM) hri_nn]
  have hMi : ‖M • P.inwardNormal i‖ = M := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), P.norm_inwardNormal (hP.row_ne_zero _),
      mul_one]
  have hden : ‖u‖ ≤ M + (maxActiveCount hP : ℝ) - 1 := by
    linarith [norm_add_le (M • P.inwardNormal i) (∑ ℓ ∈ activeFacets P k.1 \ {i}, P.inwardNormal ℓ),
      (sdiff_card_and_norm_le hP hk_vert hi_act).2]
  rw [nearBoundaryQuery_image_eq, real_inner_smul_left, ← div_eq_inv_mul]
  exact (div_le_div_of_nonneg_left (etaS_pos hP (one_le_dim_of_facet hP i)).le hu_pos hden).trans
    (div_le_div_of_nonneg_right hnum hu_pos.le)
/-- Representative-proximity bound (`sec/app-proof.tex:191-193`): for `K - 1 < M` and `0 ≤ R`,
$\|\tilde{x}_{ikj} - \bar{x}_{i0j}\| \le \frac{2 R (K - 1)}{M - (K - 1)}$. -/
theorem norm_nearBoundaryQuery_sub_xBar_le {P : LinearPolytope n m}
    {hP : IsIrredundantCompactPolytope P} {P_a : Matrix (Fin n) (Fin d) ℝ} {M R : ℝ}
    (hMK : (maxActiveCount hP : ℝ) - 1 < M) (hR : 0 ≤ R) {r : ℕ}
    (call : BoundarySamplingCall P hP P_a M r) (i : Fin m) (k : facetVertices hP i) (j : Fin r)
    (hxBar : ∀ ℓ : Fin m, ‖call.xBar ℓ j‖ ≤ R) :
    ‖call.nearBoundaryQuery i k j - call.xBar i j‖ ≤
      2 * R * ((maxActiveCount hP : ℝ) - 1) / (M - ((maxActiveCount hP : ℝ) - 1)) := by
  obtain ⟨hk_vert, hi_act⟩ := (mem_facetVertices_iff hP).mp k.2
  obtain ⟨hcard_le, hs_le⟩ := sdiff_card_and_norm_le hP hk_vert hi_act
  let K1 : ℝ := maxActiveCount hP - 1; have hK1_nn : 0 ≤ K1 := (Nat.cast_nonneg _).trans hcard_le
  have hM_pos : 0 < M := lt_of_le_of_lt hK1_nn hMK; have hMK_pos : 0 < M - K1 := sub_pos.mpr hMK
  let s := ∑ ℓ ∈ activeFacets P k.1 \ {i}, P.inwardNormal ℓ
  let y := ∑ ℓ ∈ activeFacets P k.1 \ {i}, call.xBar ℓ j; let Nd := ‖M • P.inwardNormal i + s‖
  have hy_le : ‖y‖ ≤ K1 * R := (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun ℓ _ ↦ hxBar ℓ
    ).trans <| by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard_le hR
  have habs_MNd : |M - Nd| ≤ K1 := by
    have hrev := abs_norm_sub_norm_le (M • P.inwardNormal i) (M • P.inwardNormal i + s)
    rw [norm_smul, Real.norm_of_nonneg hM_pos.le, P.norm_inwardNormal (hP.row_ne_zero i), mul_one,
      show M • P.inwardNormal i - (M • P.inwardNormal i + s) = -s by abel, norm_neg] at hrev
    exact hrev.trans hs_le
  have hNd_ge : M - K1 ≤ Nd := by linarith [(abs_le.mp habs_MNd).2]
  have hNd_pos : 0 < Nd := lt_of_lt_of_le hMK_pos hNd_ge
  have hdiff : call.nearBoundaryQuery i k j - call.xBar i j =
      Nd⁻¹ • ((M - Nd) • call.xBar i j + y) := by
    rw [call.nearBoundaryQuery_def]; change Nd⁻¹ • (M • call.xBar i j + y) - call.xBar i j = _
    nth_rw 2 [← inv_smul_smul₀ hNd_pos.ne' (call.xBar i j)]
    rw [← smul_sub, sub_smul, add_sub_right_comm]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNd_pos.le), ← div_eq_inv_mul]
  have h1 : ‖(M - Nd) • call.xBar i j‖ ≤ K1 * R := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul habs_MNd (hxBar i) (norm_nonneg _) hK1_nn
  exact (div_le_div_of_nonneg_right (by linarith [norm_add_le ((M - Nd) • call.xBar i j) y])
    hNd_pos.le).trans (div_le_div_of_nonneg_left (by positivity) hMK_pos hNd_ge)
end NearBoundaryGeometry

/-! ### 2. Asymptotic Facet-Ray Alignment and Global Recovery -/
section AsymptoticRecovery
variable {n m d : ℕ}
private lemma norm_toEuclideanLin_le_frob (A : Mat n d) (x : Vec d) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := (A.norm_toEuclideanLin_le_spectralNorm x).trans
  (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm A) (norm_nonneg x))
private lemma tendsto_matrix_iff {α : Type*} {l : Filter α} {p q : ℕ} {f : α → Mat p q}
    {A : Mat p q} : Tendsto f l (𝓝 A) ↔ ∀ a b, Tendsto (fun x ↦ f x a b) l (𝓝 (A a b)) :=
  ⟨fun hf a b ↦ ((continuous_id.matrix_elem a b).tendsto A).comp hf, fun hf ↦
    ((continuous_matrixOf.mpr continuous_id).tendsto fun a b ↦ A a b).comp
      (tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ hf a b)⟩
private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun l ↦ ∑ i ∈ s, f i l) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma tendsto_frobenius_norm_of_entries {p q : ℕ} {M : ℕ → Mat p q} {A : Mat p q}
    (h : ∀ a b, Tendsto (fun l ↦ M l a b) atTop (𝓝 (A a b))) :
    Tendsto (fun l ↦ ‖M l‖) atTop (𝓝 ‖A‖) := by
  simp_rw [Matrix.frobenius_norm_def]
  have hsq : Continuous fun x : ℝ ↦ ‖x‖ ^ (2 : ℝ) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).comp continuous_norm
  exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto _).comp
    (tendsto_sum_atTop Finset.univ fun a _ ↦ tendsto_sum_atTop Finset.univ fun b _ ↦
      (hsq.tendsto _).comp (h a b))
private lemma tendsto_atTop_of_subseq {X : Type*} [PseudoMetricSpace X] {u : ℕ → X} {a : X}
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun l ↦ u (φ (ψ l))) atTop (𝓝 a)) :
    Tendsto u atTop (𝓝 a) := by
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot; obtain ⟨ε, hε, hfreq⟩ := hnot
  let φ : ℕ → ℕ := fun m ↦ Nat.rec (hfreq 0).choose (fun _ prev ↦ (hfreq (prev + 1)).choose) m
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (hfreq (φ m + 1)).choose_spec.1
  have hφ_ge : ∀ m, ε ≤ dist (u (φ m)) a :=
    fun | 0 => (hfreq 0).choose_spec.2 | k + 1 => (hfreq (φ k + 1)).choose_spec.2
  obtain ⟨ψ, -, hlim⟩ := hsub φ hφ_mono
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε; linarith [hN N le_rfl, hφ_ge (ψ N)]
private lemma sInf_norm_sub_ray_eq_infDist (c r : Vec n) :
    sInf {δ : ℝ | ∃ α : ℝ, 0 ≤ α ∧ δ = ‖c - α • r‖} =
      Metric.infDist c {u : Vec n | ∃ α : ℝ, 0 ≤ α ∧ u = α • r} := by
  let S : Set (Vec n) := {u | ∃ α : ℝ, 0 ≤ α ∧ u = α • r}
  have hSne : S.Nonempty := ⟨0, 0, le_rfl, (zero_smul _ _).symm⟩
  have himg : {δ : ℝ | ∃ α : ℝ, 0 ≤ α ∧ δ = ‖c - α • r‖} = (dist c ·) '' S := by
    ext δ; simp only [mem_ofPred_eq, mem_image, S, dist_eq_norm]
    exact ⟨fun ⟨α, hα, hδ⟩ ↦ ⟨α • r, ⟨α, hα, rfl⟩, hδ.symm⟩,
      fun ⟨_, ⟨α, hα, rfl⟩, hδ⟩ ↦ ⟨α, hα, hδ.symm⟩⟩
  rw [himg, (Metric.isGLB_infDist hSne).csInf_eq (hSne.image _)]

/-- **Asymptotic facet-ray alignment (`lem:sample-error-edge`, `sec/app-proof.tex:177-184`)**:
under `M p ≥ 1`, `M p → ∞`, stopping bound `hstop`, and `Δ p * (M p + K - 1) < η_S` eventually,
`P_DM (xBar p i j)` converges in distance to $\mathbb{R}_+ r_i$ for all `i ∈ J` and `j`. -/
theorem lem_sample_error_edge {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (P_DM : Matrix (Fin n) (Fin d) ℝ)
    (J : Finset (Fin m)) {U : ℕ → Matrix (Fin n) (Fin d) ℝ} {M Δ : ℕ → ℝ}
    {D : ℕ → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))}
    (call : ∀ p : ℕ, BoundarySamplingCall P hP (U p) (M p) (d - n + 1)) (hM : ∀ p, 1 ≤ M p)
    (hstop : ∀ p, ∀ q ∈ D p, ∀ v ∈ hP.vertices, ⟪(U p).toEuclideanLin q.1, q.2 - v⟫_ℝ ≤ Δ p)
    (hret : ∀ p, (call p).RetainsQueriesOn wStar P_DM J (D p)) {R : ℝ} (hR : 0 < R)
    (hxBar : ∀ p (ℓ : Fin m) (j : Fin (d - n + 1)), ‖(call p).xBar ℓ j‖ ≤ R)
    (hM_top : Tendsto M atTop atTop)
    (heq_stop : ∀ᶠ p in atTop, Δ p * (M p + (maxActiveCount hP : ℝ) - 1) < etaS hP) :
    ∀ i ∈ J, ∀ j : Fin (d - n + 1),
      Tendsto (fun p ↦ Metric.infDist (P_DM.toEuclideanLin ((call p).xBar i j))
        {c | ∃ α : ℝ, 0 ≤ α ∧ c = α • P.inwardNormal i}) atTop (𝓝 0) ∧
      Tendsto (fun p ↦ sInf {δ : ℝ | ∃ α : ℝ, 0 ≤ α ∧
        δ = ‖P_DM.toEuclideanLin ((call p).xBar i j) - α • P.inwardNormal i‖}) atTop (𝓝 0) := by
  intro i hi j; let ray : Set (Vec n) := {c | ∃ α : ℝ, 0 ≤ α ∧ c = α • P.inwardNormal i}
  suffices hinf : Tendsto (fun p ↦ Metric.infDist (P_DM.toEuclideanLin ((call p).xBar i j)) ray)
      atTop (𝓝 0) from ⟨hinf, by simpa only [sInf_norm_sub_ray_eq_infDist] using hinf⟩
  let y : ℕ → Vec n := fun p ↦ P_DM.toEuclideanLin ((call p).xBar i j)
  have hev_cone (k : facetVertices hP i) : ∀ᶠ p in atTop,
      P_DM.toEuclideanLin ((call p).nearBoundaryQuery i k j) ∈ normalConeVertex P.carrier k.1 := by
    obtain ⟨hk_vert, hi_act⟩ := (mem_facetVertices_iff hP).mp k.2
    have hK_ge1 : (1 : ℝ) ≤ (maxActiveCount hP : ℝ) := by
      exact_mod_cast (Finset.one_le_card.mpr ⟨i, hi_act⟩).trans
        (card_activeFacets_le_maxActiveCount hP hk_vert)
    filter_upwards [heq_stop] with p hp_lt
    let x_t := (call p).nearBoundaryQuery i k j; let w_t := wStar (P_DM.toEuclideanLin x_t)
    have hmem_D := (Eq.mp ((call p).retainsQueriesOn_def wStar P_DM J (D p)) (hret p)).2 i hi k j
    have hw_sel := (isOptimalVertexSelector_iff.mp hwStar) (P_DM.toEuclideanLin x_t)
    have hw_eq : w_t = k.1 := by
      by_contra hne
      have hgap := nearBoundaryQuery_gap_ge (hM p) (call p) i k j
        ((hP.mem_vertices_iff).mpr hw_sel.2) hne
      linarith [hstop p (x_t, w_t) hmem_D k.1 hk_vert, (lt_div_iff₀ (by linarith [hM p])).mpr hp_lt]
    exact mem_normalConeVertex_iff.mpr (hw_eq ▸ hw_sel.1)
  have hdiff_lim (k : facetVertices hP i) : Tendsto
      (fun p ↦ P_DM.toEuclideanLin ((call p).nearBoundaryQuery i k j) - y p) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; let K1 : ℝ := (maxActiveCount hP : ℝ) - 1
    have hinv : Tendsto (fun p ↦ (M p - K1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Tendsto.atTop_add hM_top tendsto_const_nhds)
    have hub_lim : Tendsto (fun p ↦ ‖P_DM‖ * (2 * R * K1 / (M p - K1))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hinv)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hub_lim
    filter_upwards [hM_top.eventually_gt_atTop K1] with p hp_gt; rw [← map_sub]
    exact (norm_toEuclideanLin_le_frob P_DM _).trans (mul_le_mul_of_nonneg_left
      (norm_nearBoundaryQuery_sub_xBar_le hp_gt hR.le (call p) i k j fun ℓ ↦ hxBar p ℓ j)
      (norm_nonneg P_DM))
  have hy_ball (p : ℕ) : y p ∈ Metric.closedBall (0 : Vec n) (‖P_DM‖ * R) :=
    Metric.mem_closedBall.mpr <| (dist_zero_right _).trans_le <| (norm_toEuclideanLin_le_frob _ _
      ).trans (mul_le_mul_of_nonneg_left (hxBar p i j) (norm_nonneg P_DM))
  refine tendsto_atTop_of_subseq fun φ hφ_mono ↦ ?_
  obtain ⟨y_star, -, ψ, hψ_mono, hy_lim⟩ := (isCompact_closedBall (0 : Vec n)
    (‖P_DM‖ * R)).tendsto_subseq (x := fun m ↦ y (φ m)) fun m ↦ hy_ball (φ m)
  let θ := φ ∘ ψ; have hθ_top : Tendsto θ atTop atTop := (hφ_mono.comp hψ_mono).tendsto_atTop
  have hy_star_ray : y_star ∈ ray := by
    rw [show ray = ⋂ w ∈ facetVertices hP i, normalConeVertex P.carrier w from
      (iInter_normalConeVertex_facetVertices hP i).symm, mem_iInter₂]
    intro w hw; let k : facetVertices hP i := ⟨w, hw⟩
    have hz_lim : Tendsto (fun l ↦ P_DM.toEuclideanLin ((call (θ l)).nearBoundaryQuery i k j))
        atTop (𝓝 y_star) := by
      simpa [θ, Function.comp_def, sub_add_cancel] using ((hdiff_lim k).comp hθ_top).add hy_lim
    exact (normalConeVertex_isClosed P.carrier w).mem_of_tendsto hz_lim
      (hθ_top.eventually (hev_cone k))
  exact ⟨ψ, hψ_mono, Metric.infDist_zero_of_mem hy_star_ray ▸
    ((Metric.continuous_infDist_pt ray).tendsto y_star).comp hy_lim⟩
private lemma tendsto_toEuclideanLin_apply {A : ℕ → Mat n d} {A_star : Mat n d}
    (hA : Tendsto A atTop (𝓝 A_star)) {v : ℕ → Vec d} {v_star : Vec d}
    (hv : Tendsto v atTop (𝓝 v_star)) :
    Tendsto (fun l ↦ (A l).toEuclideanLin (v l)) atTop (𝓝 (A_star.toEuclideanLin v_star)) := by
  have hA_ent := tendsto_matrix_iff.mp hA
  have hnorm0 : Tendsto (fun l ↦ ‖A l - A_star‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using tendsto_frobenius_norm_of_entries (A := 0) fun a b ↦ by
      simpa [Matrix.sub_apply] using tendsto_sub_nhds_zero_iff.mpr (hA_ent a b)
  have hprod : Tendsto (fun l ↦ ‖A l - A_star‖ * ‖v l‖) atTop (𝓝 0) := by
    simpa using hnorm0.mul ((continuous_norm.tendsto _).comp hv)
  have hdiff := tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun l ↦ norm_toEuclideanLin_le_frob (A l - A_star) (v l)) hprod
  simpa [map_sub, LinearMap.sub_apply, sub_add_cancel] using hdiff.add
    (((LinearMap.continuous_of_finiteDimensional A_star.toEuclideanLin).tendsto _).comp hv)
private lemma colsToMatrix_toEuclideanLin_eq_sum {r : ℕ} (v : Fin r → Vec d) (g : Fin r → ℝ) :
    (colsToMatrix v).toEuclideanLin (WithLp.toLp 2 g) = ∑ j : Fin r, g j • v j := by
  classical
  have hsum_app (s : Finset (Fin r)) (row : Fin d) :
      (∑ j ∈ s, g j • v j) row = ∑ j ∈ s, (g j • v j) row := by
    induction s using Finset.induction_on with | empty => simp | insert a s ha ih => simp [ha, ih]
  ext row; rw [hsum_app]; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
private lemma inwardNormal_indep_of_dep {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) {J : Finset (Fin m)}
    (hdep : HasDependentFacetNormalsOn P J) : ∃ idx : Fin n → Fin m,
      (∀ s, idx s ∈ J) ∧ LinearIndependent ℝ (fun s : Fin n ↦ P.inwardNormal (idx s)) := by
  obtain ⟨idx, _, _, hidxJ, _, _, hlin_idx, _, _⟩ := Eq.mp (hasDependentFacetNormalsOn_def P J) hdep
  let u : Fin n → ℝˣ := fun s ↦ Units.mk0 (-(‖P.rowVec (idx s)‖)⁻¹)
    (neg_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hP.row_ne_zero (idx s)))))
  refine ⟨idx, hidxJ, ?_⟩; convert hlin_idx.units_smul u using 1
  ext s : 1; simp [u, LinearPolytope.inwardNormal_def]
private lemma exists_pos_smul_of_mul_on {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) {J : Finset (Fin m)}
    (hdep : HasDependentFacetNormalsOn P J) {U_star P_DM : Mat n d} (hDM_ne0 : P_DM ≠ 0)
    {B : Mat n n} (hB_mul : P_DM = B * U_star)
    (heig : ∀ i ∈ J, ∃ α : ℝ, 0 ≤ α ∧ B.toEuclideanLin (P.inwardNormal i) = α • P.inwardNormal i) :
    ∃ γ : ℝ, 0 < γ ∧ P_DM = γ • U_star := by
  obtain ⟨idx, k, β, hidxJ, hkJ, _, hlin, hβ, hsum⟩ :=
    Eq.mp (hasDependentFacetNormalsOn_def P J) hdep
  have heig_row (i : Fin m) (hi : i ∈ J) :
      ∃ α : ℝ, 0 ≤ α ∧ B.toEuclideanLin (P.rowVec i) = α • P.rowVec i := by
    obtain ⟨α, hα_nn, hα⟩ := heig i hi
    have hrow : P.rowVec i = (-‖P.rowVec i‖) • P.inwardNormal i := by
      rw [P.inwardNormal_def, neg_smul, neg_smul, smul_neg, neg_neg, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hP.row_ne_zero i)), one_smul]
    exact ⟨α, hα_nn, by rw [hrow, map_smul, hα, smul_comm]⟩
  choose μ _ hμ using fun s ↦ heig_row (idx s) (hidxJ s); obtain ⟨γ, hγ_nn, hγ⟩ := heig_row k hkJ
  have hcomb : ∑ s : Fin n, (β s * (μ s - γ)) • P.rowVec (idx s) = 0 := by
    have h1 : B.toEuclideanLin (∑ s, β s • P.rowVec (idx s)) -
        γ • ∑ s, β s • P.rowVec (idx s) = 0 := by rw [← hsum, hγ, sub_self]
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
    refine h1 ▸ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, hμ s, smul_smul, smul_smul, mul_comm γ (β s), ← sub_smul, ← mul_sub]
  have hμ_eq (s : Fin n) : μ s = γ := sub_eq_zero.mp
    ((mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp hlin) _ hcomb s)).resolve_left (hβ s))
  have hspan : Submodule.span ℝ (Set.range fun s : Fin n ↦ P.rowVec (idx s)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hlin, Fintype.card_fin, finrank_euclideanSpace_fin])
  have hB_eq : B.toEuclideanLin = γ • LinearMap.id := LinearMap.ext fun v ↦
    Submodule.span_induction (p := fun u _ ↦ B.toEuclideanLin u = γ • u)
      (by rintro _ ⟨s, rfl⟩; simp [hμ s, hμ_eq s]) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, smul_add])
      (fun r _ _ ha ↦ by rw [map_smul, ha, smul_comm]) (hspan ▸ Submodule.mem_top)
  have hB_mat : B = γ • 1 :=
    Matrix.toEuclideanLin.injective (by rw [hB_eq, map_smul, Matrix.toLpLin_one])
  have hDM_eq : P_DM = γ • U_star := by rw [hB_mul, hB_mat, Matrix.smul_mul, Matrix.one_mul]
  exact ⟨γ, lt_of_le_of_ne hγ_nn (Ne.symm fun h0 ↦ hDM_ne0 (by simp [hDM_eq, h0])), hDM_eq⟩

/-- Any matrix `P_a` mapping vectors `x i` (`i ∈ J`) onto `P.inwardNormal i` under
`HasDependentFacetNormalsOn P J` has full row rank `P_a.rank = n` (`sec/app.tex:185, 236`). -/
theorem rank_eq_of_map_inwardNormal {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    {J : Finset (Fin m)} (hdep : HasDependentFacetNormalsOn P J) {P_a : Matrix (Fin n) (Fin d) ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)}
    (hmap : ∀ i ∈ J, P_a.toEuclideanLin (x i) = P.inwardNormal i) : P_a.rank = n := by
  obtain ⟨idx, hidxJ, hlin_r⟩ := inwardNormal_indep_of_dep hP hdep
  have hspan_top : Submodule.span ℝ (Set.range fun s : Fin n ↦ P.inwardNormal (idx s)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hlin_r, Fintype.card_fin, finrank_euclideanSpace_fin])
  have hrange_top : LinearMap.range P_a.toEuclideanLin = ⊤ := top_le_iff.mp <| by
    rw [← hspan_top, Submodule.span_le]; rintro _ ⟨s, rfl⟩; exact ⟨x (idx s), hmap _ (hidxJ s)⟩
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hrange_top, finrank_top,
    finrank_euclideanSpace_fin]

/-- **Global matrix and prediction-loss recovery (`lem:sample-global-error`,
`sec/app-proof.tex:201-204`)**: bounded well-conditioned representatives for unit-norm `U p` on `J`
(`HasDependentFacetNormalsOn P J`, `n ≥ 2`) yield `U p → ‖P_DM‖⁻¹ • P_DM` and `predLoss → 0`. -/
theorem lem_sample_global_error (hn2 : 2 ≤ n) {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) {J : Finset (Fin m)}
    (hdep : HasDependentFacetNormalsOn P J) {P_DM : Matrix (Fin n) (Fin d) ℝ}
    (hrank_DM : P_DM.rank = n) {U : ℕ → Matrix (Fin n) (Fin d) ℝ} (hnorm_U : ∀ p, ‖U p‖ = 1)
    {xBar : ℕ → Fin m → Fin (d - n + 1) → EuclideanSpace ℝ (Fin d)}
    (hmap : ∀ p, ∀ i ∈ J, ∀ j : Fin (d - n + 1),
      (U p).toEuclideanLin (xBar p i j) = P.inwardNormal i)
    {R κ : ℝ} (hbdd : ∀ p, ∀ i ∈ J, ∀ j : Fin (d - n + 1), ‖xBar p i j‖ ≤ R) (hκ : 0 < κ)
    (hcond : ∀ p, ∀ i ∈ J, κ ≤ (colsToMatrix (xBar p i)).singularValue (d - n))
    (hray : ∀ i ∈ J, ∀ j : Fin (d - n + 1), Tendsto (fun p ↦ sInf {δ : ℝ | ∃ α : ℝ, 0 ≤ α ∧
      δ = ‖P_DM.toEuclideanLin (xBar p i j) - α • P.inwardNormal i‖}) atTop (𝓝 0)) :
    Tendsto U atTop (𝓝 (‖P_DM‖⁻¹ • P_DM)) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), P_DM.toEuclideanLin x ≠ 0 →
        Tendsto (fun p ↦ predLoss (U p) P_DM x) atTop (𝓝 0) := by
  have hDM_ne0 : P_DM ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hrank_DM; omega
  have hDM_pos : 0 < ‖P_DM‖ := norm_pos_iff.mpr hDM_ne0
  have hU_lim : Tendsto U atTop (𝓝 (‖P_DM‖⁻¹ • P_DM)) := by
    let K₁ : Set (Fin n → Fin d → ℝ) := univ.pi fun _ ↦ univ.pi fun _ ↦ Metric.closedBall 0 1
    let K₂ : Set (J × Fin (d - n + 1) → Vec d) := univ.pi fun _ ↦ Metric.closedBall 0 R
    have hcomp : IsCompact (K₁ ×ˢ K₂) := (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_closedBall 0 1).prod (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R)
    have hmem (p : ℕ) : (fun a b ↦ U p a b, fun q : J × Fin (d - n + 1) ↦ xBar p q.1.1 q.2) ∈
        K₁ ×ˢ K₂ := ⟨fun a _ b _ ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, ← hnorm_U p]
          exact Matrix.norm_apply_le_frobenius_norm (U p) a b,
        fun q _ ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hbdd p q.1.1 q.1.2 q.2⟩
    rw [tendsto_matrix_iff]; intro a₀ b₀; refine tendsto_atTop_of_subseq fun φ hφ_mono ↦ ?_
    obtain ⟨⟨u_star, x_star⟩, -, ψ, hψ_mono, hpair_lim⟩ := hcomp.tendsto_subseq
      (x := fun m ↦ (fun a b ↦ U (φ m) a b, fun q : J × Fin (d - n + 1) ↦ xBar (φ m) q.1.1 q.2))
      fun m ↦ hmem (φ m)
    let θ := φ ∘ ψ; let U_star : Mat n d := Matrix.of u_star
    have hθ_top : Tendsto θ atTop atTop := (hφ_mono.comp hψ_mono).tendsto_atTop
    have hU_ent (a : Fin n) (b : Fin d) : Tendsto (fun l ↦ U (θ l) a b) atTop (𝓝 (U_star a b)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp ((continuous_fst.tendsto _).comp hpair_lim)) a)) b
    have hU_sub : Tendsto (fun l ↦ U (θ l)) atTop (𝓝 U_star) := tendsto_matrix_iff.mpr hU_ent
    have hx_sub (i : Fin m) (hi : i ∈ J) (j : Fin (d - n + 1)) :
        Tendsto (fun l ↦ xBar (θ l) i j) atTop (𝓝 (x_star (⟨i, hi⟩, j))) :=
      (tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hpair_lim)) (⟨i, hi⟩, j)
    have hU_star_norm : ‖U_star‖ = 1 :=
      tendsto_nhds_unique (tendsto_frobenius_norm_of_entries hU_ent) (by simp [hnorm_U])
    have hmap_star (i : Fin m) (hi : i ∈ J) (j : Fin (d - n + 1)) :
        U_star.toEuclideanLin (x_star (⟨i, hi⟩, j)) = P.inwardNormal i :=
      tendsto_nhds_unique (tendsto_toEuclideanLin_apply hU_sub (hx_sub i hi j)) <| by
        simp only [hmap _ i hi j]; exact tendsto_const_nhds
    have hrank_star : U_star.rank = n := rank_eq_of_map_inwardNormal hP hdep (x := fun i ↦
      if hi : i ∈ J then x_star (⟨i, hi⟩, 0) else 0) fun i hi ↦ by simp [hi, hmap_star]
    obtain ⟨idx, hidxJ, hlin_r⟩ := inwardNormal_indep_of_dep hP hdep
    have hlin_cols (i : Fin m) (hi : i ∈ J) :
        LinearIndependent ℝ (fun j : Fin (d - n + 1) ↦ x_star (⟨i, hi⟩, j)) := by
      let v_i : Fin (d - n + 1) → Vec d := fun j ↦ x_star (⟨i, hi⟩, j)
      have hX_norm0 :
          Tendsto (fun l ↦ ‖colsToMatrix (xBar (θ l) i) - colsToMatrix v_i‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using tendsto_frobenius_norm_of_entries (A := 0) fun row col ↦ by
          have hc :=
            ((EuclideanSpace.proj (𝕜 := ℝ) row).continuous.tendsto _).comp (hx_sub i hi col)
          simpa [v_i, colsToMatrix_apply] using tendsto_sub_nhds_zero_iff.mpr hc
      have hsv_lim : Tendsto (fun l ↦ (colsToMatrix (xBar (θ l) i)).singularValue (d - n))
          atTop (𝓝 ((colsToMatrix v_i).singularValue (d - n))) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦
          (Real.norm_eq_abs _).trans_le (Matrix.abs_singularValue_sub_le_frobenius_norm _ _ _))
          hX_norm0
      have hsv_pos := lt_of_lt_of_le hκ (ge_of_tendsto' hsv_lim fun l ↦ hcond (θ l) i hi)
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hmin := Matrix.singularValue_min_mul_norm_le_norm_apply (Nat.succ_pos (d - n))
        (colsToMatrix v_i) (WithLp.toLp 2 g)
      rw [Nat.succ_sub_one, colsToMatrix_toEuclideanLin_eq_sum, hg, norm_zero] at hmin
      exact fun j ↦ congrArg (fun u : Vec (d - n + 1) ↦ u j)
        (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hmin hsv_pos))
    have hray_star (i : Fin m) (hi : i ∈ J) (j : Fin (d - n + 1)) :
        ∃ α : ℝ, 0 ≤ α ∧ P_DM.toEuclideanLin (x_star (⟨i, hi⟩, j)) = α • P.inwardNormal i := by
      let ray_i : Set (Vec n) := {c | ∃ α : ℝ, 0 ≤ α ∧ c = α • P.inwardNormal i}
      have hray_closed : IsClosed ray_i := by
        rw [show ray_i = ⋂ w ∈ facetVertices hP i, normalConeVertex P.carrier w from
          (iInter_normalConeVertex_facetVertices hP i).symm]
        exact isClosed_biInter fun w _ ↦ normalConeVertex_isClosed P.carrier w
      have hDM_lim := ((LinearMap.continuous_of_finiteDimensional P_DM.toEuclideanLin).tendsto _
        ).comp (hx_sub i hi j)
      have h2 : Tendsto
          (fun l ↦ Metric.infDist (P_DM.toEuclideanLin (xBar (θ l) i j)) ray_i) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sInf_norm_sub_ray_eq_infDist] using (hray i hi j).comp hθ_top
      exact (hray_closed.mem_iff_infDist_zero ⟨0, 0, le_rfl, (zero_smul _ _).symm⟩).mpr
        (tendsto_nhds_unique (((Metric.continuous_infDist_pt ray_i).tendsto _).comp hDM_lim) h2)
    have hspan_pre (i : Fin m) (hi : i ∈ J) :
        Submodule.span ℝ (Set.range fun j : Fin (d - n + 1) ↦ x_star (⟨i, hi⟩, j)) =
          Submodule.comap U_star.toEuclideanLin (ℝ ∙ P.inwardNormal i) := by
      let S_i := Submodule.span ℝ (Set.range fun j : Fin (d - n + 1) ↦ x_star (⟨i, hi⟩, j))
      let W_i := Submodule.comap U_star.toEuclideanLin (ℝ ∙ P.inwardNormal i)
      have hSi_le : S_i ≤ W_i := Submodule.span_le.mpr <| by
        rintro _ ⟨j, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_comap, hmap_star i hi j]
        exact Submodule.subset_span (Set.mem_singleton _)
      have hrn := LinearMap.finrank_range_add_finrank_ker U_star.toEuclideanLin
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank_star,
        finrank_euclideanSpace_fin] at hrn; let x0 := x_star (⟨i, hi⟩, 0)
      have hx0_ne : x0 ≠ 0 := fun h0 ↦ P.inwardNormal_ne_zero (hP.row_ne_zero i) <| by
        change x_star (⟨i, hi⟩, 0) = 0 at h0; rw [← hmap_star i hi 0, h0, map_zero]
      have hWi_sub : W_i ≤ LinearMap.ker U_star.toEuclideanLin ⊔ (ℝ ∙ x0) := fun x hx ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
        rw [show x = (x - c • x0) + c • x0 by abel]
        exact Submodule.add_mem_sup
          (by rw [LinearMap.mem_ker, map_sub, map_smul, hmap_star i hi 0, hc, sub_self])
          (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton x0)))
      have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.ker U_star.toEuclideanLin) (ℝ ∙ x0)
      have hspan1 := finrank_span_singleton (K := ℝ) hx0_ne
      have hWi_le := Submodule.finrank_mono hWi_sub; have hSi_le_Wi := Submodule.finrank_mono hSi_le
      have hSi_dim : Module.finrank ℝ S_i = d - n + 1 :=
        (finrank_span_eq_card (hlin_cols i hi)).trans (Fintype.card_fin _)
      exact Submodule.eq_of_le_of_finrank_eq hSi_le
        (by change Module.finrank ℝ S_i = Module.finrank ℝ W_i; omega)
    have hDM_pre (i : Fin m) (hi : i ∈ J) (x : Vec d)
        (hx : U_star.toEuclideanLin x ∈ (ℝ ∙ P.inwardNormal i)) :
        P_DM.toEuclideanLin x ∈ (ℝ ∙ P.inwardNormal i) := by
      rw [← Submodule.mem_comap, ← hspan_pre i hi] at hx
      refine Submodule.span_induction (p := fun y _ ↦ P_DM.toEuclideanLin y ∈ ℝ ∙ P.inwardNormal i)
        ?_ (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
      rintro _ ⟨j, rfl⟩; obtain ⟨α, -, hα⟩ := hray_star i hi j
      exact hα ▸ Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton _))
    have hker_le : LinearMap.ker U_star.toEuclideanLin ≤ LinearMap.ker P_DM.toEuclideanLin := by
      intro z hz; rw [LinearMap.mem_ker] at hz ⊢
      have hdisj := hlin_r.disjoint_span_image (Set.disjoint_singleton.mpr
        (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩))
      simp only [Set.image_singleton] at hdisj
      exact hdisj.le_bot ⟨hDM_pre (idx ⟨0, by omega⟩) (hidxJ _) z (by simp [hz]),
        hDM_pre (idx ⟨1, by omega⟩) (hidxJ _) z (by simp [hz])⟩
    obtain ⟨B, hB_mul⟩ := exists_matrix_mul_eq_of_ker_le hrank_star hker_le
    obtain ⟨γ, hγ_pos, hDM_eq⟩ := exists_pos_smul_of_mul_on hP hdep hDM_ne0 hB_mul fun i hi ↦ by
      obtain ⟨α, hα_nn, hα⟩ := hray_star i hi 0
      have h1 : P_DM.toEuclideanLin (x_star (⟨i, hi⟩, 0)) =
          B.toEuclideanLin (U_star.toEuclideanLin (x_star (⟨i, hi⟩, 0))) := by
        rw [hB_mul, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      rw [hmap_star i hi 0, hα] at h1; exact ⟨α, hα_nn, h1.symm⟩
    have hγ_norm : γ = ‖P_DM‖ := by
      rw [hDM_eq, norm_smul, Real.norm_of_nonneg hγ_pos.le, hU_star_norm, mul_one]
    have hU_star_eq : U_star = ‖P_DM‖⁻¹ • P_DM := by
      rw [← hγ_norm, hDM_eq, smul_smul, inv_mul_cancel₀ hγ_pos.ne', one_smul]
    exact ⟨ψ, hψ_mono, hU_star_eq ▸ hU_ent a₀ b₀⟩
  refine ⟨hU_lim, fun x hx ↦ ?_⟩; let c := P_DM.toEuclideanLin x; let c_lim := ‖P_DM‖⁻¹ • c
  have hc_lim_ne0 : c_lim ≠ 0 := smul_ne_zero (inv_ne_zero hDM_pos.ne') hx
  have hUp_x : Tendsto (fun p ↦ (U p).toEuclideanLin x) atTop (𝓝 c_lim) := by
    simpa [c_lim, c, map_smul] using tendsto_toEuclideanLin_apply hU_lim tendsto_const_nhds
  have hang_cont : ContinuousAt (fun y : Vec n ↦ InnerProductGeometry.angle y c) c_lim :=
    Real.continuous_arccos.continuousAt.comp
      ((continuous_id.inner continuous_const).continuousAt.div
        (continuous_norm.mul continuous_const).continuousAt
        (mul_ne_zero (norm_ne_zero_iff.mpr hc_lim_ne0) (norm_ne_zero_iff.mpr hx)))
  have hang0 : InnerProductGeometry.angle c_lim c = 0 := by
    dsimp [c_lim]; rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hDM_pos),
      InnerProductGeometry.angle_self hx]
  simpa only [predLoss_def, extAngle_of_ne_zero_right hx] using hang0 ▸ hang_cont.tendsto.comp hUp_x
end AsymptoticRecovery

/-! ### 3. Convergence of Adaptive Boundary Sampling and Parameter Schedules -/
section ConvergenceTheorems
variable {n m d : ℕ}
/-- First step at which the $\Delta$-stopping test holds on `D_stream t` (`algo:attack`). -/
noncomputable def attackStoppingTime {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (Δ : ℝ) (P_stream : ℕ → Matrix (Fin n) (Fin d) ℝ)
    (D_stream : ℕ → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) : ℕ :=
  sInf {t : ℕ | ∀ p ∈ D_stream t, ∀ v ∈ hP.vertices,
    ⟪(P_stream t).toEuclideanLin p.1, p.2 - v⟫_ℝ ≤ Δ}
theorem attackStoppingTime_def {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (Δ P_stream D_stream) : attackStoppingTime (d := d) hP Δ P_stream D_stream =
      sInf {t : ℕ | ∀ p ∈ D_stream t, ∀ v ∈ hP.vertices,
        ⟪(P_stream t).toEuclideanLin p.1, p.2 - v⟫_ℝ ≤ Δ} := (rfl)
/-- Terminal normalized prediction matrix $P^T$ of `algo:attack` (`sec/attacker.tex:47`). -/
noncomputable def attackOutput {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (Δ : ℝ) (P_stream : ℕ → Matrix (Fin n) (Fin d) ℝ)
    (D_stream : ℕ → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin d) ℝ := P_stream (attackStoppingTime hP Δ P_stream D_stream)
theorem attackOutput_def {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (Δ P_stream D_stream) : attackOutput (d := d) hP Δ P_stream D_stream =
      P_stream (attackStoppingTime hP Δ P_stream D_stream) := (rfl)
/-- `attackStoppingTime` realizes the unique valid `IsAttackRun` stopping update count and bound. -/
theorem attackStoppingTime_spec {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    {Δ R : ℝ} (hΔ : 0 < Δ) (hR : 0 < R) {P_stream : ℕ → Matrix (Fin n) (Fin d) ℝ}
    {D_stream : ℕ → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))}
    (htraj : IsAttackTrajectory hP Δ P_stream D_stream)
    (hbdd : ∀ t : ℕ, ∀ p ∈ D_stream t, ‖p.1‖ ≤ R) :
    IsAttackRun hP Δ (attackStoppingTime hP Δ P_stream D_stream)
        (fun s ↦ P_stream s.val) (fun s ↦ D_stream s.val) ∧
      (attackStoppingTime hP Δ P_stream D_stream : ℝ) ≤
        (1 + 2 * R * maxVertexDiam hP / Δ) ^ (n * d) := by
  obtain ⟨T, ⟨hrun, hle⟩, _⟩ := existsUnique_attackRun_of_trajectory hP hΔ hR htraj hbdd
  have hr := Eq.mp (isAttackRun_def hP Δ T (fun s ↦ P_stream s.val) (fun s ↦ D_stream s.val)) hrun
  let S : Set ℕ := {t | ∀ p ∈ D_stream t, ∀ v ∈ hP.vertices,
    ⟪(P_stream t).toEuclideanLin p.1, p.2 - v⟫_ℝ ≤ Δ}
  have hT_eq : attackStoppingTime hP Δ P_stream D_stream = T := by
    rw [attackStoppingTime_def]
    refine le_antisymm (Nat.sInf_le hr.2.2.2.2) (not_lt.mp fun hlt ↦ ?_)
    obtain ⟨p, hp, v, hv, hgt⟩ := hr.2.2.2.1 ⟨sInf S, hlt⟩
    linarith [show Δ < ⟪(P_stream (sInf S)).toEuclideanLin p.1, p.2 - v⟫_ℝ from hgt,
      Nat.sInf_mem (⟨T, hr.2.2.2.2⟩ : S.Nonempty) p hp v hv]
  exact hT_eq ▸ ⟨hrun, hle⟩
private lemma norm_last_eq_one_of_isAttackRun {P : LinearPolytope n m}
    {hP : IsIrredundantCompactPolytope P} {Δ : ℝ} {T : ℕ} {P_stream : ℕ → Mat n d}
    {D_stream : ℕ → List (Vec d × Vec n)}
    (hrun : IsAttackRun hP Δ T (fun s ↦ P_stream s.val) (fun s ↦ D_stream s.val)) :
    ‖P_stream T‖ = 1 ∧ ∀ q ∈ D_stream T, ∀ v ∈ hP.vertices,
      ⟪(P_stream T).toEuclideanLin q.1, q.2 - v⟫_ℝ ≤ Δ := by
  have hr := Eq.mp (isAttackRun_def hP Δ T (fun s ↦ P_stream s.val) (fun s ↦ D_stream s.val)) hrun
  refine ⟨?_, hr.2.2.2.2⟩; rcases Nat.eq_zero_or_pos T with rfl | hpos
  · exact hr.1
  · have := (hr.2.2.1 ⟨T - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩).1; simpa [Nat.sub_add_cancel hpos]
/-- **Restricted Boundary Sampling convergence (`lem:restricted-boundary-sampling-convergence`,
`sec/app.tex:263-266`)**: finite termination and asymptotic recovery of `‖P_DM‖⁻¹ • P_DM`. -/
theorem lem_restricted_boundary_sampling_convergence (hn2 : 2 ≤ n) {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) {J : Finset (Fin m)}
    (hdep : HasDependentFacetNormalsOn P J)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) {P_DM : Matrix (Fin n) (Fin d) ℝ}
    (hrank_DM : P_DM.rank = n) {S_Δ : Set ℝ} (hS_pos : ∀ Δ ∈ S_Δ, 0 < Δ) {M : ℝ → ℝ}
    {P_stream : ℝ → ℕ → Matrix (Fin n) (Fin d) ℝ}
    {D_stream : ℝ → ℕ → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))}
    (call : ∀ (Δ : ℝ) (t : ℕ), BoundarySamplingCall P hP (P_stream Δ t) (M Δ) (d - n + 1))
    (hM_ge1 : ∀ Δ ∈ S_Δ, 1 ≤ M Δ)
    (htraj : ∀ Δ ∈ S_Δ, IsAttackTrajectory hP Δ (P_stream Δ) (D_stream Δ))
    (hret : ∀ Δ ∈ S_Δ, ∀ t : ℕ, (call Δ t).RetainsQueriesOn wStar P_DM J (D_stream Δ t))
    {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hbdd_D : ∀ Δ ∈ S_Δ, ∀ t : ℕ, ∀ p ∈ D_stream Δ t, ‖p.1‖ ≤ R)
    (hbdd_xBar : ∀ Δ ∈ S_Δ, ∀ (t : ℕ) (ℓ : Fin m) (j : Fin (d - n + 1)), ‖(call Δ t).xBar ℓ j‖ ≤ R)
    (hcond : ∀ Δ ∈ S_Δ, ∀ t : ℕ, ∀ i ∈ J, κ ≤ ((call Δ t).repMatrix i).singularValue (d - n))
    (hM_top : Tendsto M (𝓝[S_Δ] 0) atTop)
    (hstop_ev : ∀ᶠ Δ in 𝓝[S_Δ] 0, Δ * (M Δ + (maxActiveCount hP : ℝ) - 1) < etaS hP) :
    (∀ Δ ∈ S_Δ, (∃! T, IsAttackRun hP Δ T (fun s ↦ P_stream Δ s.val) (fun s ↦ D_stream Δ s.val) ∧
          (T : ℝ) ≤ (1 + 2 * R * maxVertexDiam hP / Δ) ^ (n * d)) ∧
      IsAttackRun hP Δ (attackStoppingTime hP Δ (P_stream Δ) (D_stream Δ))
        (fun s ↦ P_stream Δ s.val) (fun s ↦ D_stream Δ s.val) ∧
      (attackStoppingTime hP Δ (P_stream Δ) (D_stream Δ) : ℝ) ≤
        (1 + 2 * R * maxVertexDiam hP / Δ) ^ (n * d)) ∧
    Tendsto (fun Δ ↦ attackOutput hP Δ (P_stream Δ) (D_stream Δ)) (𝓝[S_Δ] 0) (𝓝 (‖P_DM‖⁻¹ • P_DM)) ∧
    ∀ x : EuclideanSpace ℝ (Fin d), P_DM.toEuclideanLin x ≠ 0 →
      Tendsto (fun Δ ↦ predLoss (attackOutput hP Δ (P_stream Δ) (D_stream Δ)) P_DM x)
        (𝓝[S_Δ] 0) (𝓝 0) := by
  have hterm (Δ : ℝ) (hΔ : Δ ∈ S_Δ) := And.intro
    (existsUnique_attackRun_of_trajectory hP (hS_pos Δ hΔ) hR (htraj Δ hΔ) (hbdd_D Δ hΔ))
    (attackStoppingTime_spec hP (hS_pos Δ hΔ) hR (htraj Δ hΔ) (hbdd_D Δ hΔ))
  have hseq_rec (Δ_seq : ℕ → ℝ) (hΔ_seq : Tendsto Δ_seq atTop (𝓝[S_Δ] 0)) :
      Tendsto (fun p ↦ attackOutput hP (Δ_seq p) (P_stream (Δ_seq p)) (D_stream (Δ_seq p)))
        atTop (𝓝 (‖P_DM‖⁻¹ • P_DM)) ∧
      ∀ x : Vec d, P_DM.toEuclideanLin x ≠ 0 → Tendsto (fun p ↦ predLoss (attackOutput hP (Δ_seq p)
        (P_stream (Δ_seq p)) (D_stream (Δ_seq p))) P_DM x) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hΔ_seq).2
    let δ (k : ℕ) : ℝ := Δ_seq (k + N); have hδ_mem (k : ℕ) : δ k ∈ S_Δ := hN _ (by omega)
    have hδ_nhds : Tendsto δ atTop (𝓝[S_Δ] 0) := (tendsto_add_atTop_iff_nat N).mpr hΔ_seq
    let T_k (k : ℕ) := attackStoppingTime hP (δ k) (P_stream (δ k)) (D_stream (δ k))
    let call_k (k : ℕ) := call (δ k) (T_k k)
    have hlast (k : ℕ) := norm_last_eq_one_of_isAttackRun (hterm (δ k) (hδ_mem k)).2.1
    have hedge := lem_sample_error_edge hP hwStar P_DM J call_k (fun k ↦ hM_ge1 (δ k) (hδ_mem k))
      (fun k ↦ (hlast k).2) (fun k ↦ hret (δ k) (hδ_mem k) (T_k k)) hR
      (fun k ℓ j ↦ hbdd_xBar (δ k) (hδ_mem k) (T_k k) ℓ j)
      (hM_top.comp hδ_nhds) (hδ_nhds.eventually hstop_ev)
    have hglob := lem_sample_global_error hn2 hP hdep hrank_DM (fun k ↦ (hlast k).1)
      (fun k i _ j ↦ (call_k k).map_xBar i j)
      (fun k i _ j ↦ hbdd_xBar (δ k) (hδ_mem k) (T_k k) i j) hκ
      (fun k i hi ↦ Eq.mp (congrArg (fun M ↦ κ ≤ M.singularValue (d - n))
        ((call_k k).repMatrix_def i)) (hcond (δ k) (hδ_mem k) (T_k k) i hi))
      (fun i hi j ↦ (hedge i hi j).2)
    refine ⟨(tendsto_add_atTop_iff_nat N).mp
        (by simpa only [attackOutput_def, T_k, δ] using hglob.1),
      fun x hx ↦ (tendsto_add_atTop_iff_nat N).mp
        (by simpa only [attackOutput_def, T_k, δ] using hglob.2 x hx)⟩
  refine ⟨hterm, tendsto_matrix_iff.mpr fun a b ↦ Filter.tendsto_iff_seq_tendsto.mpr
    fun Δ_seq hΔ_seq ↦ tendsto_matrix_iff.mp (hseq_rec Δ_seq hΔ_seq).1 a b,
    fun x hx ↦ Filter.tendsto_iff_seq_tendsto.mpr fun Δ_seq hΔ_seq ↦ (hseq_rec Δ_seq hΔ_seq).2 x hx⟩
/-- **Global termination and recovery of Boundary Sampling (`thm:sample-global-error`,
`sec/app.tex:211-213`)**: full-polytope specialization under `HasDependentFacetNormals P`. -/
theorem thm_sample_global_error (hn2 : 2 ≤ n) {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) (hdep : HasDependentFacetNormals P)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) {P_DM : Matrix (Fin n) (Fin d) ℝ}
    (hrank_DM : P_DM.rank = n) {S_Δ : Set ℝ} (hS_pos : ∀ Δ ∈ S_Δ, 0 < Δ) {M : ℝ → ℝ}
    {P_stream : ℝ → ℕ → Matrix (Fin n) (Fin d) ℝ}
    {D_stream : ℝ → ℕ → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))}
    (call : ∀ (Δ : ℝ) (t : ℕ), BoundarySamplingCall P hP (P_stream Δ t) (M Δ) (d - n + 1))
    (hM_ge1 : ∀ Δ ∈ S_Δ, 1 ≤ M Δ)
    (htraj : ∀ Δ ∈ S_Δ, IsAttackTrajectory hP Δ (P_stream Δ) (D_stream Δ))
    (hret : ∀ Δ ∈ S_Δ, ∀ t : ℕ, (call Δ t).RetainsQueries wStar P_DM (D_stream Δ t))
    {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hbdd_D : ∀ Δ ∈ S_Δ, ∀ t : ℕ, ∀ p ∈ D_stream Δ t, ‖p.1‖ ≤ R)
    (hcond : ∀ Δ ∈ S_Δ, ∀ (t : ℕ) (i : Fin m), κ ≤ ((call Δ t).repMatrix i).singularValue (d - n))
    (hM_top : Tendsto M (𝓝[S_Δ] 0) atTop)
    (hstop_ev : ∀ᶠ Δ in 𝓝[S_Δ] 0, Δ * (M Δ + (maxActiveCount hP : ℝ) - 1) < etaS hP) :
    (∀ Δ ∈ S_Δ, (∃! T, IsAttackRun hP Δ T (fun s ↦ P_stream Δ s.val) (fun s ↦ D_stream Δ s.val) ∧
          (T : ℝ) ≤ (1 + 2 * R * maxVertexDiam hP / Δ) ^ (n * d)) ∧
      IsAttackRun hP Δ (attackStoppingTime hP Δ (P_stream Δ) (D_stream Δ))
        (fun s ↦ P_stream Δ s.val) (fun s ↦ D_stream Δ s.val) ∧
      (attackStoppingTime hP Δ (P_stream Δ) (D_stream Δ) : ℝ) ≤
        (1 + 2 * R * maxVertexDiam hP / Δ) ^ (n * d)) ∧
    Tendsto (fun Δ ↦ attackOutput hP Δ (P_stream Δ) (D_stream Δ)) (𝓝[S_Δ] 0) (𝓝 (‖P_DM‖⁻¹ • P_DM)) ∧
    ∀ x : EuclideanSpace ℝ (Fin d), P_DM.toEuclideanLin x ≠ 0 →
      Tendsto (fun Δ ↦ predLoss (attackOutput hP Δ (P_stream Δ) (D_stream Δ)) P_DM x)
        (𝓝[S_Δ] 0) (𝓝 0) :=
  have hret_univ (Δ : ℝ) (hΔ : Δ ∈ S_Δ) (t : ℕ) :=
    Eq.mp ((call Δ t).retainsQueries_def wStar P_DM (D_stream Δ t)) (hret Δ hΔ t)
  have hbdd_xBar (Δ : ℝ) (hΔ : Δ ∈ S_Δ) (t : ℕ) (ℓ : Fin m) (j : Fin (d - n + 1)) :
      ‖(call Δ t).xBar ℓ j‖ ≤ R := hbdd_D Δ hΔ t (_, _)
    ((Eq.mp ((call Δ t).retainsQueriesOn_def wStar P_DM Finset.univ (D_stream Δ t))
      (hret_univ Δ hΔ t)).1 ℓ (Finset.mem_univ ℓ) j)
  lem_restricted_boundary_sampling_convergence hn2 hP
    (Eq.mp (hasDependentFacetNormals_def P) hdep) hwStar hrank_DM hS_pos call hM_ge1 htraj
    hret_univ hR hκ hbdd_D hbdd_xBar (fun Δ hΔ t i _ ↦ hcond Δ hΔ t i) hM_top hstop_ev
/-- **Asymptotic prediction-loss recovery over $\Delta \downarrow 0$
(`thm:sample-global-error-informal`, `sec/attacker.tex:79-81`)**: `S_Δ = Ioi 0`. -/
theorem thm_sample_global_error_informal (hn2 : 2 ≤ n) {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) (hdep : HasDependentFacetNormals P)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) {P_DM : Matrix (Fin n) (Fin d) ℝ}
    (hrank_DM : P_DM.rank = n) {M : ℝ → ℝ} {P_stream : ℝ → ℕ → Matrix (Fin n) (Fin d) ℝ}
    {D_stream : ℝ → ℕ → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))}
    (call : ∀ (Δ : ℝ) (t : ℕ), BoundarySamplingCall P hP (P_stream Δ t) (M Δ) (d - n + 1))
    (hM_ge1 : ∀ Δ > 0, 1 ≤ M Δ) (htraj : ∀ Δ > 0, IsAttackTrajectory hP Δ (P_stream Δ) (D_stream Δ))
    (hret : ∀ Δ > 0, ∀ t : ℕ, (call Δ t).RetainsQueries wStar P_DM (D_stream Δ t))
    {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hbdd_D : ∀ Δ > 0, ∀ t : ℕ, ∀ p ∈ D_stream Δ t, ‖p.1‖ ≤ R)
    (hcond : ∀ Δ > 0, ∀ (t : ℕ) (i : Fin m), κ ≤ ((call Δ t).repMatrix i).singularValue (d - n))
    (hM_top : Tendsto M (𝓝[>] 0) atTop)
    (hstop_ev : ∀ᶠ Δ in 𝓝[>] 0, Δ * (M Δ + (maxActiveCount hP : ℝ) - 1) < etaS hP) :
    (∀ Δ > 0, IsAttackRun hP Δ (attackStoppingTime hP Δ (P_stream Δ) (D_stream Δ))
        (fun s ↦ P_stream Δ s.val) (fun s ↦ D_stream Δ s.val) ∧
      (attackStoppingTime hP Δ (P_stream Δ) (D_stream Δ) : ℝ) ≤
        (1 + 2 * R * maxVertexDiam hP / Δ) ^ (n * d)) ∧
    Tendsto (fun Δ ↦ attackOutput hP Δ (P_stream Δ) (D_stream Δ)) (𝓝[>] 0) (𝓝 (‖P_DM‖⁻¹ • P_DM)) ∧
    ∀ x : EuclideanSpace ℝ (Fin d), P_DM.toEuclideanLin x ≠ 0 →
      Tendsto (fun Δ ↦ predLoss (attackOutput hP Δ (P_stream Δ) (D_stream Δ)) P_DM x)
        (𝓝[>] 0) (𝓝 0) :=
  let hmain := thm_sample_global_error hn2 hP hdep hwStar hrank_DM (S_Δ := Ioi 0)
    (fun _ hΔ ↦ hΔ) call hM_ge1 htraj hret hR hκ hbdd_D hcond hM_top hstop_ev
  ⟨fun Δ hΔ ↦ (hmain.1 Δ hΔ).2, hmain.2⟩
/-- Coupled limit criterion for `eq:stopping` (`sec/app.tex:214-215`). -/
theorem eventually_stopping_of_tendsto_mul_zero {S_Δ : Set ℝ} {M : ℝ → ℝ}
    (hmul : Tendsto (fun Δ ↦ Δ * M Δ) (𝓝[S_Δ] 0) (𝓝 0)) (K : ℕ) :
    Tendsto (fun Δ ↦ Δ * (M Δ + (K : ℝ) - 1)) (𝓝[S_Δ] 0) (𝓝 0) ∧
      ∀ {η : ℝ}, 0 < η → ∀ᶠ Δ in 𝓝[S_Δ] 0, Δ * (M Δ + (K : ℝ) - 1) < η := by
  have hlin : Tendsto (fun Δ : ℝ ↦ Δ * ((K : ℝ) - 1)) (𝓝[S_Δ] 0) (𝓝 0) := by
    have h := (tendsto_nhdsWithin_of_tendsto_nhds (s := S_Δ)
      (continuous_id.tendsto 0)).mul_const ((K : ℝ) - 1)
    rwa [id_eq, zero_mul] at h
  have hsum : Tendsto (fun Δ ↦ Δ * (M Δ + (K : ℝ) - 1)) (𝓝[S_Δ] 0) (𝓝 0) := by
    simpa only [add_zero, show ∀ Δ : ℝ, Δ * M Δ + Δ * ((K : ℝ) - 1) = Δ * (M Δ + (K : ℝ) - 1) by
      intro; ring] using hmul.add hlin
  exact ⟨hsum, fun hη ↦ hsum.eventually (gt_mem_nhds hη)⟩
/-- Canonical proximity schedule $M(\Delta) = \max\{1, \Delta^{-1/2}\}$ (`sec/app.tex:215`). -/
noncomputable def defaultProximitySchedule (Δ : ℝ) : ℝ := max 1 (Δ ^ (-(1 / 2 : ℝ)))
theorem defaultProximitySchedule_def :
    defaultProximitySchedule = fun Δ : ℝ ↦ max 1 (Δ ^ (-(1 / 2 : ℝ))) := (rfl)
@[simp, grind =] theorem defaultProximitySchedule_apply (Δ : ℝ) :
    defaultProximitySchedule Δ = max 1 (Δ ^ (-(1 / 2 : ℝ))) := (rfl)
/-- Verification of all coupling requirements for `defaultProximitySchedule` (`sec/app.tex:215`). -/
theorem defaultProximitySchedule_spec :
    (∀ Δ : ℝ, 1 ≤ defaultProximitySchedule Δ) ∧ Tendsto defaultProximitySchedule (𝓝[>] 0) atTop ∧
      Tendsto (fun Δ : ℝ ↦ Δ * defaultProximitySchedule Δ) (𝓝[>] 0) (𝓝 0) ∧
      ∀ (K : ℕ) {η : ℝ}, 0 < η →
        ∀ᶠ Δ in 𝓝[>] 0, Δ * (defaultProximitySchedule Δ + (K : ℝ) - 1) < η := by
  have hge1 (Δ : ℝ) : 1 ≤ defaultProximitySchedule Δ := le_max_left 1 _
  have htop : Tendsto defaultProximitySchedule (𝓝[>] 0) atTop := tendsto_atTop_mono
    (fun Δ ↦ le_max_right 1 _) (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 2 : ℝ) < 0))
  have hmul : Tendsto (fun Δ : ℝ ↦ Δ * defaultProximitySchedule Δ) (𝓝[>] 0) (𝓝 0) := by
    have hcont := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0
    rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hcont
    have hub : Tendsto (fun Δ : ℝ ↦ Δ + Δ ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        (continuous_id.tendsto 0)).add (tendsto_nhdsWithin_of_tendsto_nhds hcont)
      rwa [id_eq, add_zero] at h
    refine squeeze_zero' (by
      filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ)
      exact mul_nonneg hΔ.le (zero_le_one.trans (hge1 Δ))) ?_ hub
    filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ); rw [defaultProximitySchedule_apply]
    have hpow : 0 ≤ Δ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hΔ.le _
    refine (mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right hpow) (le_add_of_nonneg_left zero_le_one))
      hΔ.le).trans_eq ?_
    rw [mul_add, mul_one]; nth_rw 2 [← Real.rpow_one Δ]; rw [← Real.rpow_add hΔ]; norm_num
  exact ⟨hge1, htop, hmul, fun K {η} hη ↦ (eventually_stopping_of_tendsto_mul_zero hmul K).2 hη⟩
end ConvergenceTheorems
end Papers.arxiv_2610_29918
