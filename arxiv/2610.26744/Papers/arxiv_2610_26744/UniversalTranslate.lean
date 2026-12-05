module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "Finite convexification by
   Minkowski summation", arXiv:2610.26744, https://arxiv.org/abs/2610.26744. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26744.Defs
public import Papers.arxiv_2610_26744.LowerDimensional

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Geometry.Convex.Grunbaum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section

/-!
# Universal Translate Characterization of Finite Convexification

Formalization of Section 3 and Theorem 1.1 of Mark Meyer's paper
"Finite convexification by Minkowski summation" (`arXiv:2610.26744`):

- **Lemma 3.1 (`lemma_characterizing_sumset`)**: For nonempty compact convex sets
  $K, V \subset \mathbb{R}^n$ with $0 \in \mathrm{relint}(K)$,
  $V + K = V \cup \bigcup_{u \in \mathbb{S}^{n-1}} \mathrm{conv}(V_u \cup (V + K)_u)$.
- **Minkowski's centroid inclusion (`neg_subset_finrank_smul_of_relativeCentroid_eq_zero`)**
  and **Lemma 3.2 (`lemma_translate_face_containment`)**: If $G \subset \mathbb{R}^n$ is nonempty
  compact convex with $g(G) = 0$ and $m = \dim(G)$, then $-G \subseteq m G$ and
  $(m + 1)^{-1}(G_u - p) \subseteq G$ for every $u \in \mathbb{S}^{n-1}$ and $p \in G_u$.
- **Lemma 3.3 (`lemma_finite_convex_faces_condition`)**: For compact convex $K \subset \mathbb{R}^n$
  with $\dim(K) \ge 1$ and nonempty compact $A \subset \mathbb{R}^n$,
  $c^{(K)}(A) < \infty \iff \Lambda^{(K)}(A) < \infty$, with quantitative bound
  $c^{(K)}(A) \le \max\{\rho^{(K^*)}(A), (1 + \dim K)\Lambda^{(K)}(A)\}$.
- **Lemma 3.4 (`lemma_cover_convex_index_equivalence`)**: $c^{(G)}(B) = \Delta^{(G)}(B)$ in
  $\mathbb{R}_{\ge 0}^\infty$ for nonempty compact convex $G$ and nonempty compact $B$.
- **Theorem 1.1 (`theorem_finite_condition_universal_translate`)**:
  $c^{(K)}(A) < \infty \iff \sup_{u \in \mathbb{S}^{n-1}} \Delta^{(K_u)}(A_u) < \infty$.

## Main declarations

- `Papers.arxiv_2610_26744.lemma_characterizing_sumset`
- `Papers.arxiv_2610_26744.neg_subset_finrank_smul_of_relativeCentroid_eq_zero`
- `Papers.arxiv_2610_26744.lemma_translate_face_containment`
- `Papers.arxiv_2610_26744.lemma_finite_convex_faces_condition`
- `Papers.arxiv_2610_26744.lemma_cover_convex_index_equivalence`
- `Papers.arxiv_2610_26744.theorem_finite_condition_universal_translate`

## Source correspondence

Compiled source:
`generalized_schneider_index/2_MEYER_generalized_index.tex`
(`arXiv:2610.26744`).

- Section 1, Theorem 1.1 (`\label{theorem:finite_condition_universal_translate}`, lines 49–54,
  429–440): `theorem_finite_condition_universal_translate`.
- Section 3, Lemma 3.1 (`\label{lemma:characterizing_sumset_lemma}`, lines 250–283):
  `lemma_characterizing_sumset`.
- Section 3, Lemma 3.2 (`\label{lemma:translate_face_containment}`, lines 285–299):
  `neg_subset_finrank_smul_of_relativeCentroid_eq_zero`, `lemma_translate_face_containment`.
- Section 3, Lemma 3.3 (`\label{lemma:finite_convex_faces_condition}`, lines 301–389):
  `lemma_finite_convex_faces_condition`.
- Section 3, Lemma 3.4 (`\label{lemma:cover_convex_index_equivalence}`, lines 391–427):
  `lemma_cover_convex_index_equivalence`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Papers.arxiv_2610_26744

/-! ### 1. Sumset boundary decomposition (Lemma 3.1) -/

section SumsetDecomposition

private lemma isClosed_mem_add_smul {n : ℕ}
    {V K : Set (EuclideanSpace ℝ (Fin n))} (hV : IsCompact V) (hK : IsCompact K)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed {t : ℝ | x ∈ V + t • K} := by
  refine isSeqClosed_iff_isClosed.mp fun t a ht hlim ↦ ?_
  have hex : ∀ m : ℕ, ∃ v ∈ V, ∃ k ∈ K, v + t m • k = x := fun m ↦ by
    obtain ⟨v, hv, _, ⟨k, hk, rfl⟩, hvk⟩ := ht m
    exact ⟨v, hv, k, hk, hvk⟩
  choose v hv k hk hvk using hex
  obtain ⟨⟨v₀, k₀⟩, ⟨hv₀, hk₀⟩, φ, hφ_mono, hφ_lim⟩ :=
    (hV.prod hK).tendsto_subseq (x := fun m ↦ (v m, k m)) fun m ↦ ⟨hv m, hk m⟩
  have ht_sub : Tendsto (t ∘ φ) atTop (𝓝 a) := hlim.comp hφ_mono.tendsto_atTop
  have hv_sub : Tendsto (v ∘ φ) atTop (𝓝 v₀) := continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hk_sub : Tendsto (k ∘ φ) atTop (𝓝 k₀) := continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hsum_lim : Tendsto (fun m ↦ v (φ m) + t (φ m) • k (φ m)) atTop (𝓝 (v₀ + a • k₀)) :=
    hv_sub.add (ht_sub.smul hk_sub)
  have hconst : (fun m ↦ v (φ m) + t (φ m) • k (φ m)) = fun _ ↦ x :=
    funext fun m ↦ hvk (φ m)
  rw [hconst] at hsum_lim
  have hxeq : x = v₀ + a • k₀ := tendsto_nhds_unique tendsto_const_nhds hsum_lim
  exact ⟨v₀, hv₀, a • k₀, ⟨k₀, hk₀, rfl⟩, hxeq.symm⟩

private lemma exists_strict_separating_sphere_of_not_mem {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) (hS_conv : Convex ℝ S)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ S) :
    ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y ∈ S, ⟪y, u⟫ < ⟪x, u⟫ := by
  obtain ⟨f, u, v, hfS, huv, hfx⟩ :=
    geometric_hahn_banach_compact_closed hS_conv hS_comp (convex_singleton x) isClosed_singleton
      (Set.disjoint_singleton_right.mpr hx)
  let w : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
  have hinner : ∀ z : EuclideanSpace ℝ (Fin n), ⟪z, w⟫ = f z := fun z ↦ by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hlt_w : ∀ y ∈ S, ⟪y, w⟫ < ⟪x, w⟫ := fun y hy ↦ by
    rw [hinner y, hinner x]
    exact ((hfS y hy).trans huv).trans (hfx x rfl)
  have hw_ne : w ≠ 0 := by
    obtain ⟨y, hy⟩ := hS_ne
    intro hw0
    have h0 := hlt_w y hy
    simp [hw0] at h0
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  refine ⟨u, ?_, fun y hy ↦ ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ hwnorm_pos.ne'
  · simp only [u, real_inner_smul_right]
    exact mul_lt_mul_of_pos_left (hlt_w y hy) (inv_pos.mpr hwnorm_pos)

/-- Lemma 3.1:
If $K, V \subset \mathbb{R}^n$ are nonempty compact convex sets with $0 \in \mathrm{relint}(K)$,
then $V + K = V \cup \bigcup_{u \in \mathbb{S}^{n-1}} \mathrm{conv}(V_u \cup (V + K)_u)$. -/
theorem lemma_characterizing_sumset {n : ℕ}
    {K V : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ intrinsicInterior ℝ K)
    (hV_comp : IsCompact V) (hV_ne : V.Nonempty) (hV_conv : Convex ℝ V) :
    V + K = V ∪ ⋃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      convexHull ℝ (exposedSet V u.1 ∪ exposedSet (V + K) u.1) := by
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := intrinsicInterior_subset h0
  have hV_sub_VK : V ⊆ V + K := fun v hv ↦ ⟨v, hv, 0, h0K, add_zero v⟩
  apply subset_antisymm
  · intro x hxVK
    by_cases hxV : x ∈ V
    · exact Or.inl hxV
    · refine Or.inr ?_
      let T : Set ℝ := Icc (0 : ℝ) 1 ∩ {t : ℝ | x ∈ V + t • K}
      have hT_ne : T.Nonempty := ⟨1, right_mem_Icc.mpr zero_le_one, by simpa using hxVK⟩
      have hT_comp : IsCompact T :=
        isCompact_Icc.inter_right (isClosed_mem_add_smul hV_comp hK_comp x)
      let τ : ℝ := sInf T
      have hτ_mem : τ ∈ T := hT_comp.sInf_mem hT_ne
      have hx_τ : x ∈ V + τ • K := hτ_mem.2
      have hτ_pos : 0 < τ := by
        refine lt_of_le_of_ne hτ_mem.1.1 fun h0eq ↦ hxV ?_
        have hx0 : x ∈ V + (0 : ℝ) • K := h0eq ▸ hx_τ
        obtain ⟨v, hv, _, ⟨k, _, rfl⟩, rfl⟩ := hx0
        simpa using hv
      let t : ℕ → ℝ := fun m ↦ (1 - 1 / ((m : ℝ) + 2)) * τ
      have ht_nonneg : ∀ m : ℕ, 0 ≤ t m := fun m ↦ by
        have hm : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        exact mul_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hm)) hτ_mem.1.1
      have ht_lt_τ : ∀ m : ℕ, t m < τ := fun m ↦ by
        have hpos : 0 < 1 / ((m : ℝ) + 2) := one_div_pos.mpr (by positivity)
        nlinarith
      have ht_lim : Tendsto t atTop (𝓝 τ) := by
        have hinv0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
          convert hinv0 using 2 with m
          push_cast; ring
        have hsub : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub hinv
        dsimp only [t]
        simpa using hsub.mul_const τ
      have hx_not_t : ∀ m : ℕ, x ∉ V + t m • K := fun m hmem ↦ by
        have hmT : t m ∈ T := ⟨⟨ht_nonneg m, (ht_lt_τ m).le.trans hτ_mem.1.2⟩, hmem⟩
        exact not_lt_of_ge (csInf_le hT_comp.bddBelow hmT) (ht_lt_τ m)
      have hsep : ∀ m : ℕ, ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∀ y ∈ V + t m • K, ⟪y, u⟫ < ⟪x, u⟫ := fun m ↦
        exists_strict_separating_sphere_of_not_mem
          (hV_comp.add (hK_comp.smul (t m))) (hV_ne.add hK_ne.smul_set)
          (hV_conv.add (hK_conv.smul (t m))) (hx_not_t m)
      choose u hu_sph hu_lt using hsep
      obtain ⟨u₀, hu₀_sph, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hu_sph
      have hmax : ∀ y ∈ V + τ • K, ⟪y, u₀⟫ ≤ ⟪x, u₀⟫ := by
        rintro _ ⟨v, hv, _, ⟨k, hk, rfl⟩, rfl⟩
        have ht_sub : Tendsto (t ∘ φ) atTop (𝓝 τ) := ht_lim.comp hφ_mono.tendsto_atTop
        have h_lhs : Tendsto (fun m ↦ ⟪v + t (φ m) • k, u (φ m)⟫) atTop (𝓝 ⟪v + τ • k, u₀⟫) :=
          (tendsto_const_nhds.add (ht_sub.smul tendsto_const_nhds)).inner hφ_lim
        have h_rhs : Tendsto (fun m ↦ ⟪x, u (φ m)⟫) atTop (𝓝 ⟪x, u₀⟫) :=
          tendsto_const_nhds.inner hφ_lim
        refine le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall fun m ↦ ?_)
        exact (hu_lt (φ m) (v + t (φ m) • k) ⟨v, hv, t (φ m) • k, ⟨k, hk, rfl⟩, rfl⟩).le
      have hx_exp : x ∈ exposedSet (V + τ • K) u₀ :=
        (mem_exposedSet_iff (hV_comp.add (hK_comp.smul τ)) (hV_ne.add hK_ne.smul_set)).mpr
          ⟨hx_τ, hmax⟩
      rw [exposedSet_add hV_comp hV_ne (hK_comp.smul τ) hK_ne.smul_set u₀,
        exposedSet_smul_pos hK_comp hK_ne u₀ hτ_pos] at hx_exp
      obtain ⟨v, hv_exp, _, ⟨k, hk_exp, rfl⟩, hxeq⟩ := hx_exp
      have hvk_exp : v + k ∈ exposedSet (V + K) u₀ := by
        rw [exposedSet_add hV_comp hV_ne hK_comp hK_ne u₀]
        exact ⟨v, hv_exp, k, hk_exp, rfl⟩
      refine mem_iUnion.mpr ⟨⟨u₀, hu₀_sph⟩, ?_⟩
      have hcomb : x = (1 - τ) • v + τ • (v + k) := by
        rw [← hxeq, sub_smul, one_smul, smul_add]; abel_nf
      rw [hcomb]
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (Or.inl hv_exp)) (subset_convexHull ℝ _ (Or.inr hvk_exp))
        (sub_nonneg.mpr hτ_mem.1.2) hτ_mem.1.1 (sub_add_cancel 1 τ)
  · rintro x (hxV | hxU)
    · exact hV_sub_VK hxV
    · obtain ⟨u, hx_hull⟩ := mem_iUnion.mp hxU
      have hsub : exposedSet V u.1 ∪ exposedSet (V + K) u.1 ⊆ V + K := by
        rintro y (hyV | hyVK)
        · exact hV_sub_VK (exposedSet_subset V u.1 hyV)
        · exact exposedSet_subset (V + K) u.1 hyVK
      exact convexHull_min hsub (hV_conv.add hK_conv) hx_hull

end SumsetDecomposition

/-! ### 2. Minkowski's centroid inclusion and Lemma 3.2 -/

section CentroidInclusion

private lemma section_profile_integral_euclid {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK_bdd : Bornology.IsBounded K) (hK_meas : MeasurableSet K)
    {e : EuclideanSpace ℝ (Fin m)} (he : ‖e‖ = 1) :
    let φ : ℝ → ℝ :=
      fun t ↦ volume.real {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin m)) + t • e ∈ K}
    Integrable φ ∧ (∫ t, φ t = volume.real K) ∧
      (∀ {I : Set ℝ}, MeasurableSet I → ∫ t in I, φ t = volume.real {x ∈ K | ⟪e, x⟫ ∈ I}) := by
  intro φ
  have hfin (t : ℝ) := (hK_bdd.volume_hyperplaneSection_lt_top e t).ne
  have hm := TauCeti.measurable_volume_hyperplaneSection e he hK_meas
  have hφ_int : Integrable φ := integrable_toReal_of_lintegral_ne_top hm.aemeasurable (by
    rw [← TauCeti.volume_eq_lintegral_volume_hyperplaneSection e he hK_meas.nullMeasurableSet]
    exact hK_bdd.measure_lt_top.ne)
  have hI : ∀ {I : Set ℝ}, MeasurableSet I →
      ∫ t in I, φ t = volume.real {x ∈ K | ⟪e, x⟫ ∈ I} := fun {I} hIm ↦ by
    have hlin : ∫⁻ t in I,
        volume {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin m)) + t • e ∈ K} =
        ENNReal.ofReal (∫ t in I, φ t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hφ_int.integrableOn
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      exact setLIntegral_congr_fun hIm fun t _ ↦ (ENNReal.ofReal_toReal (hfin t)).symm
    rw [measureReal_def,
      TauCeti.volume_sep_inner_mem_eq_setLIntegral e he hK_meas.nullMeasurableSet hIm, hlin]
    exact (ENNReal.toReal_ofReal (setIntegral_nonneg hIm fun _ _ ↦ ENNReal.toReal_nonneg)).symm
  refine ⟨hφ_int, ?_, hI⟩
  simpa using hI MeasurableSet.univ

private lemma setIntegral_inner_eq_integral_mul_section_euclid {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK_bdd : Bornology.IsBounded K) (hK_meas : MeasurableSet K)
    {e : EuclideanSpace ℝ (Fin m)} (he : ‖e‖ = 1) :
    ∫ x in K, ⟪e, x⟫ =
      ∫ t : ℝ, t *
        volume.real {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin m)) + t • e ∈ K} := by
  let Φ := TauCeti.orthogonalLineEquiv e he
  have hΦ_mp : MeasurePreserving Φ (volume.prod volume) volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv e he
  have hK_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪e, x⟫) K := by
    obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
    exact ((continuous_const.inner continuous_id).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set hR
  have hind_int : Integrable (K.indicator (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪e, x⟫)) :=
    (integrable_indicator_iff hK_meas).mpr hK_int
  have hcomp_int : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
      K.indicator (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪e, x⟫) (Φ p)) (volume.prod volume) :=
    hΦ_mp.integrable_comp_of_integrable hind_int
  calc ∫ x in K, ⟪e, x⟫
      = ∫ x, K.indicator (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪e, x⟫) x :=
          (integral_indicator hK_meas).symm
    _ = ∫ p : (ℝ ∙ e)ᗮ × ℝ,
          K.indicator (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪e, x⟫) (Φ p) ∂(volume.prod volume) :=
          (hΦ_mp.integral_comp Φ.toHomeomorph.measurableEmbedding _).symm
    _ = ∫ t : ℝ, ∫ y : (ℝ ∙ e)ᗮ,
          K.indicator (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪e, x⟫) (Φ (y, t)) :=
          integral_prod_symm _ hcomp_int
    _ = ∫ t : ℝ, t *
          volume.real {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin m)) + t • e ∈ K} := by
          congr 1; ext t
          have hsec_meas : MeasurableSet
              {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin m)) + t • e ∈ K} :=
            hK_meas.preimage (continuous_subtype_val.add continuous_const).measurable
          have hpt : ∀ y : (ℝ ∙ e)ᗮ,
              K.indicator (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪e, x⟫) (Φ (y, t)) =
              {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin m)) + t • e ∈ K}.indicator
                (fun _ ↦ t) y := fun y ↦ by
            simp only [Φ, TauCeti.orthogonalLineEquiv_apply]
            by_cases hy : (y : EuclideanSpace ℝ (Fin m)) + t • e ∈ K
            · simp [hy, TauCeti.inner_add_smul e he y t]
            · simp [hy]
          simp_rw [hpt]
          rw [integral_indicator hsec_meas, setIntegral_const, smul_eq_mul, mul_comm]

private lemma integral_one_add_div_pow {k : ℕ} {r u v : ℝ} (hr : 0 < r) (huv : u ≤ v) :
    ∫ t in Icc u v, (1 + t / r) ^ k =
      r / ((k : ℝ) + 1) * ((1 + v / r) ^ (k + 1) - (1 + u / r) ^ (k + 1)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
  let F : ℝ → ℝ := fun t ↦ (r / ((k : ℝ) + 1)) * (1 + t / r) ^ (k + 1)
  have hderiv : ∀ t ∈ uIcc u v, HasDerivAt F ((1 + t / r) ^ k) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s / r) (1 / r) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ s / r) (1 / r) t := HasDerivAt.div_const (hasDerivAt_id t) r
      have hb := (hasDerivAt_const t (1 : ℝ)).add ha
      convert hb using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s / r) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (1 + t / r) ^ k * (1 / r)) t := by
      have hp := h1.pow (k + 1)
      convert hp using 1; simp
    have h3 := HasDerivAt.const_mul (r / ((k : ℝ) + 1)) h2
    convert h3 using 1
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hr.ne', hk1]
  have hcont : Continuous (fun t : ℝ ↦ (1 + t / r) ^ k) :=
    (continuous_const.add (continuous_id.div_const r)).pow k
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)]
  simp only [F]; ring

private lemma integral_mul_one_add_cone_neg {k : ℕ} {b t₀ : ℝ}
    (hb : 0 < b) (ht₀ : 0 < t₀) (hmt : ((k : ℝ) + 1) * t₀ < 1) :
    ∫ t in Icc (-b / t₀) b, t * (1 + t₀ * t / b) ^ k < 0 := by
  set r : ℝ := b / t₀
  have hr : 0 < r := div_pos hb ht₀
  have hsub_le : -r ≤ b := by linarith
  have hrew_arg : ∀ t : ℝ, 1 + t₀ * t / b = 1 + t / r := fun t ↦ by
    dsimp only [r]; field_simp [hb.ne', ht₀.ne']
  have hrew : ∀ t : ℝ, t * (1 + t₀ * t / b) ^ k =
      r * (1 + t / r) ^ (k + 1) - r * (1 + t / r) ^ k := fun t ↦ by
    rw [hrew_arg t, pow_succ]
    have htr : t = r * ((1 + t / r) - 1) := by field_simp [hr.ne']; ring
    nth_rw 1 [htr]; ring
  have hcont1 : Continuous (fun t : ℝ ↦ (1 + t / r) ^ (k + 1)) :=
    (continuous_const.add (continuous_id.div_const r)).pow (k + 1)
  have hcont2 : Continuous (fun t : ℝ ↦ (1 + t / r) ^ k) :=
    (continuous_const.add (continuous_id.div_const r)).pow k
  rw [neg_div t₀ b]
  simp_rw [hrew]
  rw [integral_sub ((hcont1.const_mul r).continuousOn.integrableOn_Icc)
        ((hcont2.const_mul r).continuousOn.integrableOn_Icc),
      integral_const_mul, integral_const_mul,
      integral_one_add_div_pow (k := k + 1) hr hsub_le,
      integral_one_add_div_pow (k := k) hr hsub_le]
  have hu0 : 1 + (-r) / r = 0 := by field_simp [hr.ne']; ring
  have hv0 : 1 + b / r = 1 + t₀ := by dsimp only [r]; field_simp [hb.ne', ht₀.ne']
  rw [hu0, hv0, zero_pow (Nat.succ_ne_zero (k + 1)), zero_pow (Nat.succ_ne_zero k),
    sub_zero, sub_zero]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hpow_pos : 0 < (1 + t₀) ^ (k + 1) := pow_pos (by linarith) (k + 1)
  have hfac : r * (r / ((k : ℝ) + 2) * (1 + t₀) ^ (k + 2)) -
      r * (r / ((k : ℝ) + 1) * (1 + t₀) ^ (k + 1)) =
      r ^ 2 * (1 + t₀) ^ (k + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        (((k : ℝ) + 1) * t₀ - 1) := by
    rw [pow_succ]; field_simp [hk1.ne', hk2.ne']; ring
  have hcast_eq : (↑(k + 1) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
  have hpow_eq : k + 1 + 1 = k + 2 := rfl
  rw [hcast_eq, hpow_eq, hfac]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

private lemma neg_subset_finrank_smul_of_barycenter_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {K₀ : Set (EuclideanSpace ℝ (Fin m))}
    (hK_comp : IsCompact K₀) (hK_conv : Convex ℝ K₀)
    (h0_int : (0 : EuclideanSpace ℝ (Fin m)) ∈ _root_.interior K₀)
    (hK_cent : Convex.centroid K₀ = 0) :
    (-K₀) ⊆ (m : ℝ) • K₀ := by
  have h0K : (0 : EuclideanSpace ℝ (Fin m)) ∈ K₀ := interior_subset h0_int
  have hK_bdd : Bornology.IsBounded K₀ := hK_comp.isBounded
  have hK_meas : MeasurableSet K₀ := hK_comp.isClosed.measurableSet
  have hvol_int : 0 < volume (_root_.interior K₀) :=
    isOpen_interior.measure_pos volume ⟨0, h0_int⟩
  have hvol_pos : 0 < volume.real K₀ :=
    ENNReal.toReal_pos (hvol_int.trans_le (measure_mono interior_subset)).ne'
      hK_comp.measure_lt_top.ne
  have hK_int_id : IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦ x) K₀ :=
    continuous_id.continuousOn.integrableOn_compact hK_comp
  have hint_zero : ∫ x in K₀, x = 0 := by
    have hc := hK_cent
    rw [Convex.centroid_def] at hc
    exact (smul_eq_zero.mp hc).resolve_left (inv_ne_zero hvol_pos.ne')
  intro z hz_neg
  rw [Set.mem_neg] at hz_neg
  set x : EuclideanSpace ℝ (Fin m) := -z
  have hxK : x ∈ K₀ := hz_neg
  have hxz : -x = z := neg_neg z
  rw [← hxz]
  by_cases hx0 : x = 0
  · rw [hx0, neg_zero]; exact ⟨0, h0K, by simp⟩
  · have hxnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let S : Set ℝ := Ici (0 : ℝ) ∩ {t : ℝ | (-t) • x ∈ K₀}
    have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using h0K⟩
    have hS_closed : IsClosed S := isClosed_Ici.inter
      (hK_comp.isClosed.preimage (continuous_id.neg.smul continuous_const))
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK_bdd
    have hS_bdd : Bornology.IsBounded S := by
      refine isBounded_iff_forall_norm_le.mpr ⟨|R| / ‖x‖, fun t ht ↦ ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hle : ‖(-t) • x‖ ≤ R := hR ((-t) • x) ht.2
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1] at hle
      exact (le_div_iff₀ hxnorm_pos).mpr (hle.trans (le_abs_self R))
    have hS_comp : IsCompact S := isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
    let t₀ : ℝ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_comp.sSup_mem hS_ne
    have ht₀_K : (-t₀) • x ∈ K₀ := ht₀_mem.2
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
    have ht₀_pos : 0 < t₀ := by
      let t₁ : ℝ := δ / (2 * ‖x‖)
      have ht₁_pos : 0 < t₁ := by positivity
      have ht₁_mem : t₁ ∈ S := ⟨ht₁_pos.le, hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg ht₁_pos.le]
        have hcalc : δ / (2 * ‖x‖) * ‖x‖ = δ / 2 := by field_simp [hxnorm_pos.ne']
        dsimp only [t₁]; rw [hcalc]; exact half_lt_self hδ_pos)⟩
      exact ht₁_pos.trans_le (le_csSup hS_comp.bddAbove ht₁_mem)
    have ht₀_fr : (-t₀) • x ∈ frontier K₀ := by
      refine ⟨subset_closure ht₀_K, fun hint_pt ↦ ?_⟩
      have hcont : ContinuousAt (fun t : ℝ ↦ (-t) • x) t₀ :=
        (continuous_id.neg.smul continuous_const).continuousAt
      obtain ⟨ε, hε_pos, hε_ball⟩ :=
        Metric.mem_nhds_iff.mp (hcont (isOpen_interior.mem_nhds hint_pt))
      let t₂ : ℝ := t₀ + ε / 2
      have ht₂_gt : t₀ < t₂ := by dsimp only [t₂]; linarith
      have ht₂_mem : t₂ ∈ S :=
        ⟨Set.mem_Ici.mpr (by dsimp only [t₂]; linarith [Set.mem_Ici.mp ht₀_mem.1]),
         interior_subset (s := K₀) (hε_ball (by
           rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂_gt)]
           dsimp only [t₂]; linarith [half_lt_self hε_pos]))⟩
      exact not_lt_of_ge (le_csSup hS_comp.bddAbove ht₂_mem) ht₂_gt
    obtain ⟨e, he_sph, he_exp⟩ := exists_mem_exposedSet_of_mem_frontier hK_comp hK_conv ht₀_fr
    have he_norm : ‖e‖ = 1 := mem_sphere_zero_iff_norm.mp he_sph
    rw [mem_exposedSet_iff hK_comp ⟨(-t₀) • x, ht₀_K⟩] at he_exp
    let I : Set ℝ := (fun y : EuclideanSpace ℝ (Fin m) ↦ ⟪e, y⟫) '' K₀
    have hI_ne : I.Nonempty := ⟨⟪e, 0⟫, 0, h0K, rfl⟩
    have hI_bdd : BddBelow I ∧ BddAbove I :=
      ⟨(hK_comp.image (continuous_const.inner continuous_id)).bddBelow,
       (hK_comp.image (continuous_const.inner continuous_id)).bddAbove⟩
    have hI_eq : I = Icc (sInf I) (sSup I) :=
      eq_Icc_of_connected_compact
        ⟨hI_ne, (hK_conv.linear_image (innerₛₗ ℝ e)).isPreconnected⟩
        (hK_comp.image (continuous_const.inner continuous_id))
    set a : ℝ := sInf I
    set b : ℝ := sSup I
    have hb_eq : b = ⟪e, (-t₀) • x⟫ := by
      refine le_antisymm (csSup_le hI_ne ?_) ?_
      · rintro _ ⟨y, hyK, rfl⟩; dsimp only
        rw [real_inner_comm y e, real_inner_comm (-t₀ • x) e]; exact he_exp.2 y hyK
      · exact le_csSup hI_bdd.2 ⟨(-t₀) • x, ht₀_K, rfl⟩
    have hb_pos : 0 < b := by
      let y₀ : EuclideanSpace ℝ (Fin m) := (δ / 2) • e
      have hy₀_K : y₀ ∈ K₀ := hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hδ_pos), he_norm, mul_one]
        exact half_lt_self hδ_pos)
      have hle : ⟪e, y₀⟫ ≤ b := by
        rw [hb_eq, real_inner_comm y₀ e, real_inner_comm (-t₀ • x) e]; exact he_exp.2 y₀ hy₀_K
      have hval : ⟪e, y₀⟫ = δ / 2 := by
        simp [y₀, inner_smul_right, he_norm]
      linarith [half_pos hδ_pos]
    have hex_val : ⟪e, x⟫ = -b / t₀ := by
      have h1 : b = -t₀ * ⟪e, x⟫ := by rw [hb_eq, inner_smul_right]
      field_simp [ht₀_pos.ne'] at h1 ⊢; linarith
    have ha_le_ex : a ≤ -b / t₀ := by
      rw [← hex_val]
      exact csInf_le hI_bdd.1 ⟨x, hxK, rfl⟩
    have hinner_zero : ∫ y in K₀, ⟪e, y⟫ = 0 := by
      have h1 : ∫ y in K₀, ⟪e, y⟫ = ⟪e, ∫ y in K₀, y⟫ :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) e).integral_comp_comm hK_int_id
      rw [h1, hint_zero, inner_zero_right]
    have hm_t₀ : 1 ≤ (m : ℝ) * t₀ := by
      by_contra hlt; push Not at hlt
      rcases eq_or_lt_of_le hm with hm1 | hm2
      · subst hm1
        simp only [Nat.cast_one, one_mul] at hlt
        have hfin1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 :=
          finrank_euclideanSpace_fin
        have hspan_top : (ℝ ∙ e) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
          rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [he_norm]; exact one_ne_zero)),
            hfin1]
        have hmem_iff : ∀ y : EuclideanSpace ℝ (Fin 1), y ∈ K₀ ↔ ⟪e, y⟫ ∈ Icc a b := fun y ↦ by
          have hy_eq : y = ⟪e, y⟫ • e := by
            have hy_span : y ∈ ℝ ∙ e := by rw [hspan_top]; trivial
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy_span
            rw [inner_smul_right, real_inner_self_eq_norm_mul_norm, he_norm, mul_one, mul_one]
          refine ⟨fun hy ↦ hI_eq ▸ ⟨y, hy, rfl⟩, fun hy ↦ ?_⟩
          obtain ⟨z, hzK, hz⟩ := hI_eq ▸ hy
          dsimp only [I] at hz
          have hz_eq : z = ⟪e, z⟫ • e := by
            have hz_span : z ∈ ℝ ∙ e := by rw [hspan_top]; trivial
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz_span
            rw [inner_smul_right, real_inner_self_eq_norm_mul_norm, he_norm, mul_one, mul_one]
          exact (show y = z by rw [hy_eq, hz_eq, hz]) ▸ hzK
        let c₀ : ℝ := volume.real (univ : Set (ℝ ∙ e)ᗮ)
        have hvol_sec : ∀ t : ℝ,
            volume.real {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin 1)) + t • e ∈ K₀} =
            if t ∈ Icc a b then c₀ else 0 := fun t ↦ by
          by_cases ht : t ∈ Icc a b
          · simp only [ht, ↓reduceIte]; congr 1; ext y
            simp only [mem_ofPred_eq, mem_univ, iff_true]
            rw [hmem_iff, TauCeti.inner_add_smul e he_norm y t]; exact ht
          · simp only [ht, ↓reduceIte]
            have hemp :
                {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin 1)) + t • e ∈ K₀} = ∅ := by
              ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
              rw [hmem_iff, TauCeti.inner_add_smul e he_norm y t]; exact ht
            simp [hemp]
        obtain ⟨_, htot, _⟩ := section_profile_integral_euclid hK_bdd hK_meas he_norm
        have hprof :
            (fun t : ℝ ↦
              volume.real {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin 1)) + t • e ∈ K₀}) =
            (Icc a b).indicator (fun _ ↦ c₀) := funext fun t ↦ by
          rw [hvol_sec t]; by_cases ht : t ∈ Icc a b <;> simp [ht]
        have htot_eval : volume.real K₀ = c₀ * volume.real (Icc a b) := by
          rw [← htot, hprof, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            mul_comm]
        have hc₀_pos : 0 < c₀ := by
          have h1 : 0 ≤ volume.real (Icc a b) := ENNReal.toReal_nonneg
          have h2 : 0 ≤ c₀ := ENNReal.toReal_nonneg
          nlinarith
        have hab : a ≤ b := by
          obtain ⟨w, hw⟩ := hI_ne
          exact (csInf_le hI_bdd.1 hw).trans (le_csSup hI_bdd.2 hw)
        have hid_int : ∫ t in Ioc a b, t = (b ^ 2 - a ^ 2) / 2 := by
          rw [← intervalIntegral.integral_of_le hab]
          have hder : ∀ t ∈ uIcc a b, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦ by
            have h1 : HasDerivAt (fun s : ℝ ↦ s * s * (1 / 2))
                ((1 * t + t * 1) * (1 / 2) + t * t * 0) t :=
              HasDerivAt.mul (HasDerivAt.mul (hasDerivAt_id t) (hasDerivAt_id t))
                (hasDerivAt_const t (1 / 2 : ℝ))
            convert h1 using 1
            · ext s; ring
            · ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
            (continuous_id.intervalIntegrable a b)]; ring
        have hmom := setIntegral_inner_eq_integral_mul_section_euclid hK_bdd hK_meas he_norm
        rw [hinner_zero] at hmom
        have hrew :
            (fun t : ℝ ↦
              t * volume.real {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin 1)) + t • e ∈ K₀}) =
            (Icc a b).indicator (fun t ↦ c₀ * t) := funext fun t ↦ by
          rw [hvol_sec t]; by_cases ht : t ∈ Icc a b <;> simp [ht, mul_comm]
        rw [hrew, integral_indicator measurableSet_Icc, integral_const_mul,
          integral_Icc_eq_integral_Ioc, hid_int] at hmom
        have hlt_b : -b / t₀ < -b := by
          rw [neg_div, neg_lt_neg_iff, lt_div_iff₀ ht₀_pos]
          nlinarith
        have hab_neg : a + b < 0 := by linarith
        have hba_pos : 0 < b - a := by linarith
        have hsq_neg : (b ^ 2 - a ^ 2) / 2 < 0 := by
          nlinarith [show b ^ 2 - a ^ 2 = (b - a) * (a + b) by ring]
        have hprod : c₀ * ((b ^ 2 - a ^ 2) / 2) < 0 := by nlinarith
        linarith
      · set k : ℕ := m - 1
        have hk : 1 ≤ k := by omega
        have hk_add : (k : ℝ) + 1 = (m : ℝ) := by
          have : k + 1 = m := by omega
          exact_mod_cast this
        let φ : ℝ → ℝ := fun t ↦
          volume.real {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin m)) + t • e ∈ K₀}
        obtain ⟨hφ_int, _, _⟩ := section_profile_integral_euclid hK_bdd hK_meas he_norm
        have hφ_nn : ∀ t, 0 ≤ φ t := fun _ ↦ ENNReal.toReal_nonneg
        have hφ_supp : ∀ t, t ∉ Icc a b → φ t = 0 := fun t ht ↦ by
          have hemp :
              {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin m)) + t • e ∈ K₀} = ∅ := by
            ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hmem; apply ht; rw [← hI_eq]
            exact ⟨(y : EuclideanSpace ℝ (Fin m)) + t • e, hmem,
              TauCeti.inner_add_smul e he_norm y t⟩
          simp [φ, hemp]
        have hφ_conc : ConcaveOn ℝ (Icc a b) (fun t ↦ (φ t) ^ ((k : ℝ)⁻¹)) := by
          have h := hK_conv.concaveOn_volume_real_hyperplaneSection_rpow he_norm
            (fun t ↦ (hK_bdd.volume_hyperplaneSection_lt_top e t).ne)
          rw [finrank_euclideanSpace_fin] at h
          rwa [← hI_eq]
        have hφ0_pos : 0 < φ 0 := by
          have h0_img :
              (0 : ℝ) ∈ (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪e, x⟫) '' _root_.interior K₀ :=
            ⟨0, h0_int, inner_zero_right e⟩
          exact ENNReal.toReal_pos
            (TauCeti.volume_hyperplaneSection_pos e he_norm h0_img).ne'
            (hK_bdd.volume_hyperplaneSection_lt_top e 0).ne
        have hφ_mean : ∫ t, t * φ t = 0 := by
          rw [← setIntegral_inner_eq_integral_mul_section_euclid hK_bdd hK_meas he_norm,
            hinner_zero]
        have hneg_bt₀ : -b / t₀ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hb_pos) ht₀_pos
        have hleft_mem : -b / t₀ ∈ Icc a b := ⟨ha_le_ex, by linarith⟩
        have h0_mem : (0 : ℝ) ∈ Icc a b := ⟨by linarith, hb_pos.le⟩
        let ψ : ℝ → ℝ := fun t ↦ φ 0 * (1 + t₀ * t / b) ^ k
        have hleft_le : ∀ t ∈ Icc (-b / t₀) 0, ψ t ≤ φ t := by
          intro t ht
          let lam : ℝ := 1 + t₀ * t / b
          have hlam_nn : 0 ≤ lam := by
            dsimp only [lam]
            have h1 : -b ≤ t₀ * t := by have := (div_le_iff₀ ht₀_pos).mp ht.1; linarith
            have h2 : -1 ≤ t₀ * t / b := by rw [le_div_iff₀ hb_pos]; linarith
            linarith
          have hlam_le : lam ≤ 1 := by
            dsimp only [lam]
            have h1 : t₀ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le ht.2
            have h2 : t₀ * t / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hb_pos.le
            linarith
          have hcomb : (1 - lam) • (-b / t₀) + lam • (0 : ℝ) = t := by
            simp only [smul_eq_mul, mul_zero, add_zero, lam]
            field_simp [hb_pos.ne', ht₀_pos.ne']; ring
          have hc := hφ_conc.2 hleft_mem h0_mem (sub_nonneg.mpr hlam_le) hlam_nn
            (sub_add_cancel 1 lam)
          rw [hcomb] at hc; simp only [smul_eq_mul] at hc
          have hterm1 : 0 ≤ (1 - lam) * (φ (-b / t₀)) ^ ((k : ℝ)⁻¹) :=
            mul_nonneg (sub_nonneg.mpr hlam_le) (Real.rpow_nonneg (hφ_nn _) _)
          have hbase : lam * (φ 0) ^ ((k : ℝ)⁻¹) ≤ (φ t) ^ ((k : ℝ)⁻¹) := by linarith
          have hpow := pow_le_pow_left₀ (mul_nonneg hlam_nn (Real.rpow_nonneg hφ0_pos.le _))
            hbase k
          rw [mul_pow, Real.rpow_inv_natCast_pow hφ0_pos.le (by omega),
            Real.rpow_inv_natCast_pow (hφ_nn t) (by omega), mul_comm] at hpow
          exact hpow
        have hright_ge : ∀ t ∈ Icc (0 : ℝ) b, φ t ≤ ψ t := by
          intro t ht
          have hden_pos : 0 < b / t₀ + t := by linarith [div_pos hb_pos ht₀_pos, ht.1]
          have hb_add_ne : b + t₀ * t ≠ 0 :=
            (add_pos_of_pos_of_nonneg hb_pos (mul_nonneg ht₀_pos.le ht.1)).ne'
          let mu : ℝ := (b / t₀) / (b / t₀ + t)
          have hmu_pos : 0 < mu := div_pos (div_pos hb_pos ht₀_pos) hden_pos
          have hmu_le : mu ≤ 1 := (div_le_one hden_pos).mpr (by linarith [ht.1])
          have hcomb : (1 - mu) • (-b / t₀) + mu • t = 0 := by
            simp only [smul_eq_mul, mu]; field_simp [hden_pos.ne', ht₀_pos.ne', hb_add_ne]; ring
          have hc := hφ_conc.2 hleft_mem ⟨h0_mem.1.trans ht.1, ht.2⟩ (sub_nonneg.mpr hmu_le)
            hmu_pos.le (sub_add_cancel 1 mu)
          rw [hcomb] at hc; simp only [smul_eq_mul] at hc
          have hterm1 : 0 ≤ (1 - mu) * (φ (-b / t₀)) ^ ((k : ℝ)⁻¹) :=
            mul_nonneg (sub_nonneg.mpr hmu_le) (Real.rpow_nonneg (hφ_nn _) _)
          have hbase : mu * (φ t) ^ ((k : ℝ)⁻¹) ≤ (φ 0) ^ ((k : ℝ)⁻¹) := by linarith
          have hinv_eq : (1 + t₀ * t / b) * mu = 1 := by
            dsimp only [mu]; field_simp [hb_pos.ne', ht₀_pos.ne', hden_pos.ne', hb_add_ne]
          have h1_pos : 0 < 1 + t₀ * t / b := by
            have : 0 ≤ t₀ * t / b := div_nonneg (mul_nonneg ht₀_pos.le ht.1) hb_pos.le
            linarith
          have hbase2 : (φ t) ^ ((k : ℝ)⁻¹) ≤ (1 + t₀ * t / b) * (φ 0) ^ ((k : ℝ)⁻¹) := by
            have hmul := mul_le_mul_of_nonneg_left hbase h1_pos.le
            rwa [← mul_assoc, hinv_eq, one_mul] at hmul
          have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (hφ_nn t) _) hbase2 k
          rw [mul_pow, Real.rpow_inv_natCast_pow hφ0_pos.le (by omega),
            Real.rpow_inv_natCast_pow (hφ_nn t) (by omega), mul_comm] at hpow
          exact hpow
        have hpt_le : ∀ t : ℝ,
            t * φ t ≤ (Icc (-b / t₀) b).indicator (fun s ↦ s * ψ s) t := fun t ↦ by
          by_cases htI : t ∈ Icc (-b / t₀) b
          · rw [indicator_of_mem htI]
            by_cases ht0 : t ≤ 0
            · exact mul_le_mul_of_nonpos_left (hleft_le t ⟨htI.1, ht0⟩) ht0
            · push Not at ht0
              exact mul_le_mul_of_nonneg_left (hright_ge t ⟨ht0.le, htI.2⟩) ht0.le
          · rw [indicator_of_notMem htI]
            by_cases htab : t ∈ Icc a b
            · have ht_neg : t < -b / t₀ := by
                by_contra hge; push Not at hge; exact htI ⟨hge, htab.2⟩
              exact mul_nonpos_of_nonpos_of_nonneg (lt_trans ht_neg hneg_bt₀).le (hφ_nn t)
            · simp [hφ_supp t htab]
        have htf_int : Integrable (fun t : ℝ ↦ t * φ t) := by
          have heq : (fun t : ℝ ↦ t * φ t) = (Icc a b).indicator (fun t : ℝ ↦ t * φ t) :=
            funext fun t ↦ by by_cases ht : t ∈ Icc a b <;> simp [ht, hφ_supp t]
          rw [heq]; refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
          have hbd : ∀ᵐ t ∂volume.restrict (Icc a b), ‖t * φ t‖ ≤ max |a| |b| * φ t := by
            refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn t)]
            refine mul_le_mul_of_nonneg_right ?_ (hφ_nn t)
            rw [abs_le]
            exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
              by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩
          have hφ_res : IntegrableOn φ (Icc a b) := hφ_int.integrableOn
          exact (hφ_res.const_mul (max |a| |b|)).mono'
            (measurable_id.aestronglyMeasurable.mul hφ_res.aestronglyMeasurable) hbd
        have hψ_cont : Continuous (fun t : ℝ ↦ t * ψ t) :=
          continuous_id.mul (continuous_const.mul
            ((continuous_const.add ((continuous_const.mul continuous_id).div_const b)).pow k))
        have hint_le : ∫ t, t * φ t ≤
            ∫ t, (Icc (-b / t₀) b).indicator (fun s ↦ s * ψ s) t :=
          integral_mono htf_int
            ((integrable_indicator_iff measurableSet_Icc).mpr hψ_cont.continuousOn.integrableOn_Icc)
            hpt_le
        rw [hφ_mean, integral_indicator measurableSet_Icc] at hint_le
        have hψ_eval : ∫ t in Icc (-b / t₀) b, t * ψ t =
            φ 0 * ∫ t in Icc (-b / t₀) b, t * (1 + t₀ * t / b) ^ k := by
          rw [← integral_const_mul]; congr 1; ext t; dsimp only [ψ]; ring
        rw [hψ_eval] at hint_le
        have hneg_int := integral_mul_one_add_cone_neg hb_pos ht₀_pos (by rwa [hk_add])
        linarith [mul_neg_of_pos_of_neg hφ0_pos hneg_int]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_le : (m : ℝ)⁻¹ ≤ t₀ := (inv_le_iff_one_le_mul₀ hm_pos).mpr (by linarith)
    have hinv_mem : (-(m : ℝ)⁻¹) • x ∈ K₀ := by
      let lam : ℝ := (m : ℝ)⁻¹ / t₀
      have hcomb : (1 - lam) • (0 : EuclideanSpace ℝ (Fin m)) + lam • ((-t₀) • x) =
          (-(m : ℝ)⁻¹) • x := by
        simp only [smul_zero, zero_add, smul_smul, lam]; congr 1; field_simp [ht₀_pos.ne']
      rw [← hcomb]
      exact hK_conv h0K ht₀_K (sub_nonneg.mpr ((div_le_one ht₀_pos).mpr hinv_le))
        (div_nonneg (inv_nonneg.mpr hm_pos.le) ht₀_pos.le) (sub_add_cancel 1 lam)
    refine ⟨(-(m : ℝ)⁻¹) • x, hinv_mem, ?_⟩
    dsimp only
    rw [smul_smul, mul_neg, mul_inv_cancel₀ hm_pos.ne', neg_one_smul]

/-- Minkowski's centroid inclusion: if $G \subset \mathbb{R}^n$ is nonempty compact convex with
$g(G) = 0$ and $m = \dim(G)$, then $-G \subseteq m G$. -/
theorem neg_subset_finrank_smul_of_relativeCentroid_eq_zero {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hcent : relativeCentroid G = 0) :
    (-G) ⊆ (Module.finrank ℝ (vectorSpan ℝ G) : ℝ) • G := by
  set m : ℕ := Module.finrank ℝ (vectorSpan ℝ G)
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hcent_set := centeredSet_eq_singleton_zero_of_finrank_zero hG_comp hG_ne hG_conv hm0
    have hG_eq : G = {0} := by
      rw [centeredSet_def, hcent, neg_zero, zero_vadd] at hcent_set; exact hcent_set
    rw [hm0, hG_eq]; simp
  · have h0_ri : (0 : EuclideanSpace ℝ (Fin n)) ∈ intrinsicInterior ℝ G := by
      rw [← hcent]; exact relativeCentroid_mem_intrinsicInterior hG_comp hG_ne hG_conv
    have h0G : (0 : EuclideanSpace ℝ (Fin n)) ∈ G := intrinsicInterior_subset h0_ri
    set F : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := vectorSpan ℝ G
    let b := stdOrthonormalBasis ℝ F
    let projG : Set F := F.orthogonalProjectionOnto '' G
    let K₀ : Set (EuclideanSpace ℝ (Fin m)) := b.repr '' projG
    have hmem_projG : ∀ w : F, w ∈ projG ↔ (w : EuclideanSpace ℝ (Fin n)) ∈ G := fun w ↦ by
      constructor
      · rintro ⟨g, hg, rfl⟩
        have hgF : g ∈ F := by
          simpa using (show g - 0 ∈ vectorSpan ℝ G from
            vectorSpan_def ℝ G ▸ Submodule.subset_span (vsub_mem_vsub hg h0G))
        exact (congr_arg Subtype.val
          (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨g, hgF⟩)).symm ▸ hg
      · intro hwG
        exact ⟨(w : EuclideanSpace ℝ (Fin n)), hwG,
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w⟩
    have h0_int_projG : (0 : F) ∈ _root_.interior projG := by
      rw [mem_intrinsicInterior] at h0_ri
      obtain ⟨y, hy_int, hy0⟩ := h0_ri
      have haff_eq : (affineSpan ℝ G : Set (EuclideanSpace ℝ (Fin n))) =
          (vectorSpan ℝ G : Set (EuclideanSpace ℝ (Fin n))) := by
        ext v
        constructor
        · intro hv; rw [SetLike.mem_coe, ← direction_affineSpan]
          simpa using AffineSubspace.vsub_mem_direction hv (subset_affineSpan ℝ G h0G)
        · intro hv; rw [SetLike.mem_coe] at hv ⊢; rw [← direction_affineSpan] at hv
          simpa using AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ G h0G)
      let φ : F → affineSpan ℝ G := fun v ↦
        ⟨(v : EuclideanSpace ℝ (Fin n)), by rw [← SetLike.mem_coe, haff_eq]; exact v.2⟩
      have hpre :
          φ ⁻¹' _root_.interior ((↑) ⁻¹' G : Set (affineSpan ℝ G)) ⊆ _root_.interior projG := by
        refine interior_maximal ?_
          (isOpen_interior.preimage (Continuous.subtype_mk continuous_subtype_val _))
        intro v hv; rw [hmem_projG]
        have hmem_pre : φ v ∈ ((↑) ⁻¹' G : Set (affineSpan ℝ G)) := interior_subset hv
        exact hmem_pre
      exact hpre (by simpa [show φ 0 = y from Subtype.ext hy0.symm] using hy_int)
    have h0_int_K₀ : (0 : EuclideanSpace ℝ (Fin m)) ∈ _root_.interior K₀ := by
      have hpre : b.repr.symm ⁻¹' _root_.interior projG ⊆ _root_.interior K₀ := by
        refine interior_maximal ?_ (isOpen_interior.preimage b.repr.symm.continuous)
        intro z hz; exact ⟨b.repr.symm z, interior_subset hz, b.repr.apply_symm_apply z⟩
      exact hpre (by simpa using h0_int_projG)
    have hK₀_cent : Convex.centroid K₀ = 0 := by
      have hrel := relativeCentroid_eq_add_centroid h0G
      rw [hcent] at hrel; simp only [zero_add, map_zero, sub_zero] at hrel
      exact b.repr.symm.injective
        ((F.subtype_injective hrel.symm).trans (map_zero b.repr.symm).symm)
    have hsub₀ := neg_subset_finrank_smul_of_barycenter_eq_zero hm_pos
      ((hG_comp.image F.orthogonalProjectionOnto.continuous).image b.repr.continuous)
      ((hG_conv.linear_image F.orthogonalProjectionOnto.toLinearMap).linear_image
        b.repr.toLinearMap) h0_int_K₀ hK₀_cent
    intro z hz_neg
    rw [Set.mem_neg] at hz_neg
    obtain ⟨w, ⟨u, hu_proj, rfl⟩, hweq⟩ :=
      hsub₀ (show -b.repr (F.orthogonalProjectionOnto (-z)) ∈ -K₀ by
        rw [Set.mem_neg, neg_neg]
        exact ⟨F.orthogonalProjectionOnto (-z), ⟨-z, hz_neg, rfl⟩, rfl⟩)
    have hgF : -z ∈ F := by
      simpa using (show (-z) - 0 ∈ vectorSpan ℝ G from
        vectorSpan_def ℝ G ▸ Submodule.subset_span (vsub_mem_vsub hz_neg h0G))
    have hproj_g : (F.orthogonalProjectionOnto (-z) : EuclideanSpace ℝ (Fin n)) = -z :=
      congr_arg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨-z, hgF⟩)
    have hu_eq : (m : ℝ) • u = -F.orthogonalProjectionOnto (-z) :=
      b.repr.injective (by simpa using hweq)
    refine ⟨(u : EuclideanSpace ℝ (Fin n)), (hmem_projG u).mp hu_proj, ?_⟩
    have hval : ((m : ℝ) • u : EuclideanSpace ℝ (Fin n)) =
        -(F.orthogonalProjectionOnto (-z) : EuclideanSpace ℝ (Fin n)) :=
      congr_arg Subtype.val hu_eq
    simp only [hproj_g, neg_neg] at hval
    exact hval

/-- Lemma 3.2:
If $G \subset \mathbb{R}^n$ is nonempty compact convex with $g(G) = 0$ and $m = \dim(G)$, then for
every $u \in \mathbb{S}^{n-1}$ and $p \in G_u$, $(m + 1)^{-1}(G_u - p) \subseteq G$. -/
theorem lemma_translate_face_containment {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hcent : relativeCentroid G = 0)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ exposedSet G u.1) :
    (((Module.finrank ℝ (vectorSpan ℝ G) : ℝ) + 1)⁻¹) •
      ((-p) +ᵥ exposedSet G u.1) ⊆ G := by
  set m : ℕ := Module.finrank ℝ (vectorSpan ℝ G)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hneg := neg_subset_finrank_smul_of_relativeCentroid_eq_zero hG_comp hG_ne hG_conv hcent
  obtain ⟨g₁, hg₁G, hg₁_eq⟩ := hneg (show -p ∈ -G by
    rw [Set.mem_neg, neg_neg]
    exact exposedSet_subset G u.1 hp)
  dsimp only at hg₁_eq
  rintro _ ⟨_, ⟨y, hy_exp, rfl⟩, rfl⟩
  dsimp only
  have hcomb : (((m : ℝ) + 1)⁻¹) • (-p +ᵥ y) =
      (((m : ℝ) + 1)⁻¹) • y + ((m : ℝ) / ((m : ℝ) + 1)) • g₁ := by
    rw [vadd_eq_add, ← hg₁_eq, smul_add, smul_smul, div_eq_inv_mul]; abel
  rw [hcomb]
  have hsum : ((m : ℝ) + 1)⁻¹ + (m : ℝ) / ((m : ℝ) + 1) = 1 := by
    field_simp [hm1_pos.ne']; ring
  exact hG_conv (exposedSet_subset G u.1 hy_exp) hg₁G
    (inv_nonneg.mpr hm1_pos.le) (by positivity) hsum

end CentroidInclusion

/-! ### 3. Finite convexification via exposed faces (Lemma 3.3) -/

section FiniteConvexFaces

private lemma coveringRadius_lt_top_of_faceConvexificationSup_lt_top {n : ℕ}
    {K A : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    (hK_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ K))
    (hcent : relativeCentroid K = 0)
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hΛ : faceConvexificationSup n K A < ⊤) :
    coveringRadius K A < ⊤ := by
  have h0_ri : (0 : EuclideanSpace ℝ (Fin n)) ∈ intrinsicInterior ℝ K := by
    rw [← hcent]; exact relativeCentroid_mem_intrinsicInterior hK_comp hK_ne hK_conv
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := intrinsicInterior_subset h0_ri
  rw [proposition_hausdorff_distance_finite_condition hK_comp hK_ne hK_conv hK_dim h0_ri
    hA_comp hA_ne]
  have haff_eq : (affineSpan ℝ K : Set (EuclideanSpace ℝ (Fin n))) =
      (vectorSpan ℝ K : Set (EuclideanSpace ℝ (Fin n))) := by
    ext v
    constructor
    · intro hv; rw [SetLike.mem_coe, ← direction_affineSpan]
      simpa using AffineSubspace.vsub_mem_direction hv (subset_affineSpan ℝ K h0K)
    · intro hv; rw [SetLike.mem_coe] at hv ⊢; rw [← direction_affineSpan] at hv
      simpa using AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ K h0K)
  set C : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ A
  have hC_comp : IsCompact C := IsCompact.convexHull hA_comp
  have hC_conv : Convex ℝ C := convex_convexHull ℝ A
  let μ : ℝ := (faceConvexificationSup n K A).toReal + 1
  have hμ_pos : 0 < μ := by positivity
  have hΛ_lt_μ : faceConvexificationSup n K A < ENNReal.ofReal μ := by
    rw [← ENNReal.ofReal_toReal hΛ.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by linarith)
  have hfr_claim : ∀ y ∈ frontier C, ∃ a ∈ A, y - a ∈ vectorSpan ℝ K := by
    intro y hy_fr
    obtain ⟨u, hu_sph, hy_exp⟩ := exists_mem_exposedSet_of_mem_frontier hC_comp hC_conv hy_fr
    have hidx_lt : convexificationIndex (exposedSet K u) (exposedSet A u) < ENNReal.ofReal μ := by
      have hle : convexificationIndex (exposedSet K u) (exposedSet A u) ≤
          faceConvexificationSup n K A := by
        rw [faceConvexificationSup_def]
        exact le_iSup (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          convexificationIndex (exposedSet K v.1) (exposedSet A v.1)) ⟨u, hu_sph⟩
      exact hle.trans_lt hΛ_lt_μ
    have hsum_conv := convex_add_smul_of_convexificationIndex_lt
      (convex_exposedSet hK_comp hK_ne hK_conv u) hμ_pos hidx_lt
    obtain ⟨p, hpK⟩ := exposedSet_nonempty hK_comp hK_ne u
    have hyp_mem : y + μ • p ∈ exposedSet A u + μ • exposedSet K u := by
      rw [← hsum_conv.convexHull_eq]
      have hy_hull : y ∈ convexHull ℝ (exposedSet A u) := by
        rw [convexHull_exposedSet hA_comp hA_ne u]; exact hy_exp
      rw [mem_convexHull_iff_exists_fintype] at hy_hull
      obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, rfl⟩ := hy_hull
      have hrew : (∑ i : ι, w i • z i) + μ • p = ∑ i : ι, w i • (z i + μ • p) := by
        simp_rw [smul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_smul, hw_sum, one_smul]
      rw [hrew]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw_nn i) hw_sum fun i _ ↦
        subset_convexHull ℝ _ ⟨z i, hz_mem i, μ • p, ⟨p, hpK, rfl⟩, rfl⟩
    obtain ⟨a, ha_exp, _, ⟨q, hq_exp, rfl⟩, hya⟩ := hyp_mem
    dsimp only at hya
    refine ⟨a, exposedSet_subset A u ha_exp, ?_⟩
    have hdiff : y - a = μ • (q - p) := by
      have : y + μ • p = a + μ • q := hya.symm
      rw [smul_sub]
      calc y - a
        _ = (y + μ • p) - a - μ • p := by abel
        _ = (a + μ • q) - a - μ • p := by rw [this]
        _ = μ • q - μ • p := by abel
    rw [hdiff]
    exact (vectorSpan ℝ K).smul_mem μ (vectorSpan_def ℝ K ▸ Submodule.subset_span
      (vsub_mem_vsub (exposedSet_subset K u hq_exp) (exposedSet_subset K u hpK)))
  intro x hxC
  by_cases hx_int : x ∈ _root_.interior C
  · have hL_pos : 0 < Module.finrank ℝ (vectorSpan ℝ K) := by omega
    have hL_nontriv : Nontrivial (vectorSpan ℝ K) := Module.nontrivial_of_finrank_pos hL_pos
    obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : vectorSpan ℝ K)
    let v : EuclideanSpace ℝ (Fin n) := v₀
    have hv_ne : v ≠ 0 := Subtype.coe_ne_coe.mpr hv₀_ne
    have hvnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let S : Set ℝ := Ici (0 : ℝ) ∩ {t : ℝ | x + t • v ∈ C}
    have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using hxC⟩
    have hS_closed : IsClosed S := isClosed_Ici.inter
      (hC_comp.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hC_comp.isBounded
    have hS_bdd : Bornology.IsBounded S := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨(|R| + ‖x‖) / ‖v‖, fun t ht ↦ ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hle : ‖x + t • v‖ ≤ R := hR (x + t • v) ht.2
      have htri : t * ‖v‖ ≤ ‖x + t • v‖ + ‖x‖ := by
        have h1 : ‖t • v‖ ≤ ‖x + t • v‖ + ‖x‖ := by
          simpa [add_sub_cancel_left] using norm_sub_le (x + t • v) x
        rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
      exact (le_div_iff₀ hvnorm_pos).mpr (by linarith [le_abs_self R])
    have hS_comp : IsCompact S := isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
    let t₀ : ℝ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_comp.sSup_mem hS_ne
    have hy_fr : x + t₀ • v ∈ frontier C := by
      refine ⟨subset_closure ht₀_mem.2, fun hint_pt ↦ ?_⟩
      have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) t₀ :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      obtain ⟨ε, hε_pos, hε_ball⟩ :=
        Metric.mem_nhds_iff.mp (hcont (isOpen_interior.mem_nhds hint_pt))
      let t₁ : ℝ := t₀ + ε / 2
      have ht₁_gt : t₀ < t₁ := by dsimp only [t₁]; linarith
      have ht₁_mem : t₁ ∈ S := by
        have ht₀_nn : 0 ≤ t₀ := Set.mem_Ici.mp ht₀_mem.1
        refine ⟨Set.mem_Ici.mpr (by dsimp only [t₁]; linarith), interior_subset (s := C) ?_⟩
        exact hε_ball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
          dsimp only [t₁]; linarith [half_lt_self hε_pos])
      exact not_lt_of_ge (le_csSup hS_comp.bddAbove ht₁_mem) ht₁_gt
    obtain ⟨a, haA, hya_span⟩ := hfr_claim (x + t₀ • v) hy_fr
    refine ⟨a, ⟨a - x, ?_, add_sub_cancel x a⟩, haA⟩
    rw [haff_eq]
    have hax : a - x = t₀ • v - (x + t₀ • v - a) := by abel
    rw [hax]; exact (vectorSpan ℝ K).sub_mem ((vectorSpan ℝ K).smul_mem t₀ v₀.2) hya_span
  · obtain ⟨a, haA, hxa_span⟩ := hfr_claim x ⟨subset_closure hxC, hx_int⟩
    refine ⟨a, ⟨a - x, ?_, add_sub_cancel x a⟩, haA⟩
    rw [haff_eq]
    have hax : a - x = -(x - a) := by abel
    rw [hax]; exact (vectorSpan ℝ K).neg_mem hxa_span

private lemma lemma_finite_convex_faces_condition_centered {n : ℕ}
    {K A : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    (hK_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ K))
    (hcent : relativeCentroid K = 0)
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hΛ : faceConvexificationSup n K A < ⊤) :
    coveringRadius K A < ⊤ ∧
      convexificationIndex K A ≤
        max (coveringRadius K A)
          (ENNReal.ofReal ((Module.finrank ℝ (vectorSpan ℝ K) : ℝ) + 1) *
            faceConvexificationSup n K A) := by
  have hR_lt : coveringRadius K A < ⊤ :=
    coveringRadius_lt_top_of_faceConvexificationSup_lt_top hK_comp hK_ne hK_conv hK_dim hcent
      hA_comp hA_ne hΛ
  refine ⟨hR_lt, ?_⟩
  have h0_ri : (0 : EuclideanSpace ℝ (Fin n)) ∈ intrinsicInterior ℝ K := by
    rw [← hcent]; exact relativeCentroid_mem_intrinsicInterior hK_comp hK_ne hK_conv
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := intrinsicInterior_subset h0_ri
  set m : ℕ := Module.finrank ℝ (vectorSpan ℝ K)
  set C : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ A
  have hC_comp : IsCompact C := IsCompact.convexHull hA_comp
  have hC_ne : C.Nonempty := hA_ne.convexHull
  have hC_conv : Convex ℝ C := convex_convexHull ℝ A
  set B_rhs : ℝ≥0∞ :=
    max (coveringRadius K A)
      (ENNReal.ofReal ((m : ℝ) + 1) * faceConvexificationSup n K A)
  have hB_lt : B_rhs < ⊤ := max_lt hR_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΛ)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hB_lt_add : B_rhs < B_rhs + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right hB_lt.ne (ENNReal.coe_ne_zero.mpr hε.ne')
  let D : ℝ := (B_rhs + (ε : ℝ≥0∞)).toReal
  have hD_eq : ENNReal.ofReal D = B_rhs + (ε : ℝ≥0∞) :=
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hB_lt.ne, ENNReal.coe_ne_top⟩)
  have hD_pos : 0 < D := by rw [← ENNReal.ofReal_pos, hD_eq]; exact pos_of_gt hB_lt_add
  have hR_lt_D : coveringRadius K A < ENNReal.ofReal D :=
    (le_max_left _ _).trans_lt (hD_eq ▸ hB_lt_add)
  have hΛ_mul_lt_D :
      ENNReal.ofReal ((m : ℝ) + 1) * faceConvexificationSup n K A < ENNReal.ofReal D :=
    (le_max_right _ _).trans_lt (hD_eq ▸ hB_lt_add)
  have hC_sub_ADK : C ⊆ A + D • K :=
    subset_add_smul_of_coveringRadius_lt hK_conv h0K hD_pos hR_lt_D
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let γ : ℝ := ((m : ℝ) + 1)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr hm1_pos
  have hγ_le_one : γ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  let μ : ℝ := γ * D
  have hμ_pos : 0 < μ := mul_pos hγ_pos hD_pos
  have hμ_le_D : μ ≤ D := by simpa [μ] using mul_le_mul_of_nonneg_right hγ_le_one hD_pos.le
  have hΛ_lt_μ : faceConvexificationSup n K A < ENNReal.ofReal μ := by
    have hmul : ENNReal.ofReal ((m : ℝ) + 1) * faceConvexificationSup n K A <
        ENNReal.ofReal ((m : ℝ) + 1) * ENNReal.ofReal μ := by
      rw [← ENNReal.ofReal_mul hm1_pos.le]
      have heq : ((m : ℝ) + 1) * μ = D := by
        dsimp only [μ, γ]; exact mul_inv_cancel_left₀ hm1_pos.ne' D
      rwa [heq]
    by_contra hge; push Not at hge
    exact not_lt_of_ge (mul_le_mul_right hge _) hmul
  have hconv_ADK : Convex ℝ (A + D • K) := by
    have hA_sub_C : A + D • K ⊆ C + D • K := by
      rintro _ ⟨a, ha, y, hy, rfl⟩; exact ⟨a, subset_convexHull ℝ A ha, y, hy, rfl⟩
    have h0_DK : (0 : EuclideanSpace ℝ (Fin n)) ∈ intrinsicInterior ℝ (D • K) := by
      let φ : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
        { toFun := fun z ↦ D • z
          invFun := fun z ↦ D⁻¹ • z
          left_inv := fun z ↦ by simp [smul_smul, inv_mul_cancel₀ hD_pos.ne']
          right_inv := fun z ↦ by simp [smul_smul, mul_inv_cancel₀ hD_pos.ne']
          linear :=
            { toFun := fun z ↦ D • z
              invFun := fun z ↦ D⁻¹ • z
              map_add' := fun x y ↦ smul_add D x y
              map_smul' := fun r x ↦ smul_comm D r x
              left_inv := fun z ↦ by simp [smul_smul, inv_mul_cancel₀ hD_pos.ne']
              right_inv := fun z ↦ by simp [smul_smul, mul_inv_cancel₀ hD_pos.ne'] }
          map_vadd' := fun p v ↦ by simp [vadd_eq_add, smul_add] }
      have himg : φ '' K = D • K := by
        ext z; simp [φ, mem_smul_set]
      rw [← himg, AffineEquiv.intrinsicInterior_image]
      exact ⟨0, h0_ri, by simp [φ]⟩
    have hC_sub_A : C + D • K ⊆ A + D • K := by
      rw [lemma_characterizing_sumset (hK_comp.smul D) hK_ne.smul_set (hK_conv.smul D)
        h0_DK hC_comp hC_ne hC_conv]
      rintro z (hzC | hzU)
      · exact hC_sub_ADK hzC
      · obtain ⟨u, hz_hull⟩ := mem_iUnion.mp hzU
        have hCu_ne := exposedSet_nonempty hC_comp hC_ne u.1
        have hCu_conv := convex_exposedSet hC_comp hC_ne hC_conv u.1
        have hKu_comp := isCompact_exposedSet hK_comp hK_ne u.1
        have hKu_ne := exposedSet_nonempty hK_comp hK_ne u.1
        have hKu_conv := convex_exposedSet hK_comp hK_ne hK_conv u.1
        rw [exposedSet_add hC_comp hC_ne (hK_comp.smul D) hK_ne.smul_set u.1,
          exposedSet_smul_pos hK_comp hK_ne u.1 hD_pos,
          Convex.convexHull_union hCu_conv (hCu_conv.add (hKu_conv.smul D))
            hCu_ne (hCu_ne.add hKu_ne.smul_set)] at hz_hull
        obtain ⟨c₁, hc₁, _, ⟨c₂, hc₂, _, ⟨k, hk, rfl⟩, rfl⟩, w₁, w₂, hw₁, hw₂, hwsum, rfl⟩ :=
          mem_convexJoin.mp hz_hull
        let c : EuclideanSpace ℝ (Fin n) := w₁ • c₁ + w₂ • c₂
        have hc_exp : c ∈ exposedSet C u.1 := hCu_conv hc₁ hc₂ hw₁ hw₂ hwsum
        have hz_rew : w₁ • c₁ + w₂ • (c₂ + D • k) = c + w₂ • (D • k) := by
          dsimp only [c]; rw [smul_add]; abel
        rw [hz_rew]
        let t : ℝ := 1 - w₂
        have ht_nn : 0 ≤ t := by linarith
        have ht_le : t ≤ 1 := by linarith
        have h1mt : 1 - t = w₂ := sub_sub_cancel 1 w₂
        rw [← h1mt]
        rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
        · rw [← ht0, sub_zero, one_smul]
          have hidx_D : convexificationIndex (exposedSet K u.1) (exposedSet A u.1) <
              ENNReal.ofReal D := by
            have hle : convexificationIndex (exposedSet K u.1) (exposedSet A u.1) ≤
                faceConvexificationSup n K A := by
              rw [faceConvexificationSup_def]
              exact le_iSup (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
                convexificationIndex (exposedSet K v.1) (exposedSet A v.1)) u
            exact hle.trans_lt (hΛ_lt_μ.trans_le (ENNReal.ofReal_le_ofReal hμ_le_D))
          have hconv_D := convex_add_smul_of_convexificationIndex_lt hKu_conv hD_pos hidx_D
          have hCD : exposedSet C u.1 + D • exposedSet K u.1 ⊆
              exposedSet A u.1 + D • exposedSet K u.1 := by
            rw [← hconv_D.convexHull_eq, ← convexHull_exposedSet hA_comp hA_ne u.1]
            rintro _ ⟨w, hw, _, ⟨k', hk', rfl⟩, rfl⟩
            rw [mem_convexHull_iff_exists_fintype] at hw
            obtain ⟨ι, _, α, z', hα_nn, hα_sum, hz'_mem, rfl⟩ := hw
            dsimp only
            have hrew : (∑ i : ι, α i • z' i) + D • k' = ∑ i : ι, α i • (z' i + D • k') := by
              simp_rw [smul_add]
              rw [Finset.sum_add_distrib, ← Finset.sum_smul, hα_sum, one_smul]
            rw [hrew]
            exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hα_nn i) hα_sum fun i _ ↦
              subset_convexHull ℝ _ ⟨z' i, hz'_mem i, D • k', ⟨k', hk', rfl⟩, rfl⟩
          obtain ⟨a, ha_exp, _, ⟨k', hk'_exp, rfl⟩, hck⟩ :=
            hCD ⟨c, hc_exp, D • k, ⟨k, hk, rfl⟩, rfl⟩
          exact ⟨a, exposedSet_subset A u.1 ha_exp, D • k',
            ⟨k', exposedSet_subset K u.1 hk'_exp, rfl⟩, hck⟩
        · rcases eq_or_lt_of_le ht_le with ht1 | ht_lt1
          · rw [ht1, sub_self, zero_smul, add_zero]
            exact hC_sub_ADK (exposedSet_subset C u.1 hc_exp)
          · let rt : ℝ := μ * t + D * (1 - t)
            have hrt_ge_μ : μ ≤ rt := by dsimp only [rt]; nlinarith
            have hrt_pos : 0 < rt := hμ_pos.trans_le hrt_ge_μ
            have hidx_rt : convexificationIndex (exposedSet K u.1) (exposedSet A u.1) <
                ENNReal.ofReal rt := by
              have hle : convexificationIndex (exposedSet K u.1) (exposedSet A u.1) ≤
                  faceConvexificationSup n K A := by
                rw [faceConvexificationSup_def]
                exact le_iSup (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
                  convexificationIndex (exposedSet K v.1) (exposedSet A v.1)) u
              exact hle.trans_lt (hΛ_lt_μ.trans_le (ENNReal.ofReal_le_ofReal hrt_ge_μ))
            have hconv_rt := convex_add_smul_of_convexificationIndex_lt hKu_conv hrt_pos hidx_rt
            have hCrt : exposedSet C u.1 + rt • exposedSet K u.1 ⊆
                exposedSet A u.1 + rt • exposedSet K u.1 := by
              rw [← hconv_rt.convexHull_eq, ← convexHull_exposedSet hA_comp hA_ne u.1]
              rintro _ ⟨w, hw, _, ⟨k', hk', rfl⟩, rfl⟩
              rw [mem_convexHull_iff_exists_fintype] at hw
              obtain ⟨ι, _, α, z', hα_nn, hα_sum, hz'_mem, rfl⟩ := hw
              dsimp only
              have hrew : (∑ i : ι, α i • z' i) + rt • k' =
                  ∑ i : ι, α i • (z' i + rt • k') := by
                simp_rw [smul_add]
                rw [Finset.sum_add_distrib, ← Finset.sum_smul, hα_sum, one_smul]
              rw [hrew]
              exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hα_nn i) hα_sum fun i _ ↦
                subset_convexHull ℝ _ ⟨z' i, hz'_mem i, rt • k', ⟨k', hk', rfl⟩, rfl⟩
            let p : EuclideanSpace ℝ (Fin n) := relativeCentroid (exposedSet K u.1)
            have hp_exp : p ∈ exposedSet K u.1 := relativeCentroid_mem hKu_comp hKu_ne hKu_conv
            have h_in_rtKu : (μ * t) • p + (D * (1 - t)) • k ∈ rt • exposedSet K u.1 := by
              have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
              have hαβ : (μ * t) / rt + (D * (1 - t)) / rt = 1 := by
                rw [← add_div]; exact div_self hrt_pos.ne'
              refine ⟨((μ * t) / rt) • p + ((D * (1 - t)) / rt) • k,
                hKu_conv hp_exp hk
                  (div_nonneg (mul_nonneg hμ_pos.le ht_pos.le) hrt_pos.le)
                  (div_nonneg (mul_nonneg hD_pos.le h1mt_pos.le) hrt_pos.le) hαβ, ?_⟩
              dsimp only
              rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hrt_pos.ne',
                mul_div_cancel₀ _ hrt_pos.ne']
            obtain ⟨a, ha_exp, _, ⟨k', hk'_exp, rfl⟩, h_eq⟩ :=
              hCrt ⟨c, hc_exp, (μ * t) • p + (D * (1 - t)) • k, h_in_rtKu, rfl⟩
            dsimp only at h_eq
            have htrans_K : γ • ((-p) +ᵥ k') ∈ K :=
              lemma_translate_face_containment hK_comp hK_ne hK_conv hcent u hp_exp
                ⟨(-p) +ᵥ k', ⟨k', hk'_exp, rfl⟩, rfl⟩
            have hcombo_K : t • (γ • ((-p) +ᵥ k')) + (1 - t) • k' ∈ K :=
              hK_conv htrans_K (exposedSet_subset K u.1 hk'_exp)
                ht_pos.le (sub_nonneg.mpr ht_lt1.le) (add_sub_cancel t 1)
            refine ⟨a, exposedSet_subset A u.1 ha_exp,
              D • (t • (γ • ((-p) +ᵥ k')) + (1 - t) • k'), ⟨_, hcombo_K, rfl⟩, ?_⟩
            dsimp only
            have hsub_p : c + (1 - t) • (D • k) =
                (c + ((μ * t) • p + (D * (1 - t)) • k)) - (μ * t) • p := by
              rw [smul_smul, mul_comm (1 - t) D]; abel
            rw [hsub_p, ← h_eq]
            have h1 : μ * t = D * (t * γ) := by dsimp only [μ]; ring
            dsimp only [rt]
            simp_rw [vadd_eq_add, add_smul, smul_add, smul_smul, smul_neg, ← h1]
            abel
    exact subset_antisymm hA_sub_C hC_sub_A ▸ (hC_conv.add (hK_conv.smul D))
  calc convexificationIndex K A
    _ ≤ ENNReal.ofReal D := convexificationIndex_le_of_convex hD_pos hconv_ADK
    _ = B_rhs + (ε : ℝ≥0∞) := hD_eq

/-- Lemma 3.3:
For a compact convex set $K \subset \mathbb{R}^n$ with $\dim(K) \ge 1$ and a nonempty compact set
$A \subset \mathbb{R}^n$, $c^{(K)}(A) < \infty \iff \Lambda^{(K)}(A) < \infty$, and when
$\Lambda^{(K)}(A) < \infty$, $\rho^{(K^*)}(A) < \infty$ and
$c^{(K)}(A) \le \max\{\rho^{(K^*)}(A), (1 + \dim K)\Lambda^{(K)}(A)\}$. -/
theorem lemma_finite_convex_faces_condition {n : ℕ}
    {K A : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ K))
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty) :
    (convexificationIndex K A < ⊤ ↔ faceConvexificationSup n K A < ⊤) ∧
      (faceConvexificationSup n K A < ⊤ →
        coveringRadius (centeredSet K) A < ⊤ ∧
          convexificationIndex K A ≤
            max (coveringRadius (centeredSet K) A)
              (ENNReal.ofReal ((Module.finrank ℝ (vectorSpan ℝ K) : ℝ) + 1) *
                faceConvexificationSup n K A)) := by
  have hK_ne : K.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; subst hemp
    rw [vectorSpan_def, Set.vsub_empty, Submodule.span_empty, finrank_bot] at hK_dim
    omega
  have hdir2 : faceConvexificationSup n K A < ⊤ →
      coveringRadius (centeredSet K) A < ⊤ ∧
        convexificationIndex K A ≤
          max (coveringRadius (centeredSet K) A)
            (ENNReal.ofReal ((Module.finrank ℝ (vectorSpan ℝ K) : ℝ) + 1) *
              faceConvexificationSup n K A) := by
    intro hΛ
    have hvspan_eq : vectorSpan ℝ ((-relativeCentroid K) +ᵥ K) = vectorSpan ℝ K := by
      simp only [vectorSpan_def]
      congr 1; ext z
      simp only [Set.mem_vsub, mem_vadd_set, vadd_eq_add, vsub_eq_sub]
      exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨x, hx, y, hy, by abel⟩,
        by rintro ⟨x, hx, y, hy, rfl⟩
           exact ⟨-relativeCentroid K + x, ⟨x, hx, rfl⟩, -relativeCentroid K + y, ⟨y, hy, rfl⟩,
             by abel⟩⟩
    have hcent' : relativeCentroid ((-relativeCentroid K) +ᵥ K) = 0 := by
      rw [relativeCentroid_vadd hK_comp hK_ne hK_conv (-relativeCentroid K), neg_add_cancel]
    have hΛ' : faceConvexificationSup n ((-relativeCentroid K) +ᵥ K) A < ⊤ := by
      rwa [faceConvexificationSup_vadd_left hK_comp hK_ne]
    obtain ⟨hR', hbound'⟩ := lemma_finite_convex_faces_condition_centered
      (hK_comp.vadd (-relativeCentroid K)) hK_ne.vadd_set (hK_conv.vadd (-relativeCentroid K))
      (by rwa [hvspan_eq]) hcent' hA_comp hA_ne hΛ'
    rw [centeredSet_def]
    refine ⟨hR', ?_⟩
    rw [← convexificationIndex_vadd_left (-relativeCentroid K) K A,
      ← faceConvexificationSup_vadd_left hK_comp hK_ne (-relativeCentroid K) A, ← hvspan_eq]
    exact hbound'
  refine ⟨⟨fun hidx ↦ ?_, fun hΛ ↦ ?_⟩, hdir2⟩
  · obtain ⟨r, hr_pos, hconv_r⟩ := convexificationIndex_lt_top_iff.mp hidx
    have hle : faceConvexificationSup n K A ≤ ENNReal.ofReal r := by
      rw [faceConvexificationSup_def]
      refine iSup_le fun u ↦ convexificationIndex_le_of_convex hr_pos ?_
      have hexp_eq : exposedSet (A + r • K) u.1 = exposedSet A u.1 + r • exposedSet K u.1 := by
        rw [exposedSet_add hA_comp hA_ne (hK_comp.smul r) hK_ne.smul_set u.1,
          exposedSet_smul_pos hK_comp hK_ne u.1 hr_pos]
      rw [← hexp_eq]
      exact convex_exposedSet (hA_comp.add (hK_comp.smul r))
        (hA_ne.add hK_ne.smul_set) hconv_r u.1
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · obtain ⟨hR, hbound⟩ := hdir2 hΛ
    exact hbound.trans_lt (max_lt hR (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΛ))

end FiniteConvexFaces

/-! ### 4. Equivalence with universal covering radius and Theorem 1.1 -/

section UniversalTranslateMain

/-- Lemma 3.4:
For a compact convex set $G \subset \mathbb{R}^n$ and a compact set $B \subset \mathbb{R}^n$,
$c^{(G)}(B) = \Delta^{(G)}(B)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem lemma_cover_convex_index_equivalence {n : ℕ}
    {G B : Set (EuclideanSpace ℝ (Fin n))}
    (hG_comp : IsCompact G) (hG_conv : Convex ℝ G) (hB_comp : IsCompact B) :
    convexificationIndex G B = universalCoveringRadius G B := by
  apply le_antisymm
  · rcases eq_top_or_lt_top (universalCoveringRadius G B) with htop | hlt
    · rw [htop]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hlt_add : universalCoveringRadius G B < universalCoveringRadius G B + (ε : ℝ≥0∞) :=
        ENNReal.lt_add_right hlt.ne (ENNReal.coe_ne_zero.mpr hε.ne')
      let t : ℝ := (universalCoveringRadius G B + (ε : ℝ≥0∞)).toReal
      have ht_eq : ENNReal.ofReal t = universalCoveringRadius G B + (ε : ℝ≥0∞) :=
        ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hlt.ne, ENNReal.coe_ne_top⟩)
      have ht_pos : 0 < t := by rw [← ENNReal.ofReal_pos, ht_eq]; exact pos_of_gt hlt_add
      have hsub_ri : convexHull ℝ B + t • intrinsicInterior ℝ G ⊆ B + t • G := by
        rintro _ ⟨c, hc, _, ⟨p, hp, rfl⟩, rfl⟩
        have hcov_lt : coveringRadius ((-p) +ᵥ G) B < ENNReal.ofReal t := by
          have hle : coveringRadius ((-p) +ᵥ G) B ≤ universalCoveringRadius G B := by
            rw [universalCoveringRadius_def]
            exact le_iSup (fun q : intrinsicInterior ℝ G ↦ coveringRadius ((-q.1) +ᵥ G) B) ⟨p, hp⟩
          exact hle.trans_lt (ht_eq ▸ hlt_add)
        have h0_Gp : (0 : EuclideanSpace ℝ (Fin n)) ∈ (-p) +ᵥ G :=
          ⟨p, intrinsicInterior_subset hp, neg_add_cancel p⟩
        obtain ⟨b, hb, _, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, hcb⟩ :=
          (subset_add_smul_of_coveringRadius_lt (hG_conv.vadd (-p)) h0_Gp ht_pos hcov_lt) hc
        dsimp only at hcb
        refine ⟨b, hb, t • g, ⟨g, hg, rfl⟩, ?_⟩
        dsimp only
        rw [vadd_eq_add] at hcb
        rw [← hcb, smul_add, smul_neg]
        abel
      have hsub_G : convexHull ℝ B + t • G ⊆ B + t • G := by
        have hcl_G : closure (intrinsicInterior ℝ G) = G :=
          hG_conv.closure_intrinsicInterior_eq_of_isClosed hG_comp.isClosed
        have hclosed : IsClosed (B + t • G) := (hB_comp.add (hG_comp.smul t)).isClosed
        rintro _ ⟨c, hc, _, ⟨g, hg, rfl⟩, rfl⟩
        let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ c + t • y
        have hf_cont : Continuous f := by dsimp only [f]; fun_prop
        have hpre : intrinsicInterior ℝ G ⊆ f ⁻¹' (B + t • G) := fun y hy ↦
          hsub_ri ⟨c, hc, t • y, ⟨y, hy, rfl⟩, rfl⟩
        have hg_cl : g ∈ closure (intrinsicInterior ℝ G) := by rwa [hcl_G]
        exact (hclosed.preimage hf_cont).closure_subset_iff.mpr hpre hg_cl
      have hB_sub_hull : B + t • G ⊆ convexHull ℝ B + t • G := by
        rintro _ ⟨b, hb, y, hy, rfl⟩; exact ⟨b, subset_convexHull ℝ B hb, y, hy, rfl⟩
      have hconv_BtG : Convex ℝ (B + t • G) :=
        (subset_antisymm hB_sub_hull hsub_G) ▸ ((convex_convexHull ℝ B).add (hG_conv.smul t))
      calc convexificationIndex G B
        _ ≤ ENNReal.ofReal t := convexificationIndex_le_of_convex ht_pos hconv_BtG
        _ = universalCoveringRadius G B + (ε : ℝ≥0∞) := ht_eq
  · rw [universalCoveringRadius_def]
    refine iSup_le fun p ↦ ?_
    rcases eq_top_or_lt_top (convexificationIndex G B) with htop | hlt
    · rw [htop]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hlt_add : convexificationIndex G B < convexificationIndex G B + (ε : ℝ≥0∞) :=
        ENNReal.lt_add_right hlt.ne (ENNReal.coe_ne_zero.mpr hε.ne')
      let t : ℝ := (convexificationIndex G B + (ε : ℝ≥0∞)).toReal
      have ht_eq : ENNReal.ofReal t = convexificationIndex G B + (ε : ℝ≥0∞) :=
        ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hlt.ne, ENNReal.coe_ne_top⟩)
      have ht_pos : 0 < t := by rw [← ENNReal.ofReal_pos, ht_eq]; exact pos_of_gt hlt_add
      have hconv_t : Convex ℝ (B + t • G) :=
        convex_add_smul_of_convexificationIndex_lt hG_conv ht_pos (ht_eq ▸ hlt_add)
      have hshift_eq : B + t • ((-p.1) +ᵥ G) = (t • (-p.1)) +ᵥ (B + t • G) := by
        ext z
        simp only [Set.mem_add, mem_smul_set, mem_vadd_set, vadd_eq_add]
        exact ⟨by rintro ⟨b, hb, _, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
                  exact ⟨b + t • g, ⟨b, hb, t • g, ⟨g, hg, rfl⟩, rfl⟩, by rw [smul_add]; abel⟩,
               by rintro ⟨_, ⟨b, hb, _, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
                  exact ⟨b, hb, t • (-p.1 + g), ⟨-p.1 + g, ⟨g, hg, rfl⟩, rfl⟩,
                    by rw [smul_add]; abel⟩⟩
      have hconv_shift : Convex ℝ (B + t • ((-p.1) +ᵥ G)) := hshift_eq ▸ hconv_t.vadd _
      have h0_Gp : (0 : EuclideanSpace ℝ (Fin n)) ∈ (-p.1) +ᵥ G :=
        ⟨p.1, intrinsicInterior_subset p.2, neg_add_cancel p.1⟩
      have hB_sub : B ⊆ B + t • ((-p.1) +ᵥ G) := fun b hb ↦
        ⟨b, hb, 0, ⟨0, h0_Gp, smul_zero t⟩, add_zero b⟩
      calc coveringRadius ((-p.1) +ᵥ G) B
        _ ≤ ENNReal.ofReal t :=
            coveringRadius_le_of_subset ht_pos (convexHull_min hB_sub hconv_shift)
        _ = convexificationIndex G B + (ε : ℝ≥0∞) := ht_eq

/-- Theorem 1.1:
Let $K \subset \mathbb{R}^n$ be a compact convex set with $\dim(K) \ge 1$, and let
$A \subset \mathbb{R}^n$ be a nonempty compact set. Then
$c^{(K)}(A) < \infty \iff \sup_{u \in \mathbb{S}^{n-1}} \Delta^{(K_u)}(A_u) < \infty$. -/
theorem theorem_finite_condition_universal_translate {n : ℕ}
    {K A : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ K))
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty) :
    convexificationIndex K A < ⊤ ↔
      (⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        universalCoveringRadius (exposedSet K u.1) (exposedSet A u.1)) < ⊤ := by
  have hK_ne : K.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; subst hemp
    rw [vectorSpan_def, Set.vsub_empty, Submodule.span_empty, finrank_bot] at hK_dim
    omega
  have heq : faceConvexificationSup n K A =
      ⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        universalCoveringRadius (exposedSet K u.1) (exposedSet A u.1) := by
    rw [faceConvexificationSup_def]
    refine iSup_congr fun u ↦ lemma_cover_convex_index_equivalence
      (isCompact_exposedSet hK_comp hK_ne u.1)
      (convex_exposedSet hK_comp hK_ne hK_conv u.1)
      (isCompact_exposedSet hA_comp hA_ne u.1)
  rw [← heq]
  exact (lemma_finite_convex_faces_condition hK_comp hK_conv hK_dim hA_comp hA_ne).1

end UniversalTranslateMain

end Papers.arxiv_2610_26744
