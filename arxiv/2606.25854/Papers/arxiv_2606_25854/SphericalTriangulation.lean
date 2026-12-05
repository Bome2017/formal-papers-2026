module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25854.SphericalDelaunay
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Embedded `SphericalTriangulation` Realization of `Del(X)`

Embedded geometric `Geometry.SimplicialComplex ℝ (EucSpace (d + 1))` and
`SphericalTriangulation d` realization of the spherical Delaunay complex $\mathrm{Del}(X)$ for an
admissible finite subset $X \subset S^d$ in spherical general position for `arXiv:2606.25854v1`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.delaunaySimplicialComplex`,
  `Papers.arxiv_2606_25854.delaunayTriangulation`,
  `Papers.arxiv_2606_25854.delaunayTriangulation_vertexFinset`,
  `Papers.arxiv_2606_25854.triangulationMaxCircumradius_delaunayTriangulation`,
  `Papers.arxiv_2606_25854.triangulationMaxDiameter_delaunayTriangulation_le`:
  embedded geometric realization of $\mathrm{Del}(X)$ under general position and its vertex set,
  circumradius, and geodesic diameter formulas.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`, Section 2.1):
  `\label{subsec:delaunay_triangulations}` (`delaunayTriangulation`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset Filter Topology
open scoped RealInnerProductSpace

/-! ### 5. Embedded `SphericalTriangulation` realization and general-position perturbation -/

private noncomputable def coeSphereEmb (d : ℕ) : SpherePt d ↪ EucSpace (d + 1) :=
  ⟨Subtype.val, Subtype.val_injective⟩

private theorem coe_map_coeSphereEmb {d : ℕ} (τ : Finset (SpherePt d)) :
    ((τ.map (coeSphereEmb d) : Finset (EucSpace (d + 1))) : Set (EucSpace (d + 1))) =
      Subtype.val '' (τ : Set (SpherePt d)) := by
  ext z
  simp [coeSphereEmb]

/-- Under `InSphericalGeneralPosition`, the vertices of any spherical Delaunay facet $\sigma$ of an
admissible set $X$ are the *only* points of $X$ on its circumscribing geodesic sphere. -/
private theorem eq_facet_of_sphereDist_eq_of_generalPosition {d : ℕ} {X σ : Finset (SpherePt d)}
    (hX : IsAdmissible X) (hgp : InSphericalGeneralPosition (X : Set (SpherePt d)))
    (hσ : IsSphericalDelaunayFacet X σ) {u : SpherePt d} {r : ℝ}
    (hr0 : 0 ≤ r) (hdist : ∀ v ∈ σ, TauCeti.sphereDist u v = r)
    (hdisj : Disjoint (X : Set (SpherePt d)) (TauCeti.sphereBallVolume u r)) :
    ∀ x ∈ X, (⟪(u : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ = Real.cos r ↔ x ∈ σ) ∧
      (x ∉ σ → ⟪(u : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ < Real.cos r) := by
  classical
  obtain ⟨hσX, hcard, _, _⟩ := isSphericalDelaunayFacet_iff.mp hσ
  obtain ⟨_, _, hr_lt, _⟩ :=
    sphericalCircumradius_eq_of_isSphericalDelaunayFacet hX hσ hr0 hdist hdisj
  have hle_all : ∀ x ∈ X, ⟪(u : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ ≤ Real.cos r := by
    intro x hx
    have hnot : x ∉ TauCeti.sphereBallVolume u r := Set.disjoint_left.mp hdisj hx
    rw [TauCeti.mem_sphereBall, not_lt] at hnot
    rw [real_inner_comm, ← TauCeti.cos_sphereDist x u]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨hr0, by linarith [Real.pi_pos]⟩
      ⟨TauCeti.sphereDist_nonneg x u, TauCeti.sphereDist_le_pi x u⟩ hnot
  let S := X.filter fun x ↦ TauCeti.sphereDist u x = r
  have hσS : σ ⊆ S := fun v hv ↦ Finset.mem_filter.mpr ⟨hσX hv, hdist v hv⟩
  have hS_eq : S = σ := by
    rcases hr0.eq_or_lt with rfl | hr_pos
    · refine Finset.Subset.antisymm (fun x hx ↦ ?_) hσS
      have hxu : x = u := (TauCeti.sphereDist_eq_zero_iff.mp (Finset.mem_filter.mp hx).2).symm
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
      have hv₀u : v₀ = u := (TauCeti.sphereDist_eq_zero_iff.mp (hdist v₀ hv₀)).symm
      exact hxu.trans hv₀u.symm ▸ hv₀
    · have hScard : S.card ≤ d + 1 :=
        (inSphericalGeneralPosition_iff.mp hgp) u r hr_pos (by linarith [Real.pi_pos]) S
          (Finset.coe_subset.mpr (Finset.filter_subset _ X))
          (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      exact (Finset.eq_of_subset_of_card_le hσS (by omega)).symm
  intro x hx
  have hiff : ⟪(u : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ = Real.cos r ↔ x ∈ σ := by
    refine ⟨fun heq ↦ ?_, fun hxσ ↦ ?_⟩
    · have hd : TauCeti.sphereDist u x = r := by
        rw [TauCeti.sphereDist_def, heq, Real.arccos_cos hr0 (by linarith [Real.pi_pos])]
      exact hS_eq ▸ Finset.mem_filter.mpr ⟨hx, hd⟩
    · rw [← TauCeti.cos_sphereDist u x, hdist x hxσ]
  exact ⟨hiff, fun hxnot ↦ lt_of_le_of_ne (hle_all x hx) (mt hiff.mp hxnot)⟩

/-- Core ray-intersection and face-gluing lemma for $\mathrm{Del}(X)$ in general position: if
$p_1 \in \mathrm{conv}(\tau_1)$ and $p_2 \in \mathrm{conv}(\tau_2)$ satisfy $p_2 = \lambda p_1$
with $\lambda > 0$, then $\lambda = 1$, $p_1 = p_2$, and
$p_1 \in \mathrm{conv}(\tau_1 \cap \tau_2)$. -/
private theorem eq_and_mem_convexHull_inter_of_smul {d : ℕ} {X τ₁ τ₂ σ₁ σ₂ : Finset (SpherePt d)}
    (hX : IsAdmissible X) (hgp : InSphericalGeneralPosition (X : Set (SpherePt d)))
    (hσ₁ : IsSphericalDelaunayFacet X σ₁) (hσ₂ : IsSphericalDelaunayFacet X σ₂)
    (hτ₁ : τ₁ ⊆ σ₁) (hτ₂ : τ₂ ⊆ σ₂) {p₁ p₂ : EucSpace (d + 1)} {lam : ℝ} (hlam : 0 < lam)
    (hp₁ : p₁ ∈ convexHull ℝ (Subtype.val '' (τ₁ : Set (SpherePt d))))
    (hp₂ : p₂ ∈ convexHull ℝ (Subtype.val '' (τ₂ : Set (SpherePt d))))
    (hsmul : p₂ = lam • p₁) :
    lam = 1 ∧ p₁ ∈ convexHull ℝ (Subtype.val '' ((τ₁ ∩ τ₂ : Finset (SpherePt d)) :
      Set (SpherePt d))) := by
  classical
  obtain ⟨hσ₁X, _, haff₁, u₁, r₁, hr₁0, hdist₁, hdisj₁⟩ := isSphericalDelaunayFacet_iff.mp hσ₁
  obtain ⟨hσ₂X, _, _, u₂, r₂, hr₂0, hdist₂, hdisj₂⟩ := isSphericalDelaunayFacet_iff.mp hσ₂
  obtain ⟨_, _, hr₁_lt, _⟩ :=
    sphericalCircumradius_eq_of_isSphericalDelaunayFacet hX hσ₁ hr₁0 hdist₁ hdisj₁
  obtain ⟨_, _, hr₂_lt, _⟩ :=
    sphericalCircumradius_eq_of_isSphericalDelaunayFacet hX hσ₂ hr₂0 hdist₂ hdisj₂
  have hcos₁_pos : 0 < Real.cos r₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr₁_lt⟩
  have hcos₂_pos : 0 < Real.cos r₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr₂_lt⟩
  have hsep₁ := eq_facet_of_sphereDist_eq_of_generalPosition hX hgp hσ₁ hr₁0 hdist₁ hdisj₁
  have hsep₂ := eq_facet_of_sphereDist_eq_of_generalPosition hX hgp hσ₂ hr₂0 hdist₂ hdisj₂
  have hinner_eq : ∀ {τ σ : Finset (SpherePt d)} {u : SpherePt d} {r : ℝ} {p : EucSpace (d + 1)},
      σ ⊆ X → (∀ x ∈ X, (⟪(u : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ = Real.cos r ↔ x ∈ σ) ∧
        (x ∉ σ → ⟪(u : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ < Real.cos r)) →
      τ ⊆ σ → p ∈ convexHull ℝ (Subtype.val '' (τ : Set (SpherePt d))) →
      ⟪(u : EucSpace (d + 1)), p⟫ = Real.cos r := by
    intro τ σ u r p hσX hsep hτ hp
    change p ∈ {z : EucSpace (d + 1) | ⟪(u : EucSpace (d + 1)), z⟫ = Real.cos r}
    refine convexHull_min ?_ ?_ hp
    · rintro _ ⟨v, hv, rfl⟩; exact (hsep v (hσX (hτ hv))).1.mpr (hτ hv)
    · intro a ha b hb t₁ t₂ _ _ ht12
      dsimp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [inner_add_right, inner_smul_right, inner_smul_right, ha, hb]
      linear_combination Real.cos r * ht12
  have hinner_le : ∀ {τ σ : Finset (SpherePt d)} {u : SpherePt d} {r : ℝ} {p : EucSpace (d + 1)},
      (∀ v ∈ τ, ⟪(u : EucSpace (d + 1)), (v : EucSpace (d + 1))⟫ ≤ Real.cos r) →
      p ∈ convexHull ℝ (Subtype.val '' (τ : Set (SpherePt d))) →
      ⟪(u : EucSpace (d + 1)), p⟫ ≤ Real.cos r := by
    intro τ σ u r p hle hp
    change p ∈ {z : EucSpace (d + 1) | ⟪(u : EucSpace (d + 1)), z⟫ ≤ Real.cos r}
    refine convexHull_min ?_ ?_ hp
    · rintro _ ⟨v, hv, rfl⟩; exact hle v hv
    · intro a ha b hb t₁ t₂ ht₁ ht₂ ht12
      dsimp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 : t₁ * Real.cos r + t₂ * Real.cos r = Real.cos r := by
        linear_combination Real.cos r * ht12
      nlinarith
  have hinner_p₁_u₁ := hinner_eq hσ₁X hsep₁ hτ₁ hp₁
  have hinner_p₂_u₂ := hinner_eq hσ₂X hsep₂ hτ₂ hp₂
  have hinner_p₂_u₁_le : ⟪(u₁ : EucSpace (d + 1)), p₂⟫ ≤ Real.cos r₁ :=
    hinner_le (σ := σ₁) (fun v hv ↦ by
      have hvX := hσ₂X (hτ₂ hv)
      by_cases hvσ₁ : v ∈ σ₁
      · exact ((hsep₁ v hvX).1.mpr hvσ₁).le
      · exact ((hsep₁ v hvX).2 hvσ₁).le) hp₂
  have hinner_p₁_u₂_le : ⟪(u₂ : EucSpace (d + 1)), p₁⟫ ≤ Real.cos r₂ :=
    hinner_le (σ := σ₂) (fun v hv ↦ by
      have hvX := hσ₁X (hτ₁ hv)
      by_cases hvσ₂ : v ∈ σ₂
      · exact ((hsep₂ v hvX).1.mpr hvσ₂).le
      · exact ((hsep₂ v hvX).2 hvσ₂).le) hp₁
  have hlam_le_one : lam ≤ 1 := by
    have h1 : lam * Real.cos r₁ ≤ Real.cos r₁ := by
      simpa [hsmul, inner_smul_right, hinner_p₁_u₁] using hinner_p₂_u₁_le
    nlinarith
  have hone_le_lam : 1 ≤ lam := by
    have h1 : Real.cos r₂ ≤ lam * Real.cos r₂ := calc
      Real.cos r₂ = ⟪(u₂ : EucSpace (d + 1)), p₂⟫ := hinner_p₂_u₂.symm
      _ = lam * ⟪(u₂ : EucSpace (d + 1)), p₁⟫ := by rw [hsmul, inner_smul_right]
      _ ≤ lam * Real.cos r₂ := mul_le_mul_of_nonneg_left hinner_p₁_u₂_le hlam.le
    nlinarith
  have hlam_eq : lam = 1 := le_antisymm hlam_le_one hone_le_lam
  have hp_eq : p₂ = p₁ := by simp [hsmul, hlam_eq]
  rw [hp_eq] at hp₂
  obtain ⟨ι₁, _, z₁, w₁, hz₁, _, hw₁_pos, hw₁_sum, hp₁_sum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hp₁
  obtain ⟨ι₂, _, z₂, w₂, hz₂, _, hw₂_pos, hw₂_sum, hp₂_sum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hp₂
  have hz₂_in_σ₁ : ∀ j : ι₂, ∃ v ∈ σ₁ ∩ τ₂, z₂ j = (v : EucSpace (d + 1)) := by
    intro j₀
    obtain ⟨v₀, hv₀τ₂, hzv₀⟩ := hz₂ (Set.mem_range_self j₀)
    have hdiff0 : ∑ j : ι₂, w₂ j * (Real.cos r₁ - ⟪(u₁ : EucSpace (d + 1)), z₂ j⟫) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₂_sum, one_mul,
        ← inner_smul_right, ← inner_sum, hp₂_sum, hinner_p₁_u₁, sub_self]
    have hnonneg : ∀ j : ι₂, 0 ≤ w₂ j * (Real.cos r₁ - ⟪(u₁ : EucSpace (d + 1)), z₂ j⟫) := by
      intro j
      obtain ⟨v, hvτ₂, hzv⟩ := hz₂ (Set.mem_range_self j)
      have hvX : v ∈ X := hσ₂X (hτ₂ hvτ₂)
      have hle : ⟪(u₁ : EucSpace (d + 1)), z₂ j⟫ ≤ Real.cos r₁ := by
        rw [← hzv]
        by_cases hvσ₁ : v ∈ σ₁
        · exact ((hsep₁ v hvX).1.mpr hvσ₁).le
        · exact ((hsep₁ v hvX).2 hvσ₁).le
      exact mul_nonneg (hw₂_pos j).le (sub_nonneg.mpr hle)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp hdiff0 j₀
      (Finset.mem_univ j₀)
    have heq_cos : ⟪(u₁ : EucSpace (d + 1)), (v₀ : EucSpace (d + 1))⟫ = Real.cos r₁ := by
      rw [hzv₀]; linarith [(mul_eq_zero.mp h0).resolve_left (hw₂_pos j₀).ne']
    have hv₀σ₁ : v₀ ∈ σ₁ := (hsep₁ v₀ (hσ₂X (hτ₂ hv₀τ₂))).1.mp heq_cos
    exact ⟨v₀, Finset.mem_inter.mpr ⟨hv₀σ₁, hv₀τ₂⟩, hzv₀.symm⟩
  let a₁ : σ₁ → ℝ :=
    fun v ↦ ∑ i ∈ Finset.univ.filter (fun i : ι₁ ↦ z₁ i = (v.1 : EucSpace (d + 1))), w₁ i
  let a₂ : σ₁ → ℝ :=
    fun v ↦ ∑ j ∈ Finset.univ.filter (fun j : ι₂ ↦ z₂ j = (v.1 : EucSpace (d + 1))), w₂ j
  have hf₁_ex : ∀ i : ι₁, ∃! v : σ₁, z₁ i = (v.1 : EucSpace (d + 1)) := fun i ↦ by
    obtain ⟨v, hvτ₁, hzv⟩ := hz₁ (Set.mem_range_self i)
    exact ⟨⟨v, hτ₁ hvτ₁⟩, hzv.symm,
      fun v' hv' ↦ Subtype.ext (Subtype.ext (hv'.symm.trans hzv.symm))⟩
  let f₁ : ι₁ → σ₁ := fun i ↦ (hf₁_ex i).choose
  have hf₁_eq : ∀ i : ι₁, z₁ i = (f₁ i).1 := fun i ↦ (hf₁_ex i).choose_spec.1
  have hpart₁ : ∀ v : σ₁,
      Finset.univ.filter (fun i : ι₁ ↦ z₁ i = (v.1 : EucSpace (d + 1))) =
        Finset.univ.filter (fun i : ι₁ ↦ f₁ i = v) := fun v ↦ by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ((hf₁_ex i).choose_spec.2 v h).symm, fun h ↦ h ▸ hf₁_eq i⟩
  have hf₂_ex : ∀ j : ι₂, ∃! v : σ₁, z₂ j = (v.1 : EucSpace (d + 1)) := fun j ↦ by
    obtain ⟨v, hv_inter, hzv⟩ := hz₂_in_σ₁ j
    exact ⟨⟨v, (Finset.mem_inter.mp hv_inter).1⟩, hzv,
      fun v' hv' ↦ Subtype.ext (Subtype.ext (hv'.symm.trans hzv))⟩
  let f₂ : ι₂ → σ₁ := fun j ↦ (hf₂_ex j).choose
  have hf₂_eq : ∀ j : ι₂, z₂ j = (f₂ j).1 := fun j ↦ (hf₂_ex j).choose_spec.1
  have hpart₂ : ∀ v : σ₁,
      Finset.univ.filter (fun j : ι₂ ↦ z₂ j = (v.1 : EucSpace (d + 1))) =
        Finset.univ.filter (fun j : ι₂ ↦ f₂ j = v) := fun v ↦ by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ((hf₂_ex j).choose_spec.2 v h).symm, fun h ↦ h ▸ hf₂_eq j⟩
  have ha₁_sum : ∑ v : σ₁, a₁ v = 1 := by
    simp_rw [a₁, hpart₁]
    exact (Finset.sum_fiberwise Finset.univ f₁ w₁).trans hw₁_sum
  have ha₂_sum : ∑ v : σ₁, a₂ v = 1 := by
    simp_rw [a₂, hpart₂]
    exact (Finset.sum_fiberwise Finset.univ f₂ w₂).trans hw₂_sum
  have ha₁_comb : ∑ v : σ₁, a₁ v • (v.1 : EucSpace (d + 1)) = p₁ := by
    simp_rw [a₁, hpart₁, Finset.sum_smul]
    have hcongr : ∀ v : σ₁,
        ∑ x ∈ Finset.univ.filter (fun i ↦ f₁ i = v), w₁ x • (v.1 : EucSpace (d + 1)) =
          ∑ x ∈ Finset.univ.filter (fun i ↦ f₁ i = v), w₁ x • z₁ x := fun v ↦
      Finset.sum_congr rfl fun i hi ↦ by rw [← (Finset.mem_filter.mp hi).2, hf₁_eq i]
    simp_rw [hcongr]
    exact (Finset.sum_fiberwise Finset.univ f₁ (fun i ↦ w₁ i • z₁ i)).trans hp₁_sum
  have ha₂_comb : ∑ v : σ₁, a₂ v • (v.1 : EucSpace (d + 1)) = p₁ := by
    simp_rw [a₂, hpart₂, Finset.sum_smul]
    have hcongr : ∀ v : σ₁,
        ∑ x ∈ Finset.univ.filter (fun j ↦ f₂ j = v), w₂ x • (v.1 : EucSpace (d + 1)) =
          ∑ x ∈ Finset.univ.filter (fun j ↦ f₂ j = v), w₂ x • z₂ x := fun v ↦
      Finset.sum_congr rfl fun j hj ↦ by rw [← (Finset.mem_filter.mp hj).2, hf₂_eq j]
    simp_rw [hcongr]
    exact (Finset.sum_fiberwise Finset.univ f₂ (fun j ↦ w₂ j • z₂ j)).trans hp₂_sum
  have ha_eq : ∀ v : σ₁, a₁ v = a₂ v := fun v ↦
    haff₁.eq_of_sum_eq_sum (ha₁_sum.trans ha₂_sum.symm) (ha₁_comb.trans ha₂_comb.symm) v
      (Finset.mem_univ v)
  refine ⟨hlam_eq, ?_⟩
  rw [← hp₂_sum]
  refine (convex_convexHull ℝ _).sum_mem (fun j _ ↦ (hw₂_pos j).le) hw₂_sum fun j _ ↦ ?_
  obtain ⟨v, hv_inter, hzv⟩ := hz₂_in_σ₁ j
  have hvσ₁ : v ∈ σ₁ := (Finset.mem_inter.mp hv_inter).1
  have hvτ₂ : v ∈ τ₂ := (Finset.mem_inter.mp hv_inter).2
  have ha₂_pos : 0 < a₂ ⟨v, hvσ₁⟩ := Finset.sum_pos' (fun k _ ↦ (hw₂_pos k).le)
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzv⟩, hw₂_pos j⟩
  have ha₁_pos : 0 < a₁ ⟨v, hvσ₁⟩ := ha_eq ⟨v, hvσ₁⟩ ▸ ha₂_pos
  have hfilt_ne : (Finset.univ.filter (fun i : ι₁ ↦ z₁ i = (v : EucSpace (d + 1)))).Nonempty := by
    by_contra hemp
    dsimp only [a₁] at ha₁_pos
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at ha₁_pos
    exact lt_irrefl 0 ha₁_pos
  obtain ⟨i, hi⟩ := hfilt_ne
  obtain ⟨v', hv'τ₁, hzv'⟩ := hz₁ (Set.mem_range_self i)
  have hvv' : v' = v := Subtype.ext (hzv'.trans (Finset.mem_filter.mp hi).2)
  exact subset_convexHull ℝ _ ⟨v, Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hvv' ▸ hv'τ₁, hvτ₂⟩),
    hzv.symm⟩

/-- Embedded Euclidean `Geometry.SimplicialComplex` underlying $\mathrm{Del}(X)$ for an admissible
point set $X \subset S^d$ in spherical general position. -/
noncomputable def delaunaySimplicialComplex {d : ℕ} {X : Finset (SpherePt d)}
    (hX : IsAdmissible X) (hgp : InSphericalGeneralPosition (X : Set (SpherePt d))) :
    Geometry.SimplicialComplex ℝ (EucSpace (d + 1)) where
  faces := (fun τ : Finset (SpherePt d) ↦ τ.map (coeSphereEmb d)) '' (sphericalDelaunay X).faces
  isRelLowerSet_faces := by
    rintro s ⟨τ, hτ, rfl⟩
    obtain ⟨hτ_ne, σ, hσ, hτσ⟩ := mem_sphericalDelaunay_iff.mp hτ
    refine ⟨hτ_ne.map, fun t hts ht_ne ↦ ?_⟩
    classical
    let ρ : Finset (SpherePt d) := τ.filter fun x ↦ (x : EucSpace (d + 1)) ∈ t
    have hρ_map : ρ.map (coeSphereEmb d) = t := by
      ext z
      simp only [ρ, Finset.mem_map, Finset.mem_filter, coeSphereEmb, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨x, ⟨_, hxt⟩, hxz⟩ ↦ hxz ▸ hxt, fun hzt ↦ ?_⟩
      obtain ⟨x, hxτ, hxz⟩ := Finset.mem_map.mp (hts hzt)
      refine ⟨x, ⟨hxτ, ?_⟩, hxz⟩
      have hxz' : (x : EucSpace (d + 1)) = z := hxz
      rwa [hxz']
    have hρ_ne : ρ.Nonempty := by
      obtain ⟨z, hz⟩ := ht_ne
      rw [← hρ_map] at hz
      obtain ⟨x, hx, _⟩ := Finset.mem_map.mp hz
      exact ⟨x, hx⟩
    exact ⟨ρ, mem_sphericalDelaunay_iff.mpr ⟨hρ_ne, σ, hσ, (Finset.filter_subset _ τ).trans hτσ⟩,
      hρ_map⟩
  indep := by
    rintro s ⟨τ, hτ, rfl⟩
    obtain ⟨_, σ, hσ, hτσ⟩ := mem_sphericalDelaunay_iff.mp hτ
    have haff_σ : AffineIndependent ℝ (fun v : σ ↦ (v.1 : EucSpace (d + 1))) :=
      (isSphericalDelaunayFacet_iff.mp hσ).2.2.1
    rw [affineIndependent_iff]
    intro S c hc0 hcomb i hiS
    let T_emb : ↥(τ.map (coeSphereEmb d) : Set (EucSpace (d + 1))) → σ := fun z ↦
      let hx := Finset.mem_map.mp z.2
      ⟨hx.choose, hτσ hx.choose_spec.1⟩
    have hT_val : ∀ z, (T_emb z : EucSpace (d + 1)) = z.1 := fun z ↦
      (Finset.mem_map.mp z.2).choose_spec.2
    have hT_inj : Function.Injective T_emb := fun z₁ z₂ h ↦ Subtype.ext (by
      rw [← hT_val z₁, ← hT_val z₂, congr_arg (fun a : σ ↦ (a.1 : EucSpace (d + 1))) h])
    let S' : Finset σ := S.image T_emb
    let c' : σ → ℝ := fun u ↦ if hu : ∃ z ∈ S, T_emb z = u then c hu.choose else 0
    have hc'_apply : ∀ z ∈ S, c' (T_emb z) = c z := fun z hz ↦ by
      have hex : ∃ w ∈ S, T_emb w = T_emb z := ⟨z, hz, rfl⟩
      simp only [c', hex, ↓reduceDIte]
      rw [hT_inj hex.choose_spec.2]
    have hc'0 : ∑ u ∈ S', c' u = 0 := by
      rw [← hc0]; dsimp only [S']
      rw [Finset.sum_image (fun a _ b _ hab ↦ hT_inj hab)]
      exact Finset.sum_congr rfl fun z hz ↦ hc'_apply z hz
    have hc'_comb : ∑ u ∈ S', c' u • (u.1 : EucSpace (d + 1)) = 0 := by
      have hcomb_val : ∑ z ∈ S, c z • (z.1 : EucSpace (d + 1)) = 0 := hcomb
      have hsub_eq : ∑ u ∈ S', c' u • (u.1 : EucSpace (d + 1)) =
          ∑ z ∈ S, c z • (z.1 : EucSpace (d + 1)) := by
        dsimp only [S']
        rw [Finset.sum_image (fun a _ b _ hab ↦ hT_inj hab)]
        exact Finset.sum_congr rfl fun z hz ↦ by
          rw [hc'_apply z hz, hT_val z]
      exact hsub_eq.trans hcomb_val
    have hres := affineIndependent_iff.mp haff_σ S' c' hc'0 hc'_comb
      (T_emb i) (Finset.mem_image_of_mem T_emb hiS)
    rwa [hc'_apply i hiS] at hres
  inter_subset_convexHull := by
    rintro s t ⟨τ₁, hτ₁, rfl⟩ ⟨τ₂, hτ₂, rfl⟩ p ⟨hp₁, hp₂⟩
    classical
    obtain ⟨_, σ₁, hσ₁, hτ₁σ₁⟩ := mem_sphericalDelaunay_iff.mp hτ₁
    obtain ⟨_, σ₂, hσ₂, hτ₂σ₂⟩ := mem_sphericalDelaunay_iff.mp hτ₂
    dsimp only at hp₁ hp₂ ⊢
    rw [coe_map_coeSphereEmb] at hp₁ hp₂
    obtain ⟨_, hmem⟩ := eq_and_mem_convexHull_inter_of_smul hX hgp hσ₁ hσ₂ hτ₁σ₁ hτ₂σ₂
      zero_lt_one hp₁ hp₂ (one_smul ℝ p).symm
    have hinter_eq : ((τ₁.map (coeSphereEmb d) ∩ τ₂.map (coeSphereEmb d) :
        Finset (EucSpace (d + 1))) : Set (EucSpace (d + 1))) =
        Subtype.val '' ((τ₁ ∩ τ₂ : Finset (SpherePt d)) : Set (SpherePt d)) := by
      rw [← Finset.map_inter, coe_map_coeSphereEmb]
    rwa [← Finset.coe_inter, hinter_eq]

private theorem facets_delaunaySimplicialComplex {d : ℕ} {X : Finset (SpherePt d)}
    (hX : IsAdmissible X) (hgp : InSphericalGeneralPosition (X : Set (SpherePt d))) :
    (delaunaySimplicialComplex hX hgp).facets =
      (fun σ : Finset (SpherePt d) ↦ σ.map (coeSphereEmb d)) ''
        {σ : Finset (SpherePt d) | IsSphericalDelaunayFacet X σ} := by
  ext s
  rw [Geometry.SimplicialComplex.mem_facets]
  constructor
  · rintro ⟨⟨τ, hτ, rfl⟩, hmax⟩
    obtain ⟨_, σ, hσ, hτσ⟩ := mem_sphericalDelaunay_iff.mp hτ
    have hσ_ne : σ.Nonempty :=
      Finset.card_pos.mp (by rw [(isSphericalDelaunayFacet_iff.mp hσ).2.1]; omega)
    have hσ_face : σ.map (coeSphereEmb d) ∈ (delaunaySimplicialComplex hX hgp).faces :=
      ⟨σ, mem_sphericalDelaunay_iff.mpr ⟨hσ_ne, σ, hσ, Finset.Subset.rfl⟩, rfl⟩
    exact ⟨σ, hσ, (hmax _ hσ_face (Finset.map_subset_map.mpr hτσ)).symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    have hσ_card : σ.card = d + 1 := (isSphericalDelaunayFacet_iff.mp hσ).2.1
    refine ⟨⟨σ, mem_sphericalDelaunay_iff.mpr
      ⟨Finset.card_pos.mp (by omega), σ, hσ, Finset.Subset.rfl⟩, rfl⟩, ?_⟩
    rintro t ⟨τ, hτ, rfl⟩ hsub
    obtain ⟨_, σ', hσ', hτσ'⟩ := mem_sphericalDelaunay_iff.mp hτ
    have hσ'_card : σ'.card = d + 1 := (isSphericalDelaunayFacet_iff.mp hσ').2.1
    have hτ_le : τ.card ≤ d + 1 := (Finset.card_le_card hτσ').trans hσ'_card.le
    have hsub' : σ ⊆ τ := Finset.map_subset_map.mp hsub
    rw [Finset.eq_of_subset_of_card_le hsub' (by omega)]

/-- Embedded `SphericalTriangulation` realization of $\mathrm{Del}(X)$ for an admissible finite
subset $X \subset S^d$ in spherical general position. -/
noncomputable def delaunayTriangulation {d : ℕ} {X : Finset (SpherePt d)}
    (hX : IsAdmissible X) (hgp : InSphericalGeneralPosition (X : Set (SpherePt d))) :
    SphericalTriangulation d where
  complex := delaunaySimplicialComplex hX hgp
  finite_faces := by
    refine ((X.powerset.finite_toSet).image fun τ ↦ τ.map (coeSphereEmb d)).subset ?_
    rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨_, σ, hσ, hτσ⟩ := mem_sphericalDelaunay_iff.mp hτ
    exact ⟨τ, Finset.mem_powerset.mpr (hτσ.trans (isSphericalDelaunayFacet_iff.mp hσ).1), rfl⟩
  vertices_subset_sphere := by
    intro z hz
    rw [Geometry.SimplicialComplex.mem_vertices] at hz
    obtain ⟨τ, _, hmap⟩ := hz
    dsimp only at hmap
    have hz_mem : z ∈ τ.map (coeSphereEmb d) := by rw [hmap]; exact Finset.mem_singleton_self z
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz_mem
    exact x.2
  pure_facets := by
    rintro s ⟨τ, hτ, rfl⟩
    obtain ⟨_, σ, hσ, hτσ⟩ := mem_sphericalDelaunay_iff.mp hτ
    refine ⟨σ.map (coeSphereEmb d), ?_, Finset.map_subset_map.mpr hτσ, ?_⟩
    · rw [facets_delaunaySimplicialComplex]
      exact ⟨σ, hσ, rfl⟩
    · rw [Finset.card_map, (isSphericalDelaunayFacet_iff.mp hσ).2.1]
  zero_notMem_space := by
    intro h0
    rw [Geometry.SimplicialComplex.mem_space_iff] at h0
    obtain ⟨_, ⟨τ, hτ, rfl⟩, h0_conv⟩ := h0
    obtain ⟨_, σ, hσ, hτσ⟩ := mem_sphericalDelaunay_iff.mp hτ
    dsimp only at h0_conv
    rw [coe_map_coeSphereEmb] at h0_conv
    have h0_σ : (0 : EucSpace (d + 1)) ∈ convexHull ℝ (Subtype.val '' (σ : Set (SpherePt d))) :=
      convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hτσ)) h0_conv
    have hσ_card : σ.card ≤ d + 1 := (isSphericalDelaunayFacet_iff.mp hσ).2.1.le
    have hΔ_lt : sphericalCircumradius σ < Real.pi / 2 :=
      (sphericalCircumradius_le_coveringRadius_of_facet hX hσ).2
    obtain ⟨hcos_le, _, _⟩ :=
      norm_radialProj_sub_le_of_sphericalCircumradius hσ_card hΔ_lt h0_σ h0_σ
    have hcos_pos : 0 < Real.cos (sphericalCircumradius σ) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by linarith [(exists_sphereDist_eq_sphericalCircumradius_of_card_le hσ_card).1,
          Real.pi_pos], hΔ_lt⟩
    simp only [norm_zero] at hcos_le
    linarith
  bijOn_radialProj := by
    have hzero_not : ∀ p ∈ (delaunaySimplicialComplex hX hgp).space, p ≠ 0 := by
      intro p hp hp0
      subst hp0
      rw [Geometry.SimplicialComplex.mem_space_iff] at hp
      obtain ⟨_, ⟨τ, hτ, rfl⟩, h0_conv⟩ := hp
      obtain ⟨_, σ, hσ, hτσ⟩ := mem_sphericalDelaunay_iff.mp hτ
      dsimp only at h0_conv
      rw [coe_map_coeSphereEmb] at h0_conv
      have h0_σ : (0 : EucSpace (d + 1)) ∈ convexHull ℝ (Subtype.val '' (σ : Set (SpherePt d))) :=
        convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hτσ)) h0_conv
      have hσ_card : σ.card ≤ d + 1 := (isSphericalDelaunayFacet_iff.mp hσ).2.1.le
      have hΔ_lt := (sphericalCircumradius_le_coveringRadius_of_facet hX hσ).2
      obtain ⟨hcos_le, _, _⟩ :=
        norm_radialProj_sub_le_of_sphericalCircumradius hσ_card hΔ_lt h0_σ h0_σ
      have hcos_pos : 0 < Real.cos (sphericalCircumradius σ) :=
        Real.cos_pos_of_mem_Ioo
          ⟨by linarith [(exists_sphereDist_eq_sphericalCircumradius_of_card_le hσ_card).1,
            Real.pi_pos], hΔ_lt⟩
      simp only [norm_zero] at hcos_le
      linarith
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [mem_sphere_zero_iff_norm, radialProj_apply, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hzero_not p hp))]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp₁_ne := hzero_not p₁ hp₁
      have hp₂_ne := hzero_not p₂ hp₂
      rw [Geometry.SimplicialComplex.mem_space_iff] at hp₁ hp₂
      obtain ⟨_, ⟨τ₁, hτ₁, rfl⟩, hp₁_conv⟩ := hp₁
      obtain ⟨_, ⟨τ₂, hτ₂, rfl⟩, hp₂_conv⟩ := hp₂
      obtain ⟨_, σ₁, hσ₁, hτ₁σ₁⟩ := mem_sphericalDelaunay_iff.mp hτ₁
      obtain ⟨_, σ₂, hσ₂, hτ₂σ₂⟩ := mem_sphericalDelaunay_iff.mp hτ₂
      dsimp only at hp₁_conv hp₂_conv
      rw [coe_map_coeSphereEmb] at hp₁_conv hp₂_conv
      let lam : ℝ := ‖p₂‖ / ‖p₁‖
      have hlam_pos : 0 < lam := div_pos (norm_pos_iff.mpr hp₂_ne) (norm_pos_iff.mpr hp₁_ne)
      have hsmul : p₂ = lam • p₁ := by
        have h1 := congr_arg (‖p₂‖ • ·) heq.symm
        simp only [radialProj_apply, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp₂_ne), one_smul] at h1
        exact h1.trans (by dsimp [lam]; rw [div_eq_mul_inv])
      obtain ⟨hlam1, _⟩ := eq_and_mem_convexHull_inter_of_smul hX hgp hσ₁ hσ₂ hτ₁σ₁ hτ₂σ₂
        hlam_pos hp₁_conv hp₂_conv hsmul
      simpa [hlam1] using hsmul.symm
    · intro z hz
      obtain ⟨σ, hσ, y, hy_σ, hy_ne, hproj⟩ := exists_delaunayFacet_radialProjSphere_eq hX ⟨z, hz⟩
      have hσ_ne : σ.Nonempty :=
        Finset.card_pos.mp (by rw [(isSphericalDelaunayFacet_iff.mp hσ).2.1]; omega)
      have hy_space : y ∈ (delaunaySimplicialComplex hX hgp).space := by
        rw [Geometry.SimplicialComplex.mem_space_iff]
        refine ⟨σ.map (coeSphereEmb d),
          ⟨σ, mem_sphericalDelaunay_iff.mpr ⟨hσ_ne, σ, hσ, Finset.Subset.rfl⟩, rfl⟩, ?_⟩
        change y ∈ convexHull ℝ ((σ.map (coeSphereEmb d) : Finset (EucSpace (d + 1))) :
          Set (EucSpace (d + 1)))
        rwa [coe_map_coeSphereEmb]
      refine ⟨y, hy_space, ?_⟩
      simpa using congr_arg Subtype.val hproj

/-- The vertex set of `delaunayTriangulation hX hgp` equals $X$. -/
@[simp]
theorem delaunayTriangulation_vertexFinset {d : ℕ} {X : Finset (SpherePt d)}
    (hX : IsAdmissible X) (hgp : InSphericalGeneralPosition (X : Set (SpherePt d))) :
    (delaunayTriangulation hX hgp).vertexFinset = X := by
  ext x
  rw [SphericalTriangulation.mem_vertexFinset_iff, Geometry.SimplicialComplex.mem_vertices]
  change {(x : EucSpace (d + 1))} ∈ (delaunaySimplicialComplex hX hgp).faces ↔ x ∈ X
  constructor
  · rintro ⟨τ, hτ, hmap⟩
    obtain ⟨_, σ, hσ, hτσ⟩ := mem_sphericalDelaunay_iff.mp hτ
    have hx_map : (x : EucSpace (d + 1)) ∈ τ.map (coeSphereEmb d) := by
      rw [show τ.map (coeSphereEmb d) = {(x : EucSpace (d + 1))} from hmap]
      exact Finset.mem_singleton_self _
    obtain ⟨x', hx'τ, hx'eq⟩ := Finset.mem_map.mp hx_map
    have hxx' : x' = x := Subtype.ext hx'eq
    exact (isSphericalDelaunayFacet_iff.mp hσ).1 (hτσ (hxx' ▸ hx'τ))
  · intro hxX
    obtain ⟨σ, hσ, hxσ⟩ := exists_delaunayFacet_mem_of_mem hX hxX
    refine ⟨{x}, mem_sphericalDelaunay_iff.mpr
      ⟨Finset.singleton_nonempty x, σ, hσ, Finset.singleton_subset_iff.mpr hxσ⟩, ?_⟩
    simp [coeSphereEmb]

/-- The maximal spherical circumradius of `delaunayTriangulation hX hgp` equals
$\mathrm{cov\,rad}(X)$. -/
@[simp]
theorem triangulationMaxCircumradius_delaunayTriangulation {d : ℕ} {X : Finset (SpherePt d)}
    (hX : IsAdmissible X) (hgp : InSphericalGeneralPosition (X : Set (SpherePt d))) :
    triangulationMaxCircumradius (delaunayTriangulation hX hgp) =
      sphericalCoveringRadius X := by
  rw [triangulationMaxCircumradius_def, ← maxCircumradius_eq_sphericalCoveringRadius hX,
    maxCircumradius_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  change (∃ s ∈ (delaunaySimplicialComplex hX hgp).facets,
    r = sInf {θ : ℝ | 0 ≤ θ ∧ ∃ u : SpherePt d,
      ∀ v ∈ s, Real.arccos ⟪(u : EucSpace (d + 1)), v⟫ = θ}) ↔ _
  rw [facets_delaunaySimplicialComplex]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    refine ⟨σ, hσ, ?_⟩
    rw [sphericalCircumradius_def]
    congr 1
    ext θ
    simp [coeSphereEmb, TauCeti.sphereDist_def]
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨σ.map (coeSphereEmb d), ⟨σ, hσ, rfl⟩, ?_⟩
    rw [sphericalCircumradius_def]
    congr 1
    ext θ
    simp [coeSphereEmb, TauCeti.sphereDist_def]

/-- The maximal geodesic simplex diameter of `delaunayTriangulation hX hgp` is at most
$2\,\mathrm{cov\,rad}(X)$. -/
theorem triangulationMaxDiameter_delaunayTriangulation_le {d : ℕ} {X : Finset (SpherePt d)}
    (hX : IsAdmissible X) (hgp : InSphericalGeneralPosition (X : Set (SpherePt d))) :
    triangulationMaxDiameter (delaunayTriangulation hX hgp) ≤
      2 * sphericalCoveringRadius X := by
  have hd_eq : triangulationMaxDiameter (delaunayTriangulation hX hgp) =
      maxDiameter (sphericalDelaunay X) := by
    rw [triangulationMaxDiameter_def, maxDiameter_def]
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    change (∃ s ∈ (delaunaySimplicialComplex hX hgp).faces,
      r = sSup ((fun p : EucSpace (d + 1) × EucSpace (d + 1) ↦ Real.arccos ⟪p.1, p.2⟫) ''
        ((s : Set (EucSpace (d + 1))) ×ˢ (s : Set (EucSpace (d + 1)))))) ↔ _
    have hset_eq : ∀ τ : Finset (SpherePt d),
        ((fun p : EucSpace (d + 1) × EucSpace (d + 1) ↦ Real.arccos ⟪p.1, p.2⟫) ''
          ((Subtype.val '' (τ : Set (SpherePt d))) ×ˢ
            (Subtype.val '' (τ : Set (SpherePt d))))) =
        (fun p : SpherePt d × SpherePt d ↦ TauCeti.sphereDist p.1 p.2) ''
          ((τ : Set (SpherePt d)) ×ˢ (τ : Set (SpherePt d))) := fun τ ↦ by
      ext θ
      constructor
      · rintro ⟨⟨a, b⟩, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, h⟩
        refine ⟨⟨x, y⟩, ⟨hx, hy⟩, ?_⟩
        simpa only [TauCeti.sphereDist_def] using h
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩
        refine ⟨⟨x.1, y.1⟩, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, ?_⟩
        simpa only [TauCeti.sphereDist_def] using h
    constructor
    · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
      have hτ_ne : τ.Nonempty := (mem_sphericalDelaunay_iff.mp hτ).1
      refine ⟨τ, hτ, ?_⟩
      rw [sphericalSetDiam_of_nonempty hτ_ne, coe_map_coeSphereEmb, hset_eq]
    · rintro ⟨τ, hτ, rfl⟩
      have hτ_ne : τ.Nonempty := (mem_sphericalDelaunay_iff.mp hτ).1
      refine ⟨τ.map (coeSphereEmb d), ⟨τ, hτ, rfl⟩, ?_⟩
      rw [sphericalSetDiam_of_nonempty hτ_ne, coe_map_coeSphereEmb, hset_eq]
  rw [hd_eq]
  exact (maxDiameter_sphericalDelaunay_le hX).2

end Papers.arxiv_2606_25854
