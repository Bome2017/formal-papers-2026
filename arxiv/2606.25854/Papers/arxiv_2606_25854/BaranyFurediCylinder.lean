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

public import Papers.arxiv_2606_25854.MinicenterCentroid
public import Papers.arxiv_2606_25854.BarycentricCovering
public import Papers.arxiv_2606_25854.ApproximateCaratheodory
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Bárány–Füredi Cylinder Covering Corollary and Unified Euclidean Covering Theorem

Corollary 2 establishing the
Bárány–Füredi orthogonal cylinder covering conjecture in the range
$1 \le k \le \lfloor (d + 1) / 2 \rfloor$, and Theorem 1
unifying the Euclidean covering bounds and optimality across all valid `RefinementScheme`s
($d \ge 2$) for `arXiv:2606.25854v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.barany_furedi_cylinder_covering`:
  Corollary 2 proving Eq. `(eq:barany_furedi)` for $1 \le k \le \lfloor (d + 1) / 2 \rfloor$.
- `Papers.arxiv_2606_25854.steiner_covering_unitBall`,
  `Papers.arxiv_2606_25854.steiner_covering_ball`,
  `Papers.arxiv_2606_25854.steiner_covering_optimal`:
  Theorem 1 unified covering bound and sharpness/optimality across all valid `RefinementScheme`s
  ($d \ge 2$).

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`):
  - `\label{cor:barany_furedi}`, `\label{eq:barany_furedi}`:
    `barany_furedi_cylinder_covering`.
  - `\label{thm:steiner_covering}`, `\label{table:constant_alpha}`:
    `steiner_covering_unitBall`, `steiner_covering_ball`, `steiner_covering_optimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset
open scoped RealInnerProductSpace

/-! ### Section 4.4: Bárány–Füredi Cylinder Covering Corollary (Corollary 2) -/

private theorem dist_nearest_convexHull_finset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset E) (hs : s.Nonempty) (y : E) :
    ∃ q ∈ convexHull ℝ (s : Set E),
      ∀ z ∈ convexHull ℝ (s : Set E), ‖y - q‖ ≤ ‖y - z‖ ∧ ⟪y - q, z - q⟫ ≤ 0 := by
  have hcomp : IsCompact (convexHull ℝ (s : Set E)) := s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hne : (convexHull ℝ (s : Set E)).Nonempty :=
    (Finset.coe_nonempty.mpr hs).convexHull
  obtain ⟨q, hq_mem, hq_min⟩ :=
    hcomp.exists_isMinOn hne (continuous_const.sub continuous_id).norm.continuousOn
  have hle : ∀ z ∈ convexHull ℝ (s : Set E), ‖y - q‖ ≤ ‖y - z‖ := fun z hz ↦ hq_min hz
  refine ⟨q, hq_mem, fun z hz ↦ ⟨hle z hz, ?_⟩⟩
  by_contra! hpos
  let dvec := z - q
  have hd_pos : 0 < ⟪y - q, dvec⟫ := hpos
  let ε : ℝ := min (1 / 2) (⟪y - q, dvec⟫ / (‖dvec‖ ^ 2 + 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hd_pos (by positivity))
  have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let q_ε : E := (1 - ε) • q + ε • z
  have hq_ε_mem : q_ε ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ (s : Set E)) hq_mem hz (by linarith) hε_pos.le (by ring)
  have hdiff_ε : y - q_ε = (y - q) - ε • dvec := by
    dsimp only [q_ε, dvec]; rw [sub_smul, one_smul, smul_sub]; abel
  have hsq_lt : ‖y - q_ε‖ ^ 2 < ‖y - q‖ ^ 2 := by
    rw [hdiff_ε, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos,
      real_inner_smul_right]
    have hε_lt : ε * ‖dvec‖ ^ 2 < 2 * ⟪y - q, dvec⟫ := calc
      ε * ‖dvec‖ ^ 2 ≤ (⟪y - q, dvec⟫ / (‖dvec‖ ^ 2 + 1)) * ‖dvec‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = ⟪y - q, dvec⟫ * (‖dvec‖ ^ 2 / (‖dvec‖ ^ 2 + 1)) := by ring
      _ ≤ ⟪y - q, dvec⟫ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hd_pos.le
        exact div_le_one_of_le₀ (by linarith [sq_nonneg ‖dvec‖]) (by positivity)
      _ < 2 * ⟪y - q, dvec⟫ := by linarith
    nlinarith [mul_lt_mul_of_pos_left hε_lt hε_pos]
  nlinarith [hle q_ε hq_ε_mem, norm_nonneg (y - q_ε), norm_nonneg (y - q)]

private theorem inner_vertex_eq_zero_of_nearest {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} (v : ι → E) (T : Finset ι) {y q : E}
    (hq_mem : q ∈ convexHull ℝ (v '' (T : Set ι)))
    (hvar : ∀ z ∈ convexHull ℝ (v '' (T : Set ι)), ⟪y - q, z - q⟫ ≤ 0) :
    ∃ T' : Finset ι, T' ⊆ T ∧ T'.Nonempty ∧
      q ∈ convexHull ℝ (v '' (T' : Set ι)) ∧
      ∀ u ∈ T', ⟪y - q, v u - q⟫ = 0 := by
  classical
  have hq_span : q ∈ convexHull ℝ ((T.image v : Finset E) : Set E) := by
    rwa [Finset.coe_image]
  obtain ⟨ι₀, _, z, w, hz, _, hw_pos, hw_sum, hq_sum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hq_span
  have hne_ι₀ : Nonempty ι₀ := by
    by_contra! hemp
    simp [Finset.univ_eq_empty] at hw_sum
  have hz_mem_conv : ∀ a : ι₀, z a ∈ convexHull ℝ (v '' (T : Set ι)) := fun a ↦
    subset_convexHull ℝ _ (by simpa [Finset.coe_image] using hz (Set.mem_range_self a))
  have hle_zero : ∀ a : ι₀, ⟪y - q, z a - q⟫ ≤ 0 := fun a ↦ hvar (z a) (hz_mem_conv a)
  have hsum_zero : ∑ a : ι₀, w a * ⟪y - q, z a - q⟫ = 0 := by
    have hlin : ∑ a : ι₀, w a • (z a - q) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, hq_sum, ← Finset.sum_smul, hw_sum, one_smul,
        sub_self]
    have h0 : ⟪y - q, ∑ a : ι₀, w a • (z a - q)⟫ = 0 := by rw [hlin, inner_zero_right]
    rw [inner_sum] at h0
    have hcongr : ∑ a : ι₀, ⟪y - q, w a • (z a - q)⟫ = ∑ a : ι₀, w a * ⟪y - q, z a - q⟫ :=
      Finset.sum_congr rfl fun a _ ↦ real_inner_smul_right _ _ _
    exact hcongr.symm.trans h0
  have hza_zero : ∀ a : ι₀, ⟪y - q, z a - q⟫ = 0 := fun a ↦ by
    have hneg : ∀ b : ι₀, 0 ≤ -(w b * ⟪y - q, z b - q⟫) := fun b ↦
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw_pos b).le (hle_zero b))
    have hsum_neg : ∑ b : ι₀, -(w b * ⟪y - q, z b - q⟫) = 0 := by
      rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hneg b).mp
      hsum_neg a (Finset.mem_univ a)
    have hmul0 : w a * ⟪y - q, z a - q⟫ = 0 := neg_eq_zero.mp ha0
    exact (mul_eq_zero.mp hmul0).resolve_left (hw_pos a).ne'
  choose idx hidx_mem hidx_eq using fun a : ι₀ ↦
    Finset.mem_image.mp (Finset.mem_coe.mp (hz (Set.mem_range_self a)))
  let T' : Finset ι := Finset.univ.image idx
  refine ⟨T', fun u hu ↦ ?_, Finset.univ_nonempty.image idx, ?_, fun u hu ↦ ?_⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    exact hidx_mem a
  · rw [← hq_sum]
    refine (convex_convexHull ℝ _).sum_mem (fun a _ ↦ (hw_pos a).le) hw_sum fun a _ ↦ ?_
    refine subset_convexHull ℝ _ ⟨idx a, ?_, hidx_eq a⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem idx (Finset.mem_univ a))
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    rw [hidx_eq a]
    exact hza_zero a

/-- **Corollary 2**: for every dimension
$d \ge 1$, every integer $1 \le k \le \lfloor (d + 1) / 2 \rfloor$, and every simplex
$v_0, \dots, v_d \in B^d \subset \mathbb{R}^d$, every $y \in \mathrm{conv}(v)$ lies in the
$\zeta_{d, k}$-cylinder over $\mathrm{conv}(v'' \tau)$ for some $k$-element index subset
$\tau \subseteq \mathrm{Fin}(d + 1)$. -/
theorem barany_furedi_cylinder_covering {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hk_half : k ≤ (d + 1) / 2) (v : Fin (d + 1) → EucSpace d) (hv : ∀ i, ‖v i‖ ≤ 1)
    {y : EucSpace d} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ τ : Finset (Fin (d + 1)), τ.card = k ∧
      y ∈ orthCylinder (v '' (τ : Set (Fin (d + 1)))) (cylinderRadius d k) := by
  classical
  have hk_le_d1 : k ≤ d + 1 := hk_half.trans (by omega)
  let δ := cylinderRadius d k
  have hδ_nn : 0 ≤ δ := by rw [show δ = cylinderRadius d k from rfl, cylinderRadius_def]; positivity
  have hinit : ∃ T₀ : Finset (Fin (d + 1)), T₀.Nonempty ∧ T₀.card ≤ k ∧
      ∃ q₀ ∈ convexHull ℝ (v '' (T₀ : Set (Fin (d + 1)))), ‖y - q₀‖ ≤ δ := by
    by_cases hk1 : k = 1
    · subst hk1
      have hδ1 : δ = 1 := by
        dsimp only [δ]; rw [cylinderRadius_def]
        have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        rw [Nat.add_sub_cancel, Nat.cast_one, mul_one, div_self hd_ne, Real.sqrt_one]
      obtain ⟨lam, hlam0, hlam1, hcomb⟩ := mem_convexHull_range_iff_approx.mp hy
      have hex_ge : ∃ i₀ : Fin (d + 1), ‖y‖ ^ 2 ≤ ⟪v i₀, y⟫ := by
        by_contra! hlt
        have hex_ne := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hlam1]; exact one_ne_zero)
        let j₀ : Fin (d + 1) := Classical.choose hex_ne
        have hj₀_ne : lam j₀ ≠ 0 := (Classical.choose_spec hex_ne).2
        have hj₀_pos : 0 < lam j₀ := lt_of_le_of_ne (hlam0 j₀) hj₀_ne.symm
        have hlt_sum : ∑ i : Fin (d + 1), lam i * ⟪v i, y⟫ <
            ∑ i : Fin (d + 1), lam i * ‖y‖ ^ 2 := by
          refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hlt i).le (hlam0 i)) ?_
          exact ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (hlt j₀) hj₀_pos⟩
        have hL : ∑ i : Fin (d + 1), lam i * ⟪v i, y⟫ = ‖y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← hcomb]
          calc
            ∑ i : Fin (d + 1), lam i * ⟪v i, ∑ j : Fin (d + 1), lam j • v j⟫
                = ∑ i : Fin (d + 1), ⟪lam i • v i, ∑ j : Fin (d + 1), lam j • v j⟫ :=
                  Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
            _ = ⟪∑ i : Fin (d + 1), lam i • v i, ∑ j : Fin (d + 1), lam j • v j⟫ := by
              rw [sum_inner]
        have hR : ∑ i : Fin (d + 1), lam i * ‖y‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [← Finset.sum_mul, hlam1, one_mul]
        linarith
      obtain ⟨i₀, hi₀⟩ := hex_ge
      refine ⟨{i₀}, Finset.singleton_nonempty i₀, by simp, v i₀,
        subset_convexHull ℝ _ ⟨i₀, Finset.mem_coe.mpr (Finset.mem_singleton_self i₀), rfl⟩, ?_⟩
      have hsq : ‖y - v i₀‖ ^ 2 ≤ 1 := by
        rw [norm_sub_sq_real, real_inner_comm]
        nlinarith [hv i₀, norm_nonneg (v i₀), sq_nonneg ‖y‖]
      rw [hδ1]
      nlinarith [norm_nonneg (y - v i₀)]
    · have hk2 : 2 ≤ k := by omega
      have hne_k : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      obtain ⟨u, hu⟩ := steiner_covering_kfold_unitBall hd hk2 v hv hy
      have hcb_eq : caratheodoryBound d k = δ := by
        dsimp only [δ]
        rw [caratheodoryBound_def, cylinderRadius_def, Nat.min_eq_left hk_half]
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        dsimp only
        congr 1; field_simp
      rw [hcb_eq] at hu
      let T₀ : Finset (Fin (d + 1)) := Finset.univ.image u
      have hT₀_ne : T₀.Nonempty := Finset.univ_nonempty.image u
      have hT₀_card : T₀.card ≤ k := (Finset.card_image_le).trans (by simp)
      let x := (k : ℝ)⁻¹ • ∑ ℓ : Fin k, v (u ℓ)
      have hx_mem : x ∈ convexHull ℝ (v '' (T₀ : Set (Fin (d + 1)))) := by
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        have hsum1 : ∑ _ℓ : Fin k, (k : ℝ)⁻¹ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_inv_cancel₀ hk_ne
        have hcm : (Finset.univ : Finset (Fin k)).centerMass (fun _ ↦ (k : ℝ)⁻¹)
            (fun ℓ ↦ v (u ℓ)) ∈ convexHull ℝ (v '' (T₀ : Set (Fin (d + 1)))) := by
          refine Finset.centerMass_mem_convexHull (Finset.univ : Finset (Fin k))
            (fun _ _ ↦ by positivity) (by rw [hsum1]; exact zero_lt_one) ?_
          intro ℓ _
          exact ⟨u ℓ, Finset.mem_coe.mpr (Finset.mem_image_of_mem u (Finset.mem_univ ℓ)), rfl⟩
        rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1] at hcm
        simpa only [x, ← Finset.smul_sum] using hcm
      exact ⟨T₀, hT₀_ne, hT₀_card, x, hx_mem, by rw [norm_sub_rev]; exact hu⟩
  obtain ⟨T₀, hT₀_ne, hT₀_card, q₀, hq₀_mem, hq₀_dist⟩ := hinit
  let S_k : Finset (Finset (Fin (d + 1))) :=
    (Finset.univ : Finset (Fin (d + 1))).powerset.filter fun T ↦ T.Nonempty ∧ T.card ≤ k
  have hT₀_mem : T₀ ∈ S_k :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hT₀_ne, hT₀_card⟩
  let nearestPt (T : Finset (Fin (d + 1))) (hT : T.Nonempty) : EucSpace d :=
    Classical.choose (dist_nearest_convexHull_finset (T.image v) (hT.image v) y)
  have hnearest_spec : ∀ (T : Finset (Fin (d + 1))) (hT : T.Nonempty),
      nearestPt T hT ∈ convexHull ℝ (v '' (T : Set (Fin (d + 1)))) ∧
        ∀ z ∈ convexHull ℝ (v '' (T : Set (Fin (d + 1)))),
          ‖y - nearestPt T hT‖ ≤ ‖y - z‖ ∧ ⟪y - nearestPt T hT, z - nearestPt T hT⟫ ≤ 0 := by
    intro T hT
    have hsp :
        nearestPt T hT ∈ convexHull ℝ ((T.image v : Finset (EucSpace d)) : Set (EucSpace d)) ∧
        ∀ z ∈ convexHull ℝ ((T.image v : Finset (EucSpace d)) : Set (EucSpace d)),
          ‖y - nearestPt T hT‖ ≤ ‖y - z‖ ∧ ⟪y - nearestPt T hT, z - nearestPt T hT⟫ ≤ 0 :=
      Classical.choose_spec (dist_nearest_convexHull_finset (T.image v) (hT.image v) y)
    simpa only [Finset.coe_image] using hsp
  let dFun (T : Finset (Fin (d + 1))) : ℝ :=
    if hT : T.Nonempty then ‖y - nearestPt T hT‖ else 0
  obtain ⟨T₁, hT₁_mem, hT₁_min⟩ := Finset.exists_min_image S_k dFun ⟨T₀, hT₀_mem⟩
  have hT₁_spec := Finset.mem_filter.mp hT₁_mem
  have hT₁_ne : T₁.Nonempty := hT₁_spec.2.1
  have hT₁_card : T₁.card ≤ k := hT₁_spec.2.2
  let q₁ := nearestPt T₁ hT₁_ne
  have hq₁_mem : q₁ ∈ convexHull ℝ (v '' (T₁ : Set (Fin (d + 1)))) :=
    (hnearest_spec T₁ hT₁_ne).1
  have hq₁_var : ∀ z ∈ convexHull ℝ (v '' (T₁ : Set (Fin (d + 1)))), ⟪y - q₁, z - q₁⟫ ≤ 0 :=
    fun z hz ↦ ((hnearest_spec T₁ hT₁_ne).2 z hz).2
  have hdT₁_eq : dFun T₁ = ‖y - q₁‖ := dite_eq_left hT₁_ne
  have hq₁_le_δ : ‖y - q₁‖ ≤ δ := by
    have hT₀_le : dFun T₀ ≤ ‖y - q₀‖ := by
      rw [show dFun T₀ = ‖y - nearestPt T₀ hT₀_ne‖ from dite_eq_left hT₀_ne]
      exact ((hnearest_spec T₀ hT₀_ne).2 q₀ hq₀_mem).1
    have hmin_le : dFun T₁ ≤ dFun T₀ := hT₁_min T₀ hT₀_mem
    linarith [hdT₁_eq]
  obtain ⟨T', hT'sub, hT'ne, hq₁_T', hT'_orth⟩ :=
    inner_vertex_eq_zero_of_nearest v T₁ hq₁_mem hq₁_var
  have hT'_card : T'.card ≤ k := (Finset.card_le_card hT'sub).trans hT₁_card
  have h_orth_mem : ∀ (τ : Finset (Fin (d + 1))), T' ⊆ τ → ‖y - q₁‖ ≤ δ →
      (∀ u ∈ τ, ⟪y - q₁, v u - q₁⟫ = 0) →
      y ∈ orthCylinder (v '' (τ : Set (Fin (d + 1)))) δ := by
    intro τ hsub hnorm horth
    rw [mem_orthCylinder_iff]
    refine ⟨q₁, convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hsub)) hq₁_T', ?_, hnorm⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
    have hu0 := horth u (Finset.mem_coe.mp hu)
    have hw0 := horth w (Finset.mem_coe.mp hw)
    rw [show v u - v w = (v u - q₁) - (v w - q₁) by abel, inner_sub_right, hu0, hw0, sub_zero]
  by_cases hyq₁ : y = q₁
  · obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (d + 1))) \ T') (n := k - T'.card)
      (by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega)
    let τ := T' ∪ E
    have hdisj : Disjoint T' E := Finset.sdiff_disjoint.symm.mono_right hE_sub
    have hτ_card : τ.card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hE_card]
      omega
    refine ⟨τ, hτ_card, h_orth_mem τ Finset.subset_union_left hq₁_le_δ fun u _ ↦ ?_⟩
    simp [hyq₁]
  · by_cases hcard_eq : T'.card = k
    · exact ⟨T', hcard_eq, h_orth_mem T' Finset.Subset.rfl hq₁_le_δ hT'_orth⟩
    · exfalso
      have hT'_lt : T'.card < k := lt_of_le_of_ne hT'_card hcard_eq
      have hpos_norm : 0 < ‖y - q₁‖ ^ 2 := by
        have hne : y - q₁ ≠ 0 := sub_ne_zero.mpr hyq₁
        exact sq_pos_of_pos (norm_pos_iff.mpr hne)
      obtain ⟨lam, hlam0, hlam1, hcomb⟩ := mem_convexHull_range_iff_approx.mp hy
      have hsum_inner : ∑ i : Fin (d + 1), lam i * ⟪y - q₁, v i - q₁⟫ = ‖y - q₁‖ ^ 2 := by
        have hcomb_sub : ∑ i : Fin (d + 1), lam i • (v i - q₁) = y - q₁ := by
          simp only [smul_sub, Finset.sum_sub_distrib, hcomb, ← Finset.sum_smul, hlam1, one_smul]
        rw [← real_inner_self_eq_norm_sq, ← hcomb_sub, inner_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm
      have hex_pos_i : ∃ i₀ : Fin (d + 1), 0 < ⟪y - q₁, v i₀ - q₁⟫ := by
        by_contra! hle0
        have hle_sum : ∑ i : Fin (d + 1), lam i * ⟪y - q₁, v i - q₁⟫ ≤ 0 :=
          Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam0 i) (hle0 i)
        linarith
      obtain ⟨i₀, hi₀_pos⟩ := hex_pos_i
      have hi₀_not : i₀ ∉ T' := fun hi₀_mem ↦ by linarith [hT'_orth i₀ hi₀_mem]
      let T₂ := insert i₀ T'
      have hT₂_ne : T₂.Nonempty := ⟨i₀, Finset.mem_insert_self i₀ T'⟩
      have hT₂_card : T₂.card ≤ k := by
        rw [Finset.card_insert_of_notMem hi₀_not]; omega
      have hT₂_mem : T₂ ∈ S_k :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hT₂_ne, hT₂_card⟩
      let ε : ℝ := min (1 / 2) (⟪y - q₁, v i₀ - q₁⟫ / (‖v i₀ - q₁‖ ^ 2 + 1))
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hi₀_pos (by positivity))
      have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
      let q_ε : EucSpace d := (1 - ε) • q₁ + ε • v i₀
      have hq₁_T₂ : q₁ ∈ convexHull ℝ (v '' (T₂ : Set (Fin (d + 1)))) :=
        convexHull_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))) hq₁_T'
      have hvi₀_T₂ : v i₀ ∈ convexHull ℝ (v '' (T₂ : Set (Fin (d + 1)))) :=
        subset_convexHull ℝ _ ⟨i₀, Finset.mem_coe.mpr (Finset.mem_insert_self i₀ T'), rfl⟩
      have hq_ε_T₂ : q_ε ∈ convexHull ℝ (v '' (T₂ : Set (Fin (d + 1)))) :=
        (convex_convexHull ℝ _) hq₁_T₂ hvi₀_T₂ (by linarith) hε_pos.le (by ring)
      have hsq_lt : ‖y - q_ε‖ ^ 2 < ‖y - q₁‖ ^ 2 := by
        have hdiff_ε : y - q_ε = (y - q₁) - ε • (v i₀ - q₁) := by
          dsimp only [q_ε]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [hdiff_ε, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hε_pos.le,
          real_inner_smul_right]
        have hε_lt : ε * ‖v i₀ - q₁‖ ^ 2 < 2 * ⟪y - q₁, v i₀ - q₁⟫ := calc
          ε * ‖v i₀ - q₁‖ ^ 2 ≤
              (⟪y - q₁, v i₀ - q₁⟫ / (‖v i₀ - q₁‖ ^ 2 + 1)) * ‖v i₀ - q₁‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
          _ = ⟪y - q₁, v i₀ - q₁⟫ * (‖v i₀ - q₁‖ ^ 2 / (‖v i₀ - q₁‖ ^ 2 + 1)) := by ring
          _ ≤ ⟪y - q₁, v i₀ - q₁⟫ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hi₀_pos.le
            exact div_le_one_of_le₀ (by linarith [sq_nonneg ‖v i₀ - q₁‖]) (by positivity)
          _ < 2 * ⟪y - q₁, v i₀ - q₁⟫ := by linarith
        nlinarith [mul_lt_mul_of_pos_left hε_lt hε_pos]
      have hdT₂_lt : dFun T₂ < dFun T₁ := by
        rw [hdT₁_eq, show dFun T₂ = ‖y - nearestPt T₂ hT₂_ne‖ from dite_eq_left hT₂_ne]
        have hle_qε : ‖y - nearestPt T₂ hT₂_ne‖ ≤ ‖y - q_ε‖ :=
          ((hnearest_spec T₂ hT₂_ne).2 q_ε hq_ε_T₂).1
        have hqε_lt : ‖y - q_ε‖ < ‖y - q₁‖ := by
          nlinarith [norm_nonneg (y - q_ε), norm_nonneg (y - q₁)]
        exact hle_qε.trans_lt hqε_lt
      linarith [hT₁_min T₂ hT₂_mem]

/-! ### Section 2.2: Unified Euclidean Covering Theorem and Optimality (Theorem 1) -/

/-- **Theorem 1 (`\label{thm:steiner_covering}`, unit-ball form)**: for every valid refinement
scheme `scheme` (`RefinementScheme.Valid`), dimension $d \ge 2$, vertices
$v_0, \dots, v_d \in B^d \subset \mathbb{R}^d$, and point $y \in \mathrm{conv}(v)$, there exists
$x \in \mathrm{range}(v) \cup \mathrm{euclideanSteinerPoints}\,\mathrm{scheme}\,v$ with
$\lVert x - y \rVert \le \alpha = \mathrm{coveringAlpha}\,\mathrm{scheme}\,d$. -/
theorem steiner_covering_unitBall {scheme : RefinementScheme} (hvalid : scheme.Valid)
    {d : ℕ} (hd : 2 ≤ d) (v : Fin (d + 1) → EucSpace d) (hv : ∀ i, ‖v i‖ ≤ 1)
    {y : EucSpace d} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ euclideanSteinerPoints scheme v,
      ‖x - y‖ ≤ coveringAlpha scheme d := by
  have hv_ball : ∀ i, ‖v i - (0 : EucSpace d)‖ ≤ 1 := fun i ↦ by simpa using hv i
  cases scheme with
  | minicenter =>
    simpa [one_mul] using steiner_covering_minicenter_steinerPoints_ball v 0 zero_le_one hv_ball hy
  | centroid =>
    simpa [one_mul] using steiner_covering_centroid_steinerPoints_ball hd v 0 zero_le_one hv_ball hy
  | barycentric =>
    simpa [one_mul] using steiner_covering_barycentric_steinerPoints_ball v 0 zero_le_one hv_ball hy
  | edgewise k =>
    have hk : 2 ≤ k := RefinementScheme.valid_edgewise_iff.mp hvalid
    simpa [one_mul] using
      steiner_covering_kfold_steinerPoints_ball (by omega : 1 ≤ d) hk v 0 zero_le_one hv_ball hy

/-- **Theorem 1 (`\label{thm:steiner_covering}`, closed-ball form)**: for every valid refinement
scheme `scheme`, dimension $d \ge 2$, closed ball $\bar{B}(c_0, \delta)$ ($\delta \ge 0$),
vertices $v_0, \dots, v_d \in \bar{B}(c_0, \delta) \subset \mathbb{R}^d$, and point
$y \in \mathrm{conv}(v)$, there exists
$x \in \mathrm{range}(v) \cup \mathrm{euclideanSteinerPoints}\,\mathrm{scheme}\,v$ with
$\lVert x - y \rVert \le (\mathrm{coveringAlpha}\,\mathrm{scheme}\,d)\,\delta$. -/
theorem steiner_covering_ball {scheme : RefinementScheme} (hvalid : scheme.Valid)
    {d : ℕ} (hd : 2 ≤ d) (v : Fin (d + 1) → EucSpace d) (c₀ : EucSpace d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ i, ‖v i - c₀‖ ≤ δ) {y : EucSpace d} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ euclideanSteinerPoints scheme v,
      ‖x - y‖ ≤ coveringAlpha scheme d * δ := by
  cases scheme with
  | minicenter => exact steiner_covering_minicenter_steinerPoints_ball v c₀ hδ hv hy
  | centroid => exact steiner_covering_centroid_steinerPoints_ball hd v c₀ hδ hv hy
  | barycentric => exact steiner_covering_barycentric_steinerPoints_ball v c₀ hδ hv hy
  | edgewise k =>
    exact steiner_covering_kfold_steinerPoints_ball (by omega : 1 ≤ d)
      (RefinementScheme.valid_edgewise_iff.mp hvalid) v c₀ hδ hv hy

/-- **Optimality clause of Theorem 1**:
for every valid refinement scheme `scheme` and every dimension $d \ge 2$, the covering constant
`coveringAlpha scheme d` is attained (exact lower bound) on an explicit unit-ball simplex
$v_0, \dots, v_d \in \mathbb{R}^d$ and point $y \in \mathrm{conv}(v)$. -/
theorem steiner_covering_optimal {scheme : RefinementScheme} (hvalid : scheme.Valid)
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ (v : Fin (d + 1) → EucSpace d) (y : EucSpace d),
      (∀ i, ‖v i‖ ≤ 1) ∧ y ∈ convexHull ℝ (Set.range v) ∧
      ∀ x ∈ Set.range v ∪ euclideanSteinerPoints scheme v, coveringAlpha scheme d ≤ ‖x - y‖ := by
  cases scheme with
  | minicenter =>
    obtain ⟨hv, -, -, hy, -, -, -, hlow⟩ := sharpness_steiner_covering_minicenter hd
    refine ⟨minicenterExtremalVertices hd, _, fun i ↦ (hv i).le, hy, ?_⟩
    simpa [euclideanSteinerPoints_minicenter, coveringAlpha_minicenter] using hlow
  | centroid =>
    obtain ⟨v, y, hv, hy, hlow⟩ := sharpness_steiner_covering_centroid hd
    refine ⟨v, y, fun i ↦ (hv i).le, hy, ?_⟩
    simpa [euclideanSteinerPoints_centroid, coveringAlpha_centroid] using hlow
  | barycentric =>
    have hd1 : 1 ≤ d := by omega
    obtain ⟨v, hv, hinner⟩ := exists_regularSimplex hd1
    have hcov :=
      regularSimplex_covering_boundedCardBarycenters hd1 (k := d + 1) (by omega) hv hinner
    dsimp only at hcov
    have hmin : min (d + 1) (d + 1) = d + 1 := min_self _
    have hrad : Real.sqrt (max (1 / 4 : ℝ)
        (((d + 1 - min (d + 1) (d + 1) : ℕ) : ℝ) /
          (((min (d + 1) (d + 1) : ℕ) : ℝ) * (d : ℝ)))) = 1 / 2 := by
      rw [hmin, Nat.sub_self, Nat.cast_zero, zero_div, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4),
        ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    obtain ⟨y₀, hy₀, _, hall⟩ := hcov.2.1
    rw [hrad] at hall
    refine ⟨v, y₀, fun i ↦ (hv i).le, hy₀, fun x hx ↦ ?_⟩
    rw [coveringAlpha_barycentric]
    apply hall x
    rw [mem_boundedCardBarycenters_iff]
    rcases hx with ⟨i, rfl⟩ | hx_st
    · exact ⟨{i}, Finset.singleton_nonempty i, by simp, by simp⟩
    · rw [euclideanSteinerPoints_barycentric] at hx_st
      rcases hx_st with ⟨R, hR2, rfl⟩
      have hR_le : R.card ≤ d + 1 := (Finset.card_le_univ R).trans_eq (Fintype.card_fin _)
      exact ⟨R, Finset.card_pos.mp (by omega), hR_le, rfl⟩
  | edgewise k =>
    have hd1 : 1 ≤ d := by omega
    have hk2 : 2 ≤ k := RefinementScheme.valid_edgewise_iff.mp hvalid
    obtain ⟨v, hv, hinner⟩ := exists_regularSimplex hd1
    obtain ⟨y₀, hy₀, _, hall⟩ :=
      sharpness_steiner_covering_kfold hd1 (by omega : 1 ≤ k) hv hinner
    refine ⟨v, y₀, fun i ↦ (hv i).le, hy₀, fun x hx ↦ ?_⟩
    rw [coveringAlpha_edgewise]
    rcases hx with ⟨i, rfl⟩ | hx_st
    · have hu := hall (fun _ ↦ i)
      have hconst : (k : ℝ)⁻¹ • ∑ _ℓ : Fin k, v i = v i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
          inv_smul_smul₀ (by exact_mod_cast (by omega : k ≠ 0))]
      rwa [hconst] at hu
    · rw [euclideanSteinerPoints_edgewise] at hx_st
      rcases hx_st.1 with ⟨u, rfl⟩
      exact hall u

end Papers.arxiv_2606_25854
