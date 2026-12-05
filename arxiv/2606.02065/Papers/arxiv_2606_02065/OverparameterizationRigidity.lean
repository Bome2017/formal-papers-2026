module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas van der Jagt, Geurt Jongbloed,
   Martina Vittorietti, "Inverting Poisson-Laguerre tessellations", arXiv:2606.02065 (v1),
   https://arxiv.org/abs/2606.02065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02065.OverparameterizationConnectedness

/-! # Affine Rigidity and Connected-Graph Scale Extraction Helpers

Shared affine-dimension, triangle edge-scale rigidity, 3-site-to-2-site perturbation, and
connected-graph `Metric.laguerreTransform` reconstruction lemmas supporting both the global
overparameterization theorem (`Overparameterization`) and the bounded-domain characterization
(`OverparameterizationBounded`).

## Main declarations
- `not_mem_affineSpan_pair_of_generalPosition`, `edgeScale_eq_of_twoSiteAdj_triangle`
- `twoSite_witness_in_ball_of_threeSite`, `extract_laguerreTransform_of_connected`
- `finrank_multiSiteSubspace_pair`, `finrank_affineSpan_insert_le`,
  `finrank_affineSpan_insert_two_le`, `affineSubspace_not_subset_of_finrank_le`
- `continuous_finset_sup'_real`

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`), Section 3
(`main.tex:296–330`). -/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace Topology
open Filter Set

namespace Papers.arxiv_2606_02065

section SharedRigidityHelpers

/-- Under general position (`2 ≤ d`), no third site in `φ` lies in the affine line spanned by
two distinct sites `a` and `b`. -/
lemma not_mem_affineSpan_pair_of_generalPosition {d : ℕ} (hd : 2 ≤ d)
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ_gp : IsGeneralPositionSiteSet d φ)
    {a b c : φ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    c.1.1 ∉ affineSpan ℝ ({a.1.1, b.1.1} : Set (EuclideanSpace ℝ (Fin d))) := by
  intro hcV
  let V := affineSpan ℝ ({a.1.1, b.1.1} : Set (EuclideanSpace ℝ (Fin d)))
  have hfin_V : Module.finrank ℝ V.direction ≤ 2 - 1 := by
    dsimp [V]
    rw [direction_affineSpan, vectorSpan_pair]
    exact (finrank_span_le_card _).trans (by simp)
  let T : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := {a.1, b.1, c.1}
  have hcard : T.card = 3 := Finset.card_eq_three.mpr ⟨a.1, b.1, c.1,
    Subtype.coe_ne_coe.mpr hab, Subtype.coe_ne_coe.mpr hac, Subtype.coe_ne_coe.mpr hbc, rfl⟩
  have hsub : ↑T ⊆ φ := by
    intro q hq
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq) with rfl | hq'
    · exact a.2
    · rcases Finset.mem_insert.mp hq' with rfl | hq'
      · exact b.2
      · rw [Finset.mem_singleton] at hq'; exact hq' ▸ c.2
  have hle : T.card ≤ 2 := by
    refine (isGeneralPositionSiteSet_iff.mp hφ_gp).1 2 ⟨le_rfl, hd⟩ V hfin_V T hsub ?_
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact mem_affineSpan ℝ (Set.mem_insert _ _)
    · rcases Finset.mem_insert.mp hq' with rfl | hq'
      · exact mem_affineSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · rw [Finset.mem_singleton] at hq'; exact hq' ▸ hcV
  omega

/-- Triangle edge-scale equality: if `a, b, c ∈ φ` are distinct under general position (`2 ≤ d`)
and their image differences under `f : φ ≃ ψ` satisfy pairwise `edgeScale` proportionality, then
`edgeScale f a b = edgeScale f a c`. -/
lemma edgeScale_eq_of_twoSiteAdj_triangle {d : ℕ} (hd : 2 ≤ d)
    {φ ψ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ_gp : IsGeneralPositionSiteSet d φ)
    (hφ_inj : Set.InjOn Prod.fst φ) (f : φ ≃ ψ) {a b c : φ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : (f a).1.1 - (f b).1.1 = edgeScale f a b • (a.1.1 - b.1.1))
    (h2 : (f a).1.1 - (f c).1.1 = edgeScale f a c • (a.1.1 - c.1.1))
    (h3 : (f b).1.1 - (f c).1.1 = edgeScale f b c • (b.1.1 - c.1.1)) :
    edgeScale f a b = edgeScale f a c := by
  let l1 := edgeScale f a b
  let l2 := edgeScale f a c
  let l3 := edgeScale f b c
  let u1 := b.1.1 - a.1.1
  let u2 := c.1.1 - a.1.1
  have hcomb : (l1 - l3) • u1 + (l3 - l2) • u2 = 0 := by
    have hdiff : ((f a).1.1 - (f c).1.1) - ((f a).1.1 - (f b).1.1) =
        (f b).1.1 - (f c).1.1 := by abel
    rw [h2, h1, h3] at hdiff
    have hu : b.1.1 - c.1.1 = u1 - u2 := by dsimp [u1, u2]; abel
    have h1' : a.1.1 - b.1.1 = -u1 := by dsimp [u1]; abel
    have h2' : a.1.1 - c.1.1 = -u2 := by dsimp [u2]; abel
    rw [hu, h1', h2'] at hdiff
    calc (l1 - l3) • u1 + (l3 - l2) • u2
        = (l2 • (-u2) - l1 • (-u1)) - l3 • (u1 - u2) := by module
      _ = 0 := sub_eq_zero.mpr hdiff
  have hl13 : l1 = l3 := by
    by_contra hne
    have hne0 : l1 - l3 ≠ 0 := sub_ne_zero.mpr hne
    have hu1_eq : u1 = -((l3 - l2) / (l1 - l3)) • u2 := by
      have hmul : (l1 - l3) • u1 = (-(l3 - l2)) • u2 := by
        rw [eq_neg_of_add_eq_zero_left hcomb, neg_smul]
      calc u1 = (l1 - l3)⁻¹ • ((l1 - l3) • u1) := by
              rw [smul_smul, inv_mul_cancel₀ hne0, one_smul]
        _ = (l1 - l3)⁻¹ • ((-(l3 - l2)) • u2) := by rw [hmul]
        _ = -((l3 - l2) / (l1 - l3)) • u2 := by rw [smul_smul]; ring_nf
    have hmem : b.1.1 ∈ affineSpan ℝ ({a.1.1, c.1.1} : Set (EuclideanSpace ℝ (Fin d))) := by
      have hb_eq : b.1.1 = (-((l3 - l2) / (l1 - l3))) • (c.1.1 -ᵥ a.1.1) +ᵥ a.1.1 := by
        dsimp [u1, u2] at hu1_eq
        rw [vsub_eq_sub, vadd_eq_add, ← hu1_eq]; abel
      rw [hb_eq]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
          (mem_affineSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (mem_affineSpan ℝ (Set.mem_insert _ _))))
        (mem_affineSpan ℝ (Set.mem_insert _ _))
    exact not_mem_affineSpan_pair_of_generalPosition hd hφ_gp hac hab hbc.symm hmem
  rw [hl13, sub_self, zero_smul, zero_add] at hcomb
  have hu2_ne : u2 ≠ 0 := sub_ne_zero.mpr fun h ↦
    hac.symm (Subtype.ext (hφ_inj c.2 a.2 h))
  rcases smul_eq_zero.mp hcomb with hl | hu2_0
  · exact hl13.trans (sub_eq_zero.mp hl)
  · exact absurd hu2_0 hu2_ne

/-- Perturbation from a strict 3-site ridge point `y₀` to a nearby strict 2-site facet point
`y ∈ ball y₀ δ` shared by `a` and `b` while excluding `c` and all other sites in `φ`. -/
lemma twoSite_witness_in_ball_of_threeSite {d : ℕ} (hd : 2 ≤ d)
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ_gp : IsGeneralPositionSiteSet d φ)
    (hφ_inj : Set.InjOn Prod.fst φ) {a b c : φ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {y₀ : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 < δ)
    (hy₀a : y₀ ∈ Metric.laguerreCell φ a.1) (hy₀b : y₀ ∈ Metric.laguerreCell φ b.1)
    (hy₀c : y₀ ∈ Metric.laguerreCell φ c.1)
    (hy₀_strict : ∀ q ∈ φ, q ≠ a.1 → q ≠ b.1 → q ≠ c.1 →
      Metric.laguerreWeightPower y₀ a.1 < Metric.laguerreWeightPower y₀ q)
    {F : Finset (EuclideanSpace ℝ (Fin d) × ℝ)} (hF_sub : ↑F ⊆ φ)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hF_cover : ∀ y ∈ Metric.ball y₀ r₀, ∃ q ∈ F, y ∈ Metric.laguerreCell φ q)
    (hF_mem : ∀ q ∈ φ, ∀ y ∈ Metric.ball y₀ r₀, y ∈ Metric.laguerreCell φ q → q ∈ F) :
    ∃ y ∈ Metric.ball y₀ δ,
      y ∈ Metric.laguerreCell φ a.1 ∧ y ∈ Metric.laguerreCell φ b.1 ∧
      ∀ q ∈ φ, q ≠ a.1 → q ≠ b.1 →
        Metric.laguerreWeightPower y a.1 < Metric.laguerreWeightPower y q := by
  classical
  let u₁ : EuclideanSpace ℝ (Fin d) := b.1.1 - a.1.1
  let u₂ : EuclideanSpace ℝ (Fin d) := c.1.1 - a.1.1
  let w : EuclideanSpace ℝ (Fin d) := ⟪u₁, u₂⟫ • u₁ - ‖u₁‖ ^ 2 • u₂
  have hu₁_ne : u₁ ≠ 0 := sub_ne_zero.mpr fun h ↦
    hab.symm (Subtype.ext (hφ_inj b.2 a.2 h))
  have hu₁_sq : 0 < ‖u₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₁_ne)
  have hw_ne : w ≠ 0 := by
    intro h0
    have hmul : ‖u₁‖ ^ 2 • u₂ = ⟪u₁, u₂⟫ • u₁ := (sub_eq_zero.mp h0).symm
    have hu₂_eq : u₂ = (⟪u₁, u₂⟫ / ‖u₁‖ ^ 2) • u₁ := by
      calc u₂ = (‖u₁‖ ^ 2)⁻¹ • (‖u₁‖ ^ 2 • u₂) := by
            rw [smul_smul, inv_mul_cancel₀ hu₁_sq.ne', one_smul]
        _ = (‖u₁‖ ^ 2)⁻¹ • (⟪u₁, u₂⟫ • u₁) := by rw [hmul]
        _ = (⟪u₁, u₂⟫ / ‖u₁‖ ^ 2) • u₁ := by rw [smul_smul]; ring_nf
    have hcV : c.1.1 ∈ affineSpan ℝ ({a.1.1, b.1.1} : Set (EuclideanSpace ℝ (Fin d))) := by
      have hc_eq : c.1.1 = (⟪u₁, u₂⟫ / ‖u₁‖ ^ 2) • (b.1.1 -ᵥ a.1.1) +ᵥ a.1.1 := by
        dsimp [u₁, u₂] at hu₂_eq
        rw [vsub_eq_sub, vadd_eq_add, ← hu₂_eq]; abel
      rw [hc_eq]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
          (mem_affineSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (mem_affineSpan ℝ (Set.mem_insert _ _))))
        (mem_affineSpan ℝ (Set.mem_insert _ _))
    exact not_mem_affineSpan_pair_of_generalPosition hd hφ_gp hab hac hbc hcV
  have hw_u₁ : ⟪w, u₁⟫ = 0 := by
    dsimp [w]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm u₂ u₁]
    ring
  have hw_u₂ : ⟪w, u₂⟫ < 0 := by
    have hww : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hcalc : ‖w‖ ^ 2 = -(‖u₁‖ ^ 2 * ⟪w, u₂⟫) := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rhs; dsimp [w]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hw_u₁, mul_zero,
        zero_sub]
    nlinarith
  let bad : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := ((F.erase a.1).erase b.1).erase c.1
  let ε₁ : ℝ := min δ r₀ / (2 * (‖w‖ + 1))
  have hε₁_pos : 0 < ε₁ := div_pos (lt_min hδ hr₀) (by positivity)
  have hbad_pos : ∀ q ∈ bad,
      0 < Metric.laguerreWeightPower y₀ q - Metric.laguerreWeightPower y₀ a.1 := by
    intro q hq
    simp only [bad, Finset.mem_erase] at hq
    exact sub_pos.mpr (hy₀_strict q (hF_sub hq.2.2.2) hq.2.2.1 hq.2.1 hq.1)
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧
      ∀ q ∈ bad, 2 * ε * |⟪w, a.1.1 - q.1⟫| <
        Metric.laguerreWeightPower y₀ q - Metric.laguerreWeightPower y₀ a.1 := by
    by_cases hbe : bad = ∅
    · exact ⟨ε₁, hε₁_pos, le_rfl, fun q hq ↦ by simp [hbe] at hq⟩
    · have hbe_ne : bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hbe
      let g : (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ := fun q ↦
        (Metric.laguerreWeightPower y₀ q - Metric.laguerreWeightPower y₀ a.1) /
          (2 * (|⟪w, a.1.1 - q.1⟫| + 1))
      let ε₀ : ℝ := min ε₁ (bad.inf' hbe_ne g)
      have hinf_pos : 0 < bad.inf' hbe_ne g := by
        obtain ⟨q₀, hq₀, hq₀_eq⟩ := Finset.exists_mem_eq_inf' hbe_ne g
        rw [hq₀_eq]
        exact div_pos (hbad_pos q₀ hq₀) (by positivity)
      refine ⟨ε₀, lt_min hε₁_pos hinf_pos, min_le_left _ _, fun q hq ↦ ?_⟩
      have hle_g : ε₀ ≤ g q := (min_le_right _ _).trans (Finset.inf'_le g hq)
      have hden : 0 < 2 * (|⟪w, a.1.1 - q.1⟫| + 1) := by positivity
      have h1 : ε₀ * (2 * (|⟪w, a.1.1 - q.1⟫| + 1)) ≤
          Metric.laguerreWeightPower y₀ q - Metric.laguerreWeightPower y₀ a.1 :=
        (le_div_iff₀ hden).mp hle_g
      have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos hinf_pos
      nlinarith [abs_nonneg ⟪w, a.1.1 - q.1⟫]
  obtain ⟨ε, hε_pos, hε_le, hε_bad⟩ := hε_ex
  let y : EuclideanSpace ℝ (Fin d) := y₀ + ε • w
  have hy_min : y ∈ Metric.ball y₀ (min δ r₀) := by
    rw [Metric.mem_ball, dist_eq_norm, show y - y₀ = ε • w by dsimp [y]; abel,
      norm_smul, Real.norm_of_nonneg hε_pos.le]
    calc ε * ‖w‖ ≤ ε₁ * ‖w‖ := mul_le_mul_of_nonneg_right hε_le (norm_nonneg w)
      _ = min δ r₀ * (‖w‖ / (2 * (‖w‖ + 1))) := by dsimp [ε₁]; ring
      _ < min δ r₀ * 1 :=
        mul_lt_mul_of_pos_left
          ((div_lt_one (by positivity)).mpr (by linarith [norm_nonneg w]))
          (lt_min hδ hr₀)
      _ = min δ r₀ := mul_one _
  have hy_δ : y ∈ Metric.ball y₀ δ := Metric.ball_subset_ball (min_le_left _ _) hy_min
  have hy_r₀ : y ∈ Metric.ball y₀ r₀ := Metric.ball_subset_ball (min_le_right _ _) hy_min
  have hy_diff : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
      Metric.laguerreWeightPower y q - Metric.laguerreWeightPower y a.1 =
        (Metric.laguerreWeightPower y₀ q - Metric.laguerreWeightPower y₀ a.1) +
          2 * ε * ⟪w, a.1.1 - q.1⟫ := by
    intro q
    simp only [y, Metric.laguerreWeightPower_apply]
    rw [show y₀ + ε • w - q.1 = (y₀ - q.1) + ε • w by abel,
      show y₀ + ε • w - a.1.1 = (y₀ - a.1.1) + ε • w by abel,
      norm_add_sq_real, norm_add_sq_real]
    have hin : ⟪y₀ - q.1, ε • w⟫ - ⟪y₀ - a.1.1, ε • w⟫ = ε * ⟪w, a.1.1 - q.1⟫ := by
      rw [real_inner_smul_right, real_inner_smul_right, ← mul_sub, ← inner_sub_left,
        real_inner_comm]
      congr 2; abel
    linarith
  have hy_eq_ab : Metric.laguerreWeightPower y b.1 = Metric.laguerreWeightPower y a.1 := by
    have heq0 : Metric.laguerreWeightPower y₀ b.1 - Metric.laguerreWeightPower y₀ a.1 = 0 :=
      sub_eq_zero.mpr (le_antisymm (hy₀b a.1 a.2) (hy₀a b.1 b.2))
    have hin0 : ⟪w, a.1.1 - b.1.1⟫ = 0 := by
      rw [show a.1.1 - b.1.1 = -u₁ by dsimp [u₁]; abel, inner_neg_right, hw_u₁, neg_zero]
    have hdiff0 := hy_diff b.1
    rw [heq0, hin0, mul_zero, add_zero] at hdiff0
    exact sub_eq_zero.mp hdiff0
  have hy_lt_c : Metric.laguerreWeightPower y a.1 < Metric.laguerreWeightPower y c.1 := by
    have heq0 : Metric.laguerreWeightPower y₀ c.1 - Metric.laguerreWeightPower y₀ a.1 = 0 :=
      sub_eq_zero.mpr (le_antisymm (hy₀c a.1 a.2) (hy₀a c.1 c.2))
    have hin_pos : 0 < ⟪w, a.1.1 - c.1.1⟫ := by
      rw [show a.1.1 - c.1.1 = -u₂ by dsimp [u₂]; abel, inner_neg_right]
      linarith
    have hdiff0 := hy_diff c.1
    rw [heq0, zero_add] at hdiff0
    have hpos : 0 < 2 * ε * ⟪w, a.1.1 - c.1.1⟫ := by positivity
    linarith
  have hy_F_lt : ∀ q ∈ F, q ≠ a.1 → q ≠ b.1 →
      Metric.laguerreWeightPower y a.1 < Metric.laguerreWeightPower y q := by
    intro q hqF hqa hqb
    by_cases hqc : q = c.1
    · exact hqc ▸ hy_lt_c
    · have hq_bad : q ∈ bad := by simp [bad, Finset.mem_erase, hqc, hqb, hqa, hqF]
      have hlt := hε_bad q hq_bad
      have hle_abs : -(2 * ε * |⟪w, a.1.1 - q.1⟫|) ≤ 2 * ε * ⟪w, a.1.1 - q.1⟫ := by
        have := neg_abs_le ⟪w, a.1.1 - q.1⟫
        nlinarith
      linarith [hy_diff q]
  obtain ⟨q₀, hq₀F, hq₀_cell⟩ := hF_cover y hy_r₀
  have hq₀_ab : q₀ = a.1 ∨ q₀ = b.1 := by
    by_contra hnot
    push Not at hnot
    exact (not_le.mpr (hy_F_lt q₀ hq₀F hnot.1 hnot.2)) (hq₀_cell a.1 a.2)
  have hy_cell_a : y ∈ Metric.laguerreCell φ a.1 := by
    rcases hq₀_ab with rfl | rfl
    · exact hq₀_cell
    · intro r hr
      exact hy_eq_ab.symm.le.trans (hq₀_cell r hr)
  have hy_cell_b : y ∈ Metric.laguerreCell φ b.1 := fun r hr ↦
    hy_eq_ab.le.trans (hy_cell_a r hr)
  refine ⟨y, hy_δ, hy_cell_a, hy_cell_b, fun q hqφ hqa hqb ↦ ?_⟩
  by_contra! hle
  have hq_cell : y ∈ Metric.laguerreCell φ q := fun r hr ↦ hle.trans (hy_cell_a r hr)
  have hqF : q ∈ F := hF_mem q hqφ y hy_r₀ hq_cell
  exact (not_le.mpr (hy_F_lt q hqF hqa hqb)) hle

/-- Global `Metric.laguerreTransform` extraction from a connected symmetric adjacency relation on
`φ` along which pairwise `edgeScale` factors are positive, locally constant around every vertex,
and satisfy the affine-power edge relations. -/
lemma extract_laguerreTransform_of_connected {d : ℕ}
    {φ ψ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (f : φ ≃ ψ)
    (Adj : φ → φ → Prop) (hsymm : ∀ a b : φ, Adj a b → Adj b a)
    (hconn : ∀ a b : φ, Relation.ReflTransGen Adj a b)
    (hadj_spec : ∀ a b : φ, Adj a b →
      0 < edgeScale f a b ∧
        (f a).1.1 - (f b).1.1 = edgeScale f a b • (a.1.1 - b.1.1) ∧
        edgeScale f a b * (‖a.1.1‖ ^ 2 - ‖b.1.1‖ ^ 2 + a.1.2 - b.1.2) =
          ‖(f a).1.1‖ ^ 2 - ‖(f b).1.1‖ ^ 2 + (f a).1.2 - (f b).1.2)
    (hconst : ∀ a b c : φ, Adj a b → Adj a c → edgeScale f a b = edgeScale f a c) :
    ∃ lam > 0, ∃ (c : EuclideanSpace ℝ (Fin d)) (z : ℝ),
      ψ = Metric.laguerreTransform lam c z '' φ := by
  by_cases hsub : Subsingleton φ
  · by_cases hne : Nonempty φ
    · obtain ⟨a₀⟩ := hne
      let c : EuclideanSpace ℝ (Fin d) := (f a₀).1.1 - a₀.1.1
      let z : ℝ := (f a₀).1.2 + 2 * ⟪a₀.1.1, c⟫ - a₀.1.2
      refine ⟨1, zero_lt_one, c, z, ?_⟩
      ext q
      constructor
      · intro hq
        refine ⟨a₀.1, a₀.2, ?_⟩
        have hfa : f a₀ = ⟨q, hq⟩ := by
          have := Subsingleton.elim (f.symm ⟨q, hq⟩) a₀
          rw [← this, Equiv.apply_symm_apply]
        have hval : (f a₀).1 = q := congrArg Subtype.val hfa
        rw [← hval]
        refine Prod.ext ?_ ?_
        · simp only [Metric.laguerreTransform_apply, c]; module
        · simp only [Metric.laguerreTransform_apply, z]; ring
      · rintro ⟨p, hp, rfl⟩
        have hpa : (⟨p, hp⟩ : φ) = a₀ := Subsingleton.elim _ _
        have hp_eq : p = a₀.1 := congrArg Subtype.val hpa
        rw [hp_eq]
        have htr : Metric.laguerreTransform 1 c z a₀.1 = (f a₀).1 := by
          refine Prod.ext ?_ ?_
          · simp only [Metric.laguerreTransform_apply, c]; module
          · simp only [Metric.laguerreTransform_apply, z]; ring
        rw [htr]
        exact (f a₀).2
    · have hφ_e : φ = ∅ := Set.not_nonempty_iff_eq_empty.mp (fun ⟨x, hx⟩ ↦ hne ⟨⟨x, hx⟩⟩)
      have hψ_e : ψ = ∅ := by
        by_contra hne_ψ
        obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne_ψ
        exact hne ⟨f.symm ⟨y, hy⟩⟩
      refine ⟨1, zero_lt_one, 0, 0, ?_⟩
      simp [hφ_e, hψ_e]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨a₀, b₀, hab₀⟩ := exists_pair_ne φ
    have hhead : ∃ b₁ : φ, Adj a₀ b₁ ∧ Relation.ReflTransGen Adj b₁ b₀ := by
      cases h : Relation.ReflTransGen.cases_head (hconn a₀ b₀) with
      | inl heq => exact absurd heq hab₀
      | inr hex => exact hex
    obtain ⟨b₁, hb₁_adj, _⟩ := hhead
    let lam : ℝ := edgeScale f a₀ b₁
    have hlam_pos : 0 < lam := (hadj_spec a₀ b₁ hb₁_adj).1
    have hlam_edge : ∀ x y : φ, Adj x y → edgeScale f x y = lam := by
      have hind : ∀ x : φ, Relation.ReflTransGen Adj a₀ x →
          ∀ y : φ, Adj x y → edgeScale f x y = lam := by
        intro x hx
        induction hx with
        | refl =>
          intro y hy
          exact hconst a₀ y b₁ hy hb₁_adj
        | @tail u x _ hux ih =>
          intro y hy
          have hxu : Adj x u := hsymm u x hux
          calc edgeScale f x y = edgeScale f x u := hconst x y u hy hxu
            _ = edgeScale f u x := edgeScale_symm f x u
            _ = lam := ih x hux
      exact fun x y hxy ↦ hind x (hconn a₀ x) y hxy
    let c : EuclideanSpace ℝ (Fin d) := (f a₀).1.1 - lam • a₀.1.1
    let z : ℝ := (f a₀).1.2 -
      (lam * a₀.1.2 - lam * (lam - 1) * ‖a₀.1.1‖ ^ 2 - 2 * lam * ⟪a₀.1.1, c⟫)
    have hfx_eq : ∀ x : φ, (f x).1 = Metric.laguerreTransform lam c z x.1 := by
      have hind : ∀ x : φ, Relation.ReflTransGen Adj a₀ x →
          (f x).1 = Metric.laguerreTransform lam c z x.1 := by
        intro x hx
        induction hx with
        | refl =>
          refine Prod.ext ?_ ?_
          · simp only [Metric.laguerreTransform_apply, c]; module
          · simp only [Metric.laguerreTransform_apply, z]; ring
        | @tail u x _ hux ih =>
          have hspec := hadj_spec u x hux
          have hlam_ux : edgeScale f u x = lam := hlam_edge u x hux
          rw [hlam_ux] at hspec
          have hfu1 : (f u).1.1 = lam • u.1.1 + c := congrArg Prod.fst ih
          have hfu2 : (f u).1.2 =
              lam * u.1.2 - lam * (lam - 1) * ‖u.1.1‖ ^ 2 - 2 * lam * ⟪u.1.1, c⟫ + z :=
            congrArg Prod.snd ih
          have hfx1 : (f x).1.1 = lam • x.1.1 + c := by
            calc (f x).1.1 = (f u).1.1 - ((f u).1.1 - (f x).1.1) := by abel
              _ = (lam • u.1.1 + c) - lam • (u.1.1 - x.1.1) := by rw [hspec.2.1, hfu1]
              _ = lam • x.1.1 + c := by module
          have hfx2 : (f x).1.2 =
              lam * x.1.2 - lam * (lam - 1) * ‖x.1.1‖ ^ 2 - 2 * lam * ⟪x.1.1, c⟫ + z := by
            have hn_u : ‖(f u).1.1‖ ^ 2 =
                lam ^ 2 * ‖u.1.1‖ ^ 2 + 2 * lam * ⟪u.1.1, c⟫ + ‖c‖ ^ 2 := by
              rw [hfu1, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hlam_pos.le,
                real_inner_smul_left]
              ring
            have hn_x : ‖(f x).1.1‖ ^ 2 =
                lam ^ 2 * ‖x.1.1‖ ^ 2 + 2 * lam * ⟪x.1.1, c⟫ + ‖c‖ ^ 2 := by
              rw [hfx1, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hlam_pos.le,
                real_inner_smul_left]
              ring
            have hwt := hspec.2.2
            rw [hn_u, hn_x, hfu2] at hwt
            linarith
          exact Prod.ext hfx1 hfx2
      exact fun x ↦ hind x (hconn a₀ x)
    refine ⟨lam, hlam_pos, c, z, ?_⟩
    ext q
    constructor
    · intro hq
      let x : φ := f.symm ⟨q, hq⟩
      refine ⟨x.1, x.2, ?_⟩
      have hfx : (f x).1 = q := congrArg Subtype.val (f.apply_symm_apply ⟨q, hq⟩)
      rw [← hfx, hfx_eq x]
    · rintro ⟨p, hp, rfl⟩
      rw [← hfx_eq ⟨p, hp⟩]
      exact (f ⟨p, hp⟩).2

/-- The equal-power affine hyperplane of two distinct spatial sites `{p₁, p₂}` has direction
dimension `d - 1` whenever it is nonempty. -/
lemma finrank_multiSiteSubspace_pair {d : ℕ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin d) × ℝ} (hp : p₁.1 ≠ p₂.1)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ multiSiteSubspace ({p₁, p₂} : Finset _)) :
    Module.finrank ℝ (multiSiteSubspace ({p₁, p₂} : Finset _)).direction = d - 1 := by
  let H := multiSiteSubspace ({p₁, p₂} : Finset _)
  let L := Submodule.span ℝ ({p₂.1 - p₁.1} : Set (EuclideanSpace ℝ (Fin d)))
  have hdir_eq : H.direction = Lᗮ := by
    ext v
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hv u hu
      have hy_v : v +ᵥ y₀ ∈ H := AffineSubspace.vadd_mem_of_mem_direction hv hy₀
      have h1 := (mem_multiSiteSubspace_iff.mp hy₀) p₁ (by simp) p₂ (by simp)
      have h2 := (mem_multiSiteSubspace_iff.mp hy_v) p₁ (by simp) p₂ (by simp)
      have hv_orth : ⟪p₂.1 - p₁.1, v⟫ = 0 := by
        simp only [Metric.laguerreWeightPower_apply] at h1 h2
        rw [vadd_eq_add, show v + y₀ - p₁.1 = (y₀ - p₁.1) + v by abel,
          show v + y₀ - p₂.1 = (y₀ - p₂.1) + v by abel,
          norm_add_sq_real, norm_add_sq_real] at h2
        have hlin : ⟪y₀ - p₁.1, v⟫ - ⟪y₀ - p₂.1, v⟫ = ⟪p₂.1 - p₁.1, v⟫ := by
          rw [← inner_sub_left]; congr 1; abel
        linarith
      refine Submodule.span_induction (fun w hw ↦ by
        rw [Set.mem_singleton_iff.mp hw]; exact hv_orth) (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
    · intro hv
      have hv_orth : ⟪p₂.1 - p₁.1, v⟫ = 0 :=
        hv _ (Submodule.subset_span (Set.mem_singleton _))
      have hy_v : v +ᵥ y₀ ∈ H := by
        rw [mem_multiSiteSubspace_iff]
        intro q₁ hq₁ q₂ hq₂
        have h12 : Metric.laguerreWeightPower (v +ᵥ y₀) p₁ =
            Metric.laguerreWeightPower (v +ᵥ y₀) p₂ := by
          have h1 := (mem_multiSiteSubspace_iff.mp hy₀) p₁ (by simp) p₂ (by simp)
          simp only [Metric.laguerreWeightPower_apply] at h1 ⊢
          rw [vadd_eq_add, show v + y₀ - p₁.1 = (y₀ - p₁.1) + v by abel,
            show v + y₀ - p₂.1 = (y₀ - p₂.1) + v by abel,
            norm_add_sq_real, norm_add_sq_real]
          have hlin : ⟪y₀ - p₁.1, v⟫ - ⟪y₀ - p₂.1, v⟫ = ⟪p₂.1 - p₁.1, v⟫ := by
            rw [← inner_sub_left]; congr 1; abel
          linarith
        rcases Finset.mem_insert.mp hq₁ with rfl | hq₁' <;>
          rcases Finset.mem_insert.mp hq₂ with rfl | hq₂'
        · rfl
        · rw [Finset.mem_singleton] at hq₂'; subst hq₂'; exact h12
        · rw [Finset.mem_singleton] at hq₁'; subst hq₁'; exact h12.symm
        · rw [Finset.mem_singleton] at hq₁' hq₂'; subst hq₁' hq₂'; rfl
      simpa [H] using AffineSubspace.vsub_mem_direction hy_v hy₀
  have horth := Submodule.finrank_add_finrank_orthogonal L
  rw [finrank_euclideanSpace_fin] at horth
  have hfinL : Module.finrank ℝ ↥L = 1 :=
    finrank_span_singleton (sub_ne_zero.mpr hp.symm)
  change Module.finrank ℝ ↥H.direction = d - 1
  rw [hdir_eq]
  omega

/-- Inserting one point into an affine subspace increases its direction dimension by at most
`1`. -/
lemma finrank_affineSpan_insert_le {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d)) (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    Module.finrank ℝ (affineSpan ℝ (insert u (S : Set _))).direction ≤
      Module.finrank ℝ S.direction + 1 := by
  by_cases hS : (S : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hS
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ ({u - z₀} : Set (EuclideanSpace ℝ (Fin d)))
    have hdir : (affineSpan ℝ (insert u (S : Set _))).direction ≤ S.direction ⊔ K := by
      rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert u _)]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      rcases Set.mem_insert_iff.mp hx with hxu | hxS
      · rw [hxu]; simp
      · have hx_dir : x - z₀ ∈ S.direction := AffineSubspace.vsub_mem_direction hxS hz₀
        have hsub : x -ᵥ u = (x - z₀) - (u - z₀) := by rw [vsub_eq_sub]; abel
        dsimp only
        rw [hsub]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hx_dir)
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq S.direction K
    have hfin_span : Module.finrank ℝ ↥K ≤ 1 := by
      simpa [K] using finrank_span_le_card ({u - z₀} : Set (EuclideanSpace ℝ (Fin d)))
    have hmono := Submodule.finrank_mono hdir
    omega
  · have hSe : (S : Set (EuclideanSpace ℝ (Fin d))) = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    rw [hSe, insert_empty_eq, direction_affineSpan, vectorSpan_singleton, finrank_bot]
    exact Nat.zero_le _

/-- Inserting two points into an affine subspace increases its direction dimension by at most
`2`. -/
lemma finrank_affineSpan_insert_two_le {d : ℕ}
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    Module.finrank ℝ (affineSpan ℝ (insert u₁ (insert u₂ (S : Set _)))).direction ≤
      Module.finrank ℝ S.direction + 2 := by
  by_cases hS : (S : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hS
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ ({u₁ - z₀, u₂ - z₀} : Set (EuclideanSpace ℝ (Fin d)))
    have hdir :
        (affineSpan ℝ (insert u₁ (insert u₂ (S : Set _)))).direction ≤ S.direction ⊔ K := by
      rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert u₁ _)]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      rcases Set.mem_insert_iff.mp hx with hxu₁ | hx'
      · rw [hxu₁]; simp
      · rcases Set.mem_insert_iff.mp hx' with hxu₂ | hxS
        · rw [hxu₂]
          have hsub : u₂ -ᵥ u₁ = (u₂ - z₀) - (u₁ - z₀) := by rw [vsub_eq_sub]; abel
          dsimp only
          rw [hsub]
          exact Submodule.sub_mem _
            (Submodule.mem_sup_right
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
            (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _)))
        · have hx_dir : x - z₀ ∈ S.direction := AffineSubspace.vsub_mem_direction hxS hz₀
          have hsub : x -ᵥ u₁ = (x - z₀) - (u₁ - z₀) := by rw [vsub_eq_sub]; abel
          dsimp only
          rw [hsub]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left hx_dir)
            (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _)))
    have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq S.direction K
    have hfin_span : Module.finrank ℝ ↥K ≤ 2 := by
      calc Module.finrank ℝ ↥K
          ≤ ({u₁ - z₀, u₂ - z₀} : Set (EuclideanSpace ℝ (Fin d))).toFinset.card :=
            finrank_span_le_card _
        _ ≤ 2 := by
            rw [Set.toFinset_insert, Set.toFinset_singleton]
            exact (Finset.card_insert_le _ _).trans (by simp)
    have hmono := Submodule.finrank_mono hdir
    omega
  · have hSe : (S : Set (EuclideanSpace ℝ (Fin d))) = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    rw [hSe, insert_empty_eq, direction_affineSpan, vectorSpan_pair]
    have hle : Module.finrank ℝ ↥(Submodule.span ℝ {u₁ -ᵥ u₂}) ≤ 1 := by
      simpa using finrank_span_le_card ({u₁ -ᵥ u₂} : Set (EuclideanSpace ℝ (Fin d)))
    omega

/-- A hyperplane `H` (`dim = d - 1`) cannot be contained in an affine subspace `W` of dimension
`≤ d - 1` containing a point `u₀ ∉ H`. -/
lemma affineSubspace_not_subset_of_finrank_le {d : ℕ}
    {H W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    {y₀ u₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ H) (hu₀W : u₀ ∈ W) (hu₀H : u₀ ∉ H)
    (hH : Module.finrank ℝ H.direction = d - 1)
    (hW : Module.finrank ℝ W.direction ≤ d - 1) :
    ¬ ((H : Set (EuclideanSpace ℝ (Fin d))) ⊆ (W : Set _)) := by
  intro hsub
  have hle : H ≤ W := hsub
  have hdir_le : H.direction ≤ W.direction := AffineSubspace.direction_le hle
  have hdir_eq : H.direction = W.direction :=
    Submodule.eq_of_le_of_finrank_le hdir_le (by omega)
  have hHW : H = W :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir_eq ⟨y₀, hy₀⟩ hle
  exact hu₀H (hHW ▸ hu₀W)

/-- Continuity of the pointwise `Finset.sup'` of a nonempty finite family of continuous real
functions. -/
lemma continuous_finset_sup'_real {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ s.sup' hs (fun i ↦ g i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hg i (Finset.mem_singleton_self i)
  | cons i s hi hne ih =>
    have h_eq : (fun a ↦ (Finset.cons i s hi).sup' ⟨i, Finset.mem_cons_self i s⟩
        (fun j ↦ g j a)) = fun a ↦ max (g i a) (s.sup' hne (fun j ↦ g j a)) := by
      ext a; exact Finset.sup'_cons hne (fun j ↦ g j a)
    rw [h_eq]
    exact (hg i (Finset.mem_cons_self i s)).max
      (ih (fun j hj ↦ hg j (Finset.mem_cons_of_mem hj)))

end SharedRigidityHelpers

end Papers.arxiv_2606_02065
end
