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

public import Papers.arxiv_2606_02065.OverparameterizationGeometry

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! # Facet Hyperplane Rigidity and 2-Site Graph Connectedness

Step 3 (pairwise facet hyperplane identification and `edgeScale`) and Step 4 (connectedness of the
2-site adjacency graph `TwoSiteAdj` via generic segment avoidance of 3-site subspaces).

## Main declarations
- `TwoSiteAdj`, `twoSiteAdj_def`, `twoSiteAdj_symm`, `edgeScale`, `edgeScale_def`, `edgeScale_symm`
- `edgeScale_spec_of_ball_eq`, `ball_subset_laguerreHalfSpace_equiv_of_twoSiteAdj`,
  `edgeScale_spec_of_twoSiteAdj`
- `exists_mem_ball_avoid`, `exists_mem_ball_inter_affineSubspace_avoid`, `multiSiteSubspace`,
  `mem_multiSiteSubspace_iff`, `finrank_vectorSpan_fst_ge_of_generalPosition`,
  `finrank_multiSiteSubspace_le`, `reflTransGen_twoSiteAdj_of_isRegular_isGeneralPosition`

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`), Section 3 (`main.tex:296–326`). -/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace Topology
open Filter Set

namespace Papers.arxiv_2606_02065

section StepThreeLocalFacets

/-- Two distinct sites `a ≠ b` in `φ` are 2-site adjacent (`TwoSiteAdj φ a b`) when there exists
a point `y` lying strictly inside the relative interior of their common facet (so `y` belongs to
`laguerreCell φ a` and `laguerreCell φ b` and has strictly smaller power than every other site
`q ∈ φ \ {a, b}`). -/
def TwoSiteAdj {d : ℕ} (φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)) (a b : φ) : Prop :=
  a ≠ b ∧ ∃ y : EuclideanSpace ℝ (Fin d),
    y ∈ Metric.laguerreCell φ a.1 ∧ y ∈ Metric.laguerreCell φ b.1 ∧
      ∀ q ∈ φ, q ≠ a.1 → q ≠ b.1 →
        Metric.laguerreWeightPower y a.1 < Metric.laguerreWeightPower y q

/-- Definitional equality for `TwoSiteAdj`. -/
lemma twoSiteAdj_def {d : ℕ} (φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)) (a b : φ) :
    TwoSiteAdj φ a b = (a ≠ b ∧ ∃ y : EuclideanSpace ℝ (Fin d),
      y ∈ Metric.laguerreCell φ a.1 ∧ y ∈ Metric.laguerreCell φ b.1 ∧
        ∀ q ∈ φ, q ≠ a.1 → q ≠ b.1 →
          Metric.laguerreWeightPower y a.1 < Metric.laguerreWeightPower y q) := by rfl

/-- Symmetry of `TwoSiteAdj`. -/
lemma twoSiteAdj_symm {d : ℕ} {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} {a b : φ}
    (h : TwoSiteAdj φ a b) : TwoSiteAdj φ b a := by
  refine ⟨h.1.symm, ?_⟩
  obtain ⟨y, hya, hyb, hyq⟩ := h.2
  refine ⟨y, hyb, hya, fun q hqφ hqb hqa ↦ ?_⟩
  have heq : Metric.laguerreWeightPower y b.1 = Metric.laguerreWeightPower y a.1 :=
    le_antisymm (hyb a.1 a.2) (hya b.1 b.2)
  exact heq ▸ hyq q hqφ hqa hqb

/-- Explicit pairwise spatial dilation factor `λ_{ab}` induced by a cell-matching bijection
`f : φ ≃ ψ`. -/
def edgeScale {d : ℕ} {φ ψ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (f : φ ≃ ψ)
    (a b : φ) : ℝ :=
  ⟪(f a).1.1 - (f b).1.1, a.1.1 - b.1.1⟫ / ‖a.1.1 - b.1.1‖ ^ 2

/-- Definitional equality for `edgeScale`. -/
lemma edgeScale_def {d : ℕ} {φ ψ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (f : φ ≃ ψ)
    (a b : φ) :
    edgeScale f a b =
      ⟪(f a).1.1 - (f b).1.1, a.1.1 - b.1.1⟫ / ‖a.1.1 - b.1.1‖ ^ 2 := by rfl

/-- Symmetry of `edgeScale`. -/
lemma edgeScale_symm {d : ℕ} {φ ψ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (f : φ ≃ ψ)
    (a b : φ) : edgeScale f a b = edgeScale f b a := by
  simp only [edgeScale_def]
  rw [show (f b).1.1 - (f a).1.1 = -((f a).1.1 - (f b).1.1) by abel,
    show b.1.1 - a.1.1 = -(a.1.1 - b.1.1) by abel,
    inner_neg_left, inner_neg_right, neg_neg, norm_neg]

private lemma laguerreHalfSpace_iff_inner_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p q : E × ℝ} {y₀ : E}
    (heq : Metric.laguerreWeightPower y₀ p = Metric.laguerreWeightPower y₀ q) (y : E) :
    y ∈ Metric.laguerreHalfSpace p q ↔ ⟪y - y₀, q.1 - p.1⟫ ≤ 0 := by
  rw [← Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace]
  have hdiff : Metric.laguerreWeightPower y p - Metric.laguerreWeightPower y q =
      2 * ⟪y - y₀, q.1 - p.1⟫ := by
    simp only [Metric.laguerreWeightPower_apply] at heq ⊢
    rw [show y - p.1 = (y - y₀) + (y₀ - p.1) by abel,
      show y - q.1 = (y - y₀) + (y₀ - q.1) by abel,
      norm_add_sq_real, norm_add_sq_real]
    have hlin : ⟪y - y₀, y₀ - p.1⟫ - ⟪y - y₀, y₀ - q.1⟫ = ⟪y - y₀, q.1 - p.1⟫ := by
      rw [← inner_sub_right]
      congr 1; abel
    linarith
  constructor <;> intro h <;> linarith

/-- Local hyperplane-separation rigidity on any open ball `ball y₀ δ` (`δ > 0`): if on `ball y₀ δ`
the cells `C(a, φ)` and `C(b, φ)` coincide with the complementary half-spaces between `a` and `b`
and match `C(f a, ψ)` and `C(f b, ψ)`, then `0 < edgeScale f a b`, `(f a).1.1 - (f b).1.1` is
`edgeScale f a b • (a.1.1 - b.1.1)`, and the corresponding power-offset equation holds. -/
theorem edgeScale_spec_of_ball_eq {d : ℕ}
    {φ ψ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (f : φ ≃ ψ)
    (hψ_inj : Set.InjOn Prod.fst ψ)
    {a b : φ} (hab : a ≠ b) (hab_fst : a.1.1 ≠ b.1.1)
    {y₀ : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 < δ)
    (hy₀a : y₀ ∈ Metric.laguerreCell φ a.1) (hy₀b : y₀ ∈ Metric.laguerreCell φ b.1)
    (hba : ∀ y ∈ Metric.ball y₀ δ,
      (y ∈ Metric.laguerreCell φ a.1 ↔ y ∈ Metric.laguerreHalfSpace a.1 b.1))
    (hbb : ∀ y ∈ Metric.ball y₀ δ,
      (y ∈ Metric.laguerreCell φ b.1 ↔ y ∈ Metric.laguerreHalfSpace b.1 a.1))
    (hfa : ∀ y ∈ Metric.ball y₀ δ,
      (y ∈ Metric.laguerreCell φ a.1 ↔ y ∈ Metric.laguerreCell ψ (f a).1))
    (hfb : ∀ y ∈ Metric.ball y₀ δ,
      (y ∈ Metric.laguerreCell φ b.1 ↔ y ∈ Metric.laguerreCell ψ (f b).1)) :
    0 < edgeScale f a b ∧
      (f a).1.1 - (f b).1.1 = edgeScale f a b • (a.1.1 - b.1.1) ∧
      edgeScale f a b * (‖a.1.1‖ ^ 2 - ‖b.1.1‖ ^ 2 + a.1.2 - b.1.2) =
        ‖(f a).1.1‖ ^ 2 - ‖(f b).1.1‖ ^ 2 + (f a).1.2 - (f b).1.2 := by
  have hy₀_ball : y₀ ∈ Metric.ball y₀ δ := Metric.mem_ball_self hδ
  have hy₀_fa : y₀ ∈ Metric.laguerreCell ψ (f a).1 := (hfa y₀ hy₀_ball).mp hy₀a
  have hy₀_fb : y₀ ∈ Metric.laguerreCell ψ (f b).1 := (hfb y₀ hy₀_ball).mp hy₀b
  have heq_ab : Metric.laguerreWeightPower y₀ a.1 = Metric.laguerreWeightPower y₀ b.1 :=
    le_antisymm (hy₀a b.1 b.2) (hy₀b a.1 a.2)
  have heq_fab : Metric.laguerreWeightPower y₀ (f a).1 =
      Metric.laguerreWeightPower y₀ (f b).1 :=
    le_antisymm (hy₀_fa (f b).1 (f b).2) (hy₀_fb (f a).1 (f a).2)
  let v₁ : EuclideanSpace ℝ (Fin d) := b.1.1 - a.1.1
  let v₂ : EuclideanSpace ℝ (Fin d) := (f b).1.1 - (f a).1.1
  have hv₁_ne : v₁ ≠ 0 := sub_ne_zero.mpr hab_fst.symm
  have hv₂_ne : v₂ ≠ 0 := sub_ne_zero.mpr fun h ↦
    hab (f.injective (Subtype.ext (hψ_inj (f b).2 (f a).2 h).symm))
  have hhalf₁ : ∀ y : EuclideanSpace ℝ (Fin d),
      y ∈ Metric.laguerreHalfSpace a.1 b.1 ↔ ⟪y - y₀, v₁⟫ ≤ 0 :=
    laguerreHalfSpace_iff_inner_sub_le heq_ab
  have hhalf₁_rev : ∀ y : EuclideanSpace ℝ (Fin d),
      y ∈ Metric.laguerreHalfSpace b.1 a.1 ↔ 0 ≤ ⟪y - y₀, v₁⟫ := by
    intro y
    rw [laguerreHalfSpace_iff_inner_sub_le heq_ab.symm,
      show a.1.1 - b.1.1 = -v₁ by dsimp [v₁]; abel, inner_neg_right, neg_nonpos]
  have hhalf₂ : ∀ y : EuclideanSpace ℝ (Fin d),
      y ∈ Metric.laguerreHalfSpace (f a).1 (f b).1 ↔ ⟪y - y₀, v₂⟫ ≤ 0 :=
    laguerreHalfSpace_iff_inner_sub_le heq_fab
  have hhalf₂_rev : ∀ y : EuclideanSpace ℝ (Fin d),
      y ∈ Metric.laguerreHalfSpace (f b).1 (f a).1 ↔ 0 ≤ ⟪y - y₀, v₂⟫ := by
    intro y
    rw [laguerreHalfSpace_iff_inner_sub_le heq_fab.symm,
      show (f a).1.1 - (f b).1.1 = -v₂ by dsimp [v₂]; abel, inner_neg_right, neg_nonpos]
  have h_imp_le : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ < δ → ⟪u, v₁⟫ ≤ 0 → ⟪u, v₂⟫ ≤ 0 := by
    intro u hu_norm hu1
    have hy_ball : y₀ + u ∈ Metric.ball y₀ δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu_norm
    have hy_hs1 : y₀ + u ∈ Metric.laguerreHalfSpace a.1 b.1 :=
      (hhalf₁ (y₀ + u)).mpr (by simpa using hu1)
    have hy_ca : y₀ + u ∈ Metric.laguerreCell φ a.1 := (hba _ hy_ball).mpr hy_hs1
    have hy_cfa : y₀ + u ∈ Metric.laguerreCell ψ (f a).1 := (hfa _ hy_ball).mp hy_ca
    have hy_hs2 : y₀ + u ∈ Metric.laguerreHalfSpace (f a).1 (f b).1 :=
      Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp
        (hy_cfa (f b).1 (f b).2)
    simpa using (hhalf₂ (y₀ + u)).mp hy_hs2
  have h_imp_ge : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ < δ → 0 ≤ ⟪u, v₁⟫ → 0 ≤ ⟪u, v₂⟫ := by
    intro u hu_norm hu1
    have hy_ball : y₀ + u ∈ Metric.ball y₀ δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu_norm
    have hy_hs1 : y₀ + u ∈ Metric.laguerreHalfSpace b.1 a.1 :=
      (hhalf₁_rev (y₀ + u)).mpr (by simpa using hu1)
    have hy_cb : y₀ + u ∈ Metric.laguerreCell φ b.1 := (hbb _ hy_ball).mpr hy_hs1
    have hy_cfb : y₀ + u ∈ Metric.laguerreCell ψ (f b).1 := (hfb _ hy_ball).mp hy_cb
    have hy_hs2 : y₀ + u ∈ Metric.laguerreHalfSpace (f b).1 (f a).1 :=
      Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp
        (hy_cfb (f a).1 (f a).2)
    simpa using (hhalf₂_rev (y₀ + u)).mp hy_hs2
  let lam : ℝ := ⟪v₂, v₁⟫ / ‖v₁‖ ^ 2
  have hlam_eq : lam = edgeScale f a b := by
    dsimp only [lam, v₂, v₁, edgeScale]
    rw [show (f b).1.1 - (f a).1.1 = -((f a).1.1 - (f b).1.1) by abel,
      show b.1.1 - a.1.1 = -(a.1.1 - b.1.1) by abel,
      inner_neg_left, inner_neg_right, neg_neg, norm_neg]
  let w : EuclideanSpace ℝ (Fin d) := v₂ - lam • v₁
  have hw_orth : ⟪w, v₁⟫ = 0 := by
    dsimp [w, lam]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hv₁_sq : ‖v₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₁_ne)
    field_simp [hv₁_sq]; ring
  have hw_zero : w = 0 := by
    by_contra hw_ne
    let t : ℝ := δ / (2 * ‖w‖)
    have ht_pos : 0 < t := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hw_ne))
    have hnorm_tw : ‖t • w‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have heq : δ / (2 * ‖w‖) * ‖w‖ = δ / 2 := by
        field_simp [(norm_pos_iff.mpr hw_ne).ne']
      rw [heq]
      exact half_lt_self hδ
    have hin1 : ⟪t • w, v₁⟫ = 0 := by rw [real_inner_smul_left, hw_orth, mul_zero]
    have hle0 := h_imp_le (t • w) hnorm_tw hin1.le
    have hge0 := h_imp_ge (t • w) hnorm_tw hin1.ge
    have hin2 : ⟪t • w, v₂⟫ = 0 := le_antisymm hle0 hge0
    have hww : ⟪t • w, w⟫ = 0 := by
      dsimp [w]
      rw [inner_sub_right, real_inner_smul_right, hin1, hin2, mul_zero, sub_zero]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hww
    rcases mul_eq_zero.mp hww with ht0 | hwn0
    · exact ht_pos.ne' ht0
    · exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)) hwn0
  have hv₂_eq : v₂ = lam • v₁ := sub_eq_zero.mp hw_zero
  have hlam_pos : 0 < lam := by
    let u : EuclideanSpace ℝ (Fin d) := -(δ / (2 * ‖v₁‖)) • v₁
    have hnorm_v₁ : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁_ne
    have hnorm_u : ‖u‖ < δ := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      have heq : δ / (2 * ‖v₁‖) * ‖v₁‖ = δ / 2 := by field_simp [hnorm_v₁.ne']
      rw [heq]
      exact half_lt_self hδ
    have hu1 : ⟪u, v₁⟫ ≤ 0 := by
      dsimp [u]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖v₁‖, div_pos hδ (mul_pos two_pos hnorm_v₁)]
    have hu2 := h_imp_le u hnorm_u hu1
    rw [hv₂_eq, real_inner_smul_right] at hu2
    have hu1_neg : ⟪u, v₁⟫ < 0 := by
      dsimp [u]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      have : δ / (2 * ‖v₁‖) * ‖v₁‖ ^ 2 = δ / 2 * ‖v₁‖ := by field_simp [hnorm_v₁.ne']
      linarith [mul_pos (half_pos hδ) hnorm_v₁]
    have hlam_nn : 0 ≤ lam := by
      by_contra! hlt
      have : 0 < lam * ⟪u, v₁⟫ := mul_pos_of_neg_of_neg hlt hu1_neg
      linarith
    refine lt_of_le_of_ne hlam_nn fun h0 ↦ hv₂_ne ?_
    rw [hv₂_eq, ← h0, zero_smul]
  have hvec_eq : (f a).1.1 - (f b).1.1 = edgeScale f a b • (a.1.1 - b.1.1) := by
    rw [← hlam_eq]
    have hneg := congrArg Neg.neg hv₂_eq
    dsimp only [v₂, v₁] at hneg
    simpa only [neg_sub, ← smul_neg] using hneg
  have hwt_eq : edgeScale f a b * (‖a.1.1‖ ^ 2 - ‖b.1.1‖ ^ 2 + a.1.2 - b.1.2) =
      ‖(f a).1.1‖ ^ 2 - ‖(f b).1.1‖ ^ 2 + (f a).1.2 - (f b).1.2 := by
    have h1 : 2 * ⟪y₀, a.1.1 - b.1.1⟫ = ‖a.1.1‖ ^ 2 - ‖b.1.1‖ ^ 2 + a.1.2 - b.1.2 := by
      simp only [Metric.laguerreWeightPower_apply, norm_sub_sq_real] at heq_ab
      rw [inner_sub_right]
      linarith
    have h2 : 2 * ⟪y₀, (f a).1.1 - (f b).1.1⟫ =
        ‖(f a).1.1‖ ^ 2 - ‖(f b).1.1‖ ^ 2 + (f a).1.2 - (f b).1.2 := by
      simp only [Metric.laguerreWeightPower_apply, norm_sub_sq_real] at heq_fab
      rw [inner_sub_right]
      linarith
    rw [← h2, ← h1, hvec_eq, real_inner_smul_right]
    ring
  exact ⟨hlam_eq ▸ hlam_pos, hvec_eq, hwt_eq⟩

private lemma ball_subset_laguerreHalfSpace_left {d : ℕ}
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ_reg : IsRegularSiteSet φ)
    (a b : φ) {y₀ : EuclideanSpace ℝ (Fin d)}
    (hy₀_strict : ∀ q ∈ φ, q ≠ a.1 → q ≠ b.1 →
      Metric.laguerreWeightPower y₀ a.1 < Metric.laguerreWeightPower y₀ q) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Metric.ball y₀ δ,
        (y ∈ Metric.laguerreCell φ a.1 ↔ y ∈ Metric.laguerreHalfSpace a.1 b.1) := by
  classical
  let R : ℝ := ‖y₀‖ + 1
  have hF := finite_cells_meeting_closedBall_of_isRegularSiteSet hφ_reg R
  let F : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := hF.toFinset
  let G : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := (F.erase a.1).erase b.1
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.ball y₀ 1 ∩ ⋂ q ∈ G,
      {y | Metric.laguerreWeightPower y a.1 < Metric.laguerreWeightPower y q}
  have hU_open : IsOpen U := by
    refine Metric.isOpen_ball.inter ?_
    refine G.finite_toSet.isOpen_biInter fun q _ ↦ ?_
    exact isOpen_lt
      (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
      (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
  have hy₀U : y₀ ∈ U := by
    refine ⟨Metric.mem_ball_self zero_lt_one, ?_⟩
    simp only [mem_iInter, mem_ofPred_eq, G, Finset.mem_erase]
    intro q ⟨hqb, hqa, hqF⟩
    exact hy₀_strict q (hF.mem_toFinset.mp hqF).1 hqa hqb
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀U
  refine ⟨δ, hδ_pos, fun y hy_ball ↦ ?_⟩
  have hyU := hδ_sub hy_ball
  have hy_R : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖y - y₀‖ < 1 := Metric.mem_ball.mp hyU.1
    have h2 : ‖y‖ ≤ ‖y - y₀‖ + ‖y₀‖ := by simpa using norm_add_le (y - y₀) y₀
    linarith
  refine ⟨fun h ↦
      Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp (h b.1 b.2),
    fun h ↦ ?_⟩
  have hle_ab :=
    Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mpr h
  obtain ⟨q₀, hq₀φ, hq₀_cell⟩ := exists_mem_laguerreCell_of_isRegularSiteSet hφ_reg y
  have hq₀F : q₀ ∈ F := hF.mem_toFinset.mpr ⟨hq₀φ, y, hy_R, hq₀_cell⟩
  by_cases hqa : q₀ = a.1
  · exact hqa ▸ hq₀_cell
  · by_cases hqb : q₀ = b.1
    · intro r hr
      exact hle_ab.trans (hqb ▸ hq₀_cell r hr)
    · have hlt := mem_iInter₂.mp hyU.2 q₀
        (by simp [G, Finset.mem_erase, hqb, hqa, hq₀F])
      exact absurd (hq₀_cell a.1 a.2) (not_le.mpr hlt)

/-- Around a 2-site witness `y₀` for `TwoSiteAdj φ a b`, there is an open ball `ball y₀ δ`
on which `laguerreCell φ a` and `laguerreCell φ b` coincide with the mutual half-spaces. -/
lemma ball_subset_laguerreHalfSpace_equiv_of_twoSiteAdj {d : ℕ}
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ_reg : IsRegularSiteSet φ)
    {a b : φ} (hab : TwoSiteAdj φ a b) :
    ∃ (y₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ), 0 < δ ∧
      y₀ ∈ Metric.laguerreCell φ a.1 ∧ y₀ ∈ Metric.laguerreCell φ b.1 ∧
      (∀ y ∈ Metric.ball y₀ δ,
        (y ∈ Metric.laguerreCell φ a.1 ↔ y ∈ Metric.laguerreHalfSpace a.1 b.1)) ∧
      (∀ y ∈ Metric.ball y₀ δ,
        (y ∈ Metric.laguerreCell φ b.1 ↔ y ∈ Metric.laguerreHalfSpace b.1 a.1)) := by
  obtain ⟨y₀, hy₀a, hy₀b, hy₀_strict⟩ := hab.2
  have heq_ba : Metric.laguerreWeightPower y₀ b.1 = Metric.laguerreWeightPower y₀ a.1 :=
    le_antisymm (hy₀b a.1 a.2) (hy₀a b.1 b.2)
  have hy₀_strict_ba : ∀ q ∈ φ, q ≠ b.1 → q ≠ a.1 →
      Metric.laguerreWeightPower y₀ b.1 < Metric.laguerreWeightPower y₀ q := by
    intro q hqφ hqb hqa
    exact heq_ba ▸ hy₀_strict q hqφ hqa hqb
  obtain ⟨δ₁, hδ₁, hba⟩ := ball_subset_laguerreHalfSpace_left hφ_reg a b hy₀_strict
  obtain ⟨δ₂, hδ₂, hbb⟩ := ball_subset_laguerreHalfSpace_left hφ_reg b a hy₀_strict_ba
  refine ⟨y₀, min δ₁ δ₂, lt_min hδ₁ hδ₂, hy₀a, hy₀b,
    fun y hy ↦ hba y (Metric.ball_subset_ball (min_le_left _ _) hy),
    fun y hy ↦ hbb y (Metric.ball_subset_ball (min_le_right _ _) hy)⟩

/-- Step 3 facet identification for `TwoSiteAdj`: whenever `TwoSiteAdj φ a b` and `f : φ ≃ ψ`
matches cells, `0 < edgeScale f a b`, `(f a).1.1 - (f b).1.1 = edgeScale f a b • (a.1.1 - b.1.1)`,
and the offset weight identity holds. -/
theorem edgeScale_spec_of_twoSiteAdj {d : ℕ}
    {φ ψ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ_reg : IsRegularSiteSet φ)
    (hφ_ne : ∀ p ∈ φ, (Metric.laguerreCell φ p).Nonempty)
    (hψ_ne : ∀ q ∈ ψ, (Metric.laguerreCell ψ q).Nonempty)
    (f : φ ≃ ψ) (hf : ∀ p : φ, Metric.laguerreCell φ p.1 = Metric.laguerreCell ψ (f p).1)
    {a b : φ} (hab : TwoSiteAdj φ a b) :
    0 < edgeScale f a b ∧
      (f a).1.1 - (f b).1.1 = edgeScale f a b • (a.1.1 - b.1.1) ∧
      edgeScale f a b * (‖a.1.1‖ ^ 2 - ‖b.1.1‖ ^ 2 + a.1.2 - b.1.2) =
        ‖(f a).1.1‖ ^ 2 - ‖(f b).1.1‖ ^ 2 + (f a).1.2 - (f b).1.2 := by
  obtain ⟨y₀, δ, hδ, hy₀a, hy₀b, hba, hbb⟩ :=
    ball_subset_laguerreHalfSpace_equiv_of_twoSiteAdj hφ_reg hab
  have hab_fst : a.1.1 ≠ b.1.1 := fun h ↦
    hab.1 (Subtype.ext (injOn_fst_of_nonempty_laguerreCell hφ_ne a.2 b.2 h))
  refine edgeScale_spec_of_ball_eq f (injOn_fst_of_nonempty_laguerreCell hψ_ne)
    hab.1 hab_fst hδ hy₀a hy₀b hba hbb ?_ ?_
  · intro y _
    rw [hf a]
  · intro y _
    rw [hf b]

end StepThreeLocalFacets

section StepFourConnectedness

/-- Any nonempty open ball in `EuclideanSpace ℝ (Fin d)` contains a point outside any finite
union of proper (`≠ ⊤`) affine subspaces. -/
theorem exists_mem_ball_avoid {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (𝒜 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))))
    (h𝒜 : ∀ V ∈ 𝒜, V ≠ ⊤) :
    ∃ y ∈ Metric.ball x r, ∀ V ∈ 𝒜, y ∉ V := by
  have hzero : MeasureTheory.volume (⋃ V ∈ 𝒜, (V : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
    refine (MeasureTheory.measure_biUnion_null_iff 𝒜.finite_toSet.countable).mpr fun V hV ↦ ?_
    exact MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume V (h𝒜 V hV)
  have hpos : 0 < MeasureTheory.volume (Metric.ball x r) :=
    Metric.measure_ball_pos MeasureTheory.volume x hr
  have hne : (Metric.ball x r \ ⋃ V ∈ 𝒜, (V : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hle : MeasureTheory.volume (Metric.ball x r) ≤ 0 :=
      hzero ▸ MeasureTheory.measure_mono hempty
    exact (lt_irrefl _ (hpos.trans_le hle)).elim
  obtain ⟨y, hy_ball, hy_not⟩ := hne
  refine ⟨y, hy_ball, fun V hV hyV ↦ hy_not (mem_biUnion hV hyV)⟩

/-- Any nonempty open slice `ball y₀ δ ∩ H` of an affine subspace `H` contains a point avoiding
any finite union of affine subspaces that do not contain `H`. -/
theorem exists_mem_ball_inter_affineSubspace_avoid {d : ℕ}
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) {y₀ : EuclideanSpace ℝ (Fin d)}
    (hy₀ : y₀ ∈ H) {δ : ℝ} (hδ : 0 < δ)
    (𝒜 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))))
    (h𝒜 : ∀ S ∈ 𝒜, ¬ ((H : Set (EuclideanSpace ℝ (Fin d))) ⊆ (S : Set _))) :
    ∃ y ∈ Metric.ball y₀ δ ∩ (H : Set (EuclideanSpace ℝ (Fin d))), ∀ S ∈ 𝒜, y ∉ S := by
  classical
  let k : ℕ := Module.finrank ℝ H.direction
  let b : OrthonormalBasis (Fin k) ℝ H.direction := stdOrthonormalBasis ℝ H.direction
  let Φ : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ (b.repr.symm v : EuclideanSpace ℝ (Fin d)) +ᵥ y₀
      linear := H.direction.subtype.comp
        (b.repr.symm.toLinearEquiv.toLinearMap : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] H.direction)
      map_vadd' := fun p v ↦ by
        change ((b.repr.symm (v + p) : EuclideanSpace ℝ (Fin d)) + y₀) =
          (b.repr.symm v : _) + ((b.repr.symm p : _) + y₀)
        rw [map_add, Submodule.coe_add, add_assoc] }
  have hΦ_range : ∀ y ∈ H, ∃ v : EuclideanSpace ℝ (Fin k), Φ v = y := by
    intro y hy
    let dv : H.direction := ⟨y -ᵥ y₀, AffineSubspace.vsub_mem_direction hy hy₀⟩
    refine ⟨b.repr dv, ?_⟩
    change ((b.repr.symm (b.repr dv) : EuclideanSpace ℝ (Fin d)) +ᵥ y₀) = y
    rw [b.repr.symm_apply_apply]
    exact vsub_vadd y y₀
  have h𝒜_comap : ∀ S ∈ 𝒜, AffineSubspace.comap Φ S ≠ ⊤ := by
    intro S hS htop
    apply h𝒜 S hS
    intro y hy
    obtain ⟨v, rfl⟩ := hΦ_range y hy
    have hv : v ∈ AffineSubspace.comap Φ S := htop ▸ trivial
    exact AffineSubspace.mem_comap.mp hv
  obtain ⟨v, hv_ball, hv_avoid⟩ := exists_mem_ball_avoid (0 : EuclideanSpace ℝ (Fin k)) hδ
    (𝒜.image (AffineSubspace.comap Φ)) (by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
      exact h𝒜_comap S hS)
  refine ⟨Φ v, ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖Φ v - y₀‖ = ‖v‖ := by
      have heq : Φ v - y₀ = (b.repr.symm v : EuclideanSpace ℝ (Fin d)) := by
        change ((b.repr.symm v : EuclideanSpace ℝ (Fin d)) +ᵥ y₀) - y₀ = _
        simp
      rw [heq]
      change ‖b.repr.symm v‖ = ‖v‖
      exact b.repr.symm.norm_map v
    rw [hnorm]
    simpa [Metric.mem_ball, dist_zero_right] using hv_ball
  · exact AffineSubspace.vadd_mem_of_mem_direction (b.repr.symm v).2 hy₀
  · intro S hS hyS
    exact hv_avoid (AffineSubspace.comap Φ S) (Finset.mem_image_of_mem _ hS)
      (AffineSubspace.mem_comap.mpr hyS)

/-- Equal-power affine subspace
`{y | ∀ q₁ q₂ ∈ T, laguerreWeightPower y q₁ = laguerreWeightPower y q₂}`
associated with a finite site set `T`. -/
def multiSiteSubspace {d : ℕ} (T : Finset (EuclideanSpace ℝ (Fin d) × ℝ)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {y | ∀ q₁ ∈ T, ∀ q₂ ∈ T,
    Metric.laguerreWeightPower y q₁ = Metric.laguerreWeightPower y q₂}
  smul_vsub_vadd_mem' := by
    intro k y₁ y₂ y₃ hy₁ hy₂ hy₃ q₁ hq₁ q₂ hq₂
    have heq_lin : ∀ y : EuclideanSpace ℝ (Fin d),
        Metric.laguerreWeightPower y q₁ = Metric.laguerreWeightPower y q₂ ↔
          2 * ⟪y, q₂.1 - q₁.1⟫ = ‖q₂.1‖ ^ 2 - ‖q₁.1‖ ^ 2 + q₂.2 - q₁.2 := by
      intro y
      simp only [Metric.laguerreWeightPower_apply, norm_sub_sq_real, inner_sub_right]
      constructor <;> intro h <;> linarith
    rw [heq_lin]
    have h1 := (heq_lin y₁).mp (hy₁ q₁ hq₁ q₂ hq₂)
    have h2 := (heq_lin y₂).mp (hy₂ q₁ hq₁ q₂ hq₂)
    have h3 := (heq_lin y₃).mp (hy₃ q₁ hq₁ q₂ hq₂)
    rw [vsub_eq_sub, vadd_eq_add, inner_add_left, real_inner_smul_left, inner_sub_left]
    have hdiff : ⟪y₁, q₂.1 - q₁.1⟫ = ⟪y₂, q₂.1 - q₁.1⟫ := by linarith
    rw [hdiff, sub_self, mul_zero, zero_add]
    exact h3

/-- Membership characterization for `multiSiteSubspace`. -/
@[simp] lemma mem_multiSiteSubspace_iff {d : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin d) × ℝ)} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ multiSiteSubspace T ↔
      ∀ q₁ ∈ T, ∀ q₂ ∈ T,
        Metric.laguerreWeightPower y q₁ = Metric.laguerreWeightPower y q₂ := by rfl

/-- Under general position and distinct spatial projections, `k ≤ d` sites whose card is `k + 1`
span at least a `k`-dimensional vector space (`k ≤ finrank (vectorSpan (Prod.fst '' T))`). -/
lemma finrank_vectorSpan_fst_ge_of_generalPosition {d : ℕ}
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ_gp : IsGeneralPositionSiteSet d φ)
    (hφ_inj : Set.InjOn Prod.fst φ)
    {T : Finset (EuclideanSpace ℝ (Fin d) × ℝ)} (hT_sub : ↑T ⊆ φ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) (hcard : k + 1 ≤ T.card) :
    k ≤ Module.finrank ℝ
      (vectorSpan ℝ (Prod.fst '' (T : Set (EuclideanSpace ℝ (Fin d) × ℝ)))) := by
  by_contra! hlt
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨a, b, hab, hs_eq⟩ := Finset.card_eq_two.mp hs_card
    have haT : a ∈ T := hs_sub (hs_eq ▸ by simp)
    have hbT : b ∈ T := hs_sub (hs_eq ▸ by simp)
    have ha1 : a.1 ∈ Prod.fst '' (T : Set _) := ⟨a, Finset.mem_coe.mpr haT, rfl⟩
    have hb1 : b.1 ∈ Prod.fst '' (T : Set _) := ⟨b, Finset.mem_coe.mpr hbT, rfl⟩
    have hv : b.1 -ᵥ a.1 ∈
        vectorSpan ℝ (Prod.fst '' (T : Set (EuclideanSpace ℝ (Fin d) × ℝ))) :=
      vsub_mem_vectorSpan ℝ hb1 ha1
    have hzero : Module.finrank ℝ
        (vectorSpan ℝ (Prod.fst '' (T : Set (EuclideanSpace ℝ (Fin d) × ℝ)))) = 0 := by omega
    have hbot := Submodule.finrank_eq_zero.mp hzero
    rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv
    exact hab (hφ_inj (hT_sub (Finset.mem_coe.mpr hbT)) (hT_sub (Finset.mem_coe.mpr haT)) hv).symm
  · have hk_icc : k ∈ Set.Icc 2 d := ⟨hk2, hkd⟩
    let V := affineSpan ℝ (Prod.fst '' (T : Set (EuclideanSpace ℝ (Fin d) × ℝ)))
    have hfin_V : Module.finrank ℝ V.direction ≤ k - 1 := by
      dsimp [V]
      rw [direction_affineSpan]
      omega
    have hcard_le : T.card ≤ k := by
      refine (isGeneralPositionSiteSet_iff.mp hφ_gp).1 k hk_icc V hfin_V T hT_sub ?_
      intro p hp
      exact mem_affineSpan ℝ ⟨p, Finset.mem_coe.mpr hp, rfl⟩
    omega

/-- Dimension upper bound on `multiSiteSubspace T`: if `↑T ⊆ φ` has `k + 1 ≤ T.card` (`1 ≤ k ≤ d`)
under general position, then `finrank (multiSiteSubspace T).direction ≤ d - k`. -/
lemma finrank_multiSiteSubspace_le {d : ℕ}
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ_gp : IsGeneralPositionSiteSet d φ)
    (hφ_inj : Set.InjOn Prod.fst φ)
    {T : Finset (EuclideanSpace ℝ (Fin d) × ℝ)} (hT_sub : ↑T ⊆ φ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) (hcard : k + 1 ≤ T.card) :
    Module.finrank ℝ (multiSiteSubspace T).direction ≤ d - k := by
  by_cases hne : (multiSiteSubspace T : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    let S := vectorSpan ℝ (Prod.fst '' (T : Set (EuclideanSpace ℝ (Fin d) × ℝ)))
    have hdir_le : (multiSiteSubspace T).direction ≤ Sᗮ := by
      intro v hv
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hy_v : v +ᵥ y₀ ∈ multiSiteSubspace T :=
        AffineSubspace.vadd_mem_of_mem_direction hv hy₀
      have hsub_orth : ∀ w ∈ (Prod.fst '' (T : Set (EuclideanSpace ℝ (Fin d) × ℝ))) -ᵥ
          (Prod.fst '' (T : Set (EuclideanSpace ℝ (Fin d) × ℝ))), ⟪w, v⟫ = 0 := by
        rintro w ⟨x₁, ⟨p₁, hp₁, rfl⟩, x₂, ⟨p₂, hp₂, rfl⟩, rfl⟩
        have heq1 : Metric.laguerreWeightPower y₀ p₂ = Metric.laguerreWeightPower y₀ p₁ :=
          hy₀ p₂ hp₂ p₁ hp₁
        have heq2 : Metric.laguerreWeightPower (v +ᵥ y₀) p₂ =
            Metric.laguerreWeightPower (v +ᵥ y₀) p₁ := hy_v p₂ hp₂ p₁ hp₁
        have hlin : ∀ y : EuclideanSpace ℝ (Fin d),
            Metric.laguerreWeightPower y p₂ = Metric.laguerreWeightPower y p₁ ↔
              2 * ⟪y, p₁.1 - p₂.1⟫ = ‖p₁.1‖ ^ 2 - ‖p₂.1‖ ^ 2 + p₁.2 - p₂.2 := by
          intro y
          simp only [Metric.laguerreWeightPower_apply, norm_sub_sq_real, inner_sub_right]
          constructor <;> intro h <;> linarith
        have h1 := (hlin y₀).mp heq1
        have h2 := (hlin (v +ᵥ y₀)).mp heq2
        rw [vadd_eq_add, inner_add_left] at h2
        change ⟪p₁.1 - p₂.1, v⟫ = 0
        rw [real_inner_comm]
        linarith
      change u ∈ Submodule.span ℝ ((Prod.fst '' (T : Set (EuclideanSpace ℝ (Fin d) × ℝ))) -ᵥ
        (Prod.fst '' (T : Set (EuclideanSpace ℝ (Fin d) × ℝ)))) at hu
      refine Submodule.span_induction (fun w hw ↦ hsub_orth w hw) (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
    have horth := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace_fin] at horth
    dsimp only [S] at horth
    have hge := finrank_vectorSpan_fst_ge_of_generalPosition hφ_gp hφ_inj hT_sub hk1 hkd hcard
    have hle := Submodule.finrank_mono hdir_le
    dsimp only [S] at hle
    omega
  · have hbot : multiSiteSubspace T = ⊥ :=
      SetLike.coe_injective (by simp [Set.not_nonempty_iff_eq_empty.mp hne])
    rw [hbot, AffineSubspace.direction_bot, finrank_bot]
    exact Nat.zero_le _

/-- Step 4: For `2 ≤ d`, regularity, general position, and nonempty cells, the 2-site adjacency
graph `TwoSiteAdj φ` is connected on `φ`. -/
theorem reflTransGen_twoSiteAdj_of_isRegular_isGeneralPosition {d : ℕ} (hd : 2 ≤ d)
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ_reg : IsRegularSiteSet φ)
    (hφ_gp : IsGeneralPositionSiteSet d φ)
    (hφ_ne : ∀ p ∈ φ, (Metric.laguerreCell φ p).Nonempty) (a b : φ) :
    Relation.ReflTransGen (TwoSiteAdj φ) a b := by
  classical
  by_cases hab : a = b
  · subst hab; exact Relation.ReflTransGen.refl
  obtain ⟨u_a, hu_a⟩ :=
    nonempty_openLaguerreCell_of_isRegular_isGeneralPosition hφ_reg hφ_gp hφ_ne a.2
  obtain ⟨u_b, hu_b⟩ :=
    nonempty_openLaguerreCell_of_isRegular_isGeneralPosition hφ_reg hφ_gp hφ_ne b.2
  have ha_open : IsOpen (Metric.openLaguerreCell φ a.1) :=
    isOpen_openLaguerreCell_of_isRegularSiteSet hφ_reg a.1
  have hb_open : IsOpen (Metric.openLaguerreCell φ b.1) :=
    isOpen_openLaguerreCell_of_isRegularSiteSet hφ_reg b.1
  obtain ⟨ε_a, hε_a, hball_a⟩ := Metric.isOpen_iff.mp ha_open u_a hu_a
  obtain ⟨ε_b, hε_b, hball_b⟩ := Metric.isOpen_iff.mp hb_open u_b hu_b
  let R : ℝ := max (‖u_a‖ + ε_a) (‖u_b‖ + ε_b) + 1
  have hF := finite_cells_meeting_closedBall_of_isRegularSiteSet hφ_reg R
  let F : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := hF.toFinset
  let triples : Finset (Finset (EuclideanSpace ℝ (Fin d) × ℝ)) := F.powersetCard 3
  have htriples_prop : ∀ T ∈ triples, multiSiteSubspace T ≠ ⊤ := by
    intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTF, hT3⟩
    have hT_sub : ↑T ⊆ φ := fun q hq ↦ (hF.mem_toFinset.mp (hTF hq)).1
    have hfin := finrank_multiSiteSubspace_le hφ_gp (injOn_fst_of_nonempty_laguerreCell hφ_ne)
      hT_sub (k := 2) (by decide) hd (by omega)
    intro htop
    rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hfin
    omega
  obtain ⟨u₀, hu₀_ball, hu₀_avoid⟩ := exists_mem_ball_avoid u_a hε_a
    (triples.image multiSiteSubspace) (by
      intro V hV
      rcases Finset.mem_image.mp hV with ⟨T, hT, rfl⟩
      exact htriples_prop T hT)
  let Wtriples : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :=
    triples.image (fun T ↦ affineSpan ℝ (insert u₀ (multiSiteSubspace T : Set _)))
  have hW_prop : ∀ W ∈ Wtriples, W ≠ ⊤ := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨T, hT, rfl⟩
    rcases Finset.mem_powersetCard.mp hT with ⟨hTF, hT3⟩
    have hT_sub : ↑T ⊆ φ := fun q hq ↦ (hF.mem_toFinset.mp (hTF hq)).1
    have hfin_T := finrank_multiSiteSubspace_le hφ_gp (injOn_fst_of_nonempty_laguerreCell hφ_ne)
      hT_sub (k := 2) (by decide) hd (by omega)
    by_cases hTe : (multiSiteSubspace T : Set (EuclideanSpace ℝ (Fin d))).Nonempty
    · obtain ⟨z₀, hz₀⟩ := hTe
      let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        Submodule.span ℝ ({u₀ - z₀} : Set (EuclideanSpace ℝ (Fin d)))
      have hdir : (affineSpan ℝ (insert u₀ (multiSiteSubspace T : Set _))).direction ≤
          (multiSiteSubspace T).direction ⊔ K := by
        rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (mem_insert u₀ _)]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, hx, rfl⟩
        rcases mem_insert_iff.mp hx with rfl | hxT
        · simp
        · have hx_dir : x - z₀ ∈ (multiSiteSubspace T).direction :=
            AffineSubspace.vsub_mem_direction hxT hz₀
          have hsub : x -ᵥ u₀ = (x - z₀) - (u₀ - z₀) := by rw [vsub_eq_sub]; abel
          dsimp only
          rw [hsub]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left hx_dir)
            (Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _)))
      have hsup_eq :=
        Submodule.finrank_sup_add_finrank_inf_eq (multiSiteSubspace T).direction K
      have hfin_span : Module.finrank ℝ ↥K ≤ 1 := by
        simpa [K] using finrank_span_le_card ({u₀ - z₀} : Set (EuclideanSpace ℝ (Fin d)))
      have hfin_lt : Module.finrank ℝ
          (affineSpan ℝ (insert u₀ (multiSiteSubspace T : Set _))).direction < d := by
        calc Module.finrank ℝ
              (affineSpan ℝ (insert u₀ (multiSiteSubspace T : Set _))).direction
            ≤ Module.finrank ℝ ↥((multiSiteSubspace T).direction ⊔ K) :=
              Submodule.finrank_mono hdir
          _ ≤ (d - 2) + 1 := by omega
          _ < d := by omega
      intro htop
      rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hfin_lt
      omega
    · have hTe' : (multiSiteSubspace T : Set (EuclideanSpace ℝ (Fin d))) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hTe
      rw [hTe', insert_empty_eq]
      intro htop
      have hfin0 : Module.finrank ℝ
          (affineSpan ℝ ({u₀} : Set (EuclideanSpace ℝ (Fin d)))).direction = 0 := by
        simp
      rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hfin0
      omega
  obtain ⟨v₁, hv₁_ball, hv₁_avoid⟩ := exists_mem_ball_avoid u_b hε_b Wtriples hW_prop
  have hu₀_open : u₀ ∈ Metric.openLaguerreCell φ a.1 := hball_a hu₀_ball
  have hv₁_open : v₁ ∈ Metric.openLaguerreCell φ b.1 := hball_b hv₁_ball
  have hu₀_R : u₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖u₀ - u_a‖ < ε_a := Metric.mem_ball.mp hu₀_ball
    have h2 : ‖u₀‖ ≤ ‖u₀ - u_a‖ + ‖u_a‖ := by simpa using norm_add_le (u₀ - u_a) u_a
    have h3 : ‖u_a‖ + ε_a ≤ R := by
      dsimp [R]; linarith [le_max_left (‖u_a‖ + ε_a) (‖u_b‖ + ε_b)]
    linarith
  have hv₁_R : v₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖v₁ - u_b‖ < ε_b := Metric.mem_ball.mp hv₁_ball
    have h2 : ‖v₁‖ ≤ ‖v₁ - u_b‖ + ‖u_b‖ := by simpa using norm_add_le (v₁ - u_b) u_b
    have h3 : ‖u_b‖ + ε_b ≤ R := by
      dsimp [R]; linarith [le_max_right (‖u_a‖ + ε_a) (‖u_b‖ + ε_b)]
    linarith
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • u₀ + t • v₁
  have hγ_R : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    intro t ht
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) R) hu₀_R hv₁_R
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_at_most_two : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ q₁ q₂ q₃ : φ, q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
        ¬ (γ t ∈ Metric.laguerreCell φ q₁.1 ∧ γ t ∈ Metric.laguerreCell φ q₂.1 ∧
            γ t ∈ Metric.laguerreCell φ q₃.1) := by
    intro t ht q₁ q₂ q₃ h12 h13 h23 ⟨hc1, hc2, hc3⟩
    have hq₁F : q₁.1 ∈ F := hF.mem_toFinset.mpr ⟨q₁.2, γ t, hγ_R t ht, hc1⟩
    have hq₂F : q₂.1 ∈ F := hF.mem_toFinset.mpr ⟨q₂.2, γ t, hγ_R t ht, hc2⟩
    have hq₃F : q₃.1 ∈ F := hF.mem_toFinset.mpr ⟨q₃.2, γ t, hγ_R t ht, hc3⟩
    let T : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := {q₁.1, q₂.1, q₃.1}
    have hT3 : T.card = 3 :=
      Finset.card_eq_three.mpr ⟨q₁.1, q₂.1, q₃.1,
        Subtype.coe_ne_coe.mpr h12, Subtype.coe_ne_coe.mpr h13, Subtype.coe_ne_coe.mpr h23, rfl⟩
    have hTF : T ⊆ F := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hq₁F
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hq₂F
        · rw [Finset.mem_singleton] at hq; exact hq ▸ hq₃F
    have hT_mem : T ∈ triples := Finset.mem_powersetCard.mpr ⟨hTF, hT3⟩
    have hγ_sub : γ t ∈ multiSiteSubspace T := by
      intro r₁ hr₁ r₂ hr₂
      have hr₁_cell : γ t ∈ Metric.laguerreCell φ r₁ := by
        rcases Finset.mem_insert.mp hr₁ with rfl | hr₁
        · exact hc1
        · rcases Finset.mem_insert.mp hr₁ with rfl | hr₁
          · exact hc2
          · rw [Finset.mem_singleton] at hr₁; exact hr₁ ▸ hc3
      have hr₂_cell : γ t ∈ Metric.laguerreCell φ r₂ := by
        rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
        · exact hc1
        · rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
          · exact hc2
          · rw [Finset.mem_singleton] at hr₂; exact hr₂ ▸ hc3
      have hr₁φ : r₁ ∈ φ := (hF.mem_toFinset.mp (hTF hr₁)).1
      have hr₂φ : r₂ ∈ φ := (hF.mem_toFinset.mp (hTF hr₂)).1
      exact le_antisymm (hr₁_cell r₂ hr₂φ) (hr₂_cell r₁ hr₁φ)
    have ht_ne0 : t ≠ 0 := by
      intro ht0
      have hγ0 : γ t = u₀ := by simp [γ, ht0]
      exact hu₀_avoid (multiSiteSubspace T) (Finset.mem_image_of_mem _ hT_mem) (hγ0 ▸ hγ_sub)
    have hW_mem : affineSpan ℝ (insert u₀ (multiSiteSubspace T : Set _)) ∈ Wtriples :=
      Finset.mem_image_of_mem _ hT_mem
    apply hv₁_avoid _ hW_mem
    have hγ_W : γ t ∈ affineSpan ℝ (insert u₀ (multiSiteSubspace T : Set _)) :=
      mem_affineSpan ℝ (mem_insert_of_mem u₀ hγ_sub)
    have hu₀_W : u₀ ∈ affineSpan ℝ (insert u₀ (multiSiteSubspace T : Set _)) :=
      mem_affineSpan ℝ (Set.mem_insert u₀ _)
    have hv₁_eq : v₁ = t⁻¹ • (γ t -ᵥ u₀) +ᵥ u₀ := by
      dsimp [γ]
      change v₁ = t⁻¹ • ((1 - t) • u₀ + t • v₁ - u₀) + u₀
      rw [show (1 - t) • u₀ + t • v₁ - u₀ = t • (v₁ - u₀) by module,
        smul_smul, inv_mul_cancel₀ ht_ne0, one_smul]
      abel
    rw [hv₁_eq]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hγ_W hu₀_W)) hu₀_W
  let U : Set (Set.Icc (0 : ℝ) 1) :=
    {t | ∃ q : φ, γ t.1 ∈ Metric.laguerreCell φ q.1 ∧ Relation.ReflTransGen (TwoSiteAdj φ) a q}
  have hloc : ∀ t₀ : Set.Icc (0 : ℝ) 1,
      ∃ N ∈ 𝓝 t₀, ∀ t ∈ N, t ∈ U ↔ t₀ ∈ U := by
    intro t₀
    let K₀ : Finset (EuclideanSpace ℝ (Fin d) × ℝ) :=
      F.filter fun q ↦ γ t₀.1 ∈ Metric.laguerreCell φ q
    obtain ⟨r₀, hr₀φ, hr₀_cell⟩ := exists_mem_laguerreCell_of_isRegularSiteSet hφ_reg (γ t₀.1)
    have hr₀F : r₀ ∈ F := hF.mem_toFinset.mpr ⟨hr₀φ, γ t₀.1, hγ_R t₀.1 t₀.2, hr₀_cell⟩
    have hr₀K : r₀ ∈ K₀ := Finset.mem_filter.mpr ⟨hr₀F, hr₀_cell⟩
    have hnon_K : ∀ q ∈ F \ K₀,
        Metric.laguerreWeightPower (γ t₀.1) r₀ < Metric.laguerreWeightPower (γ t₀.1) q := by
      intro q hq
      have hqF : q ∈ F := (Finset.mem_sdiff.mp hq).1
      have hqK : q ∉ K₀ := (Finset.mem_sdiff.mp hq).2
      have hqφ : q ∈ φ := (hF.mem_toFinset.mp hqF).1
      have hq_not_cell : γ t₀.1 ∉ Metric.laguerreCell φ q := fun h ↦
        hqK (Finset.mem_filter.mpr ⟨hqF, h⟩)
      refine lt_of_le_of_ne (hr₀_cell q hqφ) fun heq ↦ hq_not_cell fun s hs ↦ ?_
      exact heq.symm ▸ hr₀_cell s hs
    have hcont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ γ t.1) := by
      dsimp [γ]; fun_prop
    let N : Set (Set.Icc (0 : ℝ) 1) :=
      ⋂ q ∈ F \ K₀, {t | Metric.laguerreWeightPower (γ t.1) r₀ <
        Metric.laguerreWeightPower (γ t.1) q}
    have hN_open : IsOpen N := by
      refine (F \ K₀).finite_toSet.isOpen_biInter fun q _ ↦ ?_
      exact isOpen_lt
        (((hcont.sub continuous_const).norm.pow 2).add continuous_const)
        (((hcont.sub continuous_const).norm.pow 2).add continuous_const)
    have ht₀N : t₀ ∈ N := by
      simp only [N, mem_iInter, mem_ofPred_eq]
      exact hnon_K
    refine ⟨N, hN_open.mem_nhds ht₀N, fun t htN ↦ ?_⟩
    have hsub_K : ∀ q : φ, γ t.1 ∈ Metric.laguerreCell φ q.1 → q.1 ∈ K₀ := by
      intro q hq_cell
      have hqF : q.1 ∈ F := hF.mem_toFinset.mpr ⟨q.2, γ t.1, hγ_R t.1 t.2, hq_cell⟩
      by_contra hqK
      have hlt := mem_iInter₂.mp htN q.1 (Finset.mem_sdiff.mpr ⟨hqF, hqK⟩)
      exact (not_le.mpr hlt) (hq_cell r₀ hr₀φ)
    have hK_card : K₀.card ≤ 2 := by
      by_contra! hgt2
      obtain ⟨s, hs_sub, hs_3⟩ := Finset.exists_subset_card_eq (show 3 ≤ K₀.card by omega)
      obtain ⟨q₁, q₂, q₃, h12, h13, h23, hs_eq⟩ := Finset.card_eq_three.mp hs_3
      have hm1 := Finset.mem_filter.mp
        (hs_sub (hs_eq ▸ Finset.mem_insert_self q₁ _))
      have hm2 := Finset.mem_filter.mp
        (hs_sub (hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self q₂ _)))
      have hm3 := Finset.mem_filter.mp
        (hs_sub (hs_eq ▸ Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self q₃))))
      exact hγ_at_most_two t₀.1 t₀.2
        ⟨q₁, (hF.mem_toFinset.mp hm1.1).1⟩ ⟨q₂, (hF.mem_toFinset.mp hm2.1).1⟩
        ⟨q₃, (hF.mem_toFinset.mp hm3.1).1⟩
        (fun h ↦ h12 (congrArg Subtype.val h))
        (fun h ↦ h13 (congrArg Subtype.val h))
        (fun h ↦ h23 (congrArg Subtype.val h))
        ⟨hm1.2, hm2.2, hm3.2⟩
    have hequiv : ∀ q₁ ∈ K₀, ∀ q₂ ∈ K₀,
        ∀ (hq₁φ : q₁ ∈ φ) (hq₂φ : q₂ ∈ φ),
          Relation.ReflTransGen (TwoSiteAdj φ) a ⟨q₁, hq₁φ⟩ ↔
          Relation.ReflTransGen (TwoSiteAdj φ) a ⟨q₂, hq₂φ⟩ := by
      intro q₁ hq₁ q₂ hq₂ hq₁φ hq₂φ
      by_cases h12 : q₁ = q₂
      · subst h12; rfl
      · have hadj : TwoSiteAdj φ ⟨q₁, hq₁φ⟩ ⟨q₂, hq₂φ⟩ := by
          refine ⟨fun h ↦ h12 (congrArg Subtype.val h), γ t₀.1,
            (Finset.mem_filter.mp hq₁).2, (Finset.mem_filter.mp hq₂).2,
            fun s hs hs1 hs2 ↦ ?_⟩
          by_contra! hle
          have hs_cell : γ t₀.1 ∈ Metric.laguerreCell φ s :=
            fun z hz ↦ hle.trans ((Finset.mem_filter.mp hq₁).2 z hz)
          have hsF : s ∈ F := hF.mem_toFinset.mpr ⟨hs, γ t₀.1, hγ_R t₀.1 t₀.2, hs_cell⟩
          have hsK : s ∈ K₀ := Finset.mem_filter.mpr ⟨hsF, hs_cell⟩
          have h3 : ({q₁, q₂, s} : Finset _).card ≤ K₀.card := by
            refine Finset.card_le_card fun x hx ↦ ?_
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hq₁
            · rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hq₂
              · rw [Finset.mem_singleton] at hx; exact hx ▸ hsK
          have hcard3 : ({q₁, q₂, s} : Finset _).card = 3 :=
            Finset.card_eq_three.mpr ⟨q₁, q₂, s, h12, hs1.symm, hs2.symm, rfl⟩
          omega
        exact ⟨fun h ↦ h.tail hadj, fun h ↦ h.tail (twoSiteAdj_symm hadj)⟩
    constructor
    · rintro ⟨q, hq_cell, hq_reach⟩
      have hqK : q.1 ∈ K₀ := hsub_K q hq_cell
      refine ⟨⟨r₀, hr₀φ⟩, hr₀_cell, ?_⟩
      exact (hequiv r₀ hr₀K q.1 hqK hr₀φ q.2).mpr hq_reach
    · rintro ⟨q, hq_cell, hq_reach⟩
      have hqK : q.1 ∈ K₀ := Finset.mem_filter.mpr
        ⟨hF.mem_toFinset.mpr ⟨q.2, γ t₀.1, hγ_R t₀.1 t₀.2, hq_cell⟩, hq_cell⟩
      obtain ⟨q', hq'φ, hq'_cell⟩ := exists_mem_laguerreCell_of_isRegularSiteSet hφ_reg (γ t.1)
      have hq'K : q' ∈ K₀ := hsub_K ⟨q', hq'φ⟩ hq'_cell
      refine ⟨⟨q', hq'φ⟩, hq'_cell, ?_⟩
      exact (hequiv q.1 hqK q' hq'K q.2 hq'φ).mp hq_reach
  have hU_clopen : IsClopen U := by
    refine ⟨isOpen_compl_iff.mp ?_, ?_⟩
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨N, hN, hNx⟩ := hloc x
      exact Filter.mem_of_superset hN fun y hy hyU ↦ hx ((hNx y hy).mp hyU)
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨N, hN, hNx⟩ := hloc x
      exact Filter.mem_of_superset hN fun y hy ↦ (hNx y hy).mpr hx
  have hpre : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have h0_mem : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ U := by
    refine ⟨a, ?_, Relation.ReflTransGen.refl⟩
    simp only [γ, sub_zero, one_smul, zero_smul, add_zero]
    exact Metric.openLaguerreCell_subset_laguerreCell φ a.1 hu₀_open
  have hU_univ : U = Set.univ := hU_clopen.eq_univ ⟨_, h0_mem⟩
  have h1_mem : (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) ∈ U := hU_univ ▸ trivial
  obtain ⟨q, hq_cell, hq_reach⟩ := h1_mem
  have hv₁_eq : γ 1 = v₁ := by simp [γ]
  rw [hv₁_eq] at hq_cell
  have hqb : q = b := by
    by_contra hne
    have hlt := hv₁_open q.1 q.2 (Subtype.coe_ne_coe.mpr hne)
    exact (not_le.mpr hlt) (hq_cell b.1 b.2)
  exact hqb ▸ hq_reach

end StepFourConnectedness

end Papers.arxiv_2606_02065
end
