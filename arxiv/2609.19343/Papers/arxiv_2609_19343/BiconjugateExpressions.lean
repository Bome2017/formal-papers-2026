module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmaya Karmarkar, Yves Lucet,
   "Computing the convex envelope of bivariate piecewise linear-quadratic functions in linear
   time", arXiv:2609.19343 (v1), https://arxiv.org/abs/2609.19343. Original paper copyright
   (c) 2026 Tanmaya Karmarkar, Yves Lucet, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19343.ExamplesAndCounterexamples
public import Papers.arxiv_2609_19343.Preliminaries
public import Papers.arxiv_2609_19343.SubdifferentialDomain

import Mathlib.Analysis.Convex.Join
import Papers.arxiv_2609_19343.Theorem1BiconjugateDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# PLQ Eigenvalue Trichotomy, Section 3 Table Witnesses, Section 5 Conjugate Cases, and
  Theorem `\label{t:bi}`

Formalizes the remaining Section 2, Section 3, Section 5, and Appendix A.3.3 claims of Tanmaya
Karmarkar and Yves Lucet, *"Computing the convex envelope of bivariate piecewise linear-quadratic
functions in linear time"*, `arXiv:2609.19343v1` (`biconjugate.tex`):

- **Section 2 PLQ overlap-agreement necessity and PSD/NSD envelope steps (lines 132 & 212)**:
  `not_isPLQ_nonmatching_inf`, `convexOn_univ_planarQuad_of_nonneg_disc_nonpos` (PSD),
  `concaveOn_univ_planarQuad_of_nonpos_disc_nonpos` (NSD),
  `isConvexEnvelopeOn_concave_lowerEpigraphHull`, and
  `isConvexEnvelopeOn_concave_triangle_affine`.
- **Section 3 table and piece-type witnesses (Tables 1 and 2, lines 245–308)**:
  `isAffinePlanarFun_table1_piece1`, `isAffinePlanarFun_table1_piece5`,
  `isConjugatePieceType1_table1_piece6`, `isParabolicFun_table2_piece2`, and
  `isConjugatePieceType4_table2_piece1`.
- **Section 5 conjugate expression cases (`\label{s:expr}`, lines 559–648)**:
  affine behavior of `bilinearProd` on vertical lines (`affineOn_vertical_bilinearProd`),
  Case 1 vertex linear expression across piece types 1–4
  (`fenchelConjugate_convex_add_charIndicator_of_sub_grad_mem_convexNormalCone`),
  Cases 2 and 3 parabolic-edge conjugates giving `bilinearRationalRaw`
  (`fenchelConjugate_parabolicArc_parabolic_eq`, `fenchelConjugate_parabolicArc_linear_eq`), and
  Case 4 parabolic conjugate along bounded segments, rays, and full lines (`case4ParabolicConj`,
  `fenchelConjugate_parabolicFun_linear_edge_eq`,
  `fenchelConjugate_parabolicFun_linear_ray_ge_eq`,
  `fenchelConjugate_parabolicFun_linear_ray_le_eq`,
  `fenchelConjugate_parabolicFun_linear_line_eq`, `isParabolicFun_case4_linear_edge_conj`).
- **Theorem `\label{t:bi}` (lines 590–592) and Appendix A.3.3 second root (lines 1031–1044)**:
  `effectiveDom_biconjugate_cePLQFun`, standard-Lean-axioms Case 2 disproof
  `not_t_bi_rational_subdivision`, joint standing-hypothesis non-vacuity witness
  `t_bi_joint_standing_nonvacuity`, and `triangleTwoConvexSecondRoot` /
  `not_isConvexEnvelopeOn_exampleTwoConvexSecondRoot`.

## Main declarations

- `Papers.arxiv_2609_19343.not_isPLQ_nonmatching_inf`,
  `Papers.arxiv_2609_19343.convexOn_univ_planarQuad_of_nonneg_disc_nonpos`,
  `Papers.arxiv_2609_19343.concaveOn_univ_planarQuad_of_nonpos_disc_nonpos`,
  `Papers.arxiv_2609_19343.isConvexEnvelopeOn_concave_lowerEpigraphHull`,
  `Papers.arxiv_2609_19343.isConvexEnvelopeOn_concave_triangle_affine`.
- `Papers.arxiv_2609_19343.isAffinePlanarFun_table1_piece1`,
  `Papers.arxiv_2609_19343.isAffinePlanarFun_table1_piece5`,
  `Papers.arxiv_2609_19343.isConjugatePieceType1_table1_piece6`,
  `Papers.arxiv_2609_19343.isParabolicFun_table2_piece2`,
  `Papers.arxiv_2609_19343.isConjugatePieceType4_table2_piece1`.
- `Papers.arxiv_2609_19343.affineOn_vertical_bilinearProd`,
  `fenchelConjugate_convex_add_charIndicator_of_sub_grad_mem_convexNormalCone`,
  `Papers.arxiv_2609_19343.fenchelConjugate_parabolicArc_parabolic_eq`,
  `Papers.arxiv_2609_19343.fenchelConjugate_parabolicArc_linear_eq`,
  `Papers.arxiv_2609_19343.case4ParabolicConj`,
  `Papers.arxiv_2609_19343.case4ParabolicConj_def`,
  `Papers.arxiv_2609_19343.case4ParabolicConj_apply`,
  `Papers.arxiv_2609_19343.fenchelConjugate_parabolicFun_linear_edge_eq`,
  `Papers.arxiv_2609_19343.fenchelConjugate_parabolicFun_linear_ray_ge_eq`,
  `Papers.arxiv_2609_19343.fenchelConjugate_parabolicFun_linear_ray_le_eq`,
  `Papers.arxiv_2609_19343.fenchelConjugate_parabolicFun_linear_line_eq`,
  `Papers.arxiv_2609_19343.isParabolicFun_case4_linear_edge_conj`.
- `Papers.arxiv_2609_19343.effectiveDom_biconjugate_cePLQFun`,
  `Papers.arxiv_2609_19343.not_t_bi_rational_subdivision`,
  `Papers.arxiv_2609_19343.t_bi_joint_standing_nonvacuity`,
  `Papers.arxiv_2609_19343.triangleTwoConvexSecondRoot`,
  `Papers.arxiv_2609_19343.not_isConvexEnvelopeOn_exampleTwoConvexSecondRoot`.

## Source correspondence

Anchored to `biconjugate.tex` (`arXiv:2609.19343v1`):

- Section 2 (`\label{s:prelim}`, lines 132 & 212): `not_isPLQ_nonmatching_inf`,
  `convexOn_univ_planarQuad_of_nonneg_disc_nonpos`,
  `concaveOn_univ_planarQuad_of_nonpos_disc_nonpos`,
  `isConvexEnvelopeOn_concave_lowerEpigraphHull`, `isConvexEnvelopeOn_concave_triangle_affine`.
- Section 3 (`\label{table:Fig1}`, lines 245–308):
  `isAffinePlanarFun_table1_piece1`, `isAffinePlanarFun_table1_piece5`,
  `isConjugatePieceType1_table1_piece6`, `isParabolicFun_table2_piece2`,
  `isConjugatePieceType4_table2_piece1`.
- Section 5 (`\label{s:expr}`, lines 559–648):
  `affineOn_vertical_bilinearProd`,
  `fenchelConjugate_convex_add_charIndicator_of_sub_grad_mem_convexNormalCone`,
  `fenchelConjugate_parabolicArc_parabolic_eq`, `fenchelConjugate_parabolicArc_linear_eq`,
  `case4ParabolicConj`, `fenchelConjugate_parabolicFun_linear_edge_eq`,
  `fenchelConjugate_parabolicFun_linear_ray_ge_eq`,
  `fenchelConjugate_parabolicFun_linear_ray_le_eq`,
  `fenchelConjugate_parabolicFun_linear_line_eq`, `isParabolicFun_case4_linear_edge_conj`,
  `not_t_bi_rational_subdivision`, `t_bi_joint_standing_nonvacuity`.
- Appendix A.3.3 (`\label{eq_alpha}`, lines 1031–1044):
  `triangleTwoConvexSecondRoot`, `not_isConvexEnvelopeOn_exampleTwoConvexSecondRoot`.

## Formalization Notes

- In `\label{t:bi}` (line 590 of `arXiv:2609.19343v1`), even for a proper, continuous,
  bounded-below bivariate PLQ function whose effective domain admits a finite polyhedral
  subdivision (`cePLQFun`), the biconjugate need not admit a finite polyhedral subdivision on
  which it is given by `IsQuadOverLinearOn` rational pieces (`not_t_bi_rational_subdivision`),
  while single-piece triangles (`biconjugate_bilinearProd_triangleNoConvex_eq`,
  `biconjugate_bilinearProd_triangleOneConvex_eq`, `biconjugate_bilinearProd_triangleTwoConvex_eq`)
  and `ex1Trapezoid` (`t_bi_joint_standing_nonvacuity`) do satisfy it.
- In Appendix A.3.3 (lines 1031–1044), neither the $+2\sqrt{m_h m_w}$ nor the $-2\sqrt{m_h m_w}$
  single-parabolic candidate (`triangleTwoConvexSecondRoot`) is the convex envelope of $x y$ on
  $\mathrm{conv}\{(2, 1), (0, 0), (1, 0)\}$ (`not_isConvexEnvelopeOn_exampleTwoConvexSecondRoot`).
-/

public section

namespace Papers.arxiv_2609_19343

open Set Filter Topology VariationalAnalysis
open scoped RealInnerProductSpace

private noncomputable def affPlanarBE (a b c : ℝ) : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
  a • (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).toContinuousAffineMap +
    b • (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) c

private lemma affPlanarBE_apply (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    affPlanarBE a b c x = a * x 0 + b * x 1 + c := rfl

private noncomputable def symmCLMBE (a b c : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ vec2 (a * x 0 + b * x 1) (b * x 0 + c * x 1)
      map_add' := fun x y ↦ ext_vec2 (by simp only [vec2_zero, PiLp.add_apply]; ring)
        (by simp only [vec2_one, PiLp.add_apply]; ring)
      map_smul' := fun r x ↦ ext_vec2
        (by simp only [vec2_zero, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
        (by simp only [vec2_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }

private lemma symmCLMBE_apply (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    symmCLMBE a b c x = vec2 (a * x 0 + b * x 1) (b * x 0 + c * x 1) := rfl

private lemma isSelfAdjoint_symmCLMBE (a b c : ℝ) : IsSelfAdjoint (symmCLMBE a b c) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change inner ℝ (symmCLMBE a b c x) y = inner ℝ x (symmCLMBE a b c y)
  rw [symmCLMBE_apply, symmCLMBE_apply, inner_vec2, inner_vec2, vec2_zero, vec2_one,
    vec2_zero, vec2_one]
  ring

/-! ### 1. Section 2 PLQ Overlap Necessity and PSD/NSD Convex-Envelope Steps (lines 132 & 212) -/

section Section2Regularity

/-- Without overlap agreement, the pointwise infimum of two polyhedral-indicator quadratic pieces
(`min(1 + δ_{x₀ ≤ 0}, 0 + δ_{0 ≤ x₀})`) has effective domain $\mathbb{R}^2$ yet is discontinuous
at $0$, hence is **not** `IsPLQ` (sharpness of overlap agreement in Rockafellar–Wets Def. 10.20
and Prop. 10.21). -/
theorem not_isPLQ_nonmatching_inf :
    ∃ g : EuclideanSpace ℝ (Fin 2) → EReal,
      effectiveDom g = Set.univ ∧
      ¬ ContinuousOn (fun x ↦ (g x).toReal) (effectiveDom g) ∧
      ¬ IsPLQ g := by
  let R₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≤ 0}
  let R₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0}
  let g : EuclideanSpace ℝ (Fin 2) → EReal :=
    fun x ↦ min ((1 : ℝ) + charIndicator R₁ x) ((0 : ℝ) + charIndicator R₂ x)
  have hdom : effectiveDom g = Set.univ := by
    ext x; simp only [mem_effectiveDom_iff, Set.mem_univ, iff_true, g]
    rcases le_total (x 0) 0 with hx | hx
    · exact lt_of_le_of_lt ((min_le_left _ _).trans_eq (by
        rw [charIndicator_of_mem (hx : x ∈ R₁), add_zero])) (EReal.coe_lt_top _)
    · exact lt_of_le_of_lt ((min_le_right _ _).trans_eq (by
        rw [charIndicator_of_mem (hx : x ∈ R₂), add_zero])) (EReal.coe_lt_top _)
  have hnot_cont : ¬ ContinuousOn (fun x ↦ (g x).toReal) (effectiveDom g) := by
    intro hcont
    rw [hdom, continuousOn_univ] at hcont
    have htend : Filter.Tendsto (fun n : ℕ ↦ (g (vec2 (-1 / ((n : ℝ) + 1)) 0)).toReal)
        Filter.atTop (𝓝 (g 0).toReal) := by
      have hseq : Filter.Tendsto (fun n : ℕ ↦ vec2 (-1 / ((n : ℝ) + 1)) 0)
          Filter.atTop (𝓝 0) := by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ -1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) := by
          have hneg := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
          simp only [neg_zero] at hneg
          convert hneg using 1
          ext n; ring
        have hvec := h0.smul (tendsto_const_nhds (x := vec2 1 0))
        rw [zero_smul] at hvec
        convert hvec using 1
        ext n i; fin_cases i <;> simp
      exact (hcont.continuousAt.tendsto).comp hseq
    have hval0 : (g 0).toReal = 0 := by
      have h01 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ R₁ := by simp [R₁]
      have h02 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ R₂ := by simp [R₂]
      simp [g, charIndicator_of_mem h01, charIndicator_of_mem h02]
    have hvaln : ∀ n : ℕ, (g (vec2 (-1 / ((n : ℝ) + 1)) 0)).toReal = 1 := fun n ↦ by
      have hneg : -1 / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
      have h1 : vec2 (-1 / ((n : ℝ) + 1)) 0 ∈ R₁ := by simp [R₁, hneg.le]
      have h2 : vec2 (-1 / ((n : ℝ) + 1)) 0 ∉ R₂ := by simp [R₂, hneg]
      simp [g, charIndicator_of_mem h1, charIndicator_of_notMem h2]
    simp only [hval0, hvaln] at htend
    exact zero_ne_one (tendsto_const_nhds_iff.mp htend).symm
  exact ⟨g, hdom, hnot_cont, fun hg_plq ↦ hnot_cont hg_plq.continuousOn_effectiveDom⟩

/-- **Section 2 Step 1 (PSD quadratic, line 212)**: any planar quadratic with $0 \le a$, $0 \le c$,
and $b^2 - 4ac \le 0$ is globally convex on $\mathbb{R}^2$. -/
theorem convexOn_univ_planarQuad_of_nonneg_disc_nonpos {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdisc : b ^ 2 - 4 * a * c ≤ 0) (d e f₀ : ℝ) :
    ConvexOn ℝ Set.univ (planarQuad a b c d e f₀) := by
  refine ⟨convex_univ, fun x _ y _ t s ht hs hts ↦ ?_⟩
  simp only [smul_eq_mul, planarQuad_apply]
  change a * (t * x 0 + s * y 0) ^ 2 + b * (t * x 0 + s * y 0) * (t * x 1 + s * y 1) +
    c * (t * x 1 + s * y 1) ^ 2 + d * (t * x 0 + s * y 0) + e * (t * x 1 + s * y 1) + f₀ ≤
    t * (a * (x 0) ^ 2 + b * x 0 * x 1 + c * (x 1) ^ 2 + d * x 0 + e * x 1 + f₀) +
    s * (a * (y 0) ^ 2 + b * y 0 * y 1 + c * (y 1) ^ 2 + d * y 0 + e * y 1 + f₀)
  let dx : ℝ := x 0 - y 0; let dy : ℝ := x 1 - y 1
  have hquad_nn : 0 ≤ a * dx ^ 2 + b * dx * dy + c * dy ^ 2 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb0 : b = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg b))
      rw [hb0]; exact add_nonneg (by norm_num) (mul_nonneg hc (sq_nonneg dy))
    · have h4a : 0 < 4 * a := by linarith
      have hsq : 4 * a * (a * dx ^ 2 + b * dx * dy + c * dy ^ 2) =
          (2 * a * dx + b * dy) ^ 2 + (4 * a * c - b ^ 2) * dy ^ 2 := by ring
      have hrhs : 0 ≤ (2 * a * dx + b * dy) ^ 2 + (4 * a * c - b ^ 2) * dy ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      nlinarith
  have hdiff : t * (a * (x 0) ^ 2 + b * x 0 * x 1 + c * (x 1) ^ 2 + d * x 0 + e * x 1 + f₀) +
      s * (a * (y 0) ^ 2 + b * y 0 * y 1 + c * (y 1) ^ 2 + d * y 0 + e * y 1 + f₀) -
      (a * (t * x 0 + s * y 0) ^ 2 + b * (t * x 0 + s * y 0) * (t * x 1 + s * y 1) +
        c * (t * x 1 + s * y 1) ^ 2 + d * (t * x 0 + s * y 0) + e * (t * x 1 + s * y 1) + f₀) =
      t * s * (a * dx ^ 2 + b * dx * dy + c * dy ^ 2) := by
    have ht1 : t = 1 - s := by linarith
    dsimp only [dx, dy]; rw [ht1]; ring
  linarith [mul_nonneg (mul_nonneg ht hs) hquad_nn]

/-- **Section 2 Step 1 (NSD quadratic, line 212)**: any planar quadratic with $a \le 0$, $c \le 0$,
and $b^2 - 4ac \le 0$ is globally concave on $\mathbb{R}^2$. -/
theorem concaveOn_univ_planarQuad_of_nonpos_disc_nonpos {a b c : ℝ} (ha : a ≤ 0) (hc : c ≤ 0)
    (hdisc : b ^ 2 - 4 * a * c ≤ 0) (d e f₀ : ℝ) :
    ConcaveOn ℝ Set.univ (planarQuad a b c d e f₀) := by
  have hconv := convexOn_univ_planarQuad_of_nonneg_disc_nonpos (neg_nonneg.mpr ha)
    (neg_nonneg.mpr hc) (by linarith : (-b) ^ 2 - 4 * (-a) * (-c) ≤ 0) (-d) (-e) (-f₀)
  refine ⟨convex_univ, fun x hx y hy t s ht hs hts ↦ ?_⟩
  have h := hconv.2 hx hy ht hs hts
  simp only [planarQuad_apply, smul_eq_mul] at h ⊢
  linarith

/-- **Section 2 Step 1 (Concave lower-epigraph hull envelope, line 212)**: for any concave
function `f` on a nonempty polytope `P = convexHull ℝ (V : Set _)`, the convex envelope of `f` on
`P` equals the lower boundary of the convex hull of the vertex graph `{(v, f v) | v ∈ V}`. -/
theorem isConvexEnvelopeOn_concave_lowerEpigraphHull
    {V : Finset (EuclideanSpace ℝ (Fin 2))} (hV : V.Nonempty)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ConcaveOn ℝ (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))) f) :
    let P : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (V : Set _)
    let C_V : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      convexHull ℝ ((fun v ↦ (v, f v)) '' (V : Set _))
    Convex.IsConvexEnvelopeOn P f (fun x ↦ sInf {t : ℝ | (x, t) ∈ C_V}) := by
  intro P C_V
  let env : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ sInf {t : ℝ | (x, t) ∈ C_V}
  let m₀ : ℝ := V.inf' hV f
  have hC_bdd : ∀ x : EuclideanSpace ℝ (Fin 2), BddBelow {t : ℝ | (x, t) ∈ C_V} := fun x ↦ by
    refine ⟨m₀, fun t ht ↦ ?_⟩
    have hV_img : (V.image (fun v ↦ (v, f v)) : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
        (fun v ↦ (v, f v)) '' (V : Set _) := by ext p; simp
    rw [show C_V = convexHull ℝ (V.image (fun v ↦ (v, f v)) : Set _) from by rw [hV_img],
      Finset.convexHull_eq] at ht
    rcases ht with ⟨w, hw_nn, hw_sum, hcm⟩
    have ht_eq : (∑ p ∈ V.image (fun v ↦ (v, f v)), w p * p.2) = t := by
      have h2 := congrArg Prod.snd hcm
      simp only [Finset.centerMass, hw_sum, inv_one, one_smul, id_eq, Prod.snd_sum,
        Prod.smul_snd, smul_eq_mul] at h2
      exact h2
    rw [← ht_eq]
    calc (m₀ : ℝ) = ∑ p ∈ V.image (fun v ↦ (v, f v)), w p * m₀ := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ p ∈ V.image (fun v ↦ (v, f v)), w p * p.2 := by
          refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn p hp)
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
          exact Finset.inf'_le f hv
  have hC_mem_of_P : ∀ x ∈ P, ∃ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ v ∈ V, 0 ≤ w v) ∧ (∑ v ∈ V, w v = 1) ∧ V.centerMass w id = x ∧
      (x, ∑ v ∈ V, w v * f v) ∈ C_V := by
    intro x hx
    rw [show P = convexHull ℝ (V : Set _) from rfl, Finset.convexHull_eq] at hx
    rcases hx with ⟨w, hw_nn, hw_sum, hcm⟩
    refine ⟨w, hw_nn, hw_sum, hcm, ?_⟩
    have hcm_eq : V.centerMass w (fun v ↦ (v, f v)) = (x, ∑ v ∈ V, w v * f v) := by
      ext i
      · simp only [Finset.centerMass, hw_sum, inv_one, one_smul, id_eq] at hcm
        simp only [Finset.centerMass, hw_sum, inv_one, one_smul, Prod.fst_sum, Prod.smul_fst]
        rw [hcm]
      · simp only [Finset.centerMass, hw_sum, inv_one, one_smul, Prod.snd_sum, Prod.smul_snd,
          smul_eq_mul]
    rw [← hcm_eq]
    exact (convex_convexHull ℝ _).centerMass_mem hw_nn (by linarith) fun v hv ↦
      subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  have henv_conv : ConvexOn ℝ P env := by
    refine ⟨convex_convexHull ℝ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simp [hb1]
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        simp [ha1]
      · obtain ⟨wx, hwx_nn, hwx_sum, -, hwx_C⟩ := hC_mem_of_P x hx
        obtain ⟨wy, hwy_nn, hwy_sum, -, hwy_C⟩ := hC_mem_of_P y hy
        have hne_x : {t : ℝ | (x, t) ∈ C_V}.Nonempty := ⟨_, hwx_C⟩
        have hne_y : {t : ℝ | (y, t) ∈ C_V}.Nonempty := ⟨_, hwy_C⟩
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨tx, htx_C, htx_lt⟩ := Real.lt_sInf_add_pos hne_x (half_pos hε)
        obtain ⟨ty, hty_C, hty_lt⟩ := Real.lt_sInf_add_pos hne_y (half_pos hε)
        have hcomb_C : (a • x + b • y, a * tx + b * ty) ∈ C_V := by
          have heq : a • (x, tx) + b • (y, ty) = (a • x + b • y, a * tx + b * ty) := rfl
          rw [← heq]
          exact (convex_convexHull ℝ _) htx_C hty_C ha hb hab
        have hinf_le : env (a • x + b • y) ≤ a * tx + b * ty := csInf_le (hC_bdd _) hcomb_C
        calc env (a • x + b • y)
            ≤ a * tx + b * ty := hinf_le
          _ ≤ a * (env x + ε / 2) + b * (env y + ε / 2) :=
              add_le_add (mul_le_mul_of_nonneg_left htx_lt.le ha)
                (mul_le_mul_of_nonneg_left hty_lt.le hb)
          _ = a • env x + b • env y + ε / 2 := by
              simp only [smul_eq_mul]; linear_combination (ε / 2) * hab
          _ ≤ a • env x + b • env y + ε := by linarith
  refine ⟨⟨henv_conv, fun x hx ↦ ?_⟩, fun h hh x hx ↦ ?_⟩
  · change env x ≤ f x
    obtain ⟨w, hw_nn, hw_sum, hcm, hC⟩ := hC_mem_of_P x hx
    have hinf_le : env x ≤ ∑ v ∈ V, w v * f v := csInf_le (hC_bdd x) hC
    have hconc : ∑ v ∈ V, w v * f v ≤ f x := by
      have h1 := ConcaveOn.le_map_sum hf hw_nn hw_sum (fun v hv ↦ subset_convexHull ℝ _ hv)
      simp only [Finset.centerMass, hw_sum, inv_one, one_smul, id_eq, smul_eq_mul] at hcm h1
      rw [hcm] at h1
      exact h1
    exact hinf_le.trans hconc
  · refine le_csInf ?_ fun t ht ↦ ?_
    · obtain ⟨w, -, -, -, hC⟩ := hC_mem_of_P x hx
      exact ⟨_, hC⟩
    · have hV_img : (V.image (fun v ↦ (v, f v)) : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
          (fun v ↦ (v, f v)) '' (V : Set _) := by ext p; simp
      rw [show C_V = convexHull ℝ (V.image (fun v ↦ (v, f v)) : Set _) from by rw [hV_img],
        Finset.convexHull_eq] at ht
      rcases ht with ⟨w, hw_nn, hw_sum, hcm⟩
      have hx_eq : (∑ p ∈ V.image (fun v ↦ (v, f v)), w p • p.1) = x := by
        have h1 := congrArg Prod.fst hcm
        simp only [Finset.centerMass, hw_sum, inv_one, one_smul, id_eq, Prod.fst_sum,
          Prod.smul_fst] at h1
        exact h1
      have ht_eq : (∑ p ∈ V.image (fun v ↦ (v, f v)), w p * p.2) = t := by
        have h2 := congrArg Prod.snd hcm
        simp only [Finset.centerMass, hw_sum, inv_one, one_smul, id_eq, Prod.snd_sum,
          Prod.smul_snd, smul_eq_mul] at h2
        exact h2
      have hjensen := hh.1.map_sum_le (p := Prod.fst) hw_nn hw_sum fun p hp ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        exact subset_convexHull ℝ _ hv
      rw [hx_eq] at hjensen
      simp only [smul_eq_mul] at hjensen
      calc h x ≤ ∑ p ∈ V.image (fun v ↦ (v, f v)), w p * h p.1 := hjensen
        _ ≤ ∑ p ∈ V.image (fun v ↦ (v, f v)), w p * p.2 := by
            refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn p hp)
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
            exact hh.2 v (subset_convexHull ℝ _ hv)
        _ = t := ht_eq

/-- **Section 2 Step 1 (Concave triangle affine envelope, line 212)**: for any concave function `f`
on a non-degenerate triangle `T = convexHull ℝ {v₁, v₂, v₃}`, there exists an affine function
`l(x) = α x₀ + β x₁ + γ` agreeing with `f` at `v₁, v₂, v₃` which is the convex envelope of `f` on
`T`. -/
theorem isConvexEnvelopeOn_concave_triangle_affine
    {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)} (hdet : triangleDet v₁ v₂ v₃ ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ConcaveOn ℝ (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))) f) :
    ∃ α β γ : ℝ,
      let l : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ α * x 0 + β * x 1 + γ
      l v₁ = f v₁ ∧ l v₂ = f v₂ ∧ l v₃ = f v₃ ∧
      Convex.IsConvexEnvelopeOn (convexHull ℝ ({v₁, v₂, v₃} : Set _)) f l := by
  let D : ℝ := triangleDet v₁ v₂ v₃
  have hD_eq : (v₂ 0 - v₁ 0) * (v₃ 1 - v₁ 1) - (v₃ 0 - v₁ 0) * (v₂ 1 - v₁ 1) = D := by
    dsimp only [D]; rw [triangleDet_apply]; ring
  have hD_ne : D ≠ 0 := hdet
  let df₂ : ℝ := f v₂ - f v₁
  let df₃ : ℝ := f v₃ - f v₁
  let α : ℝ := (df₂ * (v₃ 1 - v₁ 1) - df₃ * (v₂ 1 - v₁ 1)) / D
  let β : ℝ := ((v₂ 0 - v₁ 0) * df₃ - (v₃ 0 - v₁ 0) * df₂) / D
  let γ : ℝ := f v₁ - α * v₁ 0 - β * v₁ 1
  refine ⟨α, β, γ, ?_⟩
  intro l
  have hl1 : l v₁ = f v₁ := by dsimp only [l, γ]; ring
  have hl2 : l v₂ = f v₂ := by
    dsimp only [l, γ]
    have hdiff : α * v₂ 0 + β * v₂ 1 + (f v₁ - α * v₁ 0 - β * v₁ 1) - f v₂ =
        α * (v₂ 0 - v₁ 0) + β * (v₂ 1 - v₁ 1) - df₂ := by dsimp only [df₂]; ring
    have hlin : α * (v₂ 0 - v₁ 0) + β * (v₂ 1 - v₁ 1) = df₂ := by
      dsimp only [α, β]; field_simp [hD_ne]; linear_combination df₂ * hD_eq
    linarith
  have hl3 : l v₃ = f v₃ := by
    dsimp only [l, γ]
    have hdiff : α * v₃ 0 + β * v₃ 1 + (f v₁ - α * v₁ 0 - β * v₁ 1) - f v₃ =
        α * (v₃ 0 - v₁ 0) + β * (v₃ 1 - v₁ 1) - df₃ := by dsimp only [df₃]; ring
    have hlin : α * (v₃ 0 - v₁ 0) + β * (v₃ 1 - v₁ 1) = df₃ := by
      dsimp only [α, β]; field_simp [hD_ne]; linear_combination df₃ * hD_eq
    linarith
  have mem_triple : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ convexHull ℝ ({v₁, v₂, v₃} : Set _) →
      ∃ w₁ w₂ w₃ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
        w₁ • v₁ + w₂ • v₂ + w₃ • v₃ = x := fun x hx ↦ by
    rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, mem_convexJoin] at hx
    rcases hx with ⟨_, rfl, z, ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩, a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
    refine ⟨a₁, b₁ * a₂, b₁ * b₂, ha₁, mul_nonneg hb₁ ha₂, mul_nonneg hb₁ hb₂,
      by linear_combination b₁ * hab₂ + hab₁, by simp only [smul_add, mul_smul, add_assoc]⟩
  refine ⟨hl1, hl2, hl3, ⟨⟨?_, fun x hx ↦ ?_⟩, fun h hh x hx ↦ ?_⟩⟩
  · refine ⟨convex_convexHull ℝ _, fun x _ y _ p q _ _ hpq ↦ ?_⟩
    dsimp only [l]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact (show α * (p * x 0 + q * y 0) + β * (p * x 1 + q * y 1) + γ =
      p * (α * x 0 + β * x 1 + γ) + q * (α * y 0 + β * y 1 + γ) by
      linear_combination -γ * hpq).le
  · rcases mem_triple x hx with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    have hl_comb : l (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) = w₁ * f v₁ + w₂ * f v₂ + w₃ * f v₃ := by
      dsimp only [l]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination w₁ * hl1 + w₂ * hl2 + w₃ * hl3 - γ * hsum
    rw [hl_comb]
    let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![v₁, v₂, v₃]
    let w : Fin 3 → ℝ := ![w₁, w₂, w₃]
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ ↦ by
      fin_cases i <;> assumption
    have hw_sum : ∑ i : Fin 3, w i = 1 := by rw [Fin.sum_univ_three]; exact hsum
    have hp_mem : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        p i ∈ convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2))) := fun i _ ↦ by
      refine subset_convexHull ℝ _ ?_
      fin_cases i <;> simp [p]
    have hc := ConcaveOn.le_map_sum hf (t := Finset.univ) (w := w) (p := p)
      hw_nn hw_sum hp_mem
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hc
    have hw0 : w 0 = w₁ := rfl; have hw1 : w 1 = w₂ := rfl; have hw2 : w 2 = w₃ := rfl
    have hp0 : p 0 = v₁ := rfl; have hp1 : p 1 = v₂ := rfl; have hp2 : p 2 = v₃ := rfl
    rw [hw0, hw1, hw2, hp0, hp1, hp2] at hc
    simp only [smul_eq_mul] at hc
    simpa only [add_assoc] using hc
  · rcases mem_triple x hx with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    have hl_comb : l (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) = w₁ * f v₁ + w₂ * f v₂ + w₃ * f v₃ := by
      dsimp only [l]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination w₁ * hl1 + w₂ * hl2 + w₃ * hl3 - γ * hsum
    rw [hl_comb]
    let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![v₁, v₂, v₃]
    let w : Fin 3 → ℝ := ![w₁, w₂, w₃]
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ ↦ by
      fin_cases i <;> assumption
    have hw_sum : ∑ i : Fin 3, w i = 1 := by rw [Fin.sum_univ_three]; exact hsum
    have hp_mem : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        p i ∈ convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2))) := fun i _ ↦ by
      refine subset_convexHull ℝ _ ?_
      fin_cases i <;> simp [p]
    have hj := hh.le_sum_of_convexComb (s := Finset.univ) (w := w) (p := p)
      hw_nn hw_sum hp_mem
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hj
    have hw0 : w 0 = w₁ := rfl; have hw1 : w 1 = w₂ := rfl; have hw2 : w 2 = w₃ := rfl
    have hp0 : p 0 = v₁ := rfl; have hp1 : p 1 = v₂ := rfl; have hp2 : p 2 = v₃ := rfl
    rw [hw0, hw1, hw2, hp0, hp1, hp2] at hj
    exact hj.trans (by
      have hv₁ := hh.2 v₁ (subset_convexHull ℝ _ (by simp))
      have hv₂ := hh.2 v₂ (subset_convexHull ℝ _ (by simp))
      have hv₃ := hh.2 v₃ (subset_convexHull ℝ _ (by simp))
      nlinarith)

end Section2Regularity

/-! ### 2. Section 3 Remaining Table 1 and Table 2 Witnesses (lines 270–308) -/

section Section3Witnesses

/-- Concrete affine function from Table 1, Pieces 1–3 (lines 271–273):
$(s_0, s_1) \mapsto 2 s_0$. -/
theorem isAffinePlanarFun_table1_piece1 :
    IsAffinePlanarFun (fun s : EuclideanSpace ℝ (Fin 2) ↦ 2 * s 0) :=
  isAffinePlanarFun_iff.mpr ⟨2, 0, 0, by ext s; simp [planarQuad_apply]⟩

/-- Concrete affine function from Table 1, Piece 5 (line 275):
$(s_0, s_1) \mapsto s_0 + s_1 - 1$. -/
theorem isAffinePlanarFun_table1_piece5 :
    IsAffinePlanarFun (fun s : EuclideanSpace ℝ (Fin 2) ↦ s 0 + s 1 - 1) :=
  isAffinePlanarFun_iff.mpr ⟨1, 1, -1, by ext s; simp [planarQuad_apply]; ring⟩

/-- Concrete Type 1 conjugate piece witness from Table 1, Piece 6 (lines 245 & 276):
$(s_0, s_1) \mapsto 2 s_0 + s_1 - 2$ on $\{s \mid 1 \le s_0 \land 2 \le s_1\}$. -/
theorem isConjugatePieceType1_table1_piece6 :
    IsConjugatePieceType1 (fun s : EuclideanSpace ℝ (Fin 2) ↦ 2 * s 0 + s 1 - 2)
      {s : EuclideanSpace ℝ (Fin 2) | 1 ≤ s 0 ∧ 2 ≤ s 1} := by
  rw [isConjugatePieceType1_iff]
  refine ⟨isAffinePlanarFun_iff.mpr ⟨2, 1, -2, by ext s; simp [planarQuad_apply]; ring⟩, ?_⟩
  convert TauCeti.isConvexPolyhedron_setOf_forall
    ![affPlanarBE (-1) 0 1, affPlanarBE 0 (-1) 2] using 1
  ext s
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, affPlanarBE_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Concrete parabolic function from Table 2, Piece 2 (line 305):
$\frac{1}{28} s_0^2 + \frac{1}{2} s_0 s_1 + \frac{2}{7} s_0 + \frac{7}{4} s_1^2 - 2 s_1 +
\frac{4}{7}$. -/
theorem isParabolicFun_table2_piece2 :
    IsParabolicFun (fun s : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 28 : ℝ) * (s 0) ^ 2 + (1 / 2 : ℝ) * s 0 * s 1 + (2 / 7 : ℝ) * s 0 +
        (7 / 4 : ℝ) * (s 1) ^ 2 - 2 * s 1 + 4 / 7) := by
  rw [isParabolicFun_iff]
  refine ⟨1 / 28, 1 / 2, 7 / 4, 2 / 7, -2, 4 / 7, by norm_num, by norm_num, by norm_num, ?_⟩
  ext s; simp only [planarQuad_apply]; ring

/-- Concrete Type 4 conjugate piece witness from Table 2, Piece 1 (lines 248 & 304):
$\frac{1}{8} s_0^2 + \frac{1}{2} s_0 s_1 + s_0 + \frac{1}{2} s_1^2 - 2 s_1 + 2$ on
$\{s \mid -4 \le s_0 + 2 s_1 \le 4 \land s_1 \le 3\}$. -/
theorem isConjugatePieceType4_table2_piece1 :
    IsConjugatePieceType4
      (fun s : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 8 : ℝ) * (s 0) ^ 2 + (1 / 2 : ℝ) * s 0 * s 1 + (1 / 2 : ℝ) * (s 1) ^ 2 +
          s 0 - 2 * s 1 + 2)
      {s : EuclideanSpace ℝ (Fin 2) | -4 ≤ s 0 + 2 * s 1 ∧ s 0 + 2 * s 1 ≤ 4 ∧ s 1 ≤ 3} := by
  rw [isConjugatePieceType4_iff]
  refine ⟨isParabolicFun_iff.mpr ⟨1 / 8, 1 / 2, 1 / 2, 1, -2, 2, by norm_num, by norm_num,
      by norm_num, by ext s; simp only [planarQuad_apply]; ring⟩,
    ?_, vec2 1 2, vec2 0 1, -4, 4, 3, ?_, ?_, by simp only [vec2_zero, vec2_one]; norm_num,
    by norm_num, ?_⟩
  · convert TauCeti.isConvexPolyhedron_setOf_forall
      ![affPlanarBE (-1) (-2) (-4), affPlanarBE 1 2 (-4), affPlanarBE 0 1 (-3)] using 1
    ext s
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
      Matrix.cons_val_zero, Matrix.cons_val_succ, affPlanarBE_apply]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  · intro h0
    have h00 : (vec2 1 2) 0 = 0 := by rw [h0]; rfl
    simp at h00
  · intro h0
    have h01 : (vec2 0 1) 1 = 0 := by rw [h0]; rfl
    simp at h01
  · ext s; simp [inner_vec2]

end Section3Witnesses

/-! ### 3. Section 5 Conjugate Cases 1–4 and Theorem `\label{t:bi}` (lines 559–648) -/

section Section5Cases

/-- On any vertical line $x_0 = c$, `bilinearProd` reduces to the affine function
$(x_0, x_1) \mapsto c x_1$ (Section 5, line 559). -/
theorem affineOn_vertical_bilinearProd (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = c) :
    bilinearProd x = c * x 1 := by
  rw [bilinearProd_apply, hx]

/-- **Section 5 Case 1 (Vertices, `\eqref{eq:vexpr}`, lines 598–610)**: for any globally convex
differentiable function `q` with gradient `g` at `v ∈ P` (covering all piece types 1–4), if
`s - g ∈ convexNormalCone P v`, then the conjugate of `q + charIndicator P` at `s` equals the
affine function `s 0 * v 0 + s 1 * v 1 - q v`. -/
theorem fenchelConjugate_convex_add_charIndicator_of_sub_grad_mem_convexNormalCone
    {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq_conv : ConvexOn ℝ Set.univ q)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {v g s : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ P) (hg : HasGradientAt q g v) (hcone : s - g ∈ convexNormalCone P v) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (q x : EReal) + charIndicator P x) s =
      ((s 0 * v 0 + s 1 * v 1 - q v : ℝ) : EReal) := by
  have hmem : s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (q x : EReal) + charIndicator P x) v := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨?_, ?_, fun x ↦ ?_⟩
    · rw [charIndicator_of_mem hv, add_zero]; exact EReal.coe_ne_bot _
    · rw [charIndicator_of_mem hv, add_zero]; exact EReal.coe_ne_top _
    · by_cases hx : x ∈ P
      · rw [charIndicator_of_mem hv, charIndicator_of_mem hx, add_zero, add_zero,
          innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hgrad_le : inner ℝ g (x - v) ≤ q x - q v := by
          by_contra hlt
          push Not at hlt
          by_cases hxv : x = v
          · subst hxv; simp at hlt
          · have hnorm_pos : 0 < ‖x - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxv)
            let d : ℝ := inner ℝ g (x - v) - (q x - q v)
            have hd_pos : 0 < d := sub_pos.mpr hlt
            let ε : ℝ := d / (2 * ‖x - v‖)
            have hε_pos : 0 < ε := div_pos hd_pos (by positivity)
            obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
              ((hasGradientAt_iff_isLittleO.mp hg).def hε_pos)
            let t : ℝ := min (1 / 2) (δ / (2 * ‖x - v‖))
            have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
            have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
            let y : EuclideanSpace ℝ (Fin 2) := v + t • (x - v)
            have hconv_y : q y - q v ≤ t * (q x - q v) := by
              have h := hq_conv.2 (Set.mem_univ v) (Set.mem_univ x) (sub_nonneg.mpr ht_le1)
                ht_pos.le (by ring)
              simp only [smul_eq_mul] at h
              have heq : (1 - t) • v + t • x = y := by
                ext i; simp only [y, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
                ring
              rw [heq] at h; linarith
            have hy_dist : dist y v < δ := by
              rw [dist_eq_norm, show y - v = t • (x - v) by simp [y], norm_smul,
                Real.norm_of_nonneg ht_pos.le]
              calc t * ‖x - v‖ ≤ (δ / (2 * ‖x - v‖)) * ‖x - v‖ :=
                    mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
                _ = δ / 2 := by field_simp [hnorm_pos.ne']
                _ < δ := half_lt_self hδ_pos
            have herr := hball hy_dist
            rw [Real.norm_eq_abs, show y - v = t • (x - v) by simp [y], real_inner_smul_right,
              norm_smul, Real.norm_of_nonneg ht_pos.le] at herr
            have herr_lo := (abs_le.mp herr).1
            have hbound : -ε * (t * ‖x - v‖) = -(t * d / 2) := by
              dsimp only [ε]; field_simp [hnorm_pos.ne']
            rw [neg_mul] at hbound
            have htd : t * d / 2 ≤ 0 := by nlinarith [mul_pos ht_pos hd_pos]
            linarith [div_pos (mul_pos ht_pos hd_pos) (by norm_num : (0 : ℝ) < 2)]
        have hnorm := (mem_convexNormalCone_iff.mp hcone).2 x hx
        rw [inner_sub_left] at hnorm
        rw [real_inner_comm s (x - v)]
        linarith
      · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
  rw [TauCeti.mem_subdifferential_iff] at hmem
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · by_cases hxP : x ∈ P
    · have hx := hmem.2.2 x
      rw [charIndicator_of_mem hv, charIndicator_of_mem hxP, add_zero, add_zero,
        innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
      rw [charIndicator_of_mem hxP, add_zero, innerₗ_apply_apply, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      rw [inner_sub_left, inner_vec2, inner_vec2] at hx
      rw [inner_vec2]
      linarith
    · rw [charIndicator_of_notMem hxP, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  · refine le_trans ?_ (le_iSup (fun x ↦
      ((innerₗ (EuclideanSpace ℝ (Fin 2)) x s : ℝ) : EReal) -
        ((q x : EReal) + charIndicator P x)) v)
    rw [charIndicator_of_mem hv, add_zero, innerₗ_apply_apply, inner_vec2, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    linarith

private lemma parabolic_arc_point_coord_identity {m q x₁ y₁ : ℝ} (hm : m ≠ 0)
    (hy₁ : y₁ ≠ m * x₁ + q) {s : EuclideanSpace ℝ (Fin 2)}
    (hs : oneConvexParabolaPoly m q x₁ y₁ s = 0) :
    let u := s 0 + m * s 1 - q
    s 1 = (u ^ 2 - 4 * m * x₁ * u - 4 * m * x₁ * (q - y₁)) / (4 * m * (y₁ - m * x₁ - q)) ∧
    s 0 = q + u - m * s 1 := by
  intro u
  have hy₁_sub : y₁ - m * x₁ - q ≠ 0 := by intro h; apply hy₁; linarith
  have hm4y : 4 * m * (y₁ - m * x₁ - q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hm) hy₁_sub
  refine ⟨?_, by dsimp only [u]; ring⟩
  apply mul_right_cancel₀ hm4y
  rw [div_mul_cancel₀ _ hm4y]
  rw [oneConvexParabolaPoly_apply] at hs
  dsimp only [u]
  linear_combination hs

private lemma parabolic_arc_objective_vertex_form {m q x₁ y₁ : ℝ} (hm : m ≠ 0)
    (hy₁ : y₁ ≠ m * x₁ + q) {x s : EuclideanSpace ℝ (Fin 2)}
    (hden : -m * x 0 + x 1 - y₁ + m * x₁ ≠ 0)
    (hs : oneConvexParabolaPoly m q x₁ y₁ s = 0) :
    let D := -m * x 0 + x 1 - y₁ + m * x₁
    let K := 4 * m * (y₁ - m * x₁ - q)
    let u := s 0 + m * s 1 - q
    let u_star := 2 * m * (x 1 * x₁ + q * x 0 - q * x₁ - x 0 * y₁) / D
    x 0 * s 0 + x 1 * s 1 - bilinearEdgeConjParabolic m q s =
      bilinearRationalRaw m q x₁ y₁ x + (D / K) * (u - u_star) ^ 2 := by
  intro D K u u_star
  obtain ⟨hs1, hs0⟩ := parabolic_arc_point_coord_identity hm hy₁ hs
  have hy₁_sub : y₁ - m * x₁ - q ≠ 0 := by intro h; apply hy₁; linarith
  have hK_ne : K ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hm) hy₁_sub
  have hlin : x₁ * s 0 + y₁ * s 1 - x₁ * y₁ = bilinearEdgeConjParabolic m q s := by
    have h4 := oneConvexParabolaPoly_eq_four_mul_sub q x₁ y₁ hm s
    rw [hs] at h4
    linarith [(mul_eq_zero.mp h4.symm).resolve_left (mul_ne_zero (by norm_num) hm)]
  rw [← hlin, bilinearRationalRaw_apply]
  have hstep : x 0 * s 0 + x 1 * s 1 - (x₁ * s 0 + y₁ * s 1 - x₁ * y₁) =
      (x 0 - x₁) * (q + u) + D * s 1 + x₁ * y₁ := by
    dsimp only [u, D]; linear_combination (m * (x 0 - x₁)) * hs0
  rw [hstep]
  apply mul_right_cancel₀ hK_ne
  apply mul_right_cancel₀ hden
  have huD : u_star * D = 2 * m * (x 1 * x₁ + q * x 0 - q * x₁ - x 0 * y₁) :=
    div_mul_cancel₀ _ hden
  have hs1_eq : s 1 * K = u ^ 2 - 4 * m * x₁ * u - 4 * m * x₁ * (q - y₁) := by
    rw [hs1]; exact div_mul_cancel₀ _ hK_ne
  have hden_def : -m * x 0 + x 1 - y₁ + m * x₁ = D := rfl
  rw [hden_def, add_mul (_ / D), add_mul (_ / D * K), mul_right_comm (_ / D) K D]
  have h1 : (-m * y₁ * x 0 ^ 2 + q * x 0 * x 1 + x₁ * x 1 ^ 2 + (-q * y₁ + m * x₁ * y₁) * x 0 +
      (-q * x₁ - x₁ * y₁) * x 1 + q * x₁ * y₁) / D * D * K =
      K * (-m * y₁ * x 0 ^ 2 + q * x 0 * x 1 + x₁ * x 1 ^ 2 + (-q * y₁ + m * x₁ * y₁) * x 0 +
        (-q * x₁ - x₁ * y₁) * x 1 + q * x₁ * y₁) := by
    rw [div_mul_cancel₀ _ hden]; ring
  have h2 : (D / K * (u - u_star) ^ 2 * K) * D = (u * D - u_star * D) ^ 2 := by
    rw [mul_right_comm (D / K) _ K, div_mul_cancel₀ _ hK_ne]
    ring
  rw [h1, h2, huD]
  calc (((x 0 - x₁) * (q + u) + D * s 1 + x₁ * y₁) * K) * D
      = ((x 0 - x₁) * (q + u) + x₁ * y₁) * K * D + (s 1 * K) * D ^ 2 := by ring
    _ = ((x 0 - x₁) * (q + u) + x₁ * y₁) * K * D +
          (u ^ 2 - 4 * m * x₁ * u - 4 * m * x₁ * (q - y₁)) * D ^ 2 := by rw [hs1_eq]
    _ = K * (-m * y₁ * x 0 ^ 2 + q * x 0 * x 1 + x₁ * x 1 ^ 2 + (-q * y₁ + m * x₁ * y₁) * x 0 +
          (-q * x₁ - x₁ * y₁) * x 1 + q * x₁ * y₁) +
          (u * D - 2 * m * (x 1 * x₁ + q * x 0 - q * x₁ - x 0 * y₁)) ^ 2 := by
        dsimp only [D, K]; ring

/-- **Section 5 Case 2 (Edge: parabolic, Function: parabolic, `\eqref{eq:cexpr}`, lines 612–634)**:
along the parabolic arc $\{s \mid \mathrm{oneConvexParabolaPoly}(m, q, x_1, y_1, s) = 0 \land
u_l \le s_0 + m s_1 - q \le u_r\}$, when $D / K < 0$ ($D = -m x_0 + x_1' - y_1 + m x_1$,
$K = 4 m (y_1 - m x_1 - q)$) and the stationary parameter $u^\star(x) \in [u_l, u_r]$, the
conjugate of `bilinearEdgeConjParabolic m q` restricted to the arc equals
`bilinearRationalRaw m q x₁ y₁ x`. -/
theorem fenchelConjugate_parabolicArc_parabolic_eq {m q x₁ y₁ u_l u_r : ℝ}
    (hm : m ≠ 0) (hy₁ : y₁ ≠ m * x₁ + q) (x : EuclideanSpace ℝ (Fin 2))
    (hDK_neg : (-m * x 0 + x 1 - y₁ + m * x₁) / (4 * m * (y₁ - m * x₁ - q)) < 0)
    (hu_lo : u_l ≤ 2 * m * (x 1 * x₁ + q * x 0 - q * x₁ - x 0 * y₁) /
      (-m * x 0 + x 1 - y₁ + m * x₁))
    (hu_hi : 2 * m * (x 1 * x₁ + q * x 0 - q * x₁ - x 0 * y₁) /
      (-m * x 0 + x 1 - y₁ + m * x₁) ≤ u_r) :
    let arc : Set (EuclideanSpace ℝ (Fin 2)) :=
      {s | oneConvexParabolaPoly m q x₁ y₁ s = 0 ∧
        u_l ≤ s 0 + m * s 1 - q ∧ s 0 + m * s 1 - q ≤ u_r}
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun s ↦ (bilinearEdgeConjParabolic m q s : EReal) + charIndicator arc s) x =
      (bilinearRationalRaw m q x₁ y₁ x : EReal) := by
  intro arc
  have hden : -m * x 0 + x 1 - y₁ + m * x₁ ≠ 0 := by
    intro h0; rw [h0, zero_div] at hDK_neg; exact lt_irrefl 0 hDK_neg
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun s ↦ ?_) ?_
  · by_cases hs : s ∈ arc
    · have hparab : oneConvexParabolaPoly m q x₁ y₁ s = 0 := hs.1
      rw [charIndicator_of_mem hs, add_zero, innerₗ_apply_apply, real_inner_comm, inner_vec2,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rw [parabolic_arc_objective_vertex_form hm hy₁ hden hparab]
      nlinarith [sq_nonneg ((s 0 + m * s 1 - q) -
        2 * m * (x 1 * x₁ + q * x 0 - q * x₁ - x 0 * y₁) / (-m * x 0 + x 1 - y₁ + m * x₁))]
    · rw [charIndicator_of_notMem hs, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  · let D : ℝ := -m * x 0 + x 1 - y₁ + m * x₁
    let u_star : ℝ := 2 * m * (x 1 * x₁ + q * x 0 - q * x₁ - x 0 * y₁) / D
    let s₁ : ℝ := (u_star ^ 2 - 4 * m * x₁ * u_star - 4 * m * x₁ * (q - y₁)) /
      (4 * m * (y₁ - m * x₁ - q))
    let s₀ : ℝ := q + u_star - m * s₁
    let s_star : EuclideanSpace ℝ (Fin 2) := vec2 s₀ s₁
    obtain ⟨hparab, -, hid⟩ := parabolicEdge_conjugate_rational_identity hm hy₁ x hden
    have hs_u : s_star 0 + m * s_star 1 - q = u_star := by
      dsimp only [s_star]; rw [vec2_zero, vec2_one]; dsimp only [s₀]; ring
    have hs_mem : s_star ∈ arc := ⟨hparab, hs_u ▸ hu_lo, hs_u ▸ hu_hi⟩
    refine le_trans ?_ (le_iSup (fun s ↦
      ((innerₗ (EuclideanSpace ℝ (Fin 2)) s x : ℝ) : EReal) -
        ((bilinearEdgeConjParabolic m q s : EReal) + charIndicator arc s)) s_star)
    rw [charIndicator_of_mem hs_mem, add_zero, innerₗ_apply_apply, real_inner_comm, inner_vec2,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact hid.ge

/-- **Section 5 Case 3 (Edge: parabolic, Function: linear, `\eqref{eq:cexpr}`, lines 636–638)**:
along the same parabolic arc, the Type 2 affine function $s \mapsto x_1 s_0 + y_1 s_1 - x_1 y_1$
agrees identically with `bilinearEdgeConjParabolic m q` (`oneConvexParabolaPoly_eq_four_mul_sub`),
so its conjugate restricted to the arc also equals `bilinearRationalRaw m q x₁ y₁ x`. -/
theorem fenchelConjugate_parabolicArc_linear_eq {m q x₁ y₁ u_l u_r : ℝ}
    (hm : m ≠ 0) (hy₁ : y₁ ≠ m * x₁ + q) (x : EuclideanSpace ℝ (Fin 2))
    (hDK_neg : (-m * x 0 + x 1 - y₁ + m * x₁) / (4 * m * (y₁ - m * x₁ - q)) < 0)
    (hu_lo : u_l ≤ 2 * m * (x 1 * x₁ + q * x 0 - q * x₁ - x 0 * y₁) /
      (-m * x 0 + x 1 - y₁ + m * x₁))
    (hu_hi : 2 * m * (x 1 * x₁ + q * x 0 - q * x₁ - x 0 * y₁) /
      (-m * x 0 + x 1 - y₁ + m * x₁) ≤ u_r) :
    let arc : Set (EuclideanSpace ℝ (Fin 2)) :=
      {s | oneConvexParabolaPoly m q x₁ y₁ s = 0 ∧
        u_l ≤ s 0 + m * s 1 - q ∧ s 0 + m * s 1 - q ≤ u_r}
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun s ↦ ((x₁ * s 0 + y₁ * s 1 - x₁ * y₁ : ℝ) : EReal) + charIndicator arc s) x =
      (bilinearRationalRaw m q x₁ y₁ x : EReal) := by
  intro arc
  have hfun : (fun s : EuclideanSpace ℝ (Fin 2) ↦
      ((x₁ * s 0 + y₁ * s 1 - x₁ * y₁ : ℝ) : EReal) + charIndicator arc s) =
      fun s ↦ (bilinearEdgeConjParabolic m q s : EReal) + charIndicator arc s := by
    ext s
    by_cases hs : s ∈ arc
    · have h4 := oneConvexParabolaPoly_eq_four_mul_sub q x₁ y₁ hm s
      rw [hs.1] at h4
      have heq : x₁ * s 0 + y₁ * s 1 - x₁ * y₁ = bilinearEdgeConjParabolic m q s := by
        linarith [(mul_eq_zero.mp h4.symm).resolve_left (mul_ne_zero (by norm_num) hm)]
      rw [charIndicator_of_mem hs, add_zero, add_zero, heq]
    · rw [charIndicator_of_notMem hs, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  rw [hfun]
  exact fenchelConjugate_parabolicArc_parabolic_eq hm hy₁ x hDK_neg hu_lo hu_hi

/-- Conjugate parabolic quadratic obtained by minimizing a planar quadratic
`planarQuad a b c d e f₀` along a non-kernel linear edge $s_1 = m s_0 + q_0$
(`a + b * m + c * m^2 > 0`). -/
noncomputable def case4ParabolicConj (a b c d e f₀ m q₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let A := a + b * m + c * m ^ 2
  (x 0 + m * x 1 - (b * q₀ + 2 * c * m * q₀ + d + e * m)) ^ 2 / (4 * A) +
    q₀ * x 1 - (c * q₀ ^ 2 + e * q₀ + f₀)

/-- Definitional unfolding of `Papers.arxiv_2609_19343.case4ParabolicConj`. -/
theorem case4ParabolicConj_def (a b c d e f₀ m q₀ : ℝ) :
    case4ParabolicConj a b c d e f₀ m q₀ = fun x : EuclideanSpace ℝ (Fin 2) ↦
      let A := a + b * m + c * m ^ 2
      (x 0 + m * x 1 - (b * q₀ + 2 * c * m * q₀ + d + e * m)) ^ 2 / (4 * A) +
        q₀ * x 1 - (c * q₀ ^ 2 + e * q₀ + f₀) := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.case4ParabolicConj` at `x`. -/
@[simp, grind =]
theorem case4ParabolicConj_apply (a b c d e f₀ m q₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    case4ParabolicConj a b c d e f₀ m q₀ x =
      let A := a + b * m + c * m ^ 2
      (x 0 + m * x 1 - (b * q₀ + 2 * c * m * q₀ + d + e * m)) ^ 2 / (4 * A) +
        q₀ * x 1 - (c * q₀ ^ 2 + e * q₀ + f₀) := (rfl)

private lemma fenchelConjugate_parabolicFun_linear_set_eq {a b c d e f₀ m q₀ : ℝ}
    {I : Set ℝ} (hA : 0 < a + b * m + c * m ^ 2) (x : EuclideanSpace ℝ (Fin 2))
    (ht_star : (x 0 + m * x 1 - (b * q₀ + 2 * c * m * q₀ + d + e * m)) /
      (2 * (a + b * m + c * m ^ 2)) ∈ I) :
    let edge : Set (EuclideanSpace ℝ (Fin 2)) := {s | s 0 ∈ I ∧ s 1 = m * s 0 + q₀}
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun s ↦ (planarQuad a b c d e f₀ s : EReal) + charIndicator edge s) x =
      (case4ParabolicConj a b c d e f₀ m q₀ x : EReal) := by
  intro edge
  let A : ℝ := a + b * m + c * m ^ 2
  let K₁ : ℝ := b * q₀ + 2 * c * m * q₀ + d + e * m
  let t_star : ℝ := (x 0 + m * x 1 - K₁) / (2 * A)
  have hAne : A ≠ 0 := hA.ne'
  have hobj_id : ∀ t : ℝ,
      t * x 0 + (m * t + q₀) * x 1 - planarQuad a b c d e f₀ (vec2 t (m * t + q₀)) =
        case4ParabolicConj a b c d e f₀ m q₀ x - A * (t - t_star) ^ 2 := fun t ↦ by
    rw [planarQuad_apply, vec2_zero, vec2_one, case4ParabolicConj_apply]
    change t * x 0 + (m * t + q₀) * x 1 -
        (a * t ^ 2 + b * t * (m * t + q₀) + c * (m * t + q₀) ^ 2 + d * t + e * (m * t + q₀) + f₀) =
      (x 0 + m * x 1 - K₁) ^ 2 / (4 * A) + q₀ * x 1 - (c * q₀ ^ 2 + e * q₀ + f₀) -
        A * (t - t_star) ^ 2
    dsimp only [t_star]
    field_simp [hAne]
    dsimp only [A, K₁]
    ring
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun s ↦ ?_) ?_
  · by_cases hs : s ∈ edge
    · have hs1 : s 1 = m * s 0 + q₀ := hs.2
      rw [charIndicator_of_mem hs, add_zero, innerₗ_apply_apply, real_inner_comm, inner_vec2,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hs_vec : s = vec2 (s 0) (m * s 0 + q₀) := ext_vec2 (by simp) (by simp [hs1])
      have hsub : x 0 * s 0 + x 1 * s 1 - planarQuad a b c d e f₀ s =
          s 0 * x 0 + (m * s 0 + q₀) * x 1 -
            planarQuad a b c d e f₀ (vec2 (s 0) (m * s 0 + q₀)) := by
        have hp : planarQuad a b c d e f₀ s =
            planarQuad a b c d e f₀ (vec2 (s 0) (m * s 0 + q₀)) := congrArg _ hs_vec
        rw [hp, hs1]
        ring
      rw [hsub, hobj_id (s 0)]
      nlinarith [mul_nonneg hA.le (sq_nonneg (s 0 - t_star))]
    · rw [charIndicator_of_notMem hs, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  · let s_star : EuclideanSpace ℝ (Fin 2) := vec2 t_star (m * t_star + q₀)
    have hs_mem : s_star ∈ edge := ⟨ht_star, rfl⟩
    refine le_trans ?_ (le_iSup (fun s ↦
      ((innerₗ (EuclideanSpace ℝ (Fin 2)) s x : ℝ) : EReal) -
        ((planarQuad a b c d e f₀ s : EReal) + charIndicator edge s)) s_star)
    rw [charIndicator_of_mem hs_mem, add_zero, innerₗ_apply_apply, real_inner_comm, inner_vec2,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    dsimp only [s_star]; rw [vec2_zero, vec2_one]
    have hid := hobj_id t_star
    simp only [sub_self, sq, mul_zero, sub_zero] at hid
    linarith

/-- **Section 5 Case 4 (Edge: linear segment, Function: parabolic, lines 640–642)**: when
`planarQuad a b c d e f₀` is restricted to a segment edge
$\{s \mid t_l \le s_0 \le t_r \land s_1 = m s_0 + q_0\}$ with $A = a + b m + c m^2 > 0$,
whenever the stationary parameter $(x_0 + m x_1 - K_1) / (2 A)$ lies in $[t_l, t_r]$, the
conjugate equals `case4ParabolicConj a b c d e f₀ m q₀ x`. -/
theorem fenchelConjugate_parabolicFun_linear_edge_eq {a b c d e f₀ m q₀ t_l t_r : ℝ}
    (hA : 0 < a + b * m + c * m ^ 2) (x : EuclideanSpace ℝ (Fin 2))
    (ht_lo : t_l ≤ (x 0 + m * x 1 - (b * q₀ + 2 * c * m * q₀ + d + e * m)) /
      (2 * (a + b * m + c * m ^ 2)))
    (ht_hi : (x 0 + m * x 1 - (b * q₀ + 2 * c * m * q₀ + d + e * m)) /
      (2 * (a + b * m + c * m ^ 2)) ≤ t_r) :
    let edge : Set (EuclideanSpace ℝ (Fin 2)) := {s | t_l ≤ s 0 ∧ s 0 ≤ t_r ∧ s 1 = m * s 0 + q₀}
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun s ↦ (planarQuad a b c d e f₀ s : EReal) + charIndicator edge s) x =
      (case4ParabolicConj a b c d e f₀ m q₀ x : EReal) := by
  intro edge
  have hset : edge = {s | s 0 ∈ Set.Icc t_l t_r ∧ s 1 = m * s 0 + q₀} := by
    ext s; simp [edge, Set.mem_Icc, and_assoc]
  rw [hset]
  exact fenchelConjugate_parabolicFun_linear_set_eq (I := Set.Icc t_l t_r) hA x ⟨ht_lo, ht_hi⟩

/-- **Section 5 Case 4 (Edge: linear ray $t_l \le s_0$, Function: parabolic, lines 640–642)**:
when `planarQuad a b c d e f₀` is restricted to the half-line edge
$\{s \mid t_l \le s_0 \land s_1 = m s_0 + q_0\}$ with $A = a + b m + c m^2 > 0$, whenever
$t_l \le (x_0 + m x_1 - K_1) / (2 A)$, the conjugate equals `case4ParabolicConj`. -/
theorem fenchelConjugate_parabolicFun_linear_ray_ge_eq {a b c d e f₀ m q₀ t_l : ℝ}
    (hA : 0 < a + b * m + c * m ^ 2) (x : EuclideanSpace ℝ (Fin 2))
    (ht_lo : t_l ≤ (x 0 + m * x 1 - (b * q₀ + 2 * c * m * q₀ + d + e * m)) /
      (2 * (a + b * m + c * m ^ 2))) :
    let ray : Set (EuclideanSpace ℝ (Fin 2)) := {s | t_l ≤ s 0 ∧ s 1 = m * s 0 + q₀}
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun s ↦ (planarQuad a b c d e f₀ s : EReal) + charIndicator ray s) x =
      (case4ParabolicConj a b c d e f₀ m q₀ x : EReal) :=
  fenchelConjugate_parabolicFun_linear_set_eq (I := Set.Ici t_l) hA x ht_lo

/-- **Section 5 Case 4 (Edge: linear ray $s_0 \le t_r$, Function: parabolic, lines 640–642)**:
when `planarQuad a b c d e f₀` is restricted to the half-line edge
$\{s \mid s_0 \le t_r \land s_1 = m s_0 + q_0\}$ with $A = a + b m + c m^2 > 0$, whenever
$(x_0 + m x_1 - K_1) / (2 A) \le t_r$, the conjugate equals `case4ParabolicConj`. -/
theorem fenchelConjugate_parabolicFun_linear_ray_le_eq {a b c d e f₀ m q₀ t_r : ℝ}
    (hA : 0 < a + b * m + c * m ^ 2) (x : EuclideanSpace ℝ (Fin 2))
    (ht_hi : (x 0 + m * x 1 - (b * q₀ + 2 * c * m * q₀ + d + e * m)) /
      (2 * (a + b * m + c * m ^ 2)) ≤ t_r) :
    let ray : Set (EuclideanSpace ℝ (Fin 2)) := {s | s 0 ≤ t_r ∧ s 1 = m * s 0 + q₀}
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun s ↦ (planarQuad a b c d e f₀ s : EReal) + charIndicator ray s) x =
      (case4ParabolicConj a b c d e f₀ m q₀ x : EReal) :=
  fenchelConjugate_parabolicFun_linear_set_eq (I := Set.Iic t_r) hA x ht_hi

/-- **Section 5 Case 4 (Edge: full line, Function: parabolic, lines 640–642)**: when
`planarQuad a b c d e f₀` is restricted to the full line edge $\{s \mid s_1 = m s_0 + q_0\}$ with
$A = a + b m + c m^2 > 0$, the conjugate equals `case4ParabolicConj` on $\mathbb{R}^2$. -/
theorem fenchelConjugate_parabolicFun_linear_line_eq {a b c d e f₀ m q₀ : ℝ}
    (hA : 0 < a + b * m + c * m ^ 2) (x : EuclideanSpace ℝ (Fin 2)) :
    let line : Set (EuclideanSpace ℝ (Fin 2)) := {s | s 1 = m * s 0 + q₀}
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun s ↦ (planarQuad a b c d e f₀ s : EReal) + charIndicator line s) x =
      (case4ParabolicConj a b c d e f₀ m q₀ x : EReal) := by
  intro line
  have hset : line = {s | s 0 ∈ (Set.univ : Set ℝ) ∧ s 1 = m * s 0 + q₀} := by ext s; simp [line]
  rw [hset]
  exact fenchelConjugate_parabolicFun_linear_set_eq (I := Set.univ) hA x (Set.mem_univ _)

/-- For $m \ne 0$ and $A = a + b m + c m^2 > 0$, `case4ParabolicConj a b c d e f₀ m q₀` is a
parabolic function (`IsParabolicFun`) in `x`. -/
theorem isParabolicFun_case4_linear_edge_conj {a b c d e f₀ m q₀ : ℝ}
    (hm : m ≠ 0) (hA : 0 < a + b * m + c * m ^ 2) :
    IsParabolicFun (case4ParabolicConj a b c d e f₀ m q₀) := by
  let A : ℝ := a + b * m + c * m ^ 2
  let K₁ : ℝ := b * q₀ + 2 * c * m * q₀ + d + e * m
  let K₀ : ℝ := c * q₀ ^ 2 + e * q₀ + f₀
  have hAne : A ≠ 0 := hA.ne'
  rw [isParabolicFun_iff]
  refine ⟨1 / (4 * A), m / (2 * A), m ^ 2 / (4 * A), -K₁ / (2 * A),
    q₀ - m * K₁ / (2 * A), K₁ ^ 2 / (4 * A) - K₀,
    by positivity, div_pos (sq_pos_iff.mpr hm) (by positivity),
    by field_simp [hAne]; ring, ?_⟩
  ext x
  rw [planarQuad_apply, case4ParabolicConj_apply]
  change (x 0 + m * x 1 - K₁) ^ 2 / (4 * A) + q₀ * x 1 - K₀ =
    1 / (4 * A) * x 0 ^ 2 + m / (2 * A) * x 0 * x 1 + m ^ 2 / (4 * A) * x 1 ^ 2 +
      -K₁ / (2 * A) * x 0 + (q₀ - m * K₁ / (2 * A)) * x 1 + (K₁ ^ 2 / (4 * A) - K₀)
  field_simp [hAne]
  ring

/-- The effective domain of `(cePLQFun)**` equals `ceDomain`. -/
theorem effectiveDom_biconjugate_cePLQFun :
    effectiveDom
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) cePLQFun)) = ceDomain := by
  have hbdd1 : Bornology.IsBounded ceTri1 := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨4 * Real.sqrt 2 + 1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases mem_ceTri1_iff.mp hx with ⟨hx0, hx1_lo, hx1_hi⟩
    have h4 : (0 : ℝ) ≤ 4 + x 0 := by linarith
    have hx0_abs : |x 0| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hx1_abs : |x 1| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hnorm_sq : ‖x‖ ^ 2 ≤ 32 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs (x 0), sq_abs (x 1)]
    have hrhs_pos : 0 ≤ 4 * Real.sqrt 2 + 1 := by positivity
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq hrhs_pos]
    exact Real.sqrt_le_sqrt (hnorm_sq.trans (by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]))
  have hbdd2 : Bornology.IsBounded ceTri2 := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨5, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases mem_ceTri2_iff.mp hx with ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi⟩
    have hnorm_sq : ‖x‖ ^ 2 ≤ 25 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_le_sqrt (hnorm_sq.trans (by norm_num))
  have hsub := isPolyhedralSubdivision_biconjugate_of_bounded_PLQ
    (m := 2) (R := ![ceTri1, ceTri2]) (Q := ![symmCLMBE 2 0 2, symmCLMBE 0 0 2])
    (q := ![0, vec2 (-10) 0]) (κ := ![0, 0]) (f := cePLQFun)
    (fun i ↦ by
      fin_cases i
      · exact isConvexPolyhedron_ceTri1
      · exact isConvexPolyhedron_ceTri2)
    (fun i ↦ by
      fin_cases i
      · exact hbdd1
      · exact hbdd2)
    (fun x ↦ by
      have hiInf : (⨅ i : Fin 2, ((quadAffineFun (![symmCLMBE 2 0 2, symmCLMBE 0 0 2] i)
          (![0, vec2 (-10) 0] i) (![0, 0] i) x : EReal) +
          charIndicator (![ceTri1, ceTri2] i) x)) =
          min ((quadAffineFun (symmCLMBE 2 0 2) 0 0 x : EReal) + charIndicator ceTri1 x)
            ((quadAffineFun (symmCLMBE 0 0 2) (vec2 (-10) 0) 0 x : EReal) +
              charIndicator ceTri2 x) := by
        refine le_antisymm (le_min (iInf_le _ 0) (iInf_le _ 1)) (le_iInf fun i ↦ ?_)
        fin_cases i
        · exact min_le_left _ _
        · exact min_le_right _ _
      rw [hiInf, cePLQFun_apply]
      congr 2 <;>
        · rw [quadAffineFun_apply, symmCLMBE_apply, inner_vec2, inner_vec2]
          simp only [vec2_zero, vec2_one, PiLp.zero_apply, EReal.coe_eq_coe_iff]; ring)
    isProper_cePLQFun
  rcases hsub with ⟨hdom2, -, -⟩
  rw [hdom2, effectiveDom_cePLQFun, isConvexPolyhedron_ceDomain.convex.convexHull_eq]

/-- **Case 2 Disproof of literal `\label{t:bi}` (line 590 of `arXiv:2609.19343v1`) under
standard Lean axioms only**: even assuming all Section 2 standing hypotheses (`IsPLQ f`,
`TauCeti.IsProper f`, and `effectiveDom f` admitting a polyhedral subdivision), there exists a
continuous, compactly supported bivariate PLQ function (`cePLQFun`) whose biconjugate admits no
finite polyhedral subdivision on which it is given by `IsQuadOverLinearOn` rational pieces. -/
theorem not_t_bi_rational_subdivision :
    ¬ (∀ f : EuclideanSpace ℝ (Fin 2) → EReal, IsPLQ f → TauCeti.IsProper f →
      (∃ (m₀ : ℕ) (P₀ : Fin m₀ → Set (EuclideanSpace ℝ (Fin 2))),
        IsPolyhedralSubdivision P₀ (effectiveDom f)) →
      ∃ (m : ℕ) (P : Fin m → Set (EuclideanSpace ℝ (Fin 2))),
        IsPolyhedralSubdivision P (effectiveDom
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f))) ∧
        ∀ i, IsQuadOverLinearOn (P i) (fun x ↦
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f) x).toReal)) := by
  intro h
  obtain ⟨m, P, hsub, hrat⟩ := h cePLQFun isPLQ_cePLQFun isProper_cePLQFun
    ⟨2, ![ceTri1, ceTri2], effectiveDom_cePLQFun ▸ isPolyhedralSubdivision_ceDomain⟩
  rw [effectiveDom_biconjugate_cePLQFun] at hsub
  exact not_exists_polyhedral_quadOverLinear_cePLQFun ⟨m, P, hsub, hrat⟩

/-- Joint standing-hypothesis non-vacuity witness for `\label{t:bi}` on a genuinely two-dimensional
bilinear-on-triangle PLQ function (`conv{(1,-1), (-1,-1), (-1,1)}`), whose effective domain and
biconjugate admit polyhedral subdivisions with an `IsQuadOverLinearOn` rational/affine
expression. -/
theorem t_bi_joint_standing_nonvacuity :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EReal,
      IsPLQ f ∧ TauCeti.IsProper f ∧
      (∃ (m₀ : ℕ) (P₀ : Fin m₀ → Set (EuclideanSpace ℝ (Fin 2))),
        IsPolyhedralSubdivision P₀ (effectiveDom f)) ∧
      ∃ (m : ℕ) (P : Fin m → Set (EuclideanSpace ℝ (Fin 2))),
        IsPolyhedralSubdivision P (effectiveDom
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f))) ∧
        ∀ i, IsQuadOverLinearOn (P i) (fun x ↦
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f) x).toReal) := by
  let v₁ : EuclideanSpace ℝ (Fin 2) := vec2 1 (-1)
  let v₂ : EuclideanSpace ℝ (Fin 2) := vec2 (-1) (-1)
  let v₃ : EuclideanSpace ℝ (Fin 2) := vec2 (-1) 1
  let T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({v₁, v₂, v₃} : Set _)
  let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ (bilinearProd x : EReal) + charIndicator T x
  have hT_poly : TauCeti.IsConvexPolyhedron T := by
    let g : Fin 3 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
      ![affPlanarBE (-1) 0 (-1), affPlanarBE 0 (-1) (-1), affPlanarBE 1 1 0]
    convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
    refine Set.Subset.antisymm (convexHull_min ?_ ?_) (fun x hx ↦ ?_)
    · rintro x (rfl | rfl | rfl) <;>
        simp [g, v₁, v₂, v₃, Fin.forall_fin_succ, affPlanarBE_apply]
    · rw [Set.ofPred_forall]
      exact convex_iInter fun i ↦ (convex_Iic (0 : ℝ)).affine_preimage (g i).toAffineMap
    · simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, g,
        Matrix.cons_val_zero, Matrix.cons_val_succ, affPlanarBE_apply] at hx
      rcases hx with ⟨h1, h2, h3⟩
      change x ∈ convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))
      rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, mem_convexJoin]
      have hw₁ : 0 ≤ (x 0 + 1) / 2 := by linarith
      have hw₂ : 0 ≤ -(x 0 + x 1) / 2 := by linarith
      have hw₃ : 0 ≤ (x 1 + 1) / 2 := by linarith
      rcases eq_or_lt_of_le (add_nonneg hw₂ hw₃) with h0 | hpos
      · have h20 : -(x 0 + x 1) / 2 = 0 := le_antisymm (by linarith) hw₂
        have h30 : (x 1 + 1) / 2 = 0 := le_antisymm (by linarith) hw₃
        refine ⟨v₁, rfl, v₂, left_mem_segment ℝ v₂ v₃, 1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
        exact ext_vec2 (by simp [v₁, v₂]; linarith) (by simp [v₁, v₂]; linarith)
      · set d : ℝ := -(x 0 + x 1) / 2 + (x 1 + 1) / 2
        have hd_ne : d ≠ 0 := hpos.ne'
        have hm1 : d * (-(x 0 + x 1) / 2 / d) = -(x 0 + x 1) / 2 := mul_div_cancel₀ _ hd_ne
        have hm2 : d * ((x 1 + 1) / 2 / d) = (x 1 + 1) / 2 := mul_div_cancel₀ _ hd_ne
        refine ⟨v₁, rfl, (-(x 0 + x 1) / 2 / d) • v₂ + ((x 1 + 1) / 2 / d) • v₃,
          ⟨_, _, div_nonneg hw₂ hpos.le, div_nonneg hw₃ hpos.le, by
            rw [← add_div, div_self hd_ne], rfl⟩,
          (x 0 + 1) / 2, d, hw₁, hpos.le, by dsimp only [d]; ring, ?_⟩
        refine ext_vec2 ?_ ?_
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₁, v₂, v₃, vec2_zero]
          linear_combination (-(1 : ℝ)) * hm1 + (-(1 : ℝ)) * hm2
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₁, v₂, v₃, vec2_one]
          linear_combination (-(1 : ℝ)) * hm1 + hm2
  have hf_plq : IsPLQ f := by
    rw [isPLQ_iff]
    refine ⟨1, fun _ ↦ T, fun _ ↦ symmCLMBE 0 1 0, fun _ ↦ 0, fun _ ↦ 0,
      fun _ ↦ hT_poly, fun _ ↦ isSelfAdjoint_symmCLMBE 0 1 0, fun _ x hx ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only [f]
      rw [charIndicator_of_mem hx, add_zero, quadAffineFun_apply, symmCLMBE_apply, inner_vec2,
        inner_zero_left]
      simp only [vec2_zero, vec2_one, bilinearProd_apply]
      congr 1; ring
    · dsimp only [f]
      rw [charIndicator_of_notMem (hx 0), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  have hf_prop : TauCeti.IsProper f := by
    rw [isProper_iff_nonempty_effectiveDom]
    refine ⟨hf_plq.ne_bot, ⟨v₁, ?_⟩⟩
    rw [mem_effectiveDom_iff]
    dsimp only [f]
    rw [charIndicator_of_mem (subset_convexHull ℝ _ (by simp) : v₁ ∈ T), add_zero]
    exact EReal.coe_lt_top _
  have hdom_f : effectiveDom f = T := by
    ext x; rw [mem_effectiveDom_iff]
    by_cases hx : x ∈ T
    · dsimp only [f]
      rw [charIndicator_of_mem hx, add_zero]
      exact iff_of_true (EReal.coe_lt_top _) hx
    · dsimp only [f]
      rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact iff_of_false (lt_irrefl ⊤) hx
  have hbic := biconjugate_bilinearProd_triangleNoConvex_eq
    (v₁ := v₁) (v₂ := v₂) (v₃ := v₃)
    (by simp [triangleDet_apply, v₁, v₂, v₃]; norm_num)
    (by simp [v₁, v₂]) (by simp [v₁, v₃]; norm_num) (by simp [v₂, v₃])
  have hdom : effectiveDom
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f)) = T := by
    ext x; rw [mem_effectiveDom_iff, hbic.1 x]
    by_cases hx : x ∈ T
    · have hx' : x ∈ convexHull ℝ ({v₁, v₂, v₃} : Set _) := hx
      rw [charIndicator_of_mem hx', add_zero]
      exact iff_of_true (EReal.coe_lt_top _) hx
    · have hx' : x ∉ convexHull ℝ ({v₁, v₂, v₃} : Set _) := hx
      rw [charIndicator_of_notMem hx', EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact iff_of_false (lt_irrefl ⊤) hx
  refine ⟨f, hf_plq, hf_prop, ⟨1, fun _ ↦ T, ?_⟩, 1, fun _ ↦ T, ?_, fun _ ↦ ?_⟩
  · rw [hdom_f, isPolyhedralSubdivision_iff]
    exact ⟨convex_convexHull ℝ _, by ext; simp, fun _ ↦ hT_poly,
      fun j k hjk ↦ absurd (Fin.eq_zero j ▸ Fin.eq_zero k ▸ rfl) hjk⟩
  · rw [hdom, isPolyhedralSubdivision_iff]
    exact ⟨convex_convexHull ℝ _, by ext; simp, fun _ ↦ hT_poly,
      fun j k hjk ↦ absurd (Fin.eq_zero j ▸ Fin.eq_zero k ▸ rfl) hjk⟩
  · refine hbic.2.congr fun x hx ↦ ?_
    rw [hbic.1 x, charIndicator_of_mem hx, add_zero, EReal.toReal_coe]

end Section5Cases

/-! ### 4. Appendix A.3.3 Second Quadratic Root (lines 1031–1044) -/

section AppendixASecondRoot

/-- The second quadratic candidate (`-2 √(m_h m_w)`) listed in Appendix A.3.2
(lines 1031–1036) for a triangle with two strictly convex edges of slopes $m_h, m_w > 0$. -/
noncomputable def triangleTwoConvexSecondRoot (m_h q_h m_w q_w : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let d := m_h + m_w - 2 * Real.sqrt (m_h * m_w)
  (m_h * m_w * (x 0) ^ 2 - 2 * Real.sqrt (m_h * m_w) * (x 0) * (x 1) + (x 1) ^ 2 +
    (m_h * q_w + m_w * q_h) * (x 0) - (q_h + q_w) * (x 1) + q_h * q_w) / d

theorem triangleTwoConvexSecondRoot_def (m_h q_h m_w q_w : ℝ) :
    triangleTwoConvexSecondRoot m_h q_h m_w q_w = fun x : EuclideanSpace ℝ (Fin 2) ↦
      let d := m_h + m_w - 2 * Real.sqrt (m_h * m_w)
      (m_h * m_w * (x 0) ^ 2 - 2 * Real.sqrt (m_h * m_w) * (x 0) * (x 1) + (x 1) ^ 2 +
        (m_h * q_w + m_w * q_h) * (x 0) - (q_h + q_w) * (x 1) + q_h * q_w) / d := (rfl)

@[simp, grind =]
theorem triangleTwoConvexSecondRoot_apply (m_h q_h m_w q_w : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    triangleTwoConvexSecondRoot m_h q_h m_w q_w x =
      let d := m_h + m_w - 2 * Real.sqrt (m_h * m_w)
      (m_h * m_w * (x 0) ^ 2 - 2 * Real.sqrt (m_h * m_w) * (x 0) * (x 1) + (x 1) ^ 2 +
        (m_h * q_w + m_w * q_h) * (x 0) - (q_h + q_w) * (x 1) + q_h * q_w) / d := (rfl)

/-- On the Appendix A.3.3 example triangle $\mathrm{conv}\{(2, 1), (0, 0), (1, 0)\}$
(`m_h = 1, q_h = -1, m_w = 1/2, q_w = 0`), the second root `triangleTwoConvexSecondRoot` also
takes a strictly negative value $(-1/8)/(3/2 - \sqrt{2}) < 0$ at $(1/2, 0)$ whereas $x y \ge 0$ on
the triangle, so it is **not** the convex envelope either. -/
theorem not_isConvexEnvelopeOn_exampleTwoConvexSecondRoot :
    ¬ Convex.IsConvexEnvelopeOn
      (convexHull ℝ ({vec2 2 1, vec2 0 0, vec2 1 0} : Set (EuclideanSpace ℝ (Fin 2))))
      bilinearProd (triangleTwoConvexSecondRoot 1 (-1) (1 / 2) 0) := by
  intro henv
  let T : Set (EuclideanSpace ℝ (Fin 2)) :=
    convexHull ℝ ({vec2 2 1, vec2 0 0, vec2 1 0} : Set (EuclideanSpace ℝ (Fin 2)))
  have hzero_min : Convex.IsConvexMinorantOn T bilinearProd (fun _ ↦ 0) := by
    refine Convex.IsConvexMinorantOn.const (convex_convexHull ℝ _) fun x hx ↦ ?_
    change x ∈ convexHull ℝ ({vec2 2 1, vec2 0 0, vec2 1 0} : Set (EuclideanSpace ℝ (Fin 2))) at hx
    rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, mem_convexJoin] at hx
    rcases hx with ⟨_, rfl, z, ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩, a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
    rw [bilinearProd_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
    exact mul_nonneg (by nlinarith) (by nlinarith)
  let p : EuclideanSpace ℝ (Fin 2) := vec2 (1 / 2) 0
  have hp_mem : p ∈ T := by
    change p ∈ convexHull ℝ ({vec2 2 1, vec2 0 0, vec2 1 0} : Set (EuclideanSpace ℝ (Fin 2)))
    rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, mem_convexJoin]
    refine ⟨vec2 2 1, rfl, (1 / 2 : ℝ) • vec2 0 0 + (1 / 2 : ℝ) • vec2 1 0,
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩,
      0, 1, le_rfl, zero_le_one, by norm_num, ?_⟩
    exact ext_vec2 (by simp [p]) (by simp [p])
  have hge0 := henv.le_of_isConvexMinorantOn hzero_min hp_mem
  rw [triangleTwoConvexSecondRoot_apply] at hge0
  dsimp only at hge0
  have hp0 : p 0 = 1 / 2 := rfl
  have hp1 : p 1 = 0 := rfl
  rw [hp0, hp1] at hge0
  have hden_pos : 0 < (1 : ℝ) + 1 / 2 - 2 * Real.sqrt (1 * (1 / 2)) := by
    have hs : Real.sqrt (1 * (1 / 2) : ℝ) ^ 2 = 1 * (1 / 2) := Real.sq_sqrt (by norm_num)
    have hlt_sq : (2 * Real.sqrt (1 * (1 / 2))) ^ 2 < (1 + 1 / 2 : ℝ) ^ 2 := by
      calc (2 * Real.sqrt (1 * (1 / 2))) ^ 2 = 4 * Real.sqrt (1 * (1 / 2)) ^ 2 := by ring
        _ = 2 := by rw [hs]; norm_num
        _ < (1 + 1 / 2 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg (1 * (1 / 2 : ℝ))]
  have hnum_neg : (1 : ℝ) * (1 / 2) * (1 / 2) ^ 2 -
      2 * Real.sqrt (1 * (1 / 2)) * (1 / 2) * 0 + 0 ^ 2 +
      (1 * 0 + 1 / 2 * (-1)) * (1 / 2) - (-1 + 0) * 0 + (-1) * 0 < 0 := by norm_num
  have hlt0 := div_neg_of_neg_of_pos hnum_neg hden_pos
  linarith

end AppendixASecondRoot

end Papers.arxiv_2609_19343

end
