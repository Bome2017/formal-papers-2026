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

public import Papers.arxiv_2609_19343.EdgeSubdifferentials

/-!
# Nonparallel Linear Edges, Type 3 Parabolic Boundaries, and Parabolic Edges

Formalizes Section 4 (`\label{s:dom}`, lines 410–532) of Tanmaya Karmarkar
and Yves Lucet, *"Computing the convex envelope of bivariate piecewise linear-quadratic functions in
linear time"*, `arXiv:2609.19343v1` (`biconjugate.tex`):

- **Nonparallel linear edges (`\label{Cor-3}`, lines 480–492)**: for a parabolic function $q_p$
  along a bounded segment, unbounded ray, or full line (`IsLineEdge`) edge not parallel to the
  gradient line (`2 a + b m ≠ 0`), on either halfspace side (`≤ 0` or `≥ 0`), the closure of the
  union of edge subdifferentials is an unbounded convex polyhedron
  (`isConvexPolyhedron_and_unbounded_nonparallel_segment_edge_subdiff`,
  `isConvexPolyhedron_and_unbounded_nonparallel_ray_edge_subdiff`,
  `isConvexPolyhedron_and_unbounded_nonparallel_line_edge_subdiff`,
  `isConvexPolyhedron_and_unbounded_nonparallel_segment_edge_subdiff_ge`).
- **Type 3 nonconvex `conv(P)` bridge and parabolic-edge subdifferential (`\label{table:edges}`
  row 4, lines 420, 490–492)**: exact H-representation of `convexHull ℝ piece5ExampleRegion`,
  `Cor-3` application to `conv(P₅)`'s chord `s₁ = 3 s₀`, and closed subdifferential polyhedrality
  along the parabolic boundary arc of `piece5ExampleRegion`
  (`subdifferential_piece5ExampleRegion_parabolicArc_closure_eq`,
  `isConvexPolyhedron_piece5_parabolicArc_subdiff_closure`).
- **Parabolic edge with linear function (`\label{Prop-4}`, lines 495–524)**: exact single-ray normal
  cone along a smooth convex parabolic boundary (`convexNormalCone_parabolicBoundary_eq_ray`),
  two-ray polyhedral cone span (`twoRayCone`, `isConvexPolyhedron_twoRayCone`,
  `isPolyhedralConeSet_twoRayCone`), exact cone union over a non-degenerate parabolic arc wired to
  `TauCeti.subdifferential` (`prop4_affine_parabolicArc_subdifferential`,
  `prop4_subdifferential_affine_parabolicArc_eq`), and Piece 1 parabolic-edge verification
  (`subdifferential_piece1Example_parabolicArc_cone`,
  `subdifferential_piece1Example_parabolicArc_eq`).

## Main declarations

- `Papers.arxiv_2609_19343.isConvexPolyhedron_and_unbounded_nonparallel_segment_edge_subdiff`,
  `Papers.arxiv_2609_19343.isConvexPolyhedron_and_unbounded_nonparallel_ray_edge_subdiff`,
  `Papers.arxiv_2609_19343.isConvexPolyhedron_and_unbounded_nonparallel_line_edge_subdiff`,
  `Papers.arxiv_2609_19343.isConvexPolyhedron_and_unbounded_nonparallel_segment_edge_subdiff_ge`.
- `Papers.arxiv_2609_19343.convexHull_piece5ExampleRegion_eq`,
  `Papers.arxiv_2609_19343.isConvexPolyhedron_convexHull_piece5ExampleRegion`,
  `Papers.arxiv_2609_19343.isConvexPolyhedron_and_unbounded_conv_piece5_chord_subdiff`,
  `Papers.arxiv_2609_19343.subdifferential_piece5ExampleRegion_parabolicArc_closure_eq`,
  `Papers.arxiv_2609_19343.isConvexPolyhedron_piece5_parabolicArc_subdiff_closure`.
- `Papers.arxiv_2609_19343.convexNormalCone_parabolicBoundary_eq_ray`,
  `Papers.arxiv_2609_19343.twoRayCone`, `Papers.arxiv_2609_19343.twoRayCone_def`,
  `Papers.arxiv_2609_19343.mem_twoRayCone_iff`,
  `Papers.arxiv_2609_19343.isConvexPolyhedron_twoRayCone`,
  `Papers.arxiv_2609_19343.isPolyhedralConeSet_twoRayCone`,
  `Papers.arxiv_2609_19343.prop4_affine_parabolicArc_subdifferential`,
  `Papers.arxiv_2609_19343.prop4_subdifferential_affine_parabolicArc_eq`,
  `Papers.arxiv_2609_19343.subdifferential_piece1Example_parabolicArc_cone`,
  `Papers.arxiv_2609_19343.subdifferential_piece1Example_parabolicArc_eq`.

## Source correspondence

Anchored to Section 4 (`\label{s:dom}`, lines 410–532) of
`biconjugate.tex` (`arXiv:2609.19343v1`).

## Formalization Notes

- In Example on line 522 of `arXiv:2609.19343v1`, the pasted inequalities for $P_1$ differ from the
  Example 1 Piece 1 parabolic boundary `piece1ExampleRegion`, while line 523 describes the true
  two-ray subdifferential cone at `(0, 0)` and `(1/2, 3/2)` shifted by `(2, 0)`, verified in
  `subdifferential_piece1Example_parabolicArc_cone` and
  `subdifferential_piece1Example_parabolicArc_eq`.
-/

public section

namespace Papers.arxiv_2609_19343

open Set Filter Topology VariationalAnalysis
open scoped RealInnerProductSpace Pointwise

private noncomputable def affPlanarCone (a b c : ℝ) : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
  a • (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).toContinuousAffineMap +
    b • (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) c

private lemma affPlanarCone_apply (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    affPlanarCone a b c x = a * x 0 + b * x 1 + c := rfl

private lemma quad_homog_nonneg_cone {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdisc : b ^ 2 - 4 * a * c = 0) (dx dy : ℝ) :
    0 ≤ a * dx ^ 2 + b * dx * dy + c * dy ^ 2 := by
  have hb2 : b ^ 2 = 4 * a * c := sub_eq_zero.mp hdisc
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb0 : b = 0 := sq_eq_zero_iff.mp (by linarith)
    rw [hb0]; exact add_nonneg (by norm_num) (mul_nonneg hc (sq_nonneg dy))
  · have hsq : 4 * a * (a * dx ^ 2 + b * dx * dy + c * dy ^ 2) =
        (2 * a * dx + b * dy) ^ 2 := by
      calc 4 * a * (a * dx ^ 2 + b * dx * dy + c * dy ^ 2)
          = 4 * a ^ 2 * dx ^ 2 + 4 * a * b * dx * dy + (4 * a * c) * dy ^ 2 := by ring
        _ = 4 * a ^ 2 * dx ^ 2 + 4 * a * b * dx * dy + b ^ 2 * dy ^ 2 := by rw [← hb2]
        _ = (2 * a * dx + b * dy) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * a * dx + b * dy)]

/-! ### 1. Corollary 3: Nonparallel Linear Edges (lines 480–492) -/

section Corollary3NonparallelEdges

private lemma nonparallel_det_pos {a b c m : ℝ} (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = 0)
    (hnonpar : 2 * a + b * m ≠ 0) :
    0 < (2 * a + b * m) * 1 - (b + 2 * c * m) * (-m) := by
  have h4a : 2 * a * ((2 * a + b * m) * 1 - (b + 2 * c * m) * (-m)) =
      (2 * a + b * m) ^ 2 := by
    have hb2 : b ^ 2 = 4 * a * c := sub_eq_zero.mp hdisc
    calc 2 * a * ((2 * a + b * m) * 1 - (b + 2 * c * m) * (-m))
        = 4 * a ^ 2 + 4 * a * b * m + (4 * a * c) * m ^ 2 := by ring
      _ = 4 * a ^ 2 + 4 * a * b * m + b ^ 2 * m ^ 2 := by rw [hb2]
      _ = (2 * a + b * m) ^ 2 := by ring
  exact pos_of_mul_pos_right (h4a.symm ▸ sq_pos_iff.mpr hnonpar) (by linarith)

private lemma cor3_grad_eq (a b c d e m c₀ t : ℝ) :
    vec2 (2 * a * (vec2 t (m * t + c₀)) 0 + b * (vec2 t (m * t + c₀)) 1 + d)
      (b * (vec2 t (m * t + c₀)) 0 + 2 * c * (vec2 t (m * t + c₀)) 1 + e) =
    vec2 (b * c₀ + d) (2 * c * c₀ + e) + t • vec2 (2 * a + b * m) (b + 2 * c * m) :=
  ext_vec2 (by simp; ring) (by simp; ring)

private lemma cor3_sub_at {a b c : ℝ} (d e f₀ m c₀ : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hdisc : b ^ 2 - 4 * a * c = 0) {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex ℝ P)
    (hP_sub : P ⊆ {y | y 1 - m * y 0 - c₀ ≤ 0}) {t : ℝ} (ht_mem : vec2 t (m * t + c₀) ∈ P)
    (hri : ∃ δ' : ℝ, 0 < δ' ∧ ∀ r ∈ Set.Ioo (-δ') δ', vec2 (t + r) (m * (t + r) + c₀) ∈ P)
    (hP_int : ∃ y₀ ∈ P, y₀ 1 - m * y₀ 0 - c₀ < 0) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (planarQuad a b c d e f₀ z : EReal) + charIndicator P z)
      (vec2 t (m * t + c₀)) =
      {s : EuclideanSpace ℝ (Fin 2) | ∃ lam : ℝ, 0 ≤ lam ∧
        s = vec2 (b * c₀ + d) (2 * c * c₀ + e) +
          t • vec2 (2 * a + b * m) (b + 2 * c * m) + lam • vec2 (-m) 1} := by
  obtain ⟨δ', hδ', hseg⟩ := hri
  have hri' : ∃ δ : ℝ, 0 < δ ∧
      ∀ r ∈ Set.Ioo (-δ) δ, vec2 t (m * t + c₀) + vec2 r (m * r) ∈ P := by
    refine ⟨δ', hδ', fun r hr ↦ ?_⟩
    have htr : vec2 t (m * t + c₀) + vec2 r (m * r) = vec2 (t + r) (m * (t + r) + c₀) :=
      ext_vec2 (by simp) (by simp; ring)
    rw [htr]; exact hseg r hr
  rw [subdifferential_parabolic_linearBoundary_eq_ray d e f₀ m c₀ ha hc hdisc hP hP_sub
    ht_mem (by simp) hri' hP_int, cor3_grad_eq]
  ext s; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s_hat, h01, h1, rfl⟩
    refine ⟨s_hat 1, h1, ?_⟩
    congr 1; exact ext_vec2 (by simp [h01]; ring) (by simp)
  · rintro ⟨lam, hlam, rfl⟩
    exact ⟨lam • vec2 (-m) 1, by simp; ring, by simp [hlam], rfl⟩

private noncomputable def cor3Det (u w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * w 1 - u 1 * w 0

private noncomputable def cor3T (p₀ u w s : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((s 0 - p₀ 0) * w 1 - (s 1 - p₀ 1) * w 0) / cor3Det u w

private noncomputable def cor3Lam (p₀ u w s : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (u 0 * (s 1 - p₀ 1) - u 1 * (s 0 - p₀ 0)) / cor3Det u w

private lemma cor3_basis_equiv {p₀ u w : EuclideanSpace ℝ (Fin 2)}
    (hdet : cor3Det u w ≠ 0) (s : EuclideanSpace ℝ (Fin 2)) :
    s = p₀ + cor3T p₀ u w s • u + cor3Lam p₀ u w s • w ∧
    (∀ t' lam' : ℝ,
      cor3T p₀ u w (p₀ + t' • u + lam' • w) = t' ∧
      cor3Lam p₀ u w (p₀ + t' • u + lam' • w) = lam') := by
  refine ⟨ext_vec2 ?_ ?_, fun t' lam' ↦ ⟨?_, ?_⟩⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cor3T, cor3Lam]
    field_simp [hdet]; dsimp only [cor3Det]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cor3T, cor3Lam]
    field_simp [hdet]; dsimp only [cor3Det]; ring
  · simp only [cor3T, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_eq_iff hdet]; dsimp only [cor3Det]; ring
  · simp only [cor3Lam, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_eq_iff hdet]; dsimp only [cor3Det]; ring

private noncomputable def cor3Map (p₀ u w : EuclideanSpace ℝ (Fin 2))
    (hdet : cor3Det u w ≠ 0) : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ where
  toFun s := (cor3T p₀ u w s, cor3Lam p₀ u w s)
  invFun q := p₀ + q.1 • u + q.2 • w
  left_inv s := (cor3_basis_equiv hdet s).1.symm
  right_inv q := Prod.ext ((cor3_basis_equiv hdet 0).2 q.1 q.2).1
    ((cor3_basis_equiv hdet 0).2 q.1 q.2).2
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · unfold cor3T
      exact (((continuous_eval_zero.sub continuous_const).mul continuous_const).sub
        ((continuous_eval_one.sub continuous_const).mul continuous_const)).div_const _
    · unfold cor3Lam
      exact ((continuous_const.mul (continuous_eval_one.sub continuous_const)).sub
        (continuous_const.mul (continuous_eval_zero.sub continuous_const))).div_const _
  continuous_invFun :=
    (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)

private lemma cor3Map_apply (p₀ u w : EuclideanSpace ℝ (Fin 2)) (hdet : cor3Det u w ≠ 0)
    (s : EuclideanSpace ℝ (Fin 2)) :
    cor3Map p₀ u w hdet s = (cor3T p₀ u w s, cor3Lam p₀ u w s) := rfl

private lemma cor3_not_isBounded_of_ray {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p₀ u w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) (t₀ : ℝ)
    (hray : ∀ lam : ℝ, 0 ≤ lam → p₀ + t₀ • u + lam • w ∈ S) :
    ¬ Bornology.IsBounded S := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let lam : ℝ := (max R 0 + ‖p₀ + t₀ • u‖ + 1) / ‖w‖
  have hlam_nn : 0 ≤ lam := div_nonneg (by positivity) hw_pos.le
  let q : EuclideanSpace ℝ (Fin 2) := p₀ + t₀ • u + lam • w
  have hball := mem_closedBall_zero_iff.mp (hR (hray lam hlam_nn))
  have htri : ‖lam • w‖ ≤ ‖q‖ + ‖p₀ + t₀ • u‖ := by
    simpa [q, add_sub_cancel_left] using norm_sub_le q (p₀ + t₀ • u)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam_nn,
    div_mul_cancel₀ _ hw_pos.ne'] at htri
  linarith [le_max_left R 0]

private lemma cor3_closure_eq_of_I {a b c : ℝ} (d e f₀ m c₀ : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hdisc : b ^ 2 - 4 * a * c = 0)
    (hnonpar : 2 * a + b * m ≠ 0)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex ℝ P)
    (hP_sub : P ⊆ {y | y 1 - m * y 0 - c₀ ≤ 0})
    (hP_int : ∃ y₀ ∈ P, y₀ 1 - m * y₀ 0 - c₀ < 0)
    {I : Set ℝ}
    (hP_edge : ∀ t ∈ I, vec2 t (m * t + c₀) ∈ P ∧
      ∃ δ' : ℝ, 0 < δ' ∧ ∀ r ∈ Set.Ioo (-δ') δ', vec2 (t + r) (m * (t + r) + c₀) ∈ P) :
    let p₀ : EuclideanSpace ℝ (Fin 2) := vec2 (b * c₀ + d) (2 * c * c₀ + e)
    let u : EuclideanSpace ℝ (Fin 2) := vec2 (2 * a + b * m) (b + 2 * c * m)
    let w : EuclideanSpace ℝ (Fin 2) := vec2 (-m) 1
    closure (⋃ t ∈ I,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (planarQuad a b c d e f₀ z : EReal) + charIndicator P z)
        (vec2 t (m * t + c₀))) =
      {s | cor3T p₀ u w s ∈ closure I ∧ 0 ≤ cor3Lam p₀ u w s} ∧
    TauCeti.IsConvexPolyhedron {s | 0 ≤ cor3Lam p₀ u w s} ∧
    (∀ t₀ ∈ closure I,
      ¬ Bornology.IsBounded {s | cor3T p₀ u w s ∈ closure I ∧ 0 ≤ cor3Lam p₀ u w s}) := by
  intro p₀ u w
  have hdet_pos : 0 < cor3Det u w := nonparallel_det_pos ha hdisc hnonpar
  have hdet_ne : cor3Det u w ≠ 0 := hdet_pos.ne'
  have hUnion : (⋃ t ∈ I,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (planarQuad a b c d e f₀ z : EReal) + charIndicator P z)
        (vec2 t (m * t + c₀))) = cor3Map p₀ u w hdet_ne ⁻¹' (I ×ˢ Set.Ici (0 : ℝ)) := by
    ext s
    simp only [Set.mem_iUnion, exists_prop, Set.mem_preimage, cor3Map_apply, Set.mem_prod,
      Set.mem_Ici]
    constructor
    · rintro ⟨t, ht, hs⟩
      rw [cor3_sub_at d e f₀ m c₀ ha hc hdisc hP hP_sub (hP_edge t ht).1
        (hP_edge t ht).2 hP_int] at hs
      rcases hs with ⟨lam, hlam, rfl⟩
      obtain ⟨hT, hL⟩ := (cor3_basis_equiv hdet_ne 0).2 t lam
      rw [hT, hL]
      exact ⟨ht, hlam⟩
    · rintro ⟨hT, hL⟩
      refine ⟨cor3T p₀ u w s, hT, ?_⟩
      rw [cor3_sub_at d e f₀ m c₀ ha hc hdisc hP hP_sub (hP_edge _ hT).1
        (hP_edge _ hT).2 hP_int]
      exact ⟨cor3Lam p₀ u w s, hL, (cor3_basis_equiv hdet_ne s).1⟩
  have hcl : closure (⋃ t ∈ I,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (planarQuad a b c d e f₀ z : EReal) + charIndicator P z)
        (vec2 t (m * t + c₀))) =
      {s | cor3T p₀ u w s ∈ closure I ∧ 0 ≤ cor3Lam p₀ u w s} := by
    rw [hUnion, ← (cor3Map p₀ u w hdet_ne).preimage_closure, closure_prod_eq,
      isClosed_Ici.closure_eq]
    rfl
  have hlam_poly : TauCeti.IsConvexPolyhedron {s | 0 ≤ cor3Lam p₀ u w s} := by
    let α : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
      affPlanarCone (u 1 / cor3Det u w) (-u 0 / cor3Det u w)
        ((u 0 * p₀ 1 - u 1 * p₀ 0) / cor3Det u w)
    convert TauCeti.isConvexPolyhedron_setOf_le α using 1
    ext s; simp only [Set.mem_ofPred_eq, affPlanarCone_apply, α]
    have hid : u 1 / cor3Det u w * s 0 + -u 0 / cor3Det u w * s 1 +
        (u 0 * p₀ 1 - u 1 * p₀ 0) / cor3Det u w = -cor3Lam p₀ u w s := by
      unfold cor3Lam; ring
    constructor <;> intro h <;> linarith
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have h1 : w 1 = 0 := congrArg (· 1) h0
    simp [w] at h1
  refine ⟨hcl, hlam_poly, fun t₀ ht₀ ↦
    cor3_not_isBounded_of_ray (p₀ := p₀) (u := u) hw_ne t₀ fun lam hlam ↦ ?_⟩
  obtain ⟨hT, hL⟩ := (cor3_basis_equiv hdet_ne 0).2 t₀ lam
  rw [Set.mem_ofPred_eq, hT, hL]
  exact ⟨ht₀, hlam⟩

private lemma isConvexPolyhedron_cor3T_Ici (p₀ u w : EuclideanSpace ℝ (Fin 2)) (t_l : ℝ) :
    TauCeti.IsConvexPolyhedron {s | t_l ≤ cor3T p₀ u w s} := by
  let α : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
    affPlanarCone (-w 1 / cor3Det u w) (w 0 / cor3Det u w)
      (t_l + (p₀ 0 * w 1 - p₀ 1 * w 0) / cor3Det u w)
  convert TauCeti.isConvexPolyhedron_setOf_le α using 1
  ext s; simp only [Set.mem_ofPred_eq, affPlanarCone_apply, α]
  have hid : -w 1 / cor3Det u w * s 0 + w 0 / cor3Det u w * s 1 +
      (t_l + (p₀ 0 * w 1 - p₀ 1 * w 0) / cor3Det u w) = t_l - cor3T p₀ u w s := by
    unfold cor3T; ring
  constructor <;> intro h <;> linarith

private lemma isConvexPolyhedron_cor3T_Iic (p₀ u w : EuclideanSpace ℝ (Fin 2)) (t_u : ℝ) :
    TauCeti.IsConvexPolyhedron {s | cor3T p₀ u w s ≤ t_u} := by
  let α : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
    affPlanarCone (w 1 / cor3Det u w) (-w 0 / cor3Det u w)
      (-t_u - (p₀ 0 * w 1 - p₀ 1 * w 0) / cor3Det u w)
  convert TauCeti.isConvexPolyhedron_setOf_le α using 1
  ext s; simp only [Set.mem_ofPred_eq, affPlanarCone_apply, α]
  have hid : w 1 / cor3Det u w * s 0 + -w 0 / cor3Det u w * s 1 +
      (-t_u - (p₀ 0 * w 1 - p₀ 1 * w 0) / cor3Det u w) = cor3T p₀ u w s - t_u := by
    unfold cor3T; ring
  constructor <;> intro h <;> linarith

/-- **Corollary 3 (`\label{Cor-3}`, lines 480–492), bounded nonparallel linear segment**:
for a parabolic function `q_p = planarQuad a b c d e f₀` (`0 < a, 0 < c, b^2 - 4*a*c = 0`) and a
convex region `P ⊆ {y | y 1 - m * y 0 - c₀ ≤ 0}` with nonempty strict side whose boundary segment
along `y₁ = m y₀ + c₀` (`t_l ≤ y₀ ≤ t_u`, `t_l < t_u`) is **not parallel** to the gradient line
(`2 * a + b * m ≠ 0`), the closed subdifferential over the relative interior of that edge is an
unbounded convex polyhedron. -/
theorem isConvexPolyhedron_and_unbounded_nonparallel_segment_edge_subdiff {a b c : ℝ}
    (d e f₀ m c₀ t_l t_u : ℝ) (ha : 0 < a) (hc : 0 < c) (hdisc : b ^ 2 - 4 * a * c = 0)
    (hnonpar : 2 * a + b * m ≠ 0) (ht_lt : t_l < t_u)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex ℝ P)
    (hP_sub : P ⊆ {y | y 1 - m * y 0 - c₀ ≤ 0})
    (hP_edge : ∀ t ∈ Set.Icc t_l t_u, vec2 t (m * t + c₀) ∈ P)
    (hP_int : ∃ y₀ ∈ P, y₀ 1 - m * y₀ 0 - c₀ < 0) :
    let S := closure (⋃ t ∈ Set.Ioo t_l t_u,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (planarQuad a b c d e f₀ z : EReal) + charIndicator P z)
        (vec2 t (m * t + c₀)))
    TauCeti.IsConvexPolyhedron S ∧ ¬ Bornology.IsBounded S := by
  intro S
  let p₀ := vec2 (b * c₀ + d) (2 * c * c₀ + e)
  let u := vec2 (2 * a + b * m) (b + 2 * c * m)
  let w := vec2 (-m) 1
  obtain ⟨hS_eq, hlam_poly, hunbdd⟩ := cor3_closure_eq_of_I d e f₀ m c₀ ha hc hdisc hnonpar
    hP hP_sub hP_int (I := Set.Ioo t_l t_u) fun t ht ↦ ⟨hP_edge t ⟨ht.1.le, ht.2.le⟩,
      min (t - t_l) (t_u - t), lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2), fun r hr ↦
        hP_edge (t + r) ⟨by linarith [hr.1, min_le_left (t - t_l) (t_u - t)],
          by linarith [hr.2, min_le_right (t - t_l) (t_u - t)]⟩⟩
  have hS_inter : S = {s | t_l ≤ cor3T p₀ u w s} ∩
      ({s | cor3T p₀ u w s ≤ t_u} ∩ {s | 0 ≤ cor3Lam p₀ u w s}) := by
    rw [show S = closure _ from rfl, hS_eq, closure_Ioo ht_lt.ne]
    ext s; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, and_assoc]; rfl
  rw [hS_inter]
  refine ⟨(isConvexPolyhedron_cor3T_Ici p₀ u w t_l).inter
    ((isConvexPolyhedron_cor3T_Iic p₀ u w t_u).inter hlam_poly), ?_⟩
  have hI : {s | t_l ≤ cor3T p₀ u w s} ∩
      ({s | cor3T p₀ u w s ≤ t_u} ∩ {s | 0 ≤ cor3Lam p₀ u w s}) =
      {s | cor3T p₀ u w s ∈ closure (Set.Ioo t_l t_u) ∧ 0 ≤ cor3Lam p₀ u w s} := by
    rw [closure_Ioo ht_lt.ne]
    ext s; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, and_assoc]
  rw [hI]
  exact hunbdd t_l (by rw [closure_Ioo ht_lt.ne]; exact ⟨le_rfl, ht_lt.le⟩)

/-- **Corollary 3 (`\label{Cor-3}`, lines 480–492), unbounded nonparallel linear ray**:
for a parabolic function `q_p = planarQuad a b c d e f₀` (`0 < a, 0 < c, b^2 - 4*a*c = 0`) and a
convex region `P ⊆ {y | y 1 - m * y 0 - c₀ ≤ 0}` bounded along a nonparallel ray edge
`y₁ = m y₀ + c₀, t_l ≤ y₀`, the closed subdifferential over the relative interior of that ray edge
is an unbounded convex polyhedron. -/
theorem isConvexPolyhedron_and_unbounded_nonparallel_ray_edge_subdiff {a b c : ℝ}
    (d e f₀ m c₀ t_l : ℝ) (ha : 0 < a) (hc : 0 < c) (hdisc : b ^ 2 - 4 * a * c = 0)
    (hnonpar : 2 * a + b * m ≠ 0)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex ℝ P)
    (hP_sub : P ⊆ {y | y 1 - m * y 0 - c₀ ≤ 0})
    (hP_edge : ∀ t ∈ Set.Ici t_l, vec2 t (m * t + c₀) ∈ P)
    (hP_int : ∃ y₀ ∈ P, y₀ 1 - m * y₀ 0 - c₀ < 0) :
    let S := closure (⋃ t ∈ Set.Ioi t_l,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (planarQuad a b c d e f₀ z : EReal) + charIndicator P z)
        (vec2 t (m * t + c₀)))
    TauCeti.IsConvexPolyhedron S ∧ ¬ Bornology.IsBounded S := by
  intro S
  let p₀ := vec2 (b * c₀ + d) (2 * c * c₀ + e)
  let u := vec2 (2 * a + b * m) (b + 2 * c * m)
  let w := vec2 (-m) 1
  obtain ⟨hS_eq, hlam_poly, hunbdd⟩ := cor3_closure_eq_of_I d e f₀ m c₀ ha hc hdisc hnonpar
    hP hP_sub hP_int (I := Set.Ioi t_l) fun t ht ↦ ⟨hP_edge t ht.le, t - t_l, sub_pos.mpr ht,
      fun r hr ↦ hP_edge (t + r) (Set.mem_Ici.mpr (by linarith [hr.1]))⟩
  have hS_inter : S = {s | t_l ≤ cor3T p₀ u w s} ∩ {s | 0 ≤ cor3Lam p₀ u w s} := by
    rw [show S = closure _ from rfl, hS_eq, closure_Ioi]; ext s; rfl
  rw [hS_inter]
  refine ⟨(isConvexPolyhedron_cor3T_Ici p₀ u w t_l).inter hlam_poly, ?_⟩
  have hI : {s | t_l ≤ cor3T p₀ u w s} ∩ {s | 0 ≤ cor3Lam p₀ u w s} =
      {s | cor3T p₀ u w s ∈ closure (Set.Ioi t_l) ∧ 0 ≤ cor3Lam p₀ u w s} := by
    rw [closure_Ioi]; ext s; rfl
  rw [hI]
  exact hunbdd t_l (by rw [closure_Ioi]; exact le_rfl)

/-- **Corollary 3 (`\label{Cor-3}`, lines 480–492), full nonparallel line edge (`IsLineEdge`)**:
for a parabolic function `q_p = planarQuad a b c d e f₀` (`0 < a, 0 < c, b^2 - 4*a*c = 0`) and a
convex region `P ⊆ {y | y 1 - m * y 0 - c₀ ≤ 0}` bounded along a full line edge
`E = {y | y 1 = m * y 0 + c₀}` (`2 * a + b * m ≠ 0`), `IsLineEdge E` holds and the closed
subdifferential over `E` is an unbounded convex polyhedral halfspace. -/
theorem isConvexPolyhedron_and_unbounded_nonparallel_line_edge_subdiff {a b c : ℝ}
    (d e f₀ m c₀ : ℝ) (ha : 0 < a) (hc : 0 < c) (hdisc : b ^ 2 - 4 * a * c = 0)
    (hnonpar : 2 * a + b * m ≠ 0)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex ℝ P)
    (hP_sub : P ⊆ {y | y 1 - m * y 0 - c₀ ≤ 0})
    (hP_edge : ∀ t : ℝ, vec2 t (m * t + c₀) ∈ P)
    (hP_int : ∃ y₀ ∈ P, y₀ 1 - m * y₀ 0 - c₀ < 0) :
    let E : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 1 = m * y 0 + c₀}
    let S := closure (⋃ t : ℝ,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (planarQuad a b c d e f₀ z : EReal) + charIndicator P z)
        (vec2 t (m * t + c₀)))
    IsLineEdge E ∧ TauCeti.IsConvexPolyhedron S ∧ ¬ Bornology.IsBounded S := by
  intro E S
  have hE : IsLineEdge E := by
    refine isLineEdge_iff.mpr ⟨vec2 0 c₀, vec2 1 (m + c₀), fun h ↦ ?_, ?_⟩
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp at h0
    · ext y; simp only [E, Set.mem_ofPred_eq]
      refine ⟨fun hy ↦ ⟨1 - y 0, y 0, by ring, ext_vec2 (by simp) (by simp [hy]; ring)⟩, ?_⟩
      rintro ⟨δ₁, δ₂, hsum, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
      linear_combination c₀ * hsum
  let p₀ := vec2 (b * c₀ + d) (2 * c * c₀ + e)
  let u := vec2 (2 * a + b * m) (b + 2 * c * m)
  let w := vec2 (-m) 1
  obtain ⟨hS_eq, hlam_poly, hunbdd⟩ := cor3_closure_eq_of_I d e f₀ m c₀ ha hc hdisc hnonpar
    hP hP_sub hP_int (I := Set.univ) fun t _ ↦
      ⟨hP_edge t, 1, zero_lt_one, fun r _ ↦ hP_edge (t + r)⟩
  have hS_univ : S = {s | 0 ≤ cor3Lam p₀ u w s} := by
    have hU : (⋃ t ∈ (Set.univ : Set ℝ),
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (planarQuad a b c d e f₀ z : EReal) + charIndicator P z)
          (vec2 t (m * t + c₀))) =
        ⋃ t : ℝ, TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (planarQuad a b c d e f₀ z : EReal) + charIndicator P z)
          (vec2 t (m * t + c₀)) := by simp
    rw [show S = closure (⋃ t : ℝ, _) from rfl, ← hU, hS_eq, closure_univ]
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]; rfl
  rw [hS_univ]
  refine ⟨hE, hlam_poly, ?_⟩
  have hI : {s | 0 ≤ cor3Lam p₀ u w s} =
      {s | cor3T p₀ u w s ∈ closure (Set.univ : Set ℝ) ∧ 0 ≤ cor3Lam p₀ u w s} := by
    rw [closure_univ]; ext s; simp
  rw [hI]
  exact hunbdd 0 (by rw [closure_univ]; exact Set.mem_univ 0)

private lemma cor3_sub_neg_mp {a b c d e f₀ d' e' : ℝ}
    {P P' : Set (EuclideanSpace ℝ (Fin 2))}
    (hq_neg : ∀ z : EuclideanSpace ℝ (Fin 2),
      planarQuad a b c d' e' f₀ (-z) = planarQuad a b c d e f₀ z)
    (hI_neg : ∀ z : EuclideanSpace ℝ (Fin 2), charIndicator P' (-z) = charIndicator P z)
    {x s : EuclideanSpace ℝ (Fin 2)}
    (hs : s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (planarQuad a b c d e f₀ z : EReal) + charIndicator P z) x) :
    -s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (planarQuad a b c d' e' f₀ z : EReal) + charIndicator P' z) (-x) := by
  rw [TauCeti.mem_subdifferential_iff] at hs ⊢
  refine ⟨by rw [hq_neg, hI_neg]; exact hs.1, by rw [hq_neg, hI_neg]; exact hs.2.1, fun z ↦ ?_⟩
  have h1 := hs.2.2 (-z)
  have hq0 := hq_neg (-z); rw [neg_neg] at hq0
  have hI0 := hI_neg (-z); rw [neg_neg] at hI0
  have hin : innerₗ (EuclideanSpace ℝ (Fin 2)) (z - -x) (-s) =
      innerₗ (EuclideanSpace ℝ (Fin 2)) (-z - x) s := by
    simp only [innerₗ_apply_apply, inner_vec2, PiLp.sub_apply, PiLp.neg_apply]; ring
  rw [hq0, hI0, hq_neg, hI_neg, hin]; exact h1

/-- **Corollary 3 (`\label{Cor-3}`, lines 480–492), `≥ 0`-side segment variant**:
for a convex region `P ⊆ {y | 0 ≤ y 1 - m * y 0 - c₀}` with strict interior side and bounded
nonparallel boundary segment along `y₁ = m y₀ + c₀`, the closed subdifferential over the relative
interior is an unbounded convex polyhedron (by reflection `z ↦ -z`). -/
theorem isConvexPolyhedron_and_unbounded_nonparallel_segment_edge_subdiff_ge {a b c : ℝ}
    (d e f₀ m c₀ t_l t_u : ℝ) (ha : 0 < a) (hc : 0 < c) (hdisc : b ^ 2 - 4 * a * c = 0)
    (hnonpar : 2 * a + b * m ≠ 0) (ht_lt : t_l < t_u)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex ℝ P)
    (hP_sub : P ⊆ {y | 0 ≤ y 1 - m * y 0 - c₀})
    (hP_edge : ∀ t ∈ Set.Icc t_l t_u, vec2 t (m * t + c₀) ∈ P)
    (hP_int : ∃ y₀ ∈ P, 0 < y₀ 1 - m * y₀ 0 - c₀) :
    let S := closure (⋃ t ∈ Set.Ioo t_l t_u,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (planarQuad a b c d e f₀ z : EReal) + charIndicator P z)
        (vec2 t (m * t + c₀)))
    TauCeti.IsConvexPolyhedron S ∧ ¬ Bornology.IsBounded S := by
  intro S
  let P' : Set (EuclideanSpace ℝ (Fin 2)) := Neg.neg '' P
  have hmem_neg : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ P' ↔ -z ∈ P := fun z ↦
    ⟨fun ⟨w, hw, hwz⟩ ↦ by simpa [← hwz], fun hz ↦ ⟨-z, hz, neg_neg z⟩⟩
  have hP' : Convex ℝ P' := fun x hx y hy a b ha' hb' hab ↦ by
    rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
    exact ⟨a • x' + b • y', hP hx' hy' ha' hb' hab, by ext i; simp; ring⟩
  have hP'_sub : P' ⊆ {y | y 1 - m * y 0 - (-c₀) ≤ 0} := fun y hy ↦ by
    have h := hP_sub ((hmem_neg y).mp hy)
    rw [Set.mem_ofPred_eq] at h ⊢; simp only [PiLp.neg_apply] at h; linarith
  have hP'_edge : ∀ t ∈ Set.Icc (-t_u) (-t_l), vec2 t (m * t + (-c₀)) ∈ P' := fun t ht ↦ by
    rw [hmem_neg, show -(vec2 t (m * t + (-c₀))) = vec2 (-t) (m * (-t) + c₀) from
      ext_vec2 (by simp) (by simp; ring)]
    exact hP_edge (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨y₀, hy₀P, hy₀_pos⟩ := hP_int
  have hP'_int : ∃ y₀ ∈ P', y₀ 1 - m * y₀ 0 - (-c₀) < 0 :=
    ⟨-y₀, (hmem_neg (-y₀)).mpr (by simp [hy₀P]), by simp only [PiLp.neg_apply]; linarith⟩
  let S' := closure (⋃ t ∈ Set.Ioo (-t_u) (-t_l),
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (planarQuad a b c (-d) (-e) f₀ z : EReal) + charIndicator P' z)
      (vec2 t (m * t + (-c₀))))
  obtain ⟨hS'_poly, hS'_unbdd⟩ :=
    isConvexPolyhedron_and_unbounded_nonparallel_segment_edge_subdiff (-d) (-e) f₀ m (-c₀)
      (-t_u) (-t_l) ha hc hdisc hnonpar (by linarith) hP' hP'_sub hP'_edge hP'_int
  have hq_neg : ∀ z : EuclideanSpace ℝ (Fin 2),
      planarQuad a b c (-d) (-e) f₀ (-z) = planarQuad a b c d e f₀ z := fun z ↦ by
    rw [planarQuad_apply, planarQuad_apply]; simp only [PiLp.neg_apply]; ring
  have hq_pos : ∀ z : EuclideanSpace ℝ (Fin 2),
      planarQuad a b c d e f₀ (-z) = planarQuad a b c (-d) (-e) f₀ z := fun z ↦ by
    rw [planarQuad_apply, planarQuad_apply]; simp only [PiLp.neg_apply]; ring
  have hI_neg : ∀ z : EuclideanSpace ℝ (Fin 2), charIndicator P' (-z) = charIndicator P z :=
    fun z ↦ by by_cases hz : z ∈ P <;>
      [rw [charIndicator_of_mem ((hmem_neg (-z)).mpr (by simp [hz])), charIndicator_of_mem hz];
       rw [charIndicator_of_notMem (fun h ↦ hz (by simpa using (hmem_neg (-z)).mp h)),
         charIndicator_of_notMem hz]]
  have hI_pos : ∀ z : EuclideanSpace ℝ (Fin 2), charIndicator P (-z) = charIndicator P' z :=
    fun z ↦ by simpa using (hI_neg (-z)).symm
  have hS_neg : S = Neg.neg '' S' := by
    have hU : (⋃ t ∈ Set.Ioo t_l t_u,
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (planarQuad a b c d e f₀ z : EReal) + charIndicator P z)
          (vec2 t (m * t + c₀))) =
        Neg.neg '' (⋃ t ∈ Set.Ioo (-t_u) (-t_l),
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (fun z ↦ (planarQuad a b c (-d) (-e) f₀ z : EReal) + charIndicator P' z)
            (vec2 t (m * t + (-c₀)))) := by
      ext s; simp only [Set.mem_image, Set.mem_iUnion, exists_prop]
      refine ⟨fun ⟨t, ht, hs⟩ ↦ ⟨-s, ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩, neg_neg s⟩,
        fun ⟨w, ⟨t, ht, hw⟩, hws⟩ ↦ ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩⟩
      · have hvec : -(vec2 t (m * t + c₀)) = vec2 (-t) (m * (-t) + (-c₀)) :=
          ext_vec2 (by simp) (by simp; ring)
        exact hvec ▸ cor3_sub_neg_mp hq_neg hI_neg hs
      · have hvec : -(vec2 t (m * t + (-c₀))) = vec2 (-t) (m * (-t) + c₀) :=
          ext_vec2 (by simp) (by simp; ring)
        rw [← hws]; exact hvec ▸ cor3_sub_neg_mp hq_pos hI_pos hw
    rw [show S = closure _ from rfl, hU]
    exact (Homeomorph.neg (EuclideanSpace ℝ (Fin 2))).image_closure _ |>.symm
  have hS_pre : S = (-ContinuousAffineMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ⁻¹' S' := by
    rw [hS_neg]; ext s
    simp only [Set.mem_image, Set.mem_preimage, ContinuousAffineMap.neg_apply,
      ContinuousAffineMap.coe_id, id_eq]
    exact ⟨fun ⟨w, hw, hws⟩ ↦ by simpa [← hws] using hw, fun hs ↦ ⟨-s, hs, neg_neg s⟩⟩
  refine ⟨hS_pre ▸ hS'_poly.preimage _, fun hb ↦ hS'_unbdd ?_⟩
  have hS'_img : S' = Neg.neg '' S := by
    rw [hS_neg]; ext s; simp only [Set.mem_image]
    exact ⟨fun hs ↦ ⟨-s, ⟨s, hs, rfl⟩, neg_neg s⟩, fun ⟨_, ⟨u, hu, rfl⟩, hu2⟩ ↦ by simpa [← hu2]⟩
  rw [show closure _ = S' from rfl, hS'_img]
  exact isometry_neg.lipschitzWith.isBounded_image hb

end Corollary3NonparallelEdges

/-! ### 2. Proposition 4: Parabolic Edge with Linear Function (lines 495–524) -/

section ParabolicEdgeProp4

private lemma parabolic_curve_perturbation_bd {a b c d e f₀ r M₂ : ℝ} (hr_pos : 0 < r)
    {x g t_dir : EuclideanSpace ℝ (Fin 2)}
    (hM₂ : (|a| + |b| + |c| + 1) * ((|g 0| + |g 1| + 1) ^ 2 + 1) ≤ M₂)
    (hx_bdry : planarQuad a b c d e f₀ x = 0)
    (hg_eq : g = vec2 (2 * a * x 0 + b * x 1 + d) (b * x 0 + 2 * c * x 1 + e))
    (hg_ne : g ≠ 0) (ht_dir : t_dir = vec2 (-g 1) (g 0)) :
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧
      ∀ t : ℝ, |t| ≤ δ₀ →
        let v := t • t_dir - (C * t ^ 2) • g
        planarQuad a b c d e f₀ (x + v) ≤ 0 ∧ dist (x + v) x < r := by
  have hgn2_pos : 0 < (g 0) ^ 2 + (g 1) ^ 2 := by
    by_contra hle; push Not at hle
    have hg0 : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
    have hg1 : g 1 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
    exact hg_ne (ext_vec2 hg0 hg1)
  have hM₂_pos : 0 < M₂ := by
    have hnn : 0 < (|a| + |b| + |c| + 1) * ((|g 0| + |g 1| + 1) ^ 2 + 1) := by positivity
    linarith
  let C : ℝ := (M₂ + 1) / ((g 0) ^ 2 + (g 1) ^ 2)
  have hC_pos : 0 < C := by positivity
  let δ₀ : ℝ := min (1 / (C * (|g 0| + |g 1| + 1) + 1)) (r / (2 * (‖t_dir‖ + C * ‖g‖ + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (div_pos hr_pos (by positivity))
  refine ⟨C, δ₀, hC_pos, hδ₀_pos, fun t ht ↦ ?_⟩
  intro v
  have ht_le1 : |t| ≤ 1 := (ht.trans (min_le_left _ _)).trans
    (div_le_one_of_le₀ (by linarith [show 0 ≤ C * (|g 0| + |g 1| + 1) by positivity])
      (by positivity))
  have hCt_bd : C * |t| * (|g 0| + |g 1| + 1) ≤ 1 := by
    have h1 : |t| ≤ 1 / (C * (|g 0| + |g 1| + 1) + 1) := ht.trans (min_le_left _ _)
    calc C * |t| * (|g 0| + |g 1| + 1)
        = (C * (|g 0| + |g 1| + 1)) * |t| := by ring
      _ ≤ (C * (|g 0| + |g 1| + 1)) * (1 / (C * (|g 0| + |g 1| + 1) + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hcomp : ∀ a₁ a₂ : ℝ, |a₁| ≤ |g 0| + |g 1| → |a₂| ≤ |g 0| + |g 1| →
      |t * a₁ - C * t ^ 2 * a₂| ≤ |t| * (|g 0| + |g 1| + 1) := fun a₁ a₂ ha₁ ha₂ ↦ by
    have ha₂' : C * |t| * |a₂| ≤ 1 := by
      have h1 : C * |t| * |a₂| ≤ C * |t| * (|g 0| + |g 1| + 1) :=
        mul_le_mul_of_nonneg_left (ha₂.trans (by linarith)) (by positivity)
      exact h1.trans hCt_bd
    calc |t * a₁ - C * t ^ 2 * a₂| ≤ |t * a₁| + |C * t ^ 2 * a₂| := abs_sub _ _
      _ = |t| * |a₁| + |t| * (C * |t| * |a₂|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hC_pos]; ring
      _ ≤ |t| * (|g 0| + |g 1|) + |t| * 1 := by gcongr
      _ = |t| * (|g 0| + |g 1| + 1) := by ring
  have hv0_bd : |v 0| ≤ |t| * (|g 0| + |g 1| + 1) := by
    rw [show v 0 = t * (-g 1) - C * t ^ 2 * g 0 by
      simp [v, ht_dir, PiLp.sub_apply, PiLp.smul_apply]]
    exact hcomp (-g 1) (g 0) (by rw [abs_neg]; linarith [abs_nonneg (g 0)])
      (by linarith [abs_nonneg (g 1)])
  have hv1_bd : |v 1| ≤ |t| * (|g 0| + |g 1| + 1) := by
    rw [show v 1 = t * g 0 - C * t ^ 2 * g 1 by
      simp [v, ht_dir, PiLp.sub_apply, PiLp.smul_apply]]
    exact hcomp (g 0) (g 1) (by linarith [abs_nonneg (g 1)]) (by linarith [abs_nonneg (g 0)])
  have hq_homog : a * (v 0) ^ 2 + b * v 0 * v 1 + c * (v 1) ^ 2 ≤ M₂ * t ^ 2 := by
    let U : ℝ := |t| * (|g 0| + |g 1| + 1)
    have hU_nn : 0 ≤ U := by positivity
    have hv0_sq : (v 0) ^ 2 ≤ U ^ 2 := by
      rw [← sq_abs (v 0), ← sq_abs U]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv0_bd.trans (le_abs_self _)) 2
    have hv1_sq : (v 1) ^ 2 ≤ U ^ 2 := by
      rw [← sq_abs (v 1), ← sq_abs U]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv1_bd.trans (le_abs_self _)) 2
    have h1 : a * (v 0) ^ 2 ≤ |a| * U ^ 2 :=
      mul_le_mul (le_abs_self a) hv0_sq (sq_nonneg _) (abs_nonneg _)
    have h2 : b * v 0 * v 1 ≤ |b| * U ^ 2 := (le_abs_self _).trans (by
      rw [abs_mul, abs_mul]; calc |b| * |v 0| * |v 1| ≤ |b| * U * U := by gcongr
        _ = |b| * U ^ 2 := by ring)
    have h3 : c * (v 1) ^ 2 ≤ |c| * U ^ 2 :=
      mul_le_mul (le_abs_self c) hv1_sq (sq_nonneg _) (abs_nonneg _)
    have hU_sq : U ^ 2 ≤ t ^ 2 * ((|g 0| + |g 1| + 1) ^ 2 + 1) := by
      dsimp only [U]; rw [mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    calc a * (v 0) ^ 2 + b * v 0 * v 1 + c * (v 1) ^ 2
        ≤ (|a| + |b| + |c| + 1) * U ^ 2 := by linarith [sq_nonneg U]
      _ ≤ (|a| + |b| + |c| + 1) * (t ^ 2 * ((|g 0| + |g 1| + 1) ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hU_sq (by positivity)
      _ ≤ M₂ * t ^ 2 := by nlinarith [sq_nonneg t]
  have hgg : inner ℝ g g = (g 0) ^ 2 + (g 1) ^ 2 := by rw [inner_vec2]; ring
  have hgt : inner ℝ g t_dir = 0 := by rw [ht_dir, inner_vec2, vec2_zero, vec2_one]; ring
  have htaylor : planarQuad a b c d e f₀ (x + v) =
      inner ℝ g v + (a * (v 0) ^ 2 + b * v 0 * v 1 + c * (v 1) ^ 2) := by
    rw [planarQuad_apply, inner_vec2, hg_eq, vec2_zero, vec2_one]
    have hx_val : planarQuad a b c d e f₀ x = 0 := hx_bdry
    rw [planarQuad_apply] at hx_val; simp only [PiLp.add_apply]; linear_combination hx_val
  have hlin : inner ℝ g v = -(M₂ + 1) * t ^ 2 := by
    dsimp only [v]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hgt, hgg, mul_zero, zero_sub]
    dsimp only [C]; field_simp [hgn2_pos.ne']
  refine ⟨by rw [htaylor, hlin]; nlinarith [hq_homog, sq_nonneg t], ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left]
  have hv_norm : ‖v‖ ≤ |t| * ‖t_dir‖ + C * |t| ^ 2 * ‖g‖ := by
    calc ‖v‖ ≤ ‖t • t_dir‖ + ‖(C * t ^ 2) • g‖ := norm_sub_le _ _
      _ = |t| * ‖t_dir‖ + C * |t| ^ 2 * ‖g‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_mul, abs_pow, abs_of_pos hC_pos]
  have ht_sq_le : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
  have hquad_norm : |t| * ‖t_dir‖ + C * |t| ^ 2 * ‖g‖ ≤ |t| * (‖t_dir‖ + C * ‖g‖ + 1) := by
    have hC_term : C * |t| ^ 2 * ‖g‖ ≤ C * |t| * ‖g‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_sq_le hC_pos.le) (norm_nonneg g)
    linarith [abs_nonneg t]
  have hδ_le : |t| * (‖t_dir‖ + C * ‖g‖ + 1) ≤ r / 2 :=
    (mul_le_mul_of_nonneg_right (ht.trans (min_le_right _ _)) (by positivity)).trans_eq
      (by field_simp)
  exact (hv_norm.trans (hquad_norm.trans hδ_le)).trans_lt (half_lt_self hr_pos)

/-- Exact convex normal cone at any smooth boundary point $x$ of a convex parabolic region
$P \subseteq \{y \mid q_C(y) \le 0\}$ ($q_C(x) = 0$, $\nabla q_C(x) \ne 0$, locally matching
$\{q_C \le 0\}$ around $x$): $N_P(x) = \{\lambda \nabla q_C(x) \mid 0 \le \lambda\}$. -/
theorem convexNormalCone_parabolicBoundary_eq_ray {a b c d e f₀ : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hdisc : b ^ 2 - 4 * a * c = 0)
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP_sub : P ⊆ {y | planarQuad a b c d e f₀ y ≤ 0})
    {x : EuclideanSpace ℝ (Fin 2)} (hxP : x ∈ P) (hx_bdry : planarQuad a b c d e f₀ x = 0)
    (hx_local : ∃ r : ℝ, 0 < r ∧
      {y : EuclideanSpace ℝ (Fin 2) | dist y x < r ∧ planarQuad a b c d e f₀ y ≤ 0} ⊆ P)
    (hg_ne : vec2 (2 * a * x 0 + b * x 1 + d) (b * x 0 + 2 * c * x 1 + e) ≠ 0) :
    convexNormalCone P x =
      {s : EuclideanSpace ℝ (Fin 2) | ∃ lam : ℝ, 0 ≤ lam ∧
        s = lam • vec2 (2 * a * x 0 + b * x 1 + d) (b * x 0 + 2 * c * x 1 + e)} := by
  let g : EuclideanSpace ℝ (Fin 2) :=
    vec2 (2 * a * x 0 + b * x 1 + d) (b * x 0 + 2 * c * x 1 + e)
  let t_dir : EuclideanSpace ℝ (Fin 2) := vec2 (-g 1) (g 0)
  have htaylor : ∀ v : EuclideanSpace ℝ (Fin 2),
      planarQuad a b c d e f₀ (x + v) =
        inner ℝ g v + (a * (v 0) ^ 2 + b * v 0 * v 1 + c * (v 1) ^ 2) := fun v ↦ by
    rw [planarQuad_apply, inner_vec2]; dsimp only [g]; rw [vec2_zero, vec2_one]
    have hx0 : planarQuad a b c d e f₀ x = 0 := hx_bdry
    rw [planarQuad_apply] at hx0; simp only [PiLp.add_apply]; linear_combination hx0
  have hgn2_pos : 0 < (g 0) ^ 2 + (g 1) ^ 2 := by
    by_contra hle; push Not at hle
    have hg0 : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
    have hg1 : g 1 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
    exact hg_ne (ext_vec2 hg0 hg1)
  have hgg : inner ℝ g g = (g 0) ^ 2 + (g 1) ^ 2 := by rw [inner_vec2]; ring
  ext s
  rw [mem_convexNormalCone_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, hs⟩
    obtain ⟨r, hr_pos, hball⟩ := hx_local
    obtain ⟨C, δ₀, hC_pos, hδ₀_pos, hquad_bd⟩ := parabolic_curve_perturbation_bd hr_pos le_rfl
      hx_bdry rfl hg_ne rfl (t_dir := t_dir) (g := g)
    have hst_zero : inner ℝ s t_dir = 0 := by
      have hsub_t : ∀ t : ℝ, |t| ≤ δ₀ →
          t * inner ℝ s t_dir - C * t ^ 2 * inner ℝ s g ≤ 0 := fun t ht ↦ by
        obtain ⟨hq, hd⟩ := hquad_bd t ht
        have h1 := hs _ (hball ⟨hd, hq⟩)
        rwa [add_sub_cancel_left, inner_sub_right, real_inner_smul_right,
          real_inner_smul_right] at h1
      have hlin_le : ∀ α K : ℝ, 0 ≤ K →
          (∀ t : ℝ, 0 < t → t ≤ δ₀ → t * α - K * t ^ 2 ≤ 0) → α ≤ 0 := by
        intro α K hK hsub_pos
        by_contra hgt; push Not at hgt
        let t : ℝ := min δ₀ (α / (2 * (K + 1)))
        have ht_pos : 0 < t := lt_min hδ₀_pos (div_pos hgt (by positivity))
        have h1 := hsub_pos t ht_pos (min_le_left _ _)
        have hdiv : α ≤ t * K := by
          have hid : t * (α - K * t) ≤ 0 := by linarith
          linarith [nonpos_of_mul_nonpos_right hid ht_pos]
        have h3 : t * K ≤ α / 2 := calc
          t * K ≤ (α / (2 * (K + 1))) * (K + 1) :=
            mul_le_mul (min_le_right _ _) (by linarith) hK (by positivity)
          _ = α / 2 := by field_simp [show K + 1 ≠ 0 by positivity]
        linarith
      have hpos_lim : inner ℝ s t_dir ≤ 0 :=
        hlin_le (inner ℝ s t_dir) (C * |inner ℝ s g|) (by positivity) fun t ht htδ ↦ by
          have h1 := hsub_t t (by rwa [abs_of_pos ht])
          nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (inner ℝ s g))
            (mul_nonneg hC_pos.le (sq_nonneg t))]
      have hneg_lim : 0 ≤ inner ℝ s t_dir := by
        have h1 := hlin_le (-inner ℝ s t_dir) (C * |inner ℝ s g|) (by positivity) fun t ht htδ ↦ by
          have h2 := hsub_t (-t) (by rwa [abs_neg, abs_of_pos ht])
          nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (inner ℝ s g))
            (mul_nonneg hC_pos.le (sq_nonneg t))]
        linarith
      linarith
    have hsg_nn : 0 ≤ inner ℝ s g := by
      let Mg : ℝ := |a * (g 0) ^ 2 + b * g 0 * g 1 + c * (g 1) ^ 2| + 1
      let ε : ℝ := min (((g 0) ^ 2 + (g 1) ^ 2) / Mg) (r / (2 * (‖g‖ + 1)))
      have hε_pos : 0 < ε := lt_min (by positivity) (div_pos hr_pos (by positivity))
      have hq_in : planarQuad a b c d e f₀ (x + (-ε) • g) ≤ 0 := by
        rw [htaylor ((-ε) • g), real_inner_smul_right, hgg]
        have hq_eq : a * (((-ε) • g) 0) ^ 2 + b * (((-ε) • g) 0) * (((-ε) • g) 1) +
            c * (((-ε) • g) 1) ^ 2 =
            ε ^ 2 * (a * (g 0) ^ 2 + b * g 0 * g 1 + c * (g 1) ^ 2) := by
          simp only [PiLp.smul_apply, smul_eq_mul]; ring
        rw [hq_eq]
        have h1 : ε * (a * (g 0) ^ 2 + b * g 0 * g 1 + c * (g 1) ^ 2) ≤ ε * Mg :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by dsimp only [Mg]; linarith)) hε_pos.le
        have h2 : ε * Mg ≤ (g 0) ^ 2 + (g 1) ^ 2 :=
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
            (div_mul_cancel₀ _ (by positivity))
        nlinarith [mul_le_mul_of_nonneg_left h2 hε_pos.le]
      have hd_in : dist (x + (-ε) • g) x < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos hε_pos]
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_lt
          (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg g])
      have h1 := hs _ (hball ⟨hd_in, hq_in⟩)
      rw [add_sub_cancel_left, real_inner_smul_right] at h1
      by_contra hneg; push Not at hneg
      have hpos_prod := mul_pos_of_neg_of_neg (neg_neg_of_pos hε_pos) hneg
      linarith
    have hi2 : s 0 * (-g 1) + s 1 * g 0 = 0 := by
      calc s 0 * (-g 1) + s 1 * g 0 = inner ℝ s t_dir := by rw [inner_vec2]; simp [t_dir]
        _ = 0 := hst_zero
    have hsg_eq : inner ℝ s g = s 0 * g 0 + s 1 * g 1 := by rw [inner_vec2]
    refine ⟨inner ℝ s g / ((g 0) ^ 2 + (g 1) ^ 2), div_nonneg hsg_nn hgn2_pos.le, ?_⟩
    change s = (inner ℝ s g / ((g 0) ^ 2 + (g 1) ^ 2)) • g
    refine ext_vec2 ?_ ?_ <;>
      · simp only [PiLp.smul_apply, smul_eq_mul]; rw [hsg_eq]
        field_simp [hgn2_pos.ne']
        first | linear_combination (-g 1) * hi2 | linear_combination g 0 * hi2
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨hxP, fun y hy ↦ ?_⟩
    have hy_le := hP_sub hy; rw [Set.mem_ofPred_eq] at hy_le
    rw [real_inner_smul_left]
    have hdiff : planarQuad a b c d e f₀ y =
        planarQuad a b c d e f₀ x + inner ℝ g (y - x) +
          (a * (y 0 - x 0) ^ 2 + b * (y 0 - x 0) * (y 1 - x 1) + c * (y 1 - x 1) ^ 2) := by
      conv_lhs => rw [show y = x + (y - x) by abel]
      rw [htaylor (y - x), hx_bdry, zero_add]; simp only [PiLp.sub_apply]
    have hquad_nn := quad_homog_nonneg_cone ha hc hdisc (y 0 - x 0) (y 1 - x 1)
    exact mul_nonpos_of_nonneg_of_nonpos hlam (by linarith)

/-- The two-ray conic hull $\{\alpha w_1 + \beta w_2 \mid \alpha \ge 0,\; \beta \ge 0\}$ in
$\mathbb{R}^2$. -/
def twoRayCone (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ s = α • w₁ + β • w₂}

theorem twoRayCone_def (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    twoRayCone w₁ w₂ = {s | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ s = α • w₁ + β • w₂} := (rfl)

@[simp, grind =]
theorem mem_twoRayCone_iff {w₁ w₂ s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ twoRayCone w₁ w₂ ↔ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ s = α • w₁ + β • w₂ := Iff.rfl

/-- Whenever `w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 ≠ 0`, `twoRayCone w₁ w₂` is a convex polyhedron cut out by
two halfspaces and is unbounded. -/
theorem isConvexPolyhedron_twoRayCone {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 ≠ 0) :
    TauCeti.IsConvexPolyhedron (twoRayCone w₁ w₂) ∧ ¬ Bornology.IsBounded (twoRayCone w₁ w₂) := by
  let det : ℝ := w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0
  have hdet' : det ≠ 0 := hdet
  let α₁ : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ := affPlanarCone (-w₂ 1 / det) (w₂ 0 / det) 0
  let α₂ : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ := affPlanarCone (w₁ 1 / det) (-w₁ 0 / det) 0
  have hcone_eq : twoRayCone w₁ w₂ = {s | α₁ s ≤ 0 ∧ α₂ s ≤ 0} := by
    ext s
    rw [mem_twoRayCone_iff, Set.mem_ofPred_eq, affPlanarCone_apply, affPlanarCone_apply]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : (-w₂ 1 / det) * (a * w₁ 0 + b * w₂ 0) +
          (w₂ 0 / det) * (a * w₁ 1 + b * w₂ 1) + 0 = -a := by
        field_simp [hdet']; dsimp only [det]; ring
      have h2 : (w₁ 1 / det) * (a * w₁ 0 + b * w₂ 0) +
          (-w₁ 0 / det) * (a * w₁ 1 + b * w₂ 1) + 0 = -b := by
        field_simp [hdet']; dsimp only [det]; ring
      rw [h1, h2]; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨-((-w₂ 1 / det) * s 0 + (w₂ 0 / det) * s 1),
        -((w₁ 1 / det) * s 0 + (-w₁ 0 / det) * s 1), by linarith, by linarith, ?_⟩
      apply ext_vec2 <;>
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hdet']; dsimp only [det]; ring
  have hpoly : TauCeti.IsConvexPolyhedron (twoRayCone w₁ w₂) := by
    rw [hcone_eq]
    convert TauCeti.isConvexPolyhedron_setOf_forall ![α₁, α₂] using 1
    ext s; simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  refine ⟨hpoly, fun hb ↦ ?_⟩
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hw₁_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr fun h0 ↦ hdet (by simp [h0])
  let c : ℝ := (max R 0 + 1) / ‖w₁‖
  have hc_nn : 0 ≤ c := div_nonneg (by positivity) hw₁_pos.le
  have hmem_ray : c • w₁ ∈ twoRayCone w₁ w₂ := ⟨c, 0, hc_nn, le_rfl, by simp⟩
  have hball := mem_closedBall_zero_iff.mp (hR hmem_ray)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn, div_mul_cancel₀ _ hw₁_pos.ne'] at hball
  linarith [le_max_left R 0]

/-- Every `twoRayCone w₁ w₂` is a finitely generated polyhedral cone (`IsPolyhedralConeSet`) via
the two generators `D = {w₁, w₂}`. -/
theorem isPolyhedralConeSet_twoRayCone (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    IsPolyhedralConeSet (twoRayCone w₁ w₂) := by
  classical
  rw [isPolyhedralConeSet_iff]
  refine ⟨{w₁, w₂}, Set.ext fun s ↦ ?_⟩
  rw [mem_twoRayCone_iff, SetLike.mem_coe, PointedCone.mem_hull_set]
  constructor
  · rintro ⟨α, β, hα, hβ, rfl⟩
    refine ⟨Finsupp.single w₁ α + Finsupp.single w₂ β, ?_, fun y ↦ ?_, ?_⟩
    · refine Set.Subset.trans (Finset.coe_subset.mpr Finsupp.support_add) fun z hz ↦ ?_
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hz
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      exact hz.elim (fun h ↦ Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h)))
        (fun h ↦ Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h)))
    · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; split_ifs <;> linarith
    · rw [Finsupp.sum_add_index' (fun m ↦ zero_smul ℝ m) (fun m a b ↦ add_smul a b m),
        Finsupp.sum_single_index (h := fun m (r : ℝ) ↦ r • m) (zero_smul ℝ w₁),
        Finsupp.sum_single_index (h := fun m (r : ℝ) ↦ r • m) (zero_smul ℝ w₂)]
  · rintro ⟨c, hsupp, hnn, rfl⟩
    have hsub : c.support ⊆ ({w₁, w₂} : Finset (EuclideanSpace ℝ (Fin 2))) := fun z hz ↦ by
      simpa using hsupp hz
    by_cases hw : w₁ = w₂
    · subst hw
      have hsub1 : c.support ⊆ ({w₁} : Finset (EuclideanSpace ℝ (Fin 2))) := by simpa using hsub
      refine ⟨c w₁, 0, hnn w₁, le_rfl, ?_⟩
      rw [zero_smul, add_zero]
      change (∑ m ∈ c.support, c m • m) = c w₁ • w₁
      rw [Finset.sum_subset hsub1 (fun y _ hy ↦ by
        rw [Finsupp.notMem_support_iff.mp hy, zero_smul]), Finset.sum_singleton]
    · refine ⟨c w₁, c w₂, hnn w₁, hnn w₂, ?_⟩
      change (∑ m ∈ c.support, c m • m) = c w₁ • w₁ + c w₂ • w₂
      rw [Finset.sum_subset hsub (fun y _ hy ↦ by
        rw [Finsupp.notMem_support_iff.mp hy, zero_smul]), Finset.sum_pair hw]

/-- **Proposition 4 (`\label{Prop-4}`, lines 495–518)**: for a linear/affine function
$l(x) = g_0 x_0 + g_1 x_1 + g_2$ and a non-degenerate parabolic curve $q_C(x) = 0$
($0 < a$, $b^2 - 4ac = 0$, $2 a e - b d \ne 0$), the union of the normal-cone rays
$\{\nabla l + \lambda \nabla q_C(x) \mid 0 \le \lambda\}$ as $x$ varies over the parabolic arc
with parameter $u(x) = 2 a x_0 + b x_1 \in [u_l, u_r]$ equals the shifted unbounded polyhedral
cone $\nabla l + \mathrm{twoRayCone}(\nabla q_C(x_l), \nabla q_C(x_r))$ with apex
$\nabla l = (g_0, g_1)$. -/
private lemma prop4_gradQ_u_eq {a b c d e : ℝ} (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let u := 2 * a * x 0 + b * x 1
    vec2 (2 * a * x 0 + b * x 1 + d) (b * x 0 + 2 * c * x 1 + e) =
      vec2 (u + d) ((b * u + 2 * a * e) / (2 * a)) := by
  refine ext_vec2 (by simp) ?_
  have hb2 : b ^ 2 = 4 * a * c := sub_eq_zero.mp hdisc
  simp only [vec2_one]; field_simp [ha.ne']; linear_combination -x 1 * hb2

private lemma prop4_arc_point_exists {a b c d e f₀ : ℝ}
    (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = 0) (hnondeg : 2 * a * e - b * d ≠ 0)
    (x_l x_r : EuclideanSpace ℝ (Fin 2)) {α β : ℝ} (hsum_pos : 0 < α + β) :
    let gradQ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ vec2 (2 * a * x 0 + b * x 1 + d) (b * x 0 + 2 * c * x 1 + e)
    ∃ x : EuclideanSpace ℝ (Fin 2),
      planarQuad a b c d e f₀ x = 0 ∧
      2 * a * x 0 + b * x 1 =
        (1 - β / (α + β)) * (2 * a * x_l 0 + b * x_l 1) +
        (β / (α + β)) * (2 * a * x_r 0 + b * x_r 1) ∧
      (α + β) • gradQ x = α • gradQ x_l + β • gradQ x_r := by
  intro gradQ
  let θ : ℝ := β / (α + β)
  let u₀ : ℝ := (1 - θ) * (2 * a * x_l 0 + b * x_l 1) + θ * (2 * a * x_r 0 + b * x_r 1)
  let y1 : ℝ := -((u₀ + d) ^ 2 + (4 * a * f₀ - d ^ 2)) / (2 * (2 * a * e - b * d))
  let y0 : ℝ := (u₀ - b * y1) / (2 * a)
  let x : EuclideanSpace ℝ (Fin 2) := vec2 y0 y1
  have hxu : 2 * a * x 0 + b * x 1 = u₀ := by
    dsimp only [x, y0]; rw [vec2_zero, vec2_one]; field_simp [ha.ne']; ring
  have hx_parab : planarQuad a b c d e f₀ x = 0 := by
    have h4a : 4 * a * planarQuad a b c d e f₀ x =
        (2 * a * x 0 + b * x 1 + d) ^ 2 + 2 * (2 * a * e - b * d) * x 1 +
          (4 * a * f₀ - d ^ 2) := by
      rw [planarQuad_apply]; have hb2 : b ^ 2 = 4 * a * c := sub_eq_zero.mp hdisc
      linear_combination -((x 1) ^ 2) * hb2
    have hmul_y1 : 2 * (2 * a * e - b * d) * y1 = -((u₀ + d) ^ 2 + (4 * a * f₀ - d ^ 2)) :=
      mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hnondeg)
    have hrhs0 : (2 * a * x 0 + b * x 1 + d) ^ 2 + 2 * (2 * a * e - b * d) * x 1 +
        (4 * a * f₀ - d ^ 2) = 0 := by
      rw [hxu]; change (u₀ + d) ^ 2 + 2 * (2 * a * e - b * d) * y1 + (4 * a * f₀ - d ^ 2) = 0
      rw [hmul_y1]; ring
    rw [hrhs0] at h4a
    exact (mul_eq_zero.mp h4a).resolve_left (mul_ne_zero (by norm_num) ha.ne')
  refine ⟨x, hx_parab, hxu, ?_⟩
  have hgx := prop4_gradQ_u_eq (d := d) (e := e) ha hdisc x
  have hgxl := prop4_gradQ_u_eq (d := d) (e := e) ha hdisc x_l
  have hgxr := prop4_gradQ_u_eq (d := d) (e := e) ha hdisc x_r
  dsimp only [gradQ] at hgx hgxl hgxr ⊢
  rw [hgx, hgxl, hgxr, hxu]
  refine ext_vec2 ?_ ?_
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero]
    dsimp only [u₀, θ]; field_simp [hsum_pos.ne']; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_one]
    dsimp only [u₀, θ]; field_simp [hsum_pos.ne', ha.ne']; ring

theorem prop4_affine_parabolicArc_subdifferential {a b c d e f₀ g₀ g₁ : ℝ}
    (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = 0) (hnondeg : 2 * a * e - b * d ≠ 0)
    {x_l x_r : EuclideanSpace ℝ (Fin 2)}
    (hxl_parab : planarQuad a b c d e f₀ x_l = 0)
    (hxr_parab : planarQuad a b c d e f₀ x_r = 0)
    (hu_lt : 2 * a * x_l 0 + b * x_l 1 < 2 * a * x_r 0 + b * x_r 1) :
    let gradQ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ vec2 (2 * a * x 0 + b * x 1 + d) (b * x 0 + 2 * c * x 1 + e)
    let arc : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | planarQuad a b c d e f₀ x = 0 ∧
        2 * a * x_l 0 + b * x_l 1 ≤ 2 * a * x 0 + b * x 1 ∧
        2 * a * x 0 + b * x 1 ≤ 2 * a * x_r 0 + b * x_r 1}
    (⋃ x ∈ arc, {s : EuclideanSpace ℝ (Fin 2) |
      ∃ lam : ℝ, 0 ≤ lam ∧ s = vec2 g₀ g₁ + lam • gradQ x}) =
      {s : EuclideanSpace ℝ (Fin 2) | ∃ n ∈ twoRayCone (gradQ x_l) (gradQ x_r),
        s = vec2 g₀ g₁ + n} ∧
      TauCeti.IsConvexPolyhedron (twoRayCone (gradQ x_l) (gradQ x_r)) ∧
      ¬ Bornology.IsBounded (twoRayCone (gradQ x_l) (gradQ x_r)) := by
  intro gradQ arc
  let u_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 * a * x 0 + b * x 1
  have hu_lt' : u_fn x_l < u_fn x_r := hu_lt
  have hdet_ne : (gradQ x_l) 0 * (gradQ x_r) 1 - (gradQ x_l) 1 * (gradQ x_r) 0 ≠ 0 := by
    have hgxl := prop4_gradQ_u_eq (d := d) (e := e) ha hdisc x_l
    have hgxr := prop4_gradQ_u_eq (d := d) (e := e) ha hdisc x_r
    dsimp only [gradQ] at hgxl hgxr ⊢
    rw [hgxl, hgxr, vec2_zero, vec2_one, vec2_zero, vec2_one]
    have hid : (u_fn x_l + d) * ((b * u_fn x_r + 2 * a * e) / (2 * a)) -
        ((b * u_fn x_l + 2 * a * e) / (2 * a)) * (u_fn x_r + d) =
        (u_fn x_l - u_fn x_r) * (2 * a * e - b * d) / (2 * a) := by
      dsimp only [u_fn]; field_simp [ha.ne']; ring
    rw [hid]
    exact div_ne_zero (mul_ne_zero (by dsimp only [u_fn]; linarith) hnondeg) (by linarith)
  refine ⟨?_, isConvexPolyhedron_twoRayCone hdet_ne⟩
  ext s; simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, mem_twoRayCone_iff]
  constructor
  · rintro ⟨x, ⟨-, hx_lo, hx_hi⟩, lam, hlam, rfl⟩
    change u_fn x_l ≤ u_fn x at hx_lo; change u_fn x ≤ u_fn x_r at hx_hi
    let θ : ℝ := (u_fn x - u_fn x_l) / (u_fn x_r - u_fn x_l)
    have hden_pos : 0 < u_fn x_r - u_fn x_l := sub_pos.mpr hu_lt'
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx_lo) hden_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (sub_le_sub_right hx_hi _)
    have hgrad_combo : gradQ x = (1 - θ) • gradQ x_l + θ • gradQ x_r := by
      have hgx := prop4_gradQ_u_eq (d := d) (e := e) ha hdisc x
      have hgxl := prop4_gradQ_u_eq (d := d) (e := e) ha hdisc x_l
      have hgxr := prop4_gradQ_u_eq (d := d) (e := e) ha hdisc x_r
      dsimp only [gradQ] at hgx hgxl hgxr ⊢; rw [hgx, hgxl, hgxr]
      refine ext_vec2 ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero]
        dsimp only [θ, u_fn]; field_simp [hden_pos.ne']; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_one]
        dsimp only [θ, u_fn]; field_simp [hden_pos.ne', ha.ne']; ring
    refine ⟨lam • gradQ x, ⟨lam * (1 - θ), lam * θ, mul_nonneg hlam (by linarith),
      mul_nonneg hlam hθ0, ?_⟩, rfl⟩
    rw [hgrad_combo, smul_add, smul_smul, smul_smul]
  · rintro ⟨n, ⟨α, β, hα, hβ, rfl⟩, rfl⟩
    rcases hβ.eq_or_lt with rfl | hβ_pos
    · exact ⟨x_l, ⟨hxl_parab, le_rfl, hu_lt'.le⟩, α, hα, by simp⟩
    · rcases hα.eq_or_lt with rfl | hα_pos
      · exact ⟨x_r, ⟨hxr_parab, hu_lt'.le, le_rfl⟩, β, hβ, by simp⟩
      · have hsum_pos : 0 < α + β := by linarith
        obtain ⟨x, hx_parab, hxu, hgrad_combo⟩ :=
          prop4_arc_point_exists (d := d) (e := e) (f₀ := f₀) ha hdisc hnondeg x_l x_r hsum_pos
        have hθ0 : 0 ≤ β / (α + β) := div_nonneg hβ hsum_pos.le
        have hθ1 : β / (α + β) ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
        refine ⟨x, ⟨hx_parab, ?_, ?_⟩, α + β, hsum_pos.le, by rw [hgrad_combo]⟩
        · change u_fn x_l ≤ u_fn x; dsimp only [u_fn]; rw [hxu]; nlinarith [hu_lt']
        · change u_fn x ≤ u_fn x_r; dsimp only [u_fn]; rw [hxu]; nlinarith [hu_lt']

/-- **Proposition 4 (`\label{Prop-4}`, lines 495–518) wired to `TauCeti.subdifferential`**:
for an affine function $l(z) = g_0 z_0 + g_1 z_1 + g_2$ on a convex parabolic region $P \subseteq
\{y \mid q_C(y) \le 0\}$ whose open parabolic boundary arc `openArc` ($q_C = 0$, $u(x_l) < u(x) <
u(x_r)$) locally matches $\{q_C \le 0\}$ inside $P$, the closure of the union of subdifferentials
$\partial(l + \delta_P)(x)$ over $x \in \mathrm{openArc}$ equals the shifted unbounded polyhedral
cone $\nabla l + \mathrm{twoRayCone}(\nabla q_C(x_l), \nabla q_C(x_r))$. -/
theorem prop4_subdifferential_affine_parabolicArc_eq {a b c d e f₀ g₀ g₁ g₂ : ℝ}
    (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = 0) (hnondeg : 2 * a * e - b * d ≠ 0)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex ℝ P)
    (hP_sub : P ⊆ {y | planarQuad a b c d e f₀ y ≤ 0})
    {x_l x_r : EuclideanSpace ℝ (Fin 2)}
    (hxl_parab : planarQuad a b c d e f₀ x_l = 0)
    (hxr_parab : planarQuad a b c d e f₀ x_r = 0)
    (hu_lt : 2 * a * x_l 0 + b * x_l 1 < 2 * a * x_r 0 + b * x_r 1)
    (harc_sub : ∀ x : EuclideanSpace ℝ (Fin 2),
      planarQuad a b c d e f₀ x = 0 →
      2 * a * x_l 0 + b * x_l 1 < 2 * a * x 0 + b * x 1 →
      2 * a * x 0 + b * x 1 < 2 * a * x_r 0 + b * x_r 1 →
      x ∈ P ∧ ∃ r : ℝ, 0 < r ∧
        {y : EuclideanSpace ℝ (Fin 2) | dist y x < r ∧ planarQuad a b c d e f₀ y ≤ 0} ⊆ P) :
    let gradQ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ vec2 (2 * a * x 0 + b * x 1 + d) (b * x 0 + 2 * c * x 1 + e)
    let openArc : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | planarQuad a b c d e f₀ x = 0 ∧
        2 * a * x_l 0 + b * x_l 1 < 2 * a * x 0 + b * x 1 ∧
        2 * a * x 0 + b * x 1 < 2 * a * x_r 0 + b * x_r 1}
    closure (⋃ x ∈ openArc,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ ((g₀ * z 0 + g₁ * z 1 + g₂ : ℝ) : EReal) + charIndicator P z) x) =
      {s : EuclideanSpace ℝ (Fin 2) | ∃ n ∈ twoRayCone (gradQ x_l) (gradQ x_r),
        s = vec2 g₀ g₁ + n} ∧
      TauCeti.IsConvexPolyhedron
        {s : EuclideanSpace ℝ (Fin 2) | ∃ n ∈ twoRayCone (gradQ x_l) (gradQ x_r),
          s = vec2 g₀ g₁ + n} ∧
      ¬ Bornology.IsBounded
        {s : EuclideanSpace ℝ (Fin 2) | ∃ n ∈ twoRayCone (gradQ x_l) (gradQ x_r),
          s = vec2 g₀ g₁ + n} := by
  intro gradQ openArc
  have hc_nn : 0 ≤ c := by
    have hb2 : b ^ 2 = 4 * a * c := sub_eq_zero.mp hdisc
    nlinarith [sq_nonneg b]
  have hgradQ_ne : ∀ x : EuclideanSpace ℝ (Fin 2), gradQ x ≠ 0 := fun x h0 ↦ by
    have h00 : gradQ x 0 = 0 := congrArg (· 0) h0
    have h01 : gradQ x 1 = 0 := congrArg (· 1) h0
    simp only [gradQ, vec2_zero, vec2_one] at h00 h01
    have hb2 : b ^ 2 = 4 * a * c := sub_eq_zero.mp hdisc
    have hid : 2 * a * (b * x 0 + 2 * c * x 1 + e) - b * (2 * a * x 0 + b * x 1 + d) =
        2 * a * e - b * d := by linear_combination -x 1 * hb2
    simp [h00, h01] at hid; exact hnondeg hid.symm
  let l : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ g₀ * z 0 + g₁ * z 1 + g₂
  have hl_eq : l = planarQuad 0 0 0 g₀ g₁ g₂ := by ext z; rw [planarQuad_apply]; ring
  have hl_conv : ConvexOn ℝ Set.univ l :=
    hl_eq ▸ convexOn_univ_planarQuad_of_disc_eq_zero le_rfl le_rfl (by ring) g₀ g₁ g₂
  have hl_grad : ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt l (vec2 g₀ g₁) x := fun x ↦ by
    have hg := hasGradientAt_planarQuad 0 0 0 g₀ g₁ g₂ x
    have hvec : vec2 (2 * 0 * x 0 + 0 * x 1 + g₀) (0 * x 0 + 2 * 0 * x 1 + g₁) = vec2 g₀ g₁ :=
      ext_vec2 (by simp) (by simp)
    rwa [← hl_eq, hvec] at hg
  have hsub_pt : ∀ x ∈ openArc,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (l z : EReal) + charIndicator P z) x =
        {s : EuclideanSpace ℝ (Fin 2) | ∃ lam : ℝ, 0 ≤ lam ∧ s = vec2 g₀ g₁ + lam • gradQ x} := by
    intro x hx; obtain ⟨hxP, hx_loc⟩ := harc_sub x hx.1 hx.2.1 hx.2.2
    rw [subdifferential_convex_differentiable_add_charIndicator_eq hl_conv hl_grad hP hxP,
      convexNormalCone_parabolicBoundary_eq_ray ha.le hc_nn hdisc hP_sub hxP hx.1 hx_loc
        (hgradQ_ne x)]
    ext s; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨n, ⟨lam, hlam, hn⟩, hs⟩ ↦ ⟨lam, hlam, hs.symm.trans (by rw [hn])⟩,
      fun ⟨lam, hlam, hs⟩ ↦ ⟨lam • gradQ x, ⟨lam, hlam, rfl⟩, hs.symm⟩⟩
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {s | ∃ n ∈ twoRayCone (gradQ x_l) (gradQ x_r), s = vec2 g₀ g₁ + n}
  obtain ⟨harc_eq, hcone_poly, hcone_unbdd⟩ := prop4_affine_parabolicArc_subdifferential
    (g₀ := g₀) (g₁ := g₁) ha hdisc hnondeg hxl_parab hxr_parab hu_lt
  let T : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousAffineMap.id ℝ _ - ContinuousAffineMap.const ℝ _ (vec2 g₀ g₁)
  have hK_eq : K = T ⁻¹' twoRayCone (gradQ x_l) (gradQ x_r) := by
    ext s
    simp only [K, Set.mem_ofPred_eq, Set.mem_preimage, T, ContinuousAffineMap.sub_apply,
      ContinuousAffineMap.coe_id, ContinuousAffineMap.coe_const, Function.const_apply, id_eq]
    exact ⟨fun ⟨n, hn, hs⟩ ↦ by simpa [hs] using hn, fun hs ↦ ⟨s - vec2 g₀ g₁, hs, by abel⟩⟩
  have hK_poly : TauCeti.IsConvexPolyhedron K := hK_eq ▸ hcone_poly.preimage T
  have hK_unbdd : ¬ Bornology.IsBounded K := fun hb ↦ hcone_unbdd <| by
    have heq : twoRayCone (gradQ x_l) (gradQ x_r) = (fun s ↦ -vec2 g₀ g₁ + s) '' K := by
      ext n; simp only [K, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun hn ↦ ⟨vec2 g₀ g₁ + n, ⟨n, hn, rfl⟩, by abel⟩,
        fun ⟨s, ⟨m, hm, hms⟩, hns⟩ ↦ by rw [← hns, hms, neg_add_cancel_left]; exact hm⟩
    rw [heq]; exact (isometry_add_left (-vec2 g₀ g₁)).lipschitzWith.isBounded_image hb
  refine ⟨?_, hK_poly, hK_unbdd⟩
  refine Set.Subset.antisymm (closure_minimal (Set.iUnion₂_subset fun x hx s hs ↦ ?_)
    hK_poly.isClosed) fun s hs ↦ ?_
  · rw [hsub_pt x hx] at hs; rw [← harc_eq]
    exact Set.mem_iUnion₂.mpr ⟨x, ⟨hx.1, hx.2.1.le, hx.2.2.le⟩, hs⟩
  · rw [Metric.mem_closure_iff]; intro ε hε
    rcases hs with ⟨n, hn, rfl⟩; rw [mem_twoRayCone_iff] at hn
    rcases hn with ⟨α, β, hα, hβ, rfl⟩
    let δ : ℝ := ε / (2 * (‖gradQ x_l + gradQ x_r‖ + 1))
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    let α' : ℝ := α + δ; let β' : ℝ := β + δ
    have hα'_pos : 0 < α' := by linarith
    have hβ'_pos : 0 < β' := by linarith
    have hsum_pos : 0 < α' + β' := by linarith
    obtain ⟨x, hx_parab, hxu, hgrad_combo⟩ := prop4_arc_point_exists (d := d) (e := e)
      (f₀ := f₀) ha hdisc hnondeg x_l x_r hsum_pos
    have hθ_pos : 0 < β' / (α' + β') := div_pos hβ'_pos hsum_pos
    have hθ_lt1 : β' / (α' + β') < 1 := (div_lt_one hsum_pos).mpr (by linarith)
    have hx_open : x ∈ openArc :=
      ⟨hx_parab, by rw [hxu]; nlinarith [hu_lt], by rw [hxu]; nlinarith [hu_lt]⟩
    let y : EuclideanSpace ℝ (Fin 2) := vec2 g₀ g₁ + (α' + β') • gradQ x
    have hy_mem : y ∈ ⋃ x ∈ openArc,
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (l z : EReal) + charIndicator P z) x :=
      Set.mem_iUnion₂.mpr ⟨x, hx_open, by rw [hsub_pt x hx_open]; exact ⟨α' + β', hsum_pos.le, rfl⟩⟩
    refine ⟨y, hy_mem, ?_⟩
    have hdiff : y - (vec2 g₀ g₁ + (α • gradQ x_l + β • gradQ x_r)) =
        δ • (gradQ x_l + gradQ x_r) := by
      dsimp only [y]; rw [hgrad_combo]
      have hαβ : α' • gradQ x_l + β' • gradQ x_r - (α • gradQ x_l + β • gradQ x_r) =
          δ • (gradQ x_l + gradQ x_r) := by
        dsimp only [α', β']; rw [add_smul, add_smul, smul_add]; abel
      rw [add_sub_add_left_eq_sub, hαβ]
    rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
    calc δ * ‖gradQ x_l + gradQ x_r‖
        ≤ (ε / (2 * (‖gradQ x_l + gradQ x_r‖ + 1))) * (‖gradQ x_l + gradQ x_r‖ + 1) := by
          gcongr; linarith
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

/-- Verification of the Piece 1 parabolic-edge subdifferential cone in Section 4 Example
(line 523): the two-ray cone generated by the parabolic boundary gradients at $(0, 0)$ and
$(1 / 2, 3 / 2)$ shifted by $\nabla l = (2, 0)$ equals
$\{s \mid 0 \le s_1 \land s_0 + s_1 - 2 \le 0\}$. -/
theorem subdifferential_piece1Example_parabolicArc_cone :
    let gradQ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ vec2 (2 * x 0 + 2 * x 1 - 8) (2 * x 0 + 2 * x 1)
    {s : EuclideanSpace ℝ (Fin 2) |
      ∃ n ∈ twoRayCone (gradQ (vec2 0 0)) (gradQ (vec2 (1 / 2) (3 / 2))), s = vec2 2 0 + n} =
      {s : EuclideanSpace ℝ (Fin 2) | 0 ≤ s 1 ∧ s 0 + s 1 - 2 ≤ 0} := by
  intro gradQ
  have hv0 : gradQ (vec2 0 0) = vec2 (-8) 0 := ext_vec2 (by simp [gradQ]) (by simp [gradQ])
  have hv1 : gradQ (vec2 (1 / 2) (3 / 2)) = vec2 (-4) 4 :=
    ext_vec2 (by simp [gradQ]; norm_num) (by simp [gradQ]; norm_num)
  rw [hv0, hv1]; ext s; simp only [Set.mem_ofPred_eq, mem_twoRayCone_iff]
  constructor
  · rintro ⟨n, ⟨α, β, hα, hβ, rfl⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hs1, hsum⟩
    refine ⟨vec2 (s 0 - 2) (s 1), ⟨(2 - s 0 - s 1) / 8, s 1 / 4, by linarith, by linarith,
      ext_vec2 (by simp; ring) (by simp)⟩, ext_vec2 (by simp) (by simp)⟩

/-- Direct Section 4 Example (`\label{Prop-4}`, line 523) verification in terms of
`TauCeti.subdifferential` on `piece1ExampleRegion`: the closed union of subdifferentials of
`2 z₀ + δ_{piece1ExampleRegion}` over the open parabolic boundary arc between `(0, 0)` and
`(1/2, 3/2)` equals `{s | 0 ≤ s 1 ∧ s 0 + s 1 - 2 ≤ 0}`. -/
theorem subdifferential_piece1Example_parabolicArc_eq :
    let openArcP1 : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | planarQuad 1 2 1 (-8) 0 0 x = 0 ∧
        0 < 2 * x 0 + 2 * x 1 ∧ 2 * x 0 + 2 * x 1 < 4}
    closure (⋃ x ∈ openArcP1,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ ((2 * z 0 : ℝ) : EReal) + charIndicator piece1ExampleRegion z) x) =
      {s : EuclideanSpace ℝ (Fin 2) | 0 ≤ s 1 ∧ s 0 + s 1 - 2 ≤ 0} := by
  intro openArcP1
  have hP_sub : piece1ExampleRegion ⊆
      {y : EuclideanSpace ℝ (Fin 2) | planarQuad 1 2 1 (-8) 0 0 y ≤ 0} := fun y hy ↦ by
    rw [mem_piece1ExampleRegion_iff] at hy
    rw [Set.mem_ofPred_eq, planarQuad_apply]; linarith [hy.2.2]
  have harc : ∀ x : EuclideanSpace ℝ (Fin 2),
      planarQuad 1 2 1 (-8) 0 0 x = 0 →
      2 * 1 * (vec2 0 0) 0 + 2 * (vec2 0 0) 1 < 2 * 1 * x 0 + 2 * x 1 →
      2 * 1 * x 0 + 2 * x 1 < 2 * 1 * (vec2 (1 / 2) (3 / 2)) 0 + 2 * (vec2 (1 / 2) (3 / 2)) 1 →
      x ∈ piece1ExampleRegion ∧ ∃ r : ℝ, 0 < r ∧
        {y : EuclideanSpace ℝ (Fin 2) | dist y x < r ∧ planarQuad 1 2 1 (-8) 0 0 y ≤ 0} ⊆
          piece1ExampleRegion := by
    intro x hx_par hx_lo hx_hi
    simp only [vec2_zero, vec2_one] at hx_lo hx_hi
    have hx_mem : x ∈ piece1ExampleRegion := by
      rw [mem_piece1ExampleRegion_iff]; rw [planarQuad_apply] at hx_par
      exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨hx_mem, ?_⟩
    let δ : ℝ := min (x 0 + x 1) (2 - (x 0 + x 1))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨δ / 2, half_pos hδ_pos, fun y ⟨hdy, hyq⟩ ↦ ?_⟩
    have hsum_diff : |(y 0 + y 1) - (x 0 + x 1)| ≤ 2 * dist y x := by
      have h0 : |y 0 - x 0| ≤ dist y x := PiLp.norm_apply_le (y - x) 0
      have h1 : |y 1 - x 1| ≤ dist y x := PiLp.norm_apply_le (y - x) 1
      calc |(y 0 + y 1) - (x 0 + x 1)| = |(y 0 - x 0) + (y 1 - x 1)| := by ring_nf
        _ ≤ |y 0 - x 0| + |y 1 - x 1| := abs_add_le _ _
        _ ≤ dist y x + dist y x := add_le_add h0 h1
        _ = 2 * dist y x := by ring
    have hsum_bd : |(y 0 + y 1) - (x 0 + x 1)| < δ := hsum_diff.trans_lt (by linarith)
    have hlo : 0 ≤ y 0 + y 1 := by
      linarith [(abs_lt.mp hsum_bd).1, min_le_left (x 0 + x 1) (2 - (x 0 + x 1))]
    have hhi : y 0 + y 1 ≤ 2 := by
      linarith [(abs_lt.mp hsum_bd).2, min_le_right (x 0 + x 1) (2 - (x 0 + x 1))]
    rw [mem_piece1ExampleRegion_iff]; rw [planarQuad_apply] at hyq
    exact ⟨by linarith, by linarith, by linarith⟩
  have hprop4 := (prop4_subdifferential_affine_parabolicArc_eq (a := 1) (b := 2) (c := 1)
    (d := -8) (e := 0) (f₀ := 0) (g₀ := 2) (g₁ := 0) (g₂ := 0)
    one_pos (by norm_num) (by norm_num) convex_piece1ExampleRegion hP_sub
    (by simp [planarQuad_apply]) (by simp [planarQuad_apply]; norm_num)
    (by simp; norm_num) harc).1
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ((2 * z 0 + 0 * z 1 + 0 : ℝ) : EReal) + charIndicator piece1ExampleRegion z) =
      fun z ↦ ((2 * z 0 : ℝ) : EReal) + charIndicator piece1ExampleRegion z := by
    ext z; congr 2; ring
  have harc_eq : openArcP1 = {x : EuclideanSpace ℝ (Fin 2) |
      planarQuad 1 2 1 (-8) 0 0 x = 0 ∧
      2 * 1 * (vec2 0 0) 0 + 2 * (vec2 0 0) 1 < 2 * 1 * x 0 + 2 * x 1 ∧
      2 * 1 * x 0 + 2 * x 1 < 2 * 1 * (vec2 (1 / 2) (3 / 2)) 0 + 2 * (vec2 (1 / 2) (3 / 2)) 1} := by
    ext x; simp only [openArcP1, Set.mem_ofPred_eq, vec2_zero, vec2_one]; norm_num
  rw [hfun, ← harc_eq] at hprop4; rw [hprop4]
  have hcone := subdifferential_piece1Example_parabolicArc_cone
  dsimp only at hcone
  have hgrad : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      vec2 (2 * 1 * x 0 + 2 * x 1 + -8) (2 * x 0 + 2 * 1 * x 1 + 0)) =
      fun x ↦ vec2 (2 * x 0 + 2 * x 1 - 8) (2 * x 0 + 2 * x 1) :=
    funext fun x ↦ ext_vec2 (by simp; ring) (by simp)
  rw [hgrad]
  exact hcone

end ParabolicEdgeProp4

/-! ### 3. Type 3 Nonconvex `conv(P)` Bridge and Parabolic Boundary (lines 420, 490–492) -/

section Type3ParabolicBoundaryAndConvP

/-- Convex hull of the nonconvex Type 3 region `piece5ExampleRegion` (`\label{Cor-3}` Remark,
lines 490–492): joining the vertices `(0, 0)` and `(1/2, 3/2)` by the chord `s₁ = 3 s₀` yields
the unbounded convex polyhedron `{s | -s 0 - s 1 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0 ∧ 3 * s 0 - s 1 ≤ 0}`. -/
theorem convexHull_piece5ExampleRegion_eq :
    convexHull ℝ piece5ExampleRegion =
      {s : EuclideanSpace ℝ (Fin 2) |
        -s 0 - s 1 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0 ∧ 3 * s 0 - s 1 ≤ 0} := by
  let H : Set (EuclideanSpace ℝ (Fin 2)) :=
    {s | -s 0 - s 1 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0 ∧ 3 * s 0 - s 1 ≤ 0}
  have hH_poly : TauCeti.IsConvexPolyhedron H := by
    convert TauCeti.isConvexPolyhedron_setOf_forall
      ![affPlanarCone (-1) (-1) 0, affPlanarCone 1 1 (-2), affPlanarCone 3 (-1) 0] using 1
    ext s; simp only [H, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
      Matrix.cons_val_zero, Matrix.cons_val_succ, affPlanarCone_apply]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩
  refine Set.Subset.antisymm (convexHull_min (fun s hs ↦ ?_) hH_poly.convex) fun s hs ↦ ?_
  · rw [mem_piece5ExampleRegion_iff] at hs
    have hu_mul : 0 ≤ (s 0 + s 1) * (2 - (s 0 + s 1)) :=
      mul_nonneg (by linarith [hs.1]) (by linarith [hs.2.1])
    exact ⟨hs.1, hs.2.1, by linarith [hs.2.2]⟩
  · rcases hs with ⟨hlo, hhi, hchord⟩
    let u : ℝ := s 0 + s 1
    let c : EuclideanSpace ℝ (Fin 2) := vec2 (u / 4) (3 * u / 4)
    have h00 : vec2 0 0 ∈ piece5ExampleRegion := by rw [mem_piece5ExampleRegion_iff]; norm_num
    have h12 : vec2 (1 / 2) (3 / 2) ∈ piece5ExampleRegion := by
      rw [mem_piece5ExampleRegion_iff]; norm_num
    have hc_mem : c ∈ convexHull ℝ piece5ExampleRegion := by
      have heq : c = (1 - u / 2) • vec2 0 0 + (u / 2) • vec2 (1 / 2) (3 / 2) :=
        ext_vec2 (by simp [c, u]; ring) (by simp [c, u]; ring)
      rw [heq]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ h00) (subset_convexHull ℝ _ h12)
        (by dsimp only [u]; linarith) (by dsimp only [u]; linarith) (by ring)
    let r : ℝ := u / 4 - s 0
    have hr_nn : 0 ≤ r := by dsimp only [r, u]; linarith
    let p : EuclideanSpace ℝ (Fin 2) := c + (r + 1) • vec2 (-1) 1
    have hp_mem : p ∈ piece5ExampleRegion := by
      rw [mem_piece5ExampleRegion_iff]
      simp only [p, c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
      exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith,
        by nlinarith [sq_nonneg (u - 1), hr_nn]⟩
    have hs_eq : s = (1 / (r + 1)) • c + (r / (r + 1)) • p := ext_vec2
      (by simp only [p, c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero]
          have hr1 : r + 1 ≠ 0 := by linarith
          field_simp [hr1]; dsimp only [r, u]; ring)
      (by simp only [p, c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_one]
          have hr1 : r + 1 ≠ 0 := by linarith
          field_simp [hr1]; dsimp only [r, u]; ring)
    rw [hs_eq]
    have hsum1 : 1 / (r + 1) + r / (r + 1) = 1 := by
      have hr1 : r + 1 ≠ 0 := by linarith
      field_simp [hr1]; ring
    exact (convex_convexHull ℝ _) hc_mem (subset_convexHull ℝ _ hp_mem) (by positivity)
      (by positivity) hsum1

/-- `convexHull ℝ piece5ExampleRegion` is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_convexHull_piece5ExampleRegion :
    TauCeti.IsConvexPolyhedron (convexHull ℝ piece5ExampleRegion) := by
  rw [convexHull_piece5ExampleRegion_eq]
  convert TauCeti.isConvexPolyhedron_setOf_forall
    ![affPlanarCone (-1) (-1) 0, affPlanarCone 1 1 (-2), affPlanarCone 3 (-1) 0] using 1
  ext s; simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ, affPlanarCone_apply]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

/-- **Corollary 3 (`\label{Cor-3}`, lines 490–492) on `conv(P₅)`**: applying Corollary 3 to the
nonparallel chord `s₁ = 3 s₀` (`0 < s₀ < 1/2`) of `convexHull ℝ piece5ExampleRegion` with
`q_p(s) = (s₀ + s₁)^2 / 4` yields an unbounded convex polyhedron. -/
theorem isConvexPolyhedron_and_unbounded_conv_piece5_chord_subdiff :
    let Pconv := convexHull ℝ piece5ExampleRegion
    let S := closure (⋃ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (planarQuad (1 / 4) (1 / 2) (1 / 4) 0 0 0 z : EReal) + charIndicator Pconv z)
        (vec2 t (3 * t + 0)))
    TauCeti.IsConvexPolyhedron S ∧ ¬ Bornology.IsBounded S := by
  intro Pconv S
  have hPconv_eq : Pconv = {s | -s 0 - s 1 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0 ∧ 3 * s 0 - s 1 ≤ 0} :=
    convexHull_piece5ExampleRegion_eq
  refine isConvexPolyhedron_and_unbounded_nonparallel_segment_edge_subdiff_ge
    (a := 1 / 4) (b := 1 / 2) (c := 1 / 4) 0 0 0 3 0 0 (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (convex_convexHull ℝ _) ?_ ?_ ?_
  · intro y hy; rw [hPconv_eq] at hy; rw [Set.mem_ofPred_eq]; linarith [hy.2.2]
  · intro t ht; rw [hPconv_eq]; simp only [Set.mem_ofPred_eq, vec2_zero, vec2_one]
    exact ⟨by linarith [ht.1], by linarith [ht.2], by linarith⟩
  · refine ⟨vec2 (-1) 1, ?_, by simp; norm_num⟩
    rw [hPconv_eq]; simp; norm_num

private lemma subdifferential_piece5ExampleRegion_parabolicArc_at {t : ℝ} (ht : t ∈ Set.Ioo 0 2) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (((z 0 + z 1) ^ 2 / 4 : ℝ) : EReal) + charIndicator piece5ExampleRegion z)
      (vec2 (t ^ 2 / 8) (t - t ^ 2 / 8)) =
      {x : EuclideanSpace ℝ (Fin 2) |
        0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ t * x 0 + (4 - t) * x 1 = 2 * t} := by
  let z : EuclideanSpace ℝ (Fin 2) := vec2 (t ^ 2 / 8) (t - t ^ 2 / 8)
  have hzP : z ∈ piece5ExampleRegion := by
    rw [mem_piece5ExampleRegion_iff]; simp only [z, vec2_zero, vec2_one]
    exact ⟨by linarith [ht.1], by linarith [ht.2], by ring_nf; exact le_rfl⟩
  ext x
  rw [TauCeti.mem_subdifferential_iff, charIndicator_of_mem hzP, add_zero, Set.mem_ofPred_eq]
  have hz_val : (z 0 + z 1) ^ 2 / 4 = t ^ 2 / 4 := by
    simp only [z, vec2_zero, vec2_one]; ring
  constructor
  · rintro ⟨-, -, hle⟩
    have hx_ray : x 1 ≤ x 0 := by
      have hy1 : z + vec2 (-1) 1 ∈ piece5ExampleRegion := by
        rw [mem_piece5ExampleRegion_iff]
        simp only [z, PiLp.add_apply, vec2_zero, vec2_one]
        exact ⟨by linarith [ht.1], by linarith [ht.2], by ring_nf; norm_num⟩
      have h1 := hle (z + vec2 (-1) 1)
      rw [charIndicator_of_mem hy1, add_zero, add_sub_cancel_left, innerₗ_apply_apply, inner_vec2,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      have hval : ((z + vec2 (-1) 1) 0 + (z + vec2 (-1) 1) 1) ^ 2 / 4 = t ^ 2 / 4 := by
        simp only [z, PiLp.add_apply, vec2_zero, vec2_one]; ring
      rw [hz_val, hval] at h1; simp only [vec2_zero, vec2_one] at h1; linarith
    have htan : t * x 0 + (4 - t) * x 1 = 2 * t := by
      let δ : ℝ := min t (2 - t) / 2
      have hδ_pos : 0 < δ := half_pos (lt_min ht.1 (sub_pos.mpr ht.2))
      have hquad_h : ∀ h : ℝ, |h| ≤ δ →
          h * (t * x 0 + (4 - t) * x 1 - 2 * t) ≤ h ^ 2 * (2 - x 0 + x 1) / 2 := fun h hh ↦ by
        let y := vec2 ((t + h) ^ 2 / 8) ((t + h) - (t + h) ^ 2 / 8)
        have hyP : y ∈ piece5ExampleRegion := by
          rw [mem_piece5ExampleRegion_iff]; simp only [y, vec2_zero, vec2_one]
          obtain ⟨hh1, hh2⟩ := abs_le.mp hh; dsimp only [δ] at hh1 hh2
          exact ⟨by linarith [min_le_left t (2 - t)], by linarith [min_le_right t (2 - t)],
            by ring_nf; exact le_rfl⟩
        have hy := hle y
        rw [charIndicator_of_mem hyP, add_zero, innerₗ_apply_apply, inner_vec2,
          PiLp.sub_apply, PiLp.sub_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
        have hy_val : (y 0 + y 1) ^ 2 / 4 = (t + h) ^ 2 / 4 := by
          simp only [y, vec2_zero, vec2_one]; ring
        rw [hz_val, hy_val] at hy; simp only [y, vec2_zero, vec2_one] at hy; linarith
      have hdir : ∀ α : ℝ, (∀ h : ℝ, 0 < h → h ≤ δ →
          h * α ≤ h ^ 2 * (|2 - x 0 + x 1| / 2 + 1)) → α ≤ 0 := by
        intro α hsub; by_contra hgt; push Not at hgt
        let K : ℝ := |2 - x 0 + x 1| / 2 + 1
        let h : ℝ := min δ (α / (2 * K))
        have hh_pos : 0 < h := lt_min hδ_pos (div_pos hgt (by positivity))
        have h1 := hsub h hh_pos (min_le_left _ _)
        have h2 : α ≤ h * K := by
          have hid : h * (α - h * K) ≤ 0 := by dsimp only [K]; linarith
          linarith [nonpos_of_mul_nonpos_right hid hh_pos]
        have h3 : h * K ≤ α / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (by positivity)).trans_eq (by field_simp [show K ≠ 0 by positivity])
        linarith
      have hK : ∀ h : ℝ, h ^ 2 * (2 - x 0 + x 1) / 2 ≤ h ^ 2 * (|2 - x 0 + x 1| / 2 + 1) :=
        fun h ↦ by nlinarith [sq_nonneg h, le_abs_self (2 - x 0 + x 1)]
      have hle0 := hdir (t * x 0 + (4 - t) * x 1 - 2 * t) fun h hh hhδ ↦
        (hquad_h h (by rwa [abs_of_pos hh])).trans (hK h)
      have hge0 := hdir (-(t * x 0 + (4 - t) * x 1 - 2 * t)) fun h hh hhδ ↦ by
        have h1 := (hquad_h (-h) (by rwa [abs_neg, abs_of_pos hh])).trans (hK (-h))
        nlinarith [sq_nonneg h]
      linarith
    have hx1_nn : 0 ≤ x 1 := by
      have h0 := hle (vec2 0 0)
      rw [charIndicator_of_mem (by rw [mem_piece5ExampleRegion_iff]; norm_num), add_zero,
        innerₗ_apply_apply, inner_vec2, PiLp.sub_apply, PiLp.sub_apply, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h0
      rw [hz_val] at h0; simp only [vec2_zero, vec2_one] at h0; norm_num at h0
      have h0_eq : 4 * (t ^ 2 / 4 + (-(t ^ 2 / 8 * x 0) + (t ^ 2 / 8 - t) * x 1)) +
          2 * t * x 1 = t * (2 * t - (t * x 0 + (4 - t) * x 1)) / 2 := by ring
      have hmul : 0 ≤ 2 * t * x 1 := by rw [htan] at h0_eq; linarith
      exact nonneg_of_mul_nonneg_right hmul (by linarith [ht.1])
    exact ⟨hx1_nn, hx_ray, htan⟩
  · rintro ⟨hx1_nn, hx_ray, htan⟩
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
    by_cases hy : y ∈ piece5ExampleRegion
    · rw [charIndicator_of_mem hy, add_zero, innerₗ_apply_apply, inner_vec2, PiLp.sub_apply,
        PiLp.sub_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, hz_val]
      rw [mem_piece5ExampleRegion_iff] at hy
      have hsum_le : x 0 + x 1 ≤ 2 := by
        have hid : t * (2 - x 0 - x 1) =
            2 * (2 - t) * x 1 + (2 * t - (t * x 0 + (4 - t) * x 1)) := by ring
        have hnn : 0 ≤ t * (2 - x 0 - x 1) := by rw [hid, htan]; nlinarith [ht.2, hx1_nn]
        linarith [nonneg_of_mul_nonneg_right hnn ht.1]
      let u : ℝ := y 0 + y 1
      let r : ℝ := u ^ 2 / 8 - y 0
      have hr_nn : 0 ≤ r := by dsimp only [r, u]; linarith [hy.2.2]
      have hid : (y 0 + y 1) ^ 2 / 4 - (t ^ 2 / 4 + (x 0 * (y 0 - z 0) + x 1 * (y 1 - z 1))) =
          (x 0 - x 1) * r + (u - t) ^ 2 / 8 * (2 - x 0 + x 1) +
            (u - t) / 4 * (2 * t - (t * x 0 + (4 - t) * x 1)) := by
        dsimp only [r, u, z]; rw [vec2_zero, vec2_one]; ring
      have hdiff_nn : 0 ≤ (y 0 + y 1) ^ 2 / 4 -
          (t ^ 2 / 4 + (x 0 * (y 0 - z 0) + x 1 * (y 1 - z 1))) := by
        rw [hid, htan]
        have h1 := mul_nonneg (by linarith : 0 ≤ x 0 - x 1) hr_nn
        have h2 := mul_nonneg (by positivity : 0 ≤ (u - t) ^ 2 / 8)
          (by linarith : 0 ≤ 2 - x 0 + x 1)
        linarith
      linarith
    · rw [charIndicator_of_notMem hy, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

/-- **Table 3 row 4 (Type 3, Parabolic function, Parabolic edge,
lines 420 & 677)**: for $q_p(z) = (z_0 + z_1)^2 / 4$ on the nonconvex Type 3 region
`piece5ExampleRegion`, the closure of the union of subdifferentials along the parabolic boundary
arc between $(0, 0)$ and $(1/2, 3/2)$ equals `{x | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 + x 1 ≤ 2}`. -/
theorem subdifferential_piece5ExampleRegion_parabolicArc_closure_eq :
    closure (⋃ t ∈ Set.Ioo (0 : ℝ) 2,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (((z 0 + z 1) ^ 2 / 4 : ℝ) : EReal) + charIndicator piece5ExampleRegion z)
        (vec2 (t ^ 2 / 8) (t - t ^ 2 / 8))) =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 + x 1 ≤ 2} := by
  let S_closed : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 + x 1 ≤ 2}
  have hS_poly : TauCeti.IsConvexPolyhedron S_closed := by
    convert TauCeti.isConvexPolyhedron_setOf_forall
      ![affPlanarCone 0 (-1) 0, affPlanarCone (-1) 1 0, affPlanarCone 1 1 (-2)] using 1
    ext x; simp only [S_closed, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero,
      and_true, Matrix.cons_val_zero, Matrix.cons_val_succ, affPlanarCone_apply]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩
  refine Set.Subset.antisymm (closure_minimal (Set.iUnion₂_subset fun t ht x hx ↦ ?_)
    hS_poly.isClosed) fun x hx ↦ ?_
  · rw [subdifferential_piece5ExampleRegion_parabolicArc_at ht] at hx
    have hid : t * (2 - x 0 - x 1) =
        2 * (2 - t) * x 1 + (2 * t - (t * x 0 + (4 - t) * x 1)) := by ring
    have hnn : 0 ≤ t * (2 - x 0 - x 1) := by rw [hid, hx.2.2]; nlinarith [ht.2, hx.1]
    exact ⟨hx.1, hx.2.1, by linarith [nonneg_of_mul_nonneg_right hnn ht.1]⟩
  · rw [Metric.mem_closure_iff]; intro ε hε
    let v_mid : EuclideanSpace ℝ (Fin 2) := vec2 1 (1 / 3)
    let θ : ℝ := min (1 / 2) (ε / (2 * (‖v_mid - x‖ + 1)))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
    let y : EuclideanSpace ℝ (Fin 2) := (1 - θ) • x + θ • v_mid
    have hy_strict : 0 < y 1 ∧ y 1 < y 0 ∧ y 0 + y 1 < 2 := by
      simp only [y, v_mid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
      exact ⟨by nlinarith [hx.1], by nlinarith [hx.2.1], by nlinarith [hx.2.2]⟩
    have hden_pos : 0 < 2 - y 0 + y 1 := by linarith [hy_strict.1, hy_strict.2.2]
    let t : ℝ := 4 * y 1 / (2 - y 0 + y 1)
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 2 :=
      ⟨div_pos (by linarith [hy_strict.1]) hden_pos,
        (div_lt_iff₀ hden_pos).mpr (by linarith [hy_strict.2.2])⟩
    have hy_eq : t * y 0 + (4 - t) * y 1 = 2 * t := by
      dsimp only [t]; field_simp [hden_pos.ne']; ring
    refine ⟨y, Set.mem_iUnion₂.mpr ⟨t, ht_mem, ?_⟩, ?_⟩
    · rw [subdifferential_piece5ExampleRegion_parabolicArc_at ht_mem]
      exact ⟨hy_strict.1.le, hy_strict.2.1.le, hy_eq⟩
    · have hsub : x - y = θ • (x - v_mid) := by dsimp only [y]; module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos, norm_sub_rev]
      calc θ * ‖v_mid - x‖ ≤ (ε / (2 * (‖v_mid - x‖ + 1))) * ‖v_mid - x‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (v_mid - x)]

/-- Polyhedrality of the closed parabolic-edge subdifferential from
`subdifferential_piece5ExampleRegion_parabolicArc_closure_eq` (`\label{table:edges}` row 4). -/
theorem isConvexPolyhedron_piece5_parabolicArc_subdiff_closure :
    TauCeti.IsConvexPolyhedron (closure (⋃ t ∈ Set.Ioo (0 : ℝ) 2,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (((z 0 + z 1) ^ 2 / 4 : ℝ) : EReal) + charIndicator piece5ExampleRegion z)
        (vec2 (t ^ 2 / 8) (t - t ^ 2 / 8)))) := by
  rw [subdifferential_piece5ExampleRegion_parabolicArc_closure_eq]
  convert TauCeti.isConvexPolyhedron_setOf_forall
    ![affPlanarCone 0 (-1) 0, affPlanarCone (-1) 1 0, affPlanarCone 1 1 (-2)] using 1
  ext x; simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ, affPlanarCone_apply]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

end Type3ParabolicBoundaryAndConvP

end Papers.arxiv_2609_19343

end
