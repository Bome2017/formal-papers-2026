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

public import Papers.arxiv_2609_19343.Preliminaries
public import Papers.arxiv_2609_19343.TwoConvexAndConjugates

import Mathlib.Analysis.Convex.Join
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Quadratic-over-Linear Rational Pieces, Biconjugate Examples, and Multi-Piece Counterexamples

Formalizes the Section 5 quadratic-over-linear rational piece class, Section 6 Example 1, and two
multi-piece counterexamples clarifying the scope of piecewise rational biconjugate
representations in Tanmaya Karmarkar and Yves Lucet, *"Computing the convex envelope of bivariate
piecewise linear-quadratic functions in linear time"*, `arXiv:2609.19343v1`
(`biconjugate.tex`):

- **Quadratic-over-linear rational pieces (`IsQuadOverLinearOn`)**: $(a x_0^2 + b x_0 x_1 + c x_1^2
  + d x_0 + e x_1 + f_0) / (g x_0 + h x_1 + k)$ with nonvanishing denominator on $S$, subsuming
  `planarQuad`, `IsAffinePlanarFun`, `IsParabolicFun`, and `bilinearRationalRaw`.
- **Worked trapezoidal biconjugate (`ex1Trapezoid`, `ex1BiconjugateFun`)**: the trapezoid
  $\mathrm{conv}\{(0,0), (2,0), (2,1), (1,1)\}$, its subdivision `![ex1Cell1, ex1Cell2]` along
  $x_0 + x_1 = 2$, Table 5 domination, convex-envelope exactness, and the biconjugate identity
  $(x_0 x_1 + \delta_{\mathrm{ex1Trapezoid}})^{\star\star} =
  \mathrm{ex1BiconjugateFun} + \delta_{\mathrm{ex1Trapezoid}}$.
- **Multi-piece PLQ counterexamples**: $(x_0, x_1) \mapsto (x_0 x_1 : \overline{\mathbb{R}})$ is
  PLQ with $f^\star \equiv +\infty$ and $f^{\star\star} \equiv -\infty$; and the proper continuous
  two-triangle PLQ function `cePLQFun` on `ceDomain = ceTri1 ∪ ceTri2` has biconjugate
  $-12 + 2\sqrt{11}\sqrt{1 + y^2}$ along $\{0\} \times [-1/10, 1/10]$, admitting no finite closed or
  polyhedral cover by `IsQuadOverLinearOn` pieces and having a circular non-polyhedral contact
  locus.

## Main declarations

- `Papers.arxiv_2609_19343.IsQuadOverLinearOn`,
  `Papers.arxiv_2609_19343.isQuadOverLinearOn_planarQuad`,
  `Papers.arxiv_2609_19343.IsAffinePlanarFun.isQuadOverLinearOn`,
  `Papers.arxiv_2609_19343.IsParabolicFun.isQuadOverLinearOn`,
  `Papers.arxiv_2609_19343.isQuadOverLinearOn_bilinearRationalRaw`.
- `Papers.arxiv_2609_19343.ex1Trapezoid`, `Papers.arxiv_2609_19343.ex1Trapezoid_eq_convexHull`,
  `Papers.arxiv_2609_19343.ex1Cell1`, `Papers.arxiv_2609_19343.ex1Cell1_eq_convexHull`,
  `Papers.arxiv_2609_19343.ex1Cell2`, `Papers.arxiv_2609_19343.ex1Cell2_eq_convexHull`,
  `Papers.arxiv_2609_19343.ex1Trapezoid_eq_union`,
  `Papers.arxiv_2609_19343.isPolyhedralSubdivision_ex1Trapezoid`,
  `Papers.arxiv_2609_19343.ex1BiconjugateFun`,
  `Papers.arxiv_2609_19343.zero_le_ex1BiconjugateFun`,
  `Papers.arxiv_2609_19343.table5_b3_le_ex1BiconjugateFun`,
  `Papers.arxiv_2609_19343.isConvexEnvelopeOn_ex1BiconjugateFun`,
  `Papers.arxiv_2609_19343.biconjugate_ex1Trapezoid_eq`.
- `Papers.arxiv_2609_19343.isPLQ_coe_bilinearProd`,
  `Papers.arxiv_2609_19343.fenchelConjugate_coe_bilinearProd_eq_top`,
  `Papers.arxiv_2609_19343.biconjugate_coe_bilinearProd_eq_bot`,
  `Papers.arxiv_2609_19343.effectiveDom_biconjugate_coe_bilinearProd`.
- `Papers.arxiv_2609_19343.ceTri1`, `Papers.arxiv_2609_19343.ceTri2`,
  `Papers.arxiv_2609_19343.ceDomain`,
  `Papers.arxiv_2609_19343.isPolyhedralSubdivision_ceDomain`,
  `Papers.arxiv_2609_19343.cePLQFun`,
  `Papers.arxiv_2609_19343.isPLQ_cePLQFun`, `Papers.arxiv_2609_19343.isProper_cePLQFun`,
  `Papers.arxiv_2609_19343.effectiveDom_cePLQFun`,
  `Papers.arxiv_2609_19343.continuousOn_toReal_cePLQFun`,
  `Papers.arxiv_2609_19343.biconjugate_cePLQFun_vertical_segment`,
  `Papers.arxiv_2609_19343.not_exists_isClosed_cover_quadOverLinear_cePLQFun`,
  `Papers.arxiv_2609_19343.not_exists_polyhedral_quadOverLinear_cePLQFun`,
  `Papers.arxiv_2609_19343.not_isConvexPolyhedron_ceTri1_contactLocus`,
  `Papers.arxiv_2609_19343.not_isConvexPolyhedron_ceDomain_quadContactLocus`.

## Source correspondence

Anchored to `biconjugate.tex` (`arXiv:2609.19343v1`):

- Section 5 (`\label{s:expr}`, `\eqref{eq:linear}`, `\eqref{eq:parabolic}`, `\eqref{eq:rational}`,
  lines 551–566): `IsQuadOverLinearOn`, `isQuadOverLinearOn_planarQuad`,
  `IsAffinePlanarFun.isQuadOverLinearOn`, `IsParabolicFun.isQuadOverLinearOn`,
  `isQuadOverLinearOn_bilinearRationalRaw`.
- Section 6 (`\label{s:examples}`,
  lines 665–741): `ex1Trapezoid`, `ex1Cell1`, `ex1Cell2`, `isPolyhedralSubdivision_ex1Trapezoid`,
  `ex1BiconjugateFun`, `isConvexEnvelopeOn_ex1BiconjugateFun`, `biconjugate_ex1Trapezoid_eq`.
- Section 5 (`\label{t:bi}`, line 590): `isPLQ_coe_bilinearProd`,
  `biconjugate_coe_bilinearProd_eq_bot`, `cePLQFun`, `biconjugate_cePLQFun_vertical_segment`,
  `not_exists_polyhedral_quadOverLinear_cePLQFun`, `not_isConvexPolyhedron_ceTri1_contactLocus`.

## Formalization Notes

- In `\label{t:bi}` (line 590 of `arXiv:2609.19343v1`), the piecewise-rationality conclusion is
  stated for an arbitrary PLQ function while relying on the single-quadratic-over-polytope
  conjugate formulas (`biconjugate_bilinearProd_triangleNoConvex_eq`,
  `biconjugate_bilinearProd_triangleOneConvex_eq`, `biconjugate_bilinearProd_triangleTwoConvex_eq`).
  Without an affine minorant, $(x_0, x_1) \mapsto x_0 x_1$ on $\mathbb{R}^2$ is PLQ
  (`isPLQ_coe_bilinearProd`) with $f^{\star\star} \equiv -\infty$ taking no finite real values
  anywhere (`biconjugate_coe_bilinearProd_eq_bot`). Moreover, even for the proper, continuous,
  bounded-below two-triangle PLQ function `cePLQFun` on the compact convex polyhedral subdivision
  `ceDomain`, coupling distinct quadratic pieces yields $-12 + 2\sqrt{11}\sqrt{1 + y^2}$ along
  $\{0\} \times [-1/10, 1/10]$ (`biconjugate_cePLQFun_vertical_segment`), admitting no finite
  closed-set or polyhedral cover by `IsQuadOverLinearOn` pieces
  (`not_exists_polyhedral_quadOverLinear_cePLQFun`) and having a non-polyhedral circular contact
  locus on `ceTri1` (`not_isConvexPolyhedron_ceTri1_contactLocus`).
-/

public section

namespace Papers.arxiv_2609_19343

open Set Filter Topology VariationalAnalysis

/-! ### Private Planar Polyhedral, Convex-Hull, and Fenchel–Moreau Helpers -/

private noncomputable def affinePlanar (a b c : ℝ) : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
  a • (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).toContinuousAffineMap +
    b • (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) c

private lemma affinePlanar_apply (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    affinePlanar a b c x = a * x 0 + b * x 1 + c := rfl

private noncomputable def symmPlanarCLM (a b c : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ vec2 (a * x 0 + b * x 1) (b * x 0 + c * x 1)
      map_add' := fun x y ↦ ext_vec2 (by simp; ring) (by simp; ring)
      map_smul' := fun r x ↦ ext_vec2 (by simp; ring) (by simp; ring) }

private lemma symmPlanarCLM_apply (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    symmPlanarCLM a b c x = vec2 (a * x 0 + b * x 1) (b * x 0 + c * x 1) := rfl

private lemma isSelfAdjoint_symmPlanarCLM (a b c : ℝ) : IsSelfAdjoint (symmPlanarCLM a b c) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  change inner ℝ (symmPlanarCLM a b c x) y = inner ℝ x (symmPlanarCLM a b c y)
  rw [symmPlanarCLM_apply, symmPlanarCLM_apply, inner_vec2, inner_vec2]; simp; ring

private lemma convexOn_affine_planar (a b c : ℝ) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : Convex ℝ S) : ConvexOn ℝ S (fun x ↦ a * x 0 + b * x 1 + c) := by
  refine ⟨hS, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact (show a * (p * x 0 + q * y 0) + b * (p * x 1 + q * y 1) + c =
    p * (a * x 0 + b * x 1 + c) + q * (a * y 0 + b * y 1 + c) by linear_combination -c * hpq).le

private lemma isExtreme_of_mem_eq_of_le {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (α : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (hle : ∀ x ∈ A, inner ℝ α x ≤ c) (hB : B = {x ∈ A | inner ℝ α x = c}) :
    IsExtreme ℝ A B := by
  subst hB
  refine ⟨fun _ hx ↦ hx.1, fun x hx y hy z ⟨_, hzc⟩ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  rw [← hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hzc
  refine ⟨hx, by_contra fun hne ↦ ?_⟩
  have h1 := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (lt_of_le_of_ne (hle x hx) hne) ha)
    (mul_le_mul_of_nonneg_left (hle y hy) hb.le)
  rw [← add_mul, hab, one_mul] at h1; linarith

private lemma isPolyhedralSubdivision_pair {P₁ P₂ R : Set (EuclideanSpace ℝ (Fin 2))}
    (hR : Convex ℝ R) (hun : R = P₁ ∪ P₂)
    (hP₁ : TauCeti.IsConvexPolyhedron P₁) (hP₂ : TauCeti.IsConvexPolyhedron P₂)
    (hseg : IsSegmentEdge (P₁ ∩ P₂)) (α : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (hle₁ : ∀ x ∈ P₁, inner ℝ α x ≤ c) (hle₂ : ∀ x ∈ P₂, c ≤ inner ℝ α x)
    (h₁₂ : ∀ x ∈ P₁, inner ℝ α x = c → x ∈ P₂)
    (h₂₁ : ∀ x ∈ P₂, inner ℝ α x = c → x ∈ P₁) :
    IsPolyhedralSubdivision ![P₁, P₂] R := by
  have hext₁ : IsExtreme ℝ P₁ (P₁ ∩ P₂) :=
    isExtreme_of_mem_eq_of_le α c hle₁ (Set.ext fun x ↦
      ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1, le_antisymm (hle₁ x hx1) (hle₂ x hx2)⟩,
        fun ⟨hx1, heq⟩ ↦ ⟨hx1, h₁₂ x hx1 heq⟩⟩)
  have hext₂ : IsExtreme ℝ P₂ (P₂ ∩ P₁) :=
    isExtreme_of_mem_eq_of_le (-α) (-c) (fun x hx ↦ by rw [inner_neg_left]; linarith [hle₂ x hx])
      (Set.ext fun x ↦
        ⟨fun ⟨hx2, hx1⟩ ↦ ⟨hx2, by rw [inner_neg_left]; linarith [hle₁ x hx1, hle₂ x hx2]⟩,
          fun ⟨hx2, heq⟩ ↦ by rw [inner_neg_left] at heq; exact ⟨hx2, h₂₁ x hx2 (by linarith)⟩⟩)
  rw [isPolyhedralSubdivision_iff]
  refine ⟨hR, by rw [hun]; ext x; simp [Fin.exists_fin_two], fun i ↦ ?_, fun j k hjk ↦ ?_⟩
  · fin_cases i
    · exact hP₁
    · exact hP₂
  right; right
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact ⟨isLinearEdge_iff.mpr (Or.inl hseg), hext₁, by rw [Set.inter_comm]; exact hext₂⟩
  · refine ⟨isLinearEdge_iff.mpr (Or.inl ?_), hext₂, by rw [Set.inter_comm]; exact hext₁⟩
    rw [Set.inter_comm]; exact hseg
  · exact absurd rfl hjk

private lemma mem_convexHull_triple_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v₁ v₂ v₃ x : E} :
    x ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) ↔
      ∃ w₁ w₂ w₃ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
        w₁ • v₁ + w₂ • v₂ + w₃ • v₃ = x := by
  rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, mem_convexJoin]
  constructor
  · rintro ⟨_, rfl, z, ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩, a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
    exact ⟨a₁, b₁ * a₂, b₁ * b₂, ha₁, mul_nonneg hb₁ ha₂, mul_nonneg hb₁ hb₂,
      by linear_combination b₁ * hab₂ + hab₁, by simp only [smul_add, mul_smul, add_assoc]⟩
  · rintro ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    rcases eq_or_lt_of_le (add_nonneg hw₂ hw₃) with h0 | hpos
    · have hw₂0 : w₂ = 0 := le_antisymm (by linarith) hw₂
      have hw₃0 : w₃ = 0 := le_antisymm (by linarith) hw₃
      refine ⟨v₁, rfl, v₂, left_mem_segment ℝ v₂ v₃, 1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
      simp [show w₁ = 1 by linarith, hw₂0, hw₃0]
    · refine ⟨v₁, rfl, (w₂ / (w₂ + w₃)) • v₂ + (w₃ / (w₂ + w₃)) • v₃,
        ⟨w₂ / (w₂ + w₃), w₃ / (w₂ + w₃), div_nonneg hw₂ hpos.le, div_nonneg hw₃ hpos.le,
          by rw [← add_div, div_self hpos.ne'], rfl⟩,
        w₁, w₂ + w₃, hw₁, hpos.le, by linarith, ?_⟩
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ hpos.ne', add_assoc]

private lemma biconjugate_add_charIndicator_eq_of_isConvexEnvelopeOn
    {S : Set (EuclideanSpace ℝ (Fin 2))} {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hS_cl : IsClosed S) (hg_cont : ContinuousOn g S)
    (henv : Convex.IsConvexEnvelopeOn S f g) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (f z : EReal) + charIndicator S z)) x =
      (g x : EReal) + charIndicator S x := by
  let B := innerₗ (EuclideanSpace ℝ (Fin 2))
  let F : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ (f z : EReal) + charIndicator S z
  let G : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ (g z : EReal) + charIndicator S z
  have hGF : G ≤ F := fun z ↦ by
    by_cases hz : z ∈ S
    · simp only [G, F, charIndicator_of_mem hz, add_zero, EReal.coe_le_coe_iff]
      exact henv.le_of_mem hz
    · simp [G, F, charIndicator_of_notMem hz, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  have hG_bot : ∀ z, G z ≠ ⊥ := fun z ↦ by
    by_cases hz : z ∈ S <;>
      simp [G, hz, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  have hG_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | G p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    have hpS : p.1 ∈ S := by
      by_contra hnot
      simp only [G, charIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        top_le_iff] at hp
      exact EReal.coe_ne_top p.2 hp
    have hqS : q.1 ∈ S := by
      by_contra hnot
      simp only [G, charIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        top_le_iff] at hq
      exact EReal.coe_ne_top q.2 hq
    have hp_le : g p.1 ≤ p.2 := by
      simpa only [G, charIndicator_of_mem hpS, add_zero, EReal.coe_le_coe_iff] using hp
    have hq_le : g q.1 ≤ q.2 := by
      simpa only [G, charIndicator_of_mem hqS, add_zero, EReal.coe_le_coe_iff] using hq
    have habS : a • p.1 + b • q.1 ∈ S := henv.convexOn.1 hpS hqS ha hb hab
    have hjensen := henv.convexOn.2 hpS hqS ha hb hab
    dsimp only [smul_eq_mul] at hjensen; dsimp only [G]
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, charIndicator_of_mem habS, add_zero,
      Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul, EReal.coe_le_coe_iff]
    exact hjensen.trans (add_le_add (mul_le_mul_of_nonneg_left hp_le ha)
      (mul_le_mul_of_nonneg_left hq_le hb))
  have hG_lsc : LowerSemicontinuous G := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro t
    induction t with
    | bot => convert isClosed_empty using 1; ext z; simp [hG_bot z]
    | top => convert isClosed_univ using 1; ext z; simp
    | coe r =>
      have hset : G ⁻¹' Set.Iic (r : EReal) = {z ∈ S | g z ≤ r} := by
        ext z; by_cases hz : z ∈ S <;> simp [G, hz, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      rw [hset]
      refine isClosed_of_closure_subset fun z hz ↦ ?_
      have hzS : z ∈ S := closure_minimal (Set.sep_subset _ _) hS_cl hz
      have hne : (𝓝[{w ∈ S | g w ≤ r}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
      exact ⟨hzS, le_of_tendsto ((hg_cont z hzS).mono_left (nhdsWithin_mono z (Set.sep_subset _ _)))
        (eventually_nhdsWithin_of_forall fun _ hw ↦ hw.2)⟩
  have hG_biconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hG_epi hG_lsc hG_bot
  refine le_antisymm ?_ ((congrFun hG_biconj x).symm.trans_le
    (TauCeti.fenchelConjugate_antitone B (TauCeti.fenchelConjugate_antitone B hGF) x))
  by_cases hxS : x ∈ S
  · rw [charIndicator_of_mem hxS, add_zero, TauCeti.fenchelConjugate_apply]
    refine iSup_le fun y ↦ ?_
    have hFx_ne_top : F x ≠ ⊤ := by simp [F, charIndicator_of_mem hxS]
    have hFy_ne_bot : TauCeti.fenchelConjugate B F y ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot B hFx_ne_top y
    rcases eq_or_ne (TauCeti.fenchelConjugate B F y) ⊤ with htop | hntop
    · rw [htop, EReal.sub_top]; exact bot_le
    · set r : ℝ := (TauCeti.fenchelConjugate B F y).toReal
      have hr : TauCeti.fenchelConjugate B F y = (r : EReal) :=
        (EReal.coe_toReal hntop hFy_ne_bot).symm
      rw [hr, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hminor : Convex.IsConvexMinorantOn S f (fun z ↦ B z y - r) := by
        rw [Convex.isConvexMinorantOn_def]
        refine ⟨(convexOn_affine_planar (y 0) (y 1) (-r) henv.convexOn.1).congr fun z _ ↦ ?_,
          fun z hz ↦ ?_⟩
        · dsimp only [B]; rw [innerₗ_apply_apply, inner_vec2]; ring
        · have hsub := TauCeti.sub_le_fenchelConjugate B F z y
          simp only [F, charIndicator_of_mem hz, add_zero, hr, ← EReal.coe_sub,
            EReal.coe_le_coe_iff] at hsub
          linarith
      have hxy : B y x = B x y := by
        dsimp only [B]; rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_comm]
      rw [hxy]; exact henv.le_of_isConvexMinorantOn hminor hxS
  · rw [charIndicator_of_notMem hxS, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

/-! ### 1. Quadratic-over-Linear Rational Piece Predicate (`\eqref{eq:rational}`) -/

/-- A function $u : \mathbb{R}^2 \to \mathbb{R}$ is quadratic-over-linear rational on
$S \subseteq \mathbb{R}^2$ (`\eqref{eq:rational}`, lines 561–566) if there exist real coefficients
$(a, b, c, d, e, f_0, g, h, k)$ such that on $S$ the denominator $g x_0 + h x_1 + k$ never vanishes
and $u(x) = (a x_0^2 + b x_0 x_1 + c x_1^2 + d x_0 + e x_1 + f_0) / (g x_0 + h x_1 + k)$. -/
def IsQuadOverLinearOn (S : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ a b c d e f₀ g h k : ℝ, ∀ x ∈ S,
    g * x 0 + h * x 1 + k ≠ 0 ∧
    u x = (a * (x 0) ^ 2 + b * (x 0) * (x 1) + c * (x 1) ^ 2 +
      d * (x 0) + e * (x 1) + f₀) / (g * (x 0) + h * (x 1) + k)

/-- Definitional unfolding of `Papers.arxiv_2609_19343.IsQuadOverLinearOn`. -/
theorem isQuadOverLinearOn_def (S : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsQuadOverLinearOn S u = (∃ a b c d e f₀ g h k : ℝ, ∀ x ∈ S,
      g * x 0 + h * x 1 + k ≠ 0 ∧
      u x = (a * (x 0) ^ 2 + b * (x 0) * (x 1) + c * (x 1) ^ 2 +
        d * (x 0) + e * (x 1) + f₀) / (g * (x 0) + h * (x 1) + k)) := (rfl)

/-- Logical characterization of `Papers.arxiv_2609_19343.IsQuadOverLinearOn`. -/
@[simp, grind =]
theorem isQuadOverLinearOn_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsQuadOverLinearOn S u ↔ ∃ a b c d e f₀ g h k : ℝ, ∀ x ∈ S,
      g * x 0 + h * x 1 + k ≠ 0 ∧
      u x = (a * (x 0) ^ 2 + b * (x 0) * (x 1) + c * (x 1) ^ 2 +
        d * (x 0) + e * (x 1) + f₀) / (g * (x 0) + h * (x 1) + k) := Iff.rfl

/-- Congruence of `IsQuadOverLinearOn` under pointwise equality on $S$. -/
theorem IsQuadOverLinearOn.congr {S : Set (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (huv : Set.EqOn u v S) (hu : IsQuadOverLinearOn S u) :
    IsQuadOverLinearOn S v := by
  obtain ⟨a, b, c, d, e, f₀, g, h, k, hS⟩ := isQuadOverLinearOn_iff.mp hu
  exact isQuadOverLinearOn_iff.mpr ⟨a, b, c, d, e, f₀, g, h, k, fun x hx ↦
    ⟨(hS x hx).1, (huv hx).symm.trans (hS x hx).2⟩⟩

/-- Every planar quadratic polynomial `planarQuad a b c d e f₀` satisfies `IsQuadOverLinearOn S`
via constant denominator $0 \cdot x_0 + 0 \cdot x_1 + 1 = 1$ (Section 5, line 566). -/
theorem isQuadOverLinearOn_planarQuad (S : Set (EuclideanSpace ℝ (Fin 2)))
    (a b c d e f₀ : ℝ) : IsQuadOverLinearOn S (planarQuad a b c d e f₀) :=
  isQuadOverLinearOn_iff.mpr ⟨a, b, c, d, e, f₀, 0, 0, 1,
    fun x _ ↦ ⟨by norm_num, by rw [planarQuad_apply]; ring⟩⟩

/-- Every affine function (`\eqref{eq:linear}`, line 552) satisfies `IsQuadOverLinearOn`
(line 566). -/
theorem IsAffinePlanarFun.isQuadOverLinearOn {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsAffinePlanarFun u) (S : Set (EuclideanSpace ℝ (Fin 2))) : IsQuadOverLinearOn S u := by
  obtain ⟨d, e, f₀, rfl⟩ := isAffinePlanarFun_iff.mp hu
  exact isQuadOverLinearOn_planarQuad S 0 0 0 d e f₀

/-- Every parabolic function (`\eqref{eq:parabolic}`, line 556) satisfies `IsQuadOverLinearOn`
(line 566). -/
theorem IsParabolicFun.isQuadOverLinearOn {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsParabolicFun u) (S : Set (EuclideanSpace ℝ (Fin 2))) : IsQuadOverLinearOn S u := by
  obtain ⟨a, b, c, d, e, f₀, -, -, -, rfl⟩ := isParabolicFun_iff.mp hu
  exact isQuadOverLinearOn_planarQuad S a b c d e f₀

/-- `bilinearRationalRaw m q x₁ y₁` satisfies `IsQuadOverLinearOn` on every set $S$ avoiding its
singular line $-m x_0 + x_1 - y_1 + m x_1 = 0$ (`\eqref{eq:rational}`, lines 561–565). -/
theorem isQuadOverLinearOn_bilinearRationalRaw {S : Set (EuclideanSpace ℝ (Fin 2))}
    (m q x₁ y₁ : ℝ) (hden : ∀ x ∈ S, -m * x 0 + x 1 - y₁ + m * x₁ ≠ 0) :
    IsQuadOverLinearOn S (bilinearRationalRaw m q x₁ y₁) :=
  isQuadOverLinearOn_iff.mpr ⟨-m * y₁, q, x₁, -q * y₁ + m * x₁ * y₁, -q * x₁ - x₁ * y₁,
    q * x₁ * y₁, -m, 1, -y₁ + m * x₁, fun x hx ↦
      ⟨fun heq ↦ hden x hx (by linarith), by rw [bilinearRationalRaw_apply]; congr 1; ring⟩⟩

/-- **Single-piece biconjugate on a zero-convex-edge triangle**: on a triangle
$T = \mathrm{conv}\{v_1, v_2, v_3\}$ with no strictly convex edges, the biconjugate of
`bilinearProd + charIndicator T` equals `triangleNoConvexEnv v₁ v₂ v₃ + charIndicator T`, which
satisfies `IsQuadOverLinearOn T`. -/
theorem biconjugate_bilinearProd_triangleNoConvex_eq
    {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)} (hdet : triangleDet v₁ v₂ v₃ ≠ 0)
    (h12 : (v₂ 0 - v₁ 0) * (v₂ 1 - v₁ 1) ≤ 0)
    (h13 : (v₃ 0 - v₁ 0) * (v₃ 1 - v₁ 1) ≤ 0)
    (h23 : (v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1) ≤ 0) :
    (∀ x, TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (bilinearProd z : EReal) +
          charIndicator (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))) z)) x =
      (triangleNoConvexEnv v₁ v₂ v₃ x : EReal) +
        charIndicator (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))) x) ∧
    IsQuadOverLinearOn (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2))))
      (triangleNoConvexEnv v₁ v₂ v₃) := by
  let T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({v₁, v₂, v₃} : Set _)
  have hT_cl : IsClosed T :=
    (Set.Finite.insert v₁ (Set.Finite.insert v₂ (Set.finite_singleton v₃))).isClosed_convexHull
      ℝ
  have hcont : ContinuousOn (triangleNoConvexEnv v₁ v₂ v₃) T := by
    have hfun : triangleNoConvexEnv v₁ v₂ v₃ = fun x : EuclideanSpace ℝ (Fin 2) ↦
        triangleAffineA v₁ v₂ v₃ * x 0 + triangleAffineB v₁ v₂ v₃ * x 1 +
          triangleAffineC v₁ v₂ v₃ := by
      ext x; rw [triangleNoConvexEnv_apply]
    rw [hfun]
    exact (((continuous_const.mul continuous_eval_zero).add
      (continuous_const.mul continuous_eval_one)).add continuous_const).continuousOn
  refine ⟨fun x ↦ biconjugate_add_charIndicator_eq_of_isConvexEnvelopeOn hT_cl hcont
      (isConvexEnvelopeOn_triangleNoConvexEnv hdet h12 h23 h13) x, ?_⟩
  refine isQuadOverLinearOn_planarQuad T 0 0 0
    (triangleAffineA v₁ v₂ v₃) (triangleAffineB v₁ v₂ v₃) (triangleAffineC v₁ v₂ v₃) |>.congr ?_
  intro x _; rw [planarQuad_apply, triangleNoConvexEnv_apply]; ring

/-- **Single-piece biconjugate on a one-convex-edge triangle**: on a triangle
$T = \mathrm{conv}\{v_1, v_2, v_3\}$ with one strictly convex edge $y = m x + q$ (`0 < m`) opposite
$v_1$, the biconjugate equals `triangleOneConvexEnv m q v₁ + charIndicator T`, which satisfies
`IsQuadOverLinearOn (T \ {v₁})`. -/
theorem biconjugate_bilinearProd_triangleOneConvex_eq
    {m q : ℝ} {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hm : 0 < m) (hv₂_line : v₂ 1 = m * v₂ 0 + q) (hv₃_line : v₃ 1 = m * v₃ 0 + q)
    (hv₁_off : v₁ 1 - m * v₁ 0 - q ≠ 0)
    (h12 : (v₂ 0 - v₁ 0) * (v₂ 1 - v₁ 1) ≤ 0)
    (h13 : (v₃ 0 - v₁ 0) * (v₃ 1 - v₁ 1) ≤ 0) :
    (∀ x, TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (bilinearProd z : EReal) +
          charIndicator (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))) z)) x =
      (triangleOneConvexEnv m q v₁ x : EReal) +
        charIndicator (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))) x) ∧
    IsQuadOverLinearOn (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2))) \ {v₁})
      (triangleOneConvexEnv m q v₁) := by
  let T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({v₁, v₂, v₃} : Set _)
  have hT_cl : IsClosed T :=
    (Set.Finite.insert v₁ (Set.Finite.insert v₂ (Set.finite_singleton v₃))).isClosed_convexHull
      ℝ
  have hd_ne : q - v₁ 1 + m * v₁ 0 ≠ 0 := by intro h; apply hv₁_off; linarith
  have hden_ne : ∀ x ∈ T \ {v₁}, -m * x 0 + x 1 - v₁ 1 + m * v₁ 0 ≠ 0 := by
    rintro x ⟨hxT, hxv₁⟩ heq
    rw [mem_convexHull_triple_iff] at hxT
    rcases hxT with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    have hlin : (w₂ + w₃) * (v₁ 1 - m * v₁ 0 - q) = 0 := by
      have hc0 : (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) 0 =
          w₁ * v₁ 0 + w₂ * v₂ 0 + w₃ * v₃ 0 := by simp
      have hc1 : (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) 1 =
          w₁ * v₁ 1 + w₂ * v₂ 1 + w₃ * v₃ 1 := by simp
      rw [hc0, hc1, hv₂_line, hv₃_line] at heq
      have hw₁ : w₁ = 1 - w₂ - w₃ := by linarith
      rw [hw₁] at heq
      linear_combination -heq
    have hw23 : w₂ + w₃ = 0 := (mul_eq_zero.mp hlin).resolve_right hv₁_off
    have hw2 : w₂ = 0 := le_antisymm (by linarith) hw₂
    have hw3 : w₃ = 0 := le_antisymm (by linarith) hw₃
    have hw1 : w₁ = 1 := by linarith
    exact hxv₁ (by rw [hw1, hw2, hw3]; simp)
  have hcont : ContinuousOn (triangleOneConvexEnv m q v₁) T := fun x hx ↦ by
    by_cases hxv₁ : x = v₁
    · rw [hxv₁, ContinuousWithinAt]
      have hval : triangleOneConvexEnv m q v₁ v₁ = v₁ 0 * v₁ 1 := by
        simp [triangleOneConvexEnv_apply]
      rw [hval]
      exact tendsto_triangleOneConvexEnv_vertex hd_ne hv₂_line hv₃_line
    · have hden_x : -m * x 0 + x 1 - v₁ 1 + m * v₁ 0 ≠ 0 := hden_ne x ⟨hx, hxv₁⟩
      have hden_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
          -m * y 0 + y 1 - v₁ 1 + m * v₁ 0) :=
        (((continuous_const.mul continuous_eval_zero).add continuous_eval_one).sub
          continuous_const).add continuous_const
      have hnum_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (-m * v₁ 1) * (y 0) ^ 2 + q * (y 0) * (y 1) + v₁ 0 * (y 1) ^ 2 +
            (-q * v₁ 1 + m * v₁ 0 * v₁ 1) * (y 0) +
            (-q * v₁ 0 - v₁ 0 * v₁ 1) * (y 1) + q * v₁ 0 * v₁ 1) := by
        fun_prop
      have hrat_cont : ContinuousAt (bilinearRationalRaw m q (v₁ 0) (v₁ 1)) x := by
        rw [bilinearRationalRaw_def]
        exact hnum_cont.continuousAt.div hden_cont.continuousAt hden_x
      have heq : triangleOneConvexEnv m q v₁ =ᶠ[𝓝 x] bilinearRationalRaw m q (v₁ 0) (v₁ 1) :=
        (hden_cont.continuousAt.eventually_ne hden_x).mono fun y hy ↦ by
          simp only [triangleOneConvexEnv_apply, hy, ↓reduceIte]
      exact (hrat_cont.congr_of_eventuallyEq heq).continuousWithinAt
  refine ⟨fun x ↦ biconjugate_add_charIndicator_eq_of_isConvexEnvelopeOn hT_cl hcont
      (isConvexEnvelopeOn_triangleOneConvexEnv hm hv₂_line hv₃_line hd_ne h12 h13) x, ?_⟩
  refine (isQuadOverLinearOn_bilinearRationalRaw m q (v₁ 0) (v₁ 1) hden_ne).congr ?_
  intro x hx
  have hdx : -m * x 0 + x 1 - v₁ 1 + m * v₁ 0 ≠ 0 := hden_ne x hx
  simp only [triangleOneConvexEnv_apply, hdx, ↓reduceIte]

/-- **Single-piece biconjugate on a two-convex-edge triangle**: on a triangle
$T = \mathrm{conv}\{v_1, v_2, v_3\}$ with two strictly convex edges of slopes $m_h, m_w > 0$
and opposite edge of slope $-\sqrt{m_h m_w}$, the biconjugate equals
`triangleTwoConvexParabolic m_h q_h m_w q_w + charIndicator T`, which satisfies
`IsQuadOverLinearOn T`. -/
theorem biconjugate_bilinearProd_triangleTwoConvex_eq
    {m_h q_h m_w q_w : ℝ} {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hm_h : 0 < m_h) (hm_w : 0 < m_w)
    (hv₁_h : v₁ 1 = m_h * v₁ 0 + q_h) (hv₁_w : v₁ 1 = m_w * v₁ 0 + q_w)
    (hv₂_h : v₂ 1 = m_h * v₂ 0 + q_h) (hv₃_w : v₃ 1 = m_w * v₃ 0 + q_w)
    (h_opp : v₃ 1 - v₂ 1 = -Real.sqrt (m_h * m_w) * (v₃ 0 - v₂ 0)) :
    (∀ x, TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (bilinearProd z : EReal) +
          charIndicator (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))) z)) x =
      (triangleTwoConvexParabolic m_h q_h m_w q_w x : EReal) +
        charIndicator (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))) x) ∧
    IsQuadOverLinearOn (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2))))
      (triangleTwoConvexParabolic m_h q_h m_w q_w) := by
  let T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({v₁, v₂, v₃} : Set _)
  have hT_cl : IsClosed T :=
    (Set.Finite.insert v₁ (Set.Finite.insert v₂ (Set.finite_singleton v₃))).isClosed_convexHull
      ℝ
  have hcont : ContinuousOn (triangleTwoConvexParabolic m_h q_h m_w q_w) T := by
    have hfun : triangleTwoConvexParabolic m_h q_h m_w q_w =
        fun x : EuclideanSpace ℝ (Fin 2) ↦
          let denom := m_h + m_w + 2 * Real.sqrt (m_h * m_w)
          (m_h * m_w / denom) * (x 0) ^ 2 + (2 * Real.sqrt (m_h * m_w) / denom) * (x 0) * (x 1) +
            (1 / denom) * (x 1) ^ 2 + ((m_h * q_w + m_w * q_h) / denom) * (x 0) +
            (-(q_h + q_w) / denom) * (x 1) + (q_h * q_w / denom) := by
      ext x; rw [triangleTwoConvexParabolic_apply]; dsimp only; ring
    rw [hfun]; fun_prop
  have henv : Convex.IsConvexEnvelopeOn T bilinearProd
      (triangleTwoConvexParabolic m_h q_h m_w q_w) := by
    have hset : ({v₁, v₃, v₂} : Set (EuclideanSpace ℝ (Fin 2))) = {v₁, v₂, v₃} := by
      rw [Set.pair_comm v₃ v₂]
    have h0 := isConvexEnvelopeOn_triangleTwoConvexParabolic hm_h hm_w hv₁_h hv₁_w hv₃_w hv₂_h
      (by linarith [h_opp])
    rwa [hset] at h0
  refine ⟨fun x ↦ biconjugate_add_charIndicator_eq_of_isConvexEnvelopeOn hT_cl hcont henv x, ?_⟩
  let denom := m_h + m_w + 2 * Real.sqrt (m_h * m_w)
  refine isQuadOverLinearOn_planarQuad T
    (m_h * m_w / denom) (2 * Real.sqrt (m_h * m_w) / denom) (1 / denom)
    ((m_h * q_w + m_w * q_h) / denom) (-(q_h + q_w) / denom) (q_h * q_w / denom) |>.congr ?_
  intro x _; rw [planarQuad_apply, triangleTwoConvexParabolic_apply]; dsimp only [denom]; ring

/-- **Section 5 Case 2 & Case 3 parabolic-edge conjugate identity (`\eqref{eq:cexpr}`)**:
along the parabolic arc `oneConvexParabolaPoly m q x₁ y₁ s = 0` (`m ≠ 0`, `y₁ ≠ m * x₁ + q`), the
linear vertex expression $x_1 s_0 + y_1 s_1 - x_1 y_1$ agrees with the parabolic edge expression
`bilinearEdgeConjParabolic m q s`, and at the stationary parameter
$u^\star = 2 m (x_1' x_1 + q x_0 - q x_1 - x_0 y_1) / (-m x_0 + x_1' - y_1 + m x_1)$ the conjugate
objective evaluates to `bilinearRationalRaw m q x₁ y₁ x`. -/
theorem parabolicEdge_conjugate_rational_identity
    {m q x₁ y₁ : ℝ} (hm : m ≠ 0) (hy₁ : y₁ ≠ m * x₁ + q)
    (x : EuclideanSpace ℝ (Fin 2)) (hden : -m * x 0 + x 1 - y₁ + m * x₁ ≠ 0) :
    let D := -m * x 0 + x 1 - y₁ + m * x₁
    let u := 2 * m * (x 1 * x₁ + q * x 0 - q * x₁ - x 0 * y₁) / D
    let s₁ := (u ^ 2 - 4 * m * x₁ * u - 4 * m * x₁ * (q - y₁)) / (4 * m * (y₁ - m * x₁ - q))
    let s₀ := q + u - m * s₁
    let s := vec2 s₀ s₁
    oneConvexParabolaPoly m q x₁ y₁ s = 0 ∧
      x₁ * s 0 + y₁ * s 1 - x₁ * y₁ = bilinearEdgeConjParabolic m q s ∧
      x 0 * s 0 + x 1 * s 1 - bilinearEdgeConjParabolic m q s =
        bilinearRationalRaw m q x₁ y₁ x := by
  intro D u s₁ s₀ s
  have hy₁_sub : y₁ - m * x₁ - q ≠ 0 := by intro h; apply hy₁; linarith
  have h1 : oneConvexParabolaPoly m q x₁ y₁ s = 0 := by
    rw [oneConvexParabolaPoly_apply]
    simp only [s, vec2_zero, vec2_one]
    dsimp only [s₀, s₁]
    field_simp [hm, hy₁_sub]
    ring
  have h2 : x₁ * s 0 + y₁ * s 1 - x₁ * y₁ = bilinearEdgeConjParabolic m q s := by
    have hzero := h1
    rw [oneConvexParabolaPoly_eq_four_mul_sub q x₁ y₁ hm] at hzero
    have hm4 : 4 * m ≠ 0 := mul_ne_zero (by norm_num) hm
    linarith [(mul_eq_zero.mp hzero).resolve_left hm4]
  refine ⟨h1, h2, ?_⟩
  rw [← h2, bilinearRationalRaw_apply]
  have hm4y : 4 * m * (y₁ - m * x₁ - q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hm) hy₁_sub
  have hstep : x 0 * s 0 + x 1 * s 1 - (x₁ * s 0 + y₁ * s 1 - x₁ * y₁) =
      (x 0 - x₁) * (q + u) + D * s₁ + x₁ * y₁ := by
    simp only [s, vec2_zero, vec2_one]; dsimp only [s₀, D]; ring
  rw [hstep]
  apply mul_right_cancel₀ hm4y
  apply mul_right_cancel₀ hden
  have huD : u * D = 2 * m * (x 1 * x₁ + q * x 0 - q * x₁ - x 0 * y₁) :=
    div_mul_cancel₀ _ hden
  have hs1_eq : s₁ * (4 * m * (y₁ - m * x₁ - q)) =
      u ^ 2 - 4 * m * x₁ * u - 4 * m * x₁ * (q - y₁) :=
    div_mul_cancel₀ _ hm4y
  change (((x 0 - x₁) * (q + u) + D * s₁ + x₁ * y₁) * (4 * m * (y₁ - m * x₁ - q))) * D =
    ((-m * y₁ * x 0 ^ 2 + q * x 0 * x 1 + x₁ * x 1 ^ 2 + (-q * y₁ + m * x₁ * y₁) * x 0 +
      (-q * x₁ - x₁ * y₁) * x 1 + q * x₁ * y₁) / D * (4 * m * (y₁ - m * x₁ - q))) * D
  rw [mul_assoc (_ / D), mul_comm (4 * m * (y₁ - m * x₁ - q)) D, ← mul_assoc (_ / D),
    div_mul_cancel₀ _ hden]
  calc (((x 0 - x₁) * (q + u) + D * s₁ + x₁ * y₁) * (4 * m * (y₁ - m * x₁ - q))) * D
      = (x 0 - x₁) * q * (4 * m * (y₁ - m * x₁ - q)) * D +
          (x 0 - x₁) * (4 * m * (y₁ - m * x₁ - q)) * (u * D) +
          (s₁ * (4 * m * (y₁ - m * x₁ - q))) * D ^ 2 +
          x₁ * y₁ * (4 * m * (y₁ - m * x₁ - q)) * D := by ring
    _ = (x 0 - x₁) * q * (4 * m * (y₁ - m * x₁ - q)) * D +
          (x 0 - x₁) * (4 * m * (y₁ - m * x₁ - q)) * (u * D) +
          ((u * D) ^ 2 - 4 * m * x₁ * (u * D) * D - 4 * m * x₁ * (q - y₁) * D ^ 2) +
          x₁ * y₁ * (4 * m * (y₁ - m * x₁ - q)) * D := by rw [hs1_eq]; ring
    _ = _ := by rw [huD]; dsimp only [D]; ring

/-! ### 2. Section 6 Worked Trapezoidal Biconjugate (`\label{ex1}` & Table 5) -/

/-- Trapezoidal domain $\{x \in \mathbb{R}^2 \mid 0 \le x_1 \le 1 \land x_1 \le x_0 \le 2\}$ of
Section 6 (`\label{ex1}`, lines 665–741). -/
def ex1Trapezoid : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 2}

theorem ex1Trapezoid_def :
    ex1Trapezoid = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 2} := (rfl)

@[simp, grind =] theorem mem_ex1Trapezoid_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex1Trapezoid ↔ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 2 := Iff.rfl

/-- Lower-left triangular cell $\{x \in \mathrm{ex1Trapezoid} \mid x_0 + x_1 \le 2\}$. -/
def ex1Cell1 : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ ex1Trapezoid | x 0 + x 1 ≤ 2}

theorem ex1Cell1_def : ex1Cell1 = {x ∈ ex1Trapezoid | x 0 + x 1 ≤ 2} := (rfl)

@[simp, grind =] theorem mem_ex1Cell1_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex1Cell1 ↔ x ∈ ex1Trapezoid ∧ x 0 + x 1 ≤ 2 := Iff.rfl

/-- Upper-right triangular cell $\{x \in \mathrm{ex1Trapezoid} \mid 2 \le x_0 + x_1\}$. -/
def ex1Cell2 : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ ex1Trapezoid | 2 ≤ x 0 + x 1}

theorem ex1Cell2_def : ex1Cell2 = {x ∈ ex1Trapezoid | 2 ≤ x 0 + x 1} := (rfl)

@[simp, grind =] theorem mem_ex1Cell2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex1Cell2 ↔ x ∈ ex1Trapezoid ∧ 2 ≤ x 0 + x 1 := Iff.rfl

/-- `ex1Trapezoid` is a convex polyhedron in $\mathbb{R}^2$. -/
theorem isConvexPolyhedron_ex1Trapezoid : TauCeti.IsConvexPolyhedron ex1Trapezoid := by
  let g : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![affinePlanar 0 (-1) 0, affinePlanar 0 1 (-1),
      affinePlanar (-1) 1 0, affinePlanar 1 0 (-2)]
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x
  simp only [mem_ex1Trapezoid_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero,
    and_true, g, Matrix.cons_val_zero, Matrix.cons_val_succ, affinePlanar_apply]
  constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- `ex1Cell1` is a convex polyhedron in $\mathbb{R}^2$. -/
theorem isConvexPolyhedron_ex1Cell1 : TauCeti.IsConvexPolyhedron ex1Cell1 := by
  convert isConvexPolyhedron_ex1Trapezoid.inter
    (TauCeti.isConvexPolyhedron_setOf_le (affinePlanar 1 1 (-2))) using 1
  ext x; simp only [mem_ex1Cell1_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, affinePlanar_apply]
  exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith

/-- `ex1Cell2` is a convex polyhedron in $\mathbb{R}^2$. -/
theorem isConvexPolyhedron_ex1Cell2 : TauCeti.IsConvexPolyhedron ex1Cell2 := by
  convert isConvexPolyhedron_ex1Trapezoid.inter
    (TauCeti.isConvexPolyhedron_setOf_le (affinePlanar (-1) (-1) 2)) using 1
  ext x; simp only [mem_ex1Cell2_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, affinePlanar_apply]
  exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith

/-- Vertex hull description of `ex1Cell1` as $\mathrm{conv}\{(0, 0), (2, 0), (1, 1)\}$. -/
theorem ex1Cell1_eq_convexHull :
    ex1Cell1 = convexHull ℝ ({vec2 0 0, vec2 2 0, vec2 1 1} : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (convexHull_min ?_ isConvexPolyhedron_ex1Cell1.convex)
  · rcases (mem_ex1Cell1_iff.mp hx) with ⟨hxT, hsum⟩
    rcases (mem_ex1Trapezoid_iff.mp hxT) with ⟨hx1_0, -, hx10, -⟩
    exact mem_convexHull_triple_iff.mpr ⟨(2 - x 0 - x 1) / 2, (x 0 - x 1) / 2, x 1,
      by linarith, by linarith, hx1_0, by ring,
      ext_vec2 (by simp only [vec2_smul, vec2_add, vec2_zero]; ring)
        (by simp only [vec2_smul, vec2_add, vec2_one]; ring)⟩
  · rintro x (rfl | rfl | rfl) <;>
      simp only [mem_ex1Cell1_iff, mem_ex1Trapezoid_iff, vec2_zero, vec2_one] <;> norm_num

/-- Vertex hull description of `ex1Cell2` as $\mathrm{conv}\{(2, 0), (2, 1), (1, 1)\}$. -/
theorem ex1Cell2_eq_convexHull :
    ex1Cell2 = convexHull ℝ ({vec2 2 0, vec2 2 1, vec2 1 1} : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (convexHull_min ?_ isConvexPolyhedron_ex1Cell2.convex)
  · rcases (mem_ex1Cell2_iff.mp hx) with ⟨hxT, hsum⟩
    rcases (mem_ex1Trapezoid_iff.mp hxT) with ⟨-, hx1_1, -, hx0_2⟩
    exact mem_convexHull_triple_iff.mpr ⟨1 - x 1, x 0 + x 1 - 2, 2 - x 0,
      by linarith, by linarith, by linarith, by ring,
      ext_vec2 (by simp only [vec2_smul, vec2_add, vec2_zero]; ring)
        (by simp only [vec2_smul, vec2_add, vec2_one]; ring)⟩
  · rintro x (rfl | rfl | rfl) <;>
      simp only [mem_ex1Cell2_iff, mem_ex1Trapezoid_iff, vec2_zero, vec2_one] <;> norm_num

/-- `ex1Trapezoid` decomposes as the union of `ex1Cell1` and `ex1Cell2`. -/
theorem ex1Trapezoid_eq_union : ex1Trapezoid = ex1Cell1 ∪ ex1Cell2 := by
  ext x; simp only [Set.mem_union, mem_ex1Cell1_iff, mem_ex1Cell2_iff]
  exact ⟨fun hx ↦ (le_total (x 0 + x 1) 2).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
    fun h ↦ h.elim And.left And.left⟩

/-- Vertex hull description of `ex1Trapezoid` as
$\mathrm{conv}\{(0, 0), (2, 0), (2, 1), (1, 1)\}$. -/
theorem ex1Trapezoid_eq_convexHull :
    ex1Trapezoid =
      convexHull ℝ ({vec2 0 0, vec2 2 0, vec2 2 1, vec2 1 1} : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ isConvexPolyhedron_ex1Trapezoid.convex)
  · rw [ex1Trapezoid_eq_union, ex1Cell1_eq_convexHull, ex1Cell2_eq_convexHull]
    refine Set.union_subset (convexHull_mono ?_) (convexHull_mono ?_) <;>
      · intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
  · rintro x (rfl | rfl | rfl | rfl) <;>
      simp only [mem_ex1Trapezoid_iff, vec2_zero, vec2_one] <;> norm_num

/-- `![ex1Cell1, ex1Cell2]` forms a polyhedral subdivision of `ex1Trapezoid` along the shared
diagonal segment between $(2, 0)$ and $(1, 1)$. -/
theorem isPolyhedralSubdivision_ex1Trapezoid :
    IsPolyhedralSubdivision ![ex1Cell1, ex1Cell2] ex1Trapezoid := by
  refine isPolyhedralSubdivision_pair isConvexPolyhedron_ex1Trapezoid.convex ex1Trapezoid_eq_union
    isConvexPolyhedron_ex1Cell1 isConvexPolyhedron_ex1Cell2 ?_ (vec2 1 1) 2
    (fun x hx ↦ by rw [inner_vec2, vec2_zero, vec2_one]; linarith [hx.2])
    (fun x hx ↦ by rw [inner_vec2, vec2_zero, vec2_one]; linarith [hx.2])
    (fun x hx h ↦ by rw [inner_vec2, vec2_zero, vec2_one] at h; exact ⟨hx.1, by linarith⟩)
    (fun x hx h ↦ by rw [inner_vec2, vec2_zero, vec2_one] at h; exact ⟨hx.1, by linarith⟩)
  rw [isSegmentEdge_iff]
  refine ⟨vec2 2 0, vec2 1 1, fun h ↦ by have h0 := congrArg (fun p ↦ p 0) h; norm_num at h0, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, mem_ex1Cell1_iff, mem_ex1Cell2_iff, mem_ex1Trapezoid_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨hx1_0, hx1_1, -, -⟩, hle⟩, -, hge⟩
    have hsum : x 0 + x 1 = 2 := le_antisymm hle hge
    exact ⟨1 - x 1, x 1, by linarith, hx1_0, by ring,
      ext_vec2 (by simp only [vec2_smul, vec2_add, vec2_zero]; linarith)
        (by simp only [vec2_smul, vec2_add, vec2_one]; ring)⟩
  · rintro ⟨δ₁, δ₂, hδ₁, hδ₂, hδsum, rfl⟩
    simp only [vec2_smul, vec2_add, vec2_zero, vec2_one]
    exact ⟨⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩,
      ⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩

/-- Two-piece biconjugate function on `ex1Trapezoid` (`\label{ex1}`, Table 5 & Figure 4,
lines 716–739): equals $2 x_1^2 / (x_1 - x_0 + 2)$ (continuously $0$ at $(2, 0)$) for
$x_0 + x_1 \le 2$, and $x_0 + 2 x_1 - 2$ for $x_0 + x_1 > 2$. -/
noncomputable def ex1BiconjugateFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 + x 1 ≤ 2 then (if x 1 - x 0 + 2 = 0 then 0 else 2 * (x 1) ^ 2 / (x 1 - x 0 + 2))
  else x 0 + 2 * (x 1) - 2

theorem ex1BiconjugateFun_def : ex1BiconjugateFun = fun x : EuclideanSpace ℝ (Fin 2) ↦
    if x 0 + x 1 ≤ 2 then (if x 1 - x 0 + 2 = 0 then 0 else 2 * (x 1) ^ 2 / (x 1 - x 0 + 2))
    else x 0 + 2 * (x 1) - 2 := (rfl)

@[simp, grind =] theorem ex1BiconjugateFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex1BiconjugateFun x =
      if x 0 + x 1 ≤ 2 then (if x 1 - x 0 + 2 = 0 then 0 else 2 * (x 1) ^ 2 / (x 1 - x 0 + 2))
      else x 0 + 2 * (x 1) - 2 := (rfl)

private noncomputable def ex1PieceB2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 1 - x 0 + 2 = 0 then 0 else 2 * (x 1) ^ 2 / (x 1 - x 0 + 2)

private lemma ex1PieceB2_eq_triangleOneConvexEnv (x : EuclideanSpace ℝ (Fin 2)) :
    ex1PieceB2 x = triangleOneConvexEnv 1 0 (vec2 2 0) x := by
  rw [vec2_def, triangleOneConvexEnv_exampleOneConvex]; rfl

private lemma ex1BiconjugateFun_eq_max_on_trapezoid {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ex1Trapezoid) :
    ex1BiconjugateFun x = max (ex1PieceB2 x) (x 0 + 2 * x 1 - 2) := by
  rcases (mem_ex1Trapezoid_iff.mp hx) with ⟨hx1_0, -, -, hx0_2⟩
  rw [ex1BiconjugateFun_apply]
  change (if x 0 + x 1 ≤ 2 then ex1PieceB2 x else x 0 + 2 * x 1 - 2) =
    max (ex1PieceB2 x) (x 0 + 2 * x 1 - 2)
  by_cases hd0 : x 1 - x 0 + 2 = 0
  · have hsum : x 0 + x 1 ≤ 2 := by linarith
    have hb2 : ex1PieceB2 x = 0 := by simp [ex1PieceB2, hd0]
    simp only [hsum, ↓reduceIte, hb2, show x 0 + 2 * x 1 - 2 = 0 by linarith, max_self]
  · have hd_pos : 0 < x 1 - x 0 + 2 := lt_of_le_of_ne (by linarith) (Ne.symm hd0)
    have hb2 : ex1PieceB2 x = 2 * (x 1) ^ 2 / (x 1 - x 0 + 2) := by simp [ex1PieceB2, hd0]
    have hdiff : 2 * (x 1) ^ 2 / (x 1 - x 0 + 2) - (x 0 + 2 * x 1 - 2) =
        (2 - x 0) * (2 - x 0 - x 1) / (x 1 - x 0 + 2) := by field_simp [hd_pos.ne']; ring
    split_ifs with hsum
    · refine (max_eq_left ?_).symm; rw [hb2]
      linarith [div_nonneg (mul_nonneg (by linarith : 0 ≤ 2 - x 0)
        (by linarith : 0 ≤ 2 - x 0 - x 1)) hd_pos.le]
    · refine (max_eq_right ?_).symm; rw [hb2]
      linarith [div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by linarith : 0 ≤ 2 - x 0) (by linarith : 2 - x 0 - x 1 ≤ 0)) hd_pos.le]

/-- Pointwise domination of `ex1BiconjugateFun` over Table 5 piece `b1` ($0$) on `ex1Trapezoid`. -/
theorem zero_le_ex1BiconjugateFun {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex1Trapezoid) :
    0 ≤ ex1BiconjugateFun x := by
  rw [ex1BiconjugateFun_eq_max_on_trapezoid hx]
  refine le_trans ?_ (le_max_left _ _)
  rw [mem_ex1Trapezoid_iff] at hx; dsimp only [ex1PieceB2]
  split_ifs with hd0
  · exact le_rfl
  · exact div_nonneg (by positivity) (by linarith)

/-- Pointwise domination of `ex1BiconjugateFun` over Table 5 piece `b3`
($x_0 / 2 + 3 x_1 / 2 - 1$) on `ex1Trapezoid`. -/
theorem table5_b3_le_ex1BiconjugateFun {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex1Trapezoid) :
    x 0 / 2 + 3 * x 1 / 2 - 1 ≤ ex1BiconjugateFun x := by
  rw [ex1BiconjugateFun_eq_max_on_trapezoid hx]
  rcases le_total (x 0 + x 1) 2 with hle | hge
  · refine le_trans ?_ (le_max_left _ _)
    rw [mem_ex1Trapezoid_iff] at hx; dsimp only [ex1PieceB2]
    split_ifs with hd0
    · linarith
    · have hd_pos : 0 < x 1 - x 0 + 2 := lt_of_le_of_ne (by linarith) (Ne.symm hd0)
      have hdiff : 2 * (x 1) ^ 2 / (x 1 - x 0 + 2) - (x 0 / 2 + 3 * x 1 / 2 - 1) =
          (x 0 + x 1 - 2) ^ 2 / (2 * (x 1 - x 0 + 2)) := by field_simp [hd_pos.ne']; ring
      have hnn : 0 ≤ (x 0 + x 1 - 2) ^ 2 / (2 * (x 1 - x 0 + 2)) := by positivity
      linarith
  · exact le_trans (by linarith) (le_max_right _ _)

private lemma ex1Trapezoid_subset_bigTri :
    ex1Trapezoid ⊆
      convexHull ℝ ({vec2 2 0, vec2 0 0, vec2 2 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  rcases (mem_ex1Trapezoid_iff.mp hx) with ⟨hx1_0, -, hx10, hx0_2⟩
  exact mem_convexHull_triple_iff.mpr ⟨(x 0 - x 1) / 2, (2 - x 0) / 2, x 1 / 2,
    by linarith, by linarith, by linarith, by ring,
    ext_vec2 (by simp only [vec2_smul, vec2_add, vec2_zero]; ring)
      (by simp only [vec2_smul, vec2_add, vec2_one]; ring)⟩

private lemma continuousOn_ex1Trapezoid_ex1BiconjugateFun :
    ContinuousOn ex1BiconjugateFun ex1Trapezoid := by
  have hb2_cont : ContinuousOn ex1PieceB2 ex1Trapezoid := fun x hx ↦ by
    by_cases hd0 : x 1 - x 0 + 2 = 0
    · have hx_eq : x = vec2 2 0 := by
        rw [mem_ex1Trapezoid_iff] at hx
        exact ext_vec2 (by simp only [vec2_zero]; linarith) (by simp only [vec2_one]; linarith)
      rw [hx_eq, ContinuousWithinAt]
      have htend := tendsto_triangleOneConvexEnv_vertex
        (m := 1) (q := 0) (v₁ := vec2 2 0) (v₂ := vec2 0 0) (v₃ := vec2 2 2)
        (by simp) (by simp) (by simp)
      have hval : ex1PieceB2 (vec2 2 0) = (vec2 2 0) 0 * (vec2 2 0) 1 := by simp [ex1PieceB2]
      rw [hval, funext ex1PieceB2_eq_triangleOneConvexEnv]
      exact htend.mono_left (nhdsWithin_mono _ ex1Trapezoid_subset_bigTri)
    · have h0 := continuous_eval_zero
      have h1 := continuous_eval_one
      have hden_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - y 0 + 2) :=
        (h1.sub h0).add continuous_const
      have hrat_cont : ContinuousAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * (y 1) ^ 2 / (y 1 - y 0 + 2)) x :=
        ((continuous_const.mul (h1.pow 2)).continuousAt).div hden_cont.continuousAt hd0
      have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * (y 1) ^ 2 / (y 1 - y 0 + 2)) =ᶠ[𝓝 x]
          ex1PieceB2 :=
        (hden_cont.continuousAt.eventually_ne hd0).mono fun y hy ↦ by
          simp only [ex1PieceB2, hy, ↓reduceIte]
      exact (hrat_cont.congr_of_eventuallyEq heq.symm).continuousWithinAt
  have hb4_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + 2 * x 1 - 2)
      ex1Trapezoid :=
    ((continuous_eval_zero.add (continuous_const.mul continuous_eval_one)).sub
      continuous_const).continuousOn
  exact (hb2_cont.sup hb4_cont).congr fun x hx ↦ ex1BiconjugateFun_eq_max_on_trapezoid hx

/-- **Convex envelope of `bilinearProd` on `ex1Trapezoid`** (`\label{ex1}`, lines 665–741):
`ex1BiconjugateFun` is the exact convex envelope of $(x_0, x_1) \mapsto x_0 x_1$ over
`ex1Trapezoid`. -/
theorem isConvexEnvelopeOn_ex1BiconjugateFun :
    Convex.IsConvexEnvelopeOn ex1Trapezoid bilinearProd ex1BiconjugateFun := by
  rw [Convex.isConvexEnvelopeOn_def]
  have henv_big := isConvexEnvelopeOn_triangleOneConvexEnv
    (m := 1) (q := 0) (v₁ := vec2 2 0) (v₂ := vec2 0 0) (v₃ := vec2 2 2) zero_lt_one
    (by simp) (by simp) (by simp) (by simp) (by simp)
  have hb2_conv : ConvexOn ℝ ex1Trapezoid ex1PieceB2 :=
    (henv_big.convexOn.subset ex1Trapezoid_subset_bigTri
      isConvexPolyhedron_ex1Trapezoid.convex).congr
      fun x _ ↦ (ex1PieceB2_eq_triangleOneConvexEnv x).symm
  have hconv : ConvexOn ℝ ex1Trapezoid ex1BiconjugateFun :=
    (hb2_conv.sup ((convexOn_affine_planar 1 2 (-2) isConvexPolyhedron_ex1Trapezoid.convex).congr
      fun _ _ ↦ by ring)).congr fun x hx ↦ (ex1BiconjugateFun_eq_max_on_trapezoid hx).symm
  refine ⟨⟨hconv, fun x hx ↦ ?_⟩, fun h hh x hx ↦ ?_⟩
  · rw [ex1BiconjugateFun_eq_max_on_trapezoid hx]
    refine max_le ?_ ?_
    · rw [ex1PieceB2_eq_triangleOneConvexEnv]
      exact henv_big.le_of_mem (ex1Trapezoid_subset_bigTri hx)
    · rw [bilinearProd_apply]
      rcases (mem_ex1Trapezoid_iff.mp hx) with ⟨-, hx1_1, -, hx0_2⟩
      have hnn : 0 ≤ (2 - x 0) * (1 - x 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith
  · rw [ex1Trapezoid_eq_union] at hx
    rcases hx with hx1 | hx2
    · have hh1 := hh.mono_set (fun z (hz : z ∈ ex1Cell1) ↦ hz.1) isConvexPolyhedron_ex1Cell1.convex
      have heq_hull : ex1Cell1 =
          convexHull ℝ ({WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 0],
            WithLp.toLp 2 ![1, 1]} : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [ex1Cell1_eq_convexHull, ← vec2_def 2 0, ← vec2_def 0 0, ← vec2_def 1 1]
        congr 1; ext z; simp [or_left_comm]
      have hx_orig : x ∈ ex1Trapezoid := hx1.1
      rw [heq_hull] at hh1 hx1
      refine (isConvexEnvelopeOn_exampleOneConvex.le_of_isConvexMinorantOn hh1 hx1).trans ?_
      rw [ex1BiconjugateFun_eq_max_on_trapezoid hx_orig]; exact le_max_left _ _
    · have hh2 := hh.mono_set (fun z (hz : z ∈ ex1Cell2) ↦ hz.1) isConvexPolyhedron_ex1Cell2.convex
      have hx_orig : x ∈ ex1Trapezoid := hx2.1
      rw [ex1Cell2_eq_convexHull, mem_convexHull_triple_iff] at hx2
      rcases hx2 with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
      let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![vec2 2 0, vec2 2 1, vec2 1 1]
      let w : Fin 3 → ℝ := ![w₁, w₂, w₃]
      have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ ↦ by
        fin_cases i <;> assumption
      have hw_sum : ∑ i : Fin 3, w i = 1 := by rw [Fin.sum_univ_three]; exact hsum
      have hp_mem : ∀ i ∈ (Finset.univ : Finset (Fin 3)), p i ∈ ex1Cell2 := fun i _ ↦ by
        fin_cases i
        · simp [p]
        · simp [p]
        · simp [p]; norm_num
      have hjensen := hh2.le_sum_of_convexComb hw_nn hw_sum hp_mem
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at hjensen
      simp only [w, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        bilinearProd_apply, vec2_zero, vec2_one] at hjensen
      have hb4_val : (w₁ • vec2 2 0 + w₂ • vec2 2 1 + w₃ • vec2 1 1) 0 +
          2 * (w₁ • vec2 2 0 + w₂ • vec2 2 1 + w₃ • vec2 1 1) 1 - 2 =
          w₁ * (2 * 0) + w₂ * (2 * 1) + w₃ * (1 * 1) := by
        simp only [vec2_smul, vec2_add, vec2_zero, vec2_one]; linear_combination 2 * hsum
      rw [ex1BiconjugateFun_eq_max_on_trapezoid hx_orig]
      exact (hjensen.trans hb4_val.symm.le).trans (le_max_right _ _)

/-- **Extended-real Fenchel biconjugate identity on `ex1Trapezoid`** (`\label{ex1}`, Figure 4,
lines 730–741): the biconjugate of $(x_0 x_1 : \overline{\mathbb{R}}) +
\delta_{\mathrm{ex1Trapezoid}}$ equals $\mathrm{ex1BiconjugateFun} +
\delta_{\mathrm{ex1Trapezoid}}$ everywhere on $\mathbb{R}^2$. -/
theorem biconjugate_ex1Trapezoid_eq (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (bilinearProd z : EReal) + charIndicator ex1Trapezoid z)) x =
      (ex1BiconjugateFun x : EReal) + charIndicator ex1Trapezoid x :=
  biconjugate_add_charIndicator_eq_of_isConvexEnvelopeOn isConvexPolyhedron_ex1Trapezoid.isClosed
    continuousOn_ex1Trapezoid_ex1BiconjugateFun isConvexEnvelopeOn_ex1BiconjugateFun x

/-! ### 3. Unminorized Unbounded PLQ Counterexample (`bilinearProd` on $\mathbb{R}^2$) -/

/-- The globally defined indefinite quadratic $(x_0, x_1) \mapsto (x_0 x_1 : \overline{\mathbb{R}})$
on $\mathbb{R}^2$ is a single-piece PLQ function. -/
theorem isPLQ_coe_bilinearProd :
    IsPLQ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (bilinearProd x : EReal)) := by
  rw [isPLQ_iff]
  refine ⟨1, fun _ ↦ Set.univ, fun _ ↦ symmPlanarCLM 0 1 0, fun _ ↦ 0, fun _ ↦ 0,
    fun _ ↦ TauCeti.isConvexPolyhedron_univ, fun _ ↦ isSelfAdjoint_symmPlanarCLM 0 1 0,
    fun _ x _ ↦ ?_, fun x hx ↦ absurd (Set.mem_univ x) (hx 0)⟩
  rw [quadAffineFun_apply, symmPlanarCLM_apply, inner_vec2, vec2_zero, vec2_one, inner_zero_left,
    bilinearProd_apply, EReal.coe_eq_coe_iff]
  ring

/-- For $(x_0, x_1) \mapsto (x_0 x_1 : \overline{\mathbb{R}})$ on $\mathbb{R}^2$, the
Legendre–Fenchel conjugate is identically $+\infty$. -/
theorem fenchelConjugate_coe_bilinearProd_eq_top (y : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal)) y = ⊤ := by
  rw [TauCeti.fenchelConjugate_apply, EReal.eq_top_iff_forall_lt]
  intro M
  let x₀ : EuclideanSpace ℝ (Fin 2) := vec2 (M - (y 0 - 1) * y 1 + 1) (y 0 - 1)
  refine lt_of_lt_of_le ?_ (le_iSup (fun x ↦
    ((innerₗ (EuclideanSpace ℝ (Fin 2)) x y : ℝ) : EReal) - (bilinearProd x : EReal)) x₀)
  rw [innerₗ_apply_apply, inner_vec2, bilinearProd_apply, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  simp only [x₀, vec2_zero, vec2_one]
  linarith [show (M - (y 0 - 1) * y 1 + 1) * y 0 + (y 0 - 1) * y 1 -
    (M - (y 0 - 1) * y 1 + 1) * (y 0 - 1) = M + 1 by ring]

/-- For $(x_0, x_1) \mapsto (x_0 x_1 : \overline{\mathbb{R}})$ on $\mathbb{R}^2$, the Fenchel
biconjugate is identically $-\infty$. -/
theorem biconjugate_coe_bilinearProd_eq_bot (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (bilinearProd z : EReal))) x = ⊥ := by
  rw [funext fenchelConjugate_coe_bilinearProd_eq_top]
  exact TauCeti.fenchelConjugate_top _ x

/-- Although the biconjugate of $(x_0, x_1) \mapsto (x_0 x_1 : \overline{\mathbb{R}})$ has
`effectiveDom` equal to `Set.univ`, it takes no finite real values anywhere. -/
theorem effectiveDom_biconjugate_coe_bilinearProd :
    effectiveDom
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (bilinearProd z : EReal)))) = Set.univ := by
  ext x; rw [mem_effectiveDom_iff, biconjugate_coe_bilinearProd_eq_bot]; simp

/-! ### 4. Continuous Bounded Two-Triangle Proper PLQ Counterexample (`cePLQFun`) -/

/-- Left triangle $\{x \in \mathbb{R}^2 \mid x_0 \le 0 \land -4 - x_0 \le x_1 \le 4 + x_0\}$ with
vertices $(0, -4), (0, 4), (-4, 0)$. -/
def ceTri1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ -4 - x 0 ≤ x 1 ∧ x 1 ≤ 4 + x 0}

theorem ceTri1_def :
    ceTri1 = {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ -4 - x 0 ≤ x 1 ∧ x 1 ≤ 4 + x 0} := (rfl)

@[simp, grind =] theorem mem_ceTri1_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ceTri1 ↔ x 0 ≤ 0 ∧ -4 - x 0 ≤ x 1 ∧ x 1 ≤ 4 + x 0 := Iff.rfl

/-- Right triangle $\{x \in \mathbb{R}^2 \mid 0 \le x_0 \le 1 \land -4(1 - x_0) \le x_1 \le
4(1 - x_0)\}$ with vertices $(0, -4), (0, 4), (1, 0)$. -/
def ceTri2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ -4 * (1 - x 0) ≤ x 1 ∧ x 1 ≤ 4 * (1 - x 0)}

theorem ceTri2_def : ceTri2 =
    {x : EuclideanSpace ℝ (Fin 2) |
      0 ≤ x 0 ∧ x 0 ≤ 1 ∧ -4 * (1 - x 0) ≤ x 1 ∧ x 1 ≤ 4 * (1 - x 0)} := (rfl)

@[simp, grind =] theorem mem_ceTri2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ceTri2 ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ -4 * (1 - x 0) ≤ x 1 ∧ x 1 ≤ 4 * (1 - x 0) := Iff.rfl

/-- Compact kite-shaped effective domain `ceTri1 ∪ ceTri2`. -/
def ceDomain : Set (EuclideanSpace ℝ (Fin 2)) := ceTri1 ∪ ceTri2

theorem ceDomain_def : ceDomain = ceTri1 ∪ ceTri2 := (rfl)

@[simp, grind =] theorem mem_ceDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ceDomain ↔ x ∈ ceTri1 ∨ x ∈ ceTri2 := Iff.rfl

/-- `ceTri1` is a convex polyhedron in $\mathbb{R}^2$. -/
theorem isConvexPolyhedron_ceTri1 : TauCeti.IsConvexPolyhedron ceTri1 := by
  let g : Fin 3 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![affinePlanar 1 0 0, affinePlanar (-1) (-1) (-4), affinePlanar (-1) 1 (-4)]
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x; simp only [mem_ceTri1_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero,
    and_true, g, Matrix.cons_val_zero, Matrix.cons_val_succ, affinePlanar_apply]
  constructor <;> intro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- `ceTri2` is a convex polyhedron in $\mathbb{R}^2$. -/
theorem isConvexPolyhedron_ceTri2 : TauCeti.IsConvexPolyhedron ceTri2 := by
  let g : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![affinePlanar (-1) 0 0, affinePlanar 1 0 (-1),
      affinePlanar 4 (-1) (-4), affinePlanar 4 1 (-4)]
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x; simp only [mem_ceTri2_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero,
    and_true, g, Matrix.cons_val_zero, Matrix.cons_val_succ, affinePlanar_apply]
  constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- `ceDomain` is itself a convex polyhedron cut out by the four outer kite inequalities. -/
theorem isConvexPolyhedron_ceDomain : TauCeti.IsConvexPolyhedron ceDomain := by
  let g : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![affinePlanar (-1) (-1) (-4), affinePlanar (-1) 1 (-4),
      affinePlanar 4 (-1) (-4), affinePlanar 4 1 (-4)]
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x; simp only [mem_ceDomain_iff, mem_ceTri1_iff, mem_ceTri2_iff, Set.mem_ofPred_eq,
    Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, g, Matrix.cons_val_zero,
    Matrix.cons_val_succ, affinePlanar_apply]
  constructor
  · rintro (⟨hx0, h1, h2⟩ | ⟨hx0_0, -, h3, h4⟩) <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rcases le_total (x 0) 0 with hx0 | hx0
    · left; exact ⟨hx0, by linarith, by linarith⟩
    · right; exact ⟨hx0, by linarith, by linarith, by linarith⟩

/-- `![ceTri1, ceTri2]` forms a polyhedral subdivision of `ceDomain` sharing the vertical segment
edge between $(0, -4)$ and $(0, 4)$. -/
theorem isPolyhedralSubdivision_ceDomain :
    IsPolyhedralSubdivision ![ceTri1, ceTri2] ceDomain := by
  refine isPolyhedralSubdivision_pair isConvexPolyhedron_ceDomain.convex ceDomain_def
    isConvexPolyhedron_ceTri1 isConvexPolyhedron_ceTri2 (isSegmentEdge_iff.mpr
      ⟨vec2 0 (-4), vec2 0 4, fun h ↦ by have h1 := congrArg (fun p ↦ p 1) h; norm_num at h1, ?_⟩)
    (vec2 1 0) 0
    (fun x hx ↦ by rw [inner_vec2, vec2_zero, vec2_one]; linarith [hx.1])
    (fun x hx ↦ by rw [inner_vec2, vec2_zero, vec2_one]; linarith [hx.1])
    (fun x ⟨hx0, h1, h2⟩ h ↦ by
      rw [inner_vec2, vec2_zero, vec2_one] at h
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
    (fun x ⟨hx0, h1, h2, h3⟩ h ↦ by
      rw [inner_vec2, vec2_zero, vec2_one] at h
      exact ⟨by linarith, by linarith, by linarith⟩)
  ext x; simp only [Set.mem_inter_iff, mem_ceTri1_iff, mem_ceTri2_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx0_le, hx1_lo, hx1_hi⟩, hx0_ge, -, -, -⟩
    have hx0 : x 0 = 0 := le_antisymm hx0_le hx0_ge
    exact ⟨(4 - x 1) / 8, (4 + x 1) / 8, by linarith, by linarith, by ring,
      ext_vec2 (by simp only [vec2_smul, vec2_add, vec2_zero, hx0]; ring)
        (by simp only [vec2_smul, vec2_add, vec2_one]; ring)⟩
  · rintro ⟨δ₁, δ₂, hδ₁, hδ₂, hδsum, rfl⟩
    simp only [vec2_smul, vec2_add, vec2_zero, vec2_one]
    exact ⟨⟨by linarith, by linarith, by linarith⟩,
      by linarith, by linarith, by linarith, by linarith⟩

/-- Proper continuous two-triangle PLQ counterexample function:
$f(x) = \min((x_0^2 + x_1^2) + \delta_{\mathrm{ceTri1}}(x),\;
  (x_1^2 - 10 x_0) + \delta_{\mathrm{ceTri2}}(x))$. -/
noncomputable def cePLQFun (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  min (((x 0) ^ 2 + (x 1) ^ 2 : ℝ) + charIndicator ceTri1 x)
    (((x 1) ^ 2 - 10 * (x 0) : ℝ) + charIndicator ceTri2 x)

theorem cePLQFun_def : cePLQFun = fun x : EuclideanSpace ℝ (Fin 2) ↦
    min (((x 0) ^ 2 + (x 1) ^ 2 : ℝ) + charIndicator ceTri1 x)
      (((x 1) ^ 2 - 10 * (x 0) : ℝ) + charIndicator ceTri2 x) := (rfl)

@[simp, grind =] theorem cePLQFun_apply (x : EuclideanSpace ℝ (Fin 2)) : cePLQFun x =
    min (((x 0) ^ 2 + (x 1) ^ 2 : ℝ) + charIndicator ceTri1 x)
      (((x 1) ^ 2 - 10 * (x 0) : ℝ) + charIndicator ceTri2 x) := (rfl)

/-- On `ceTri1`, `cePLQFun x` evaluates to $x_0^2 + x_1^2$. -/
theorem cePLQFun_of_mem_ceTri1 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ceTri1) :
    cePLQFun x = (((x 0) ^ 2 + (x 1) ^ 2 : ℝ) : EReal) := by
  rw [cePLQFun_apply, charIndicator_of_mem hx, add_zero]
  by_cases hx2 : x ∈ ceTri2
  · rw [charIndicator_of_mem hx2, add_zero, le_antisymm hx.1 hx2.1]; norm_num
  · rw [charIndicator_of_notMem hx2, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), min_top_right]

/-- On `ceTri2`, `cePLQFun x` evaluates to $x_1^2 - 10 x_0$. -/
theorem cePLQFun_of_mem_ceTri2 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ceTri2) :
    cePLQFun x = (((x 1) ^ 2 - 10 * x 0 : ℝ) : EReal) := by
  rw [cePLQFun_apply, charIndicator_of_mem hx, add_zero]
  by_cases hx1 : x ∈ ceTri1
  · rw [charIndicator_of_mem hx1, add_zero, le_antisymm hx1.1 hx.1]; norm_num
  · rw [charIndicator_of_notMem hx1, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), min_top_left]

/-- Outside `ceDomain`, `cePLQFun x` takes the value $+\infty$. -/
theorem cePLQFun_of_notMem_ceDomain {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ ceDomain) :
    cePLQFun x = ⊤ := by
  rw [mem_ceDomain_iff, not_or] at hx
  rw [cePLQFun_apply, charIndicator_of_notMem hx.1, charIndicator_of_notMem hx.2,
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
    min_self]

/-- `cePLQFun` satisfies `IsPLQ` with two self-adjoint quadratic pieces over `ceTri1` and
`ceTri2`. -/
theorem isPLQ_cePLQFun : IsPLQ cePLQFun := by
  rw [isPLQ_iff]
  refine ⟨2, ![ceTri1, ceTri2], ![symmPlanarCLM 2 0 2, symmPlanarCLM 0 0 2],
    ![0, vec2 (-10) 0], ![0, 0], fun i ↦ ?_, fun i ↦ ?_, fun i x hx ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases i
    · exact isConvexPolyhedron_ceTri1
    · exact isConvexPolyhedron_ceTri2
  · fin_cases i <;> exact isSelfAdjoint_symmPlanarCLM _ _ _
  · fin_cases i
    · rw [cePLQFun_of_mem_ceTri1 hx, quadAffineFun_apply]
      change (((x 0) ^ 2 + (x 1) ^ 2 : ℝ) : EReal) = ((1 / 2 * inner ℝ x (symmPlanarCLM 2 0 2 x) +
        inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) x + 0 : ℝ) : EReal)
      simp only [symmPlanarCLM_apply, inner_vec2, vec2_zero, vec2_one, inner_zero_left,
        EReal.coe_eq_coe_iff]; ring
    · rw [cePLQFun_of_mem_ceTri2 hx, quadAffineFun_apply]
      change (((x 1) ^ 2 - 10 * x 0 : ℝ) : EReal) = ((1 / 2 * inner ℝ x (symmPlanarCLM 0 0 2 x) +
        inner ℝ (vec2 (-10) 0) x + 0 : ℝ) : EReal)
      simp only [symmPlanarCLM_apply, inner_vec2, vec2_zero, vec2_one, EReal.coe_eq_coe_iff]; ring
  · exact cePLQFun_of_notMem_ceDomain (by rw [mem_ceDomain_iff, not_or]; exact ⟨hx 0, hx 1⟩)

/-- The effective domain of `cePLQFun` equals `ceDomain`. -/
theorem effectiveDom_cePLQFun : effectiveDom cePLQFun = ceDomain := by
  ext x; rw [mem_effectiveDom_iff]
  by_cases hx : x ∈ ceDomain
  · refine ⟨fun _ ↦ hx, fun _ ↦ ?_⟩
    rcases hx with hx1 | hx2
    · rw [cePLQFun_of_mem_ceTri1 hx1]; exact EReal.coe_lt_top _
    · rw [cePLQFun_of_mem_ceTri2 hx2]; exact EReal.coe_lt_top _
  · rw [cePLQFun_of_notMem_ceDomain hx]; simp [hx]

/-- `cePLQFun` is a proper extended-real function (`TauCeti.IsProper`). -/
theorem isProper_cePLQFun : TauCeti.IsProper cePLQFun := by
  rw [isProper_iff_nonempty_effectiveDom, effectiveDom_cePLQFun]
  exact ⟨isPLQ_cePLQFun.ne_bot, ⟨vec2 0 0, Or.inl (by simp)⟩⟩

/-- Real-valued continuity of `cePLQFun` across its entire effective domain `ceDomain`. -/
theorem continuousOn_toReal_cePLQFun :
    ContinuousOn (fun x ↦ (cePLQFun x).toReal) ceDomain :=
  effectiveDom_cePLQFun ▸ isPLQ_cePLQFun.continuousOn_effectiveDom

/-! ### 5. Irrational Square-Root Biconjugate and Non-Piecewise-Rationality -/

private noncomputable def ceArcPoint (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (1 - Real.sqrt 11 / Real.sqrt (1 + y ^ 2))
    (Real.sqrt 11 * y / Real.sqrt (1 + y ^ 2))

private lemma sqrt11_bounds : (33 / 10 : ℝ) < Real.sqrt 11 ∧ Real.sqrt 11 < (17 / 5 : ℝ) :=
  ⟨by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 33 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
   by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private lemma ceArcPoint_props {y : ℝ} (hy : y ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)) :
    ceArcPoint y ∈ ceTri1 ∧ (ceArcPoint y 0 - 1) ^ 2 + (ceArcPoint y 1) ^ 2 = 11 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        ((innerₗ (EuclideanSpace ℝ (Fin 2)) x (vec2 (2 * ceArcPoint y 0) (2 * ceArcPoint y 1)) +
          -((ceArcPoint y 0) ^ 2 + (ceArcPoint y 1) ^ 2) : ℝ) : EReal) ≤ cePLQFun x) := by
  rcases hy with ⟨hy_lo, hy_hi⟩; rcases sqrt11_bounds with ⟨hs11_lo, hs11_hi⟩
  have hs11_sq : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hy_sq : y ^ 2 ≤ 1 / 100 := by nlinarith
  have h1y_ge1 : 1 ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg y]
  have h1y_pos : 0 < 1 + y ^ 2 := by linarith
  set R := Real.sqrt (1 + y ^ 2)
  have hR_sq : R ^ 2 = 1 + y ^ 2 := Real.sq_sqrt h1y_pos.le
  have hR_ge1 : 1 ≤ R := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1y_ge1
  have hR_pos : 0 < R := by linarith
  have hR_lt : R < 11 / 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 10)]
    exact Real.sqrt_lt_sqrt h1y_pos.le (by linarith)
  have hu0_def : ceArcPoint y 0 = 1 - Real.sqrt 11 / R := rfl
  have hu1_def : ceArcPoint y 1 = Real.sqrt 11 * y / R := rfl
  have hu0_lt_neg2 : ceArcPoint y 0 < -2 := by
    rw [hu0_def]; linarith [(lt_div_iff₀ hR_pos).mpr (by linarith : 3 * R < Real.sqrt 11)]
  have hu0_gt : -(12 / 5 : ℝ) < ceArcPoint y 0 := by
    rw [hu0_def]; linarith [(div_lt_iff₀ hR_pos).mpr (by nlinarith : Real.sqrt 11 < 17 / 5 * R)]
  have hu1_lo : -(2 / 5 : ℝ) ≤ ceArcPoint y 1 := by rw [hu1_def, le_div_iff₀ hR_pos]; nlinarith
  have hu1_hi : ceArcPoint y 1 ≤ 2 / 5 := by rw [hu1_def, div_le_iff₀ hR_pos]; nlinarith
  have hcircle : (ceArcPoint y 0 - 1) ^ 2 + (ceArcPoint y 1) ^ 2 = 11 := by
    rw [hu0_def, hu1_def]; field_simp [hR_pos.ne']
    rw [show (R - Real.sqrt 11 - R) ^ 2 + Real.sqrt 11 ^ 2 * y ^ 2 =
      Real.sqrt 11 ^ 2 * (1 + y ^ 2) by ring, hs11_sq, hR_sq]; ring
  have hsum_sq : (ceArcPoint y 0) ^ 2 + (ceArcPoint y 1) ^ 2 = 2 * ceArcPoint y 0 + 10 := by
    linear_combination hcircle
  refine ⟨mem_ceTri1_iff.mpr ⟨by linarith, by linarith, by linarith⟩, hcircle, fun x ↦ ?_⟩
  by_cases hx : x ∈ ceDomain
  · rw [innerₗ_apply_apply, inner_vec2]; simp only [vec2_zero, vec2_one]
    rcases hx with hx1 | hx2
    · rw [cePLQFun_of_mem_ceTri1 hx1, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (x 0 - ceArcPoint y 0), sq_nonneg (x 1 - ceArcPoint y 1)]
    · rw [cePLQFun_of_mem_ceTri2 hx2, EReal.coe_le_coe_iff, hsum_sq]
      rcases (mem_ceTri2_iff.mp hx2) with ⟨hx0_0, hx0_1, hx1_lo, hx1_hi⟩
      have hlin_bound : -(16 / 5 : ℝ) * (1 - x 0) ≤ -2 * ceArcPoint y 1 * x 1 := by
        rcases le_or_gt 0 (ceArcPoint y 1) with _ | _ <;> nlinarith
      have hcoef := mul_le_mul_of_nonneg_right
        (by linarith : (26 / 5 : ℝ) ≤ 10 + 2 * ceArcPoint y 0) (by linarith : 0 ≤ 1 - x 0)
      nlinarith [sq_nonneg (x 1)]
  · rw [cePLQFun_of_notMem_ceDomain hx]; exact le_top

private lemma biconjugate_cePLQFun_chord_le {y s : ℝ}
    (hy : y ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) cePLQFun)
        ((1 - s) • vec2 1 0 + s • ceArcPoint y) ≤
      (((1 - s) * (-10 : ℝ) + s * ((ceArcPoint y 0) ^ 2 + (ceArcPoint y 1) ^ 2) : ℝ) : EReal) := by
  obtain ⟨hu_mem, -, -⟩ := ceArcPoint_props hy
  have hle_self := flip_innerₗ (F := EuclideanSpace ℝ (Fin 2)) ▸
    TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin 2))) cePLQFun
  have hJ2_v := (hle_self (vec2 1 0)).trans
    (by rw [cePLQFun_of_mem_ceTri2 (by simp)]; norm_num : cePLQFun (vec2 1 0) ≤ ((-10 : ℝ) : EReal))
  have hJ2_u := (hle_self (ceArcPoint y)).trans (cePLQFun_of_mem_ceTri1 hu_mem).le
  have hepi := TauCeti.convex_epigraph_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
    (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) cePLQFun)
    (x := (vec2 1 0, (-10 : ℝ))) (y := (ceArcPoint y, (ceArcPoint y 0) ^ 2 + (ceArcPoint y 1) ^ 2))
    (a := 1 - s) (b := s) hJ2_v hJ2_u (by linarith) hs0 (by ring)
  simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hepi

/-- **Exact irrational radical biconjugate of `cePLQFun` along $\{0\} \times [-1/10, 1/10]$**:
for every $y \in [-1/10, 1/10]$, the Fenchel biconjugate of `cePLQFun` at $(0, y)$ equals
$-12 + 2\sqrt{11}\sqrt{1 + y^2}$. -/
theorem biconjugate_cePLQFun_vertical_segment {y : ℝ} (hy : y ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) cePLQFun) (vec2 0 y) =
      ((-12 + 2 * Real.sqrt 11 * Real.sqrt (1 + y ^ 2) : ℝ) : EReal) := by
  obtain ⟨-, hcircle, hminor⟩ := ceArcPoint_props hy
  have hs11_pos : 0 < Real.sqrt 11 := by linarith [sqrt11_bounds.1]
  have hs11_sq : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h1y_pos : 0 < 1 + y ^ 2 := by positivity
  set R := Real.sqrt (1 + y ^ 2)
  have hR_sq : R ^ 2 = 1 + y ^ 2 := Real.sq_sqrt h1y_pos.le
  have hR_pos : 0 < R := Real.sqrt_pos.mpr h1y_pos
  have hR_lt : R < 11 / 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 10)]
    exact Real.sqrt_lt_sqrt h1y_pos.le (by nlinarith [hy.1, hy.2])
  have hsum_sq : (ceArcPoint y 0) ^ 2 + (ceArcPoint y 1) ^ 2 = 2 * ceArcPoint y 0 + 10 := by
    linear_combination hcircle
  have hu0_def : ceArcPoint y 0 = 1 - Real.sqrt 11 / R := rfl
  have hu1_def : ceArcPoint y 1 = Real.sqrt 11 * y / R := rfl
  refine le_antisymm ?_ ?_
  · set t : ℝ := R / Real.sqrt 11
    have hchord := biconjugate_cePLQFun_chord_le hy (div_nonneg hR_pos.le hs11_pos.le)
      ((div_le_one hs11_pos).mpr (by linarith [sqrt11_bounds.1]))
    have hpt : (1 - t) • vec2 1 0 + t • ceArcPoint y = vec2 0 y :=
      ext_vec2 (by change (1 - t) * 1 + t * ceArcPoint y 0 = 0; rw [hu0_def]; dsimp only [t]
                   field_simp [hs11_pos.ne', hR_pos.ne']; ring)
        (by change (1 - t) * 0 + t * ceArcPoint y 1 = y; rw [hu1_def]; dsimp only [t]
            field_simp [hs11_pos.ne', hR_pos.ne']; ring)
    have hval : (1 - t) * (-10 : ℝ) + t * ((ceArcPoint y 0) ^ 2 + (ceArcPoint y 1) ^ 2) =
        -12 + 2 * Real.sqrt 11 * R := by
      rw [hsum_sq, hu0_def]; dsimp only [t]; field_simp [hs11_pos.ne', hR_pos.ne']
      ring_nf; rw [hs11_sq]; ring
    rwa [hpt, hval] at hchord
  · have hbound := flip_innerₗ (F := EuclideanSpace ℝ (Fin 2)) ▸
      TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin 2))) hminor (vec2 0 y)
    have hlhs : innerₗ (EuclideanSpace ℝ (Fin 2)) (vec2 0 y)
        (vec2 (2 * ceArcPoint y 0) (2 * ceArcPoint y 1)) +
        -((ceArcPoint y 0) ^ 2 + (ceArcPoint y 1) ^ 2) = -12 + 2 * Real.sqrt 11 * R := by
      rw [innerₗ_apply_apply, inner_vec2, hsum_sq, hu0_def, hu1_def]
      simp only [vec2_zero, vec2_one]; field_simp [hR_pos.ne']; ring_nf; rw [hR_sq]; ring
    rwa [hlhs] at hbound

private lemma exists_subinterval_subset_of_Icc_subset_iUnion_isClosed
    {m : ℕ} {S : Fin m → Set ℝ} {a b : ℝ} (hab : a < b)
    (hclosed : ∀ i, IsClosed (S i)) (hcov : Set.Icc a b ⊆ ⋃ i, S i) :
    ∃ (i : Fin m) (a' b' : ℝ), a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ Set.Icc a' b' ⊆ S i := by
  induction m generalizing a b with
  | zero => have hmem : a ∈ ⋃ i : Fin 0, S i := hcov ⟨le_rfl, hab.le⟩; simp at hmem
  | succ k ih =>
    by_cases h0 : Set.Icc a b ⊆ S 0
    · exact ⟨0, a, b, le_rfl, hab, le_rfl, h0⟩
    · obtain ⟨y₀, hy₀_mem, hy₀_not⟩ := Set.not_subset.mp h0
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp (hclosed 0).isOpen_compl y₀ hy₀_not
      let a₁ : ℝ := max a (y₀ - r / 2)
      let b₁ : ℝ := min b (y₀ + r / 2)
      have ha₁ : a ≤ a₁ := le_max_left _ _
      have hb₁ : b₁ ≤ b := min_le_left _ _
      have hab₁ : a₁ < b₁ := lt_min (max_lt hab (by linarith [hy₀_mem.2]))
        (max_lt (by linarith [hy₀_mem.1]) (by linarith))
      have hcov₁ : Set.Icc a₁ b₁ ⊆ ⋃ i : Fin k, S i.succ := fun y hy ↦ by
        have hy_not0 : y ∉ S 0 := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy.1, le_max_right a (y₀ - r / 2)],
            by linarith [hy.2, min_le_right b (y₀ + r / 2)]⟩)
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov ⟨ha₁.trans hy.1, hy.2.trans hb₁⟩)
        exact Fin.cases (fun h ↦ (hy_not0 h).elim) (fun i hi ↦ Set.mem_iUnion.mpr ⟨i, hi⟩) j hj
      obtain ⟨i, a', b', ha', hab', hb', hsub'⟩ := ih hab₁ (fun i ↦ hclosed i.succ) hcov₁
      exact ⟨i.succ, a', b', ha₁.trans ha', hab', hb'.trans hb₁, hsub'⟩

private lemma quartic_coeffs_eq_zero_of_eq_zero_on_Icc {p₄ p₃ p₂ p₁ p₀ a b : ℝ}
    (hab : a < b)
    (hzero : ∀ y ∈ Set.Icc a b, p₄ * y ^ 4 + p₃ * y ^ 3 + p₂ * y ^ 2 + p₁ * y + p₀ = 0) :
    p₄ = 0 ∧ p₃ = 0 ∧ p₂ = 0 ∧ p₁ = 0 ∧ p₀ = 0 := by
  let m₀ : ℝ := (a + b) / 2
  let s : ℝ := (b - a) / 4
  have hs_ne : s ≠ 0 := (show 0 < s by dsimp only [s]; linarith).ne'
  let q₀ : ℝ := p₄ * m₀ ^ 4 + p₃ * m₀ ^ 3 + p₂ * m₀ ^ 2 + p₁ * m₀ + p₀
  let q₁ : ℝ := (4 * p₄ * m₀ ^ 3 + 3 * p₃ * m₀ ^ 2 + 2 * p₂ * m₀ + p₁) * s
  let q₂ : ℝ := (6 * p₄ * m₀ ^ 2 + 3 * p₃ * m₀ + p₂) * s ^ 2
  let q₃ : ℝ := (4 * p₄ * m₀ + p₃) * s ^ 3
  let q₄ : ℝ := p₄ * s ^ 4
  have heval : ∀ t : ℝ, -2 ≤ t → t ≤ 2 →
      q₄ * t ^ 4 + q₃ * t ^ 3 + q₂ * t ^ 2 + q₁ * t + q₀ = 0 := fun t ht1 ht2 ↦ by
    have hmem : m₀ + t * s ∈ Set.Icc a b := by
      dsimp only [m₀, s]; exact ⟨by nlinarith, by nlinarith⟩
    exact (show q₄ * t ^ 4 + q₃ * t ^ 3 + q₂ * t ^ 2 + q₁ * t + q₀ =
      p₄ * (m₀ + t * s) ^ 4 + p₃ * (m₀ + t * s) ^ 3 + p₂ * (m₀ + t * s) ^ 2 +
        p₁ * (m₀ + t * s) + p₀ by dsimp only [q₀, q₁, q₂, q₃, q₄]; ring).trans (hzero _ hmem)
  have e0 := heval 0 (by norm_num) (by norm_num); have e1 := heval 1 (by norm_num) (by norm_num)
  have en1 := heval (-1) (by norm_num) (by norm_num); have e2 := heval 2 (by norm_num) (by norm_num)
  have en2 := heval (-2) (by norm_num) (by norm_num)
  have hp4 : p₄ = 0 :=
    (mul_eq_zero.mp (show q₄ = 0 by linarith)).resolve_right (pow_ne_zero 4 hs_ne)
  have hp3 : p₃ = 0 := (mul_eq_zero.mp (by
    have h : q₃ = 0 := by linarith
    dsimp only [q₃] at h; rw [hp4] at h; ring_nf at h; exact h)).resolve_right (pow_ne_zero 3 hs_ne)
  have hp2 : p₂ = 0 := (mul_eq_zero.mp (by
    have h : q₂ = 0 := by linarith
    dsimp only [q₂] at h; rw [hp4, hp3] at h; ring_nf at h; exact h)).resolve_right
      (pow_ne_zero 2 hs_ne)
  have hp1 : p₁ = 0 := (mul_eq_zero.mp (by
    have h : q₁ = 0 := by linarith
    dsimp only [q₁] at h; rw [hp4, hp3, hp2] at h; ring_nf at h; exact h)).resolve_right hs_ne
  have hp0 : p₀ = 0 := by
    have h : q₀ = 0 := by linarith
    dsimp only [q₀] at h; rw [hp4, hp3, hp2, hp1] at h; linarith
  exact ⟨hp4, hp3, hp2, hp1, hp0⟩

/-- **Non-piecewise-rationality of the biconjugate of `cePLQFun` over any finite closed cover**:
there do not exist finitely many closed sets $P_i \subseteq \mathbb{R}^2$ covering `ceDomain` on
each of which $(f^{\star\star}(x)).\mathrm{toReal}$ satisfies `IsQuadOverLinearOn`. -/
theorem not_exists_isClosed_cover_quadOverLinear_cePLQFun :
    ¬ ∃ (m : ℕ) (P : Fin m → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ i, IsClosed (P i)) ∧ ceDomain ⊆ (⋃ i, P i) ∧
      ∀ i, IsQuadOverLinearOn (P i)
        (fun x ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) cePLQFun) x).toReal) := by
  rintro ⟨m, P, hclosed, hcov, hrat⟩
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ vec2 0 y
  have hφ_cont : Continuous φ := by
    rw [show φ = fun y : ℝ ↦ y • vec2 0 1 from funext fun y ↦ ext_vec2 (by simp [φ]) (by simp [φ])]
    exact continuous_id.smul continuous_const
  have hseg_cov : Set.Icc (-1 / 10 : ℝ) (1 / 10) ⊆ ⋃ i, φ ⁻¹' P i := fun y hy ↦ by
    have hmem : φ y ∈ ceDomain := Or.inl (by simp [φ]; constructor <;> linarith [hy.1, hy.2])
    simpa only [Set.mem_iUnion, Set.mem_preimage] using hcov hmem
  obtain ⟨i, a', b', ha', hab', hb', hsub'⟩ :=
    exists_subinterval_subset_of_Icc_subset_iUnion_isClosed (by norm_num : (-1 / 10 : ℝ) < 1 / 10)
      (fun j ↦ (hclosed j).preimage hφ_cont) hseg_cov
  obtain ⟨a, b, c, d, e, f₀, g, h, k, hi⟩ := isQuadOverLinearOn_iff.mp (hrat i)
  let C₁ : ℝ := e + 12 * h
  let C₀ : ℝ := f₀ + 12 * k
  have hs11_sq : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hpoly : ∀ y ∈ Set.Icc a' b',
      (44 * h ^ 2 - c ^ 2) * y ^ 4 + (88 * h * k - 2 * c * C₁) * y ^ 3 +
        (44 * (h ^ 2 + k ^ 2) - (C₁ ^ 2 + 2 * c * C₀)) * y ^ 2 +
        (88 * h * k - 2 * C₁ * C₀) * y + (44 * k ^ 2 - C₀ ^ 2) = 0 := fun y hy ↦ by
    obtain ⟨hden, hfeq⟩ := hi (φ y) (hsub' hy)
    simp only [φ, vec2_zero, vec2_one, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
      zero_add, add_zero] at hden hfeq
    rw [biconjugate_cePLQFun_vertical_segment ⟨ha'.trans hy.1, hy.2.trans hb'⟩,
      EReal.toReal_coe] at hfeq
    have hmul := (eq_div_iff hden).mp hfeq
    have hrad : 2 * Real.sqrt 11 * (h * y + k) * Real.sqrt (1 + y ^ 2) =
        c * y ^ 2 + C₁ * y + C₀ := by dsimp only [C₁, C₀]; linarith
    have hsq := congrArg (fun z : ℝ ↦ z ^ 2) hrad
    have h1y_sq : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hlhs : (2 * Real.sqrt 11 * (h * y + k) * Real.sqrt (1 + y ^ 2)) ^ 2 =
        44 * (h * y + k) ^ 2 * (1 + y ^ 2) := by ring_nf; rw [hs11_sq, h1y_sq]; ring
    rw [hlhs] at hsq; linear_combination hsq
  obtain ⟨hp4, hp3, hp2, hp1, hp0⟩ := quartic_coeffs_eq_zero_of_eq_zero_on_Icc hab' hpoly
  have hsos1 : C₁ ^ 2 + (c - C₀) ^ 2 = 0 := sq_eq_zero_iff.mp <| by
    calc (C₁ ^ 2 + (c - C₀) ^ 2) ^ 2
        = ((44 * h ^ 2 - c ^ 2) - (44 * (h ^ 2 + k ^ 2) - (C₁ ^ 2 + 2 * c * C₀)) +
            (44 * k ^ 2 - C₀ ^ 2)) ^ 2 +
          ((88 * h * k - 2 * C₁ * C₀) - (88 * h * k - 2 * c * C₁)) ^ 2 := by ring
      _ = 0 := by rw [hp4, hp2, hp0, hp1, hp3]; norm_num
  have hC1_nn := sq_nonneg C₁
  have hc0_nn := sq_nonneg (c - C₀)
  have hC1 : C₁ = 0 := sq_eq_zero_iff.mp (by linarith)
  have hc0 : c = C₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hsos2 : 44 * (h ^ 2 + k ^ 2) = 0 := sq_eq_zero_iff.mp <| by
    rw [hc0] at hp4; rw [hC1, hc0] at hp3
    calc (44 * (h ^ 2 + k ^ 2)) ^ 2
        = ((44 * h ^ 2 - C₀ ^ 2) - (44 * k ^ 2 - C₀ ^ 2)) ^ 2 +
          (88 * h * k - 2 * C₀ * 0) ^ 2 := by ring
      _ = 0 := by rw [hp4, hp0, hp3]; norm_num
  have hh_nn := sq_nonneg h; have hk_nn := sq_nonneg k
  have hh0 : h = 0 := sq_eq_zero_iff.mp (by linarith)
  have hk0 : k = 0 := sq_eq_zero_iff.mp (by linarith)
  exact (hi (φ a') (hsub' ⟨le_rfl, hab'.le⟩)).1 (by simp [φ, hh0, hk0])

/-- **Counterexample to unrestricted multi-piece piecewise-rationality**:
for `cePLQFun`, there does not exist any polyhedral subdivision `P` of `ceDomain` on whose cells
$(f^{\star\star}(x)).\mathrm{toReal}$ is given by `IsQuadOverLinearOn` rational pieces. -/
theorem not_exists_polyhedral_quadOverLinear_cePLQFun :
    ¬ ∃ (m : ℕ) (P : Fin m → Set (EuclideanSpace ℝ (Fin 2))),
      IsPolyhedralSubdivision P ceDomain ∧
      ∀ i, IsQuadOverLinearOn (P i)
        (fun x ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) cePLQFun) x).toReal) := by
  rintro ⟨m, P, hsub, hrat⟩
  rcases isPolyhedralSubdivision_iff.mp hsub with ⟨-, hcov, hpoly, -⟩
  exact not_exists_isClosed_cover_quadOverLinear_cePLQFun
    ⟨m, P, fun i ↦ (hpoly i).isClosed, hcov.subset, hrat⟩

/-! ### 6. Circular Non-Polyhedral Contact Locus on `ceTri1` -/

private lemma ceArcPoint_mem_contactLocus {y : ℝ} (hy : y ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)) :
    ceArcPoint y ∈ {x ∈ ceTri1 |
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) cePLQFun) x =
      cePLQFun x} := by
  obtain ⟨hu_mem, -, hminor⟩ := ceArcPoint_props hy
  refine ⟨hu_mem, le_antisymm ?_ ?_⟩
  · have h := TauCeti.fenchelConjugate_flip_fenchelConjugate_le
      (innerₗ (EuclideanSpace ℝ (Fin 2))) cePLQFun
    rw [flip_innerₗ] at h; exact h (ceArcPoint y)
  · have hge := TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin 2))) hminor (ceArcPoint y)
    rw [flip_innerₗ] at hge
    have hlhs : innerₗ (EuclideanSpace ℝ (Fin 2)) (ceArcPoint y)
        (vec2 (2 * ceArcPoint y 0) (2 * ceArcPoint y 1)) +
        -((ceArcPoint y 0) ^ 2 + (ceArcPoint y 1) ^ 2) =
        (ceArcPoint y 0) ^ 2 + (ceArcPoint y 1) ^ 2 := by
      rw [innerₗ_apply_apply, inner_vec2]; simp only [vec2_zero, vec2_one]; ring
    rw [hlhs] at hge; rwa [cePLQFun_of_mem_ceTri1 hu_mem]

private lemma ceArcPoint_midpoint_strict_gap :
    let w := (1 / 2 : ℝ) • ceArcPoint (1 / 10) + (1 / 2 : ℝ) • ceArcPoint (-1 / 10)
    ∃ r : ℝ, r < (w 0) ^ 2 + (w 1) ^ 2 ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) cePLQFun) w ≤ (r : EReal) ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) cePLQFun) w ≠ ⊥ := by
  intro w
  set R : ℝ := Real.sqrt (1 + (1 / 10 : ℝ) ^ 2)
  have hR_gt1 : 1 < R := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hR_pos : 0 < R := by linarith
  set s : ℝ := 1 / R
  have hs0 : 0 < s := div_pos zero_lt_one hR_pos
  have hs1 : s < 1 := (div_lt_one hR_pos).mpr hR_gt1
  have hw_eq : w = (1 - s) • vec2 1 0 + s • ceArcPoint 0 := by
    have hR_neg : Real.sqrt (1 + (-1 / 10 : ℝ) ^ 2) = R := by congr 1; norm_num
    have hR0 : Real.sqrt (1 + (0 : ℝ) ^ 2) = 1 := by norm_num
    exact ext_vec2 (by
        change (1 / 2 : ℝ) * (1 - Real.sqrt 11 / R) +
          (1 / 2 : ℝ) * (1 - Real.sqrt 11 / Real.sqrt (1 + (-1 / 10 : ℝ) ^ 2)) =
          (1 - s) * 1 + s * (1 - Real.sqrt 11 / Real.sqrt (1 + (0 : ℝ) ^ 2))
        rw [hR_neg, hR0]; dsimp only [s]; ring)
      (by
        change (1 / 2 : ℝ) * (Real.sqrt 11 * (1 / 10) / R) +
          (1 / 2 : ℝ) * (Real.sqrt 11 * (-1 / 10) / Real.sqrt (1 + (-1 / 10 : ℝ) ^ 2)) =
          (1 - s) * 0 + s * (Real.sqrt 11 * 0 / Real.sqrt (1 + (0 : ℝ) ^ 2))
        rw [hR_neg, hR0]; ring)
  obtain ⟨-, hcircle0, hminor0⟩ := ceArcPoint_props (y := 0) ⟨by norm_num, by norm_num⟩
  have hchord := biconjugate_cePLQFun_chord_le (y := 0) ⟨by norm_num, by norm_num⟩ hs0.le hs1.le
  rw [← hw_eq] at hchord
  have hval : (1 - s) * (-10 : ℝ) + s * ((ceArcPoint 0 0) ^ 2 + (ceArcPoint 0 1) ^ 2) =
      (w 0) ^ 2 + (w 1) ^ 2 - 11 * (1 - s) ^ 2 := by
    rw [hw_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
    linear_combination (s - s ^ 2) * hcircle0
  rw [hval] at hchord
  have hlower := TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate
    (innerₗ (EuclideanSpace ℝ (Fin 2))) hminor0 w
  rw [flip_innerₗ] at hlower
  have hgap : 0 < 11 * (1 - s) ^ 2 := by positivity
  refine ⟨(w 0) ^ 2 + (w 1) ^ 2 - 11 * (1 - s) ^ 2, by linarith, hchord, fun hb ↦ ?_⟩
  rw [hb, le_bot_iff] at hlower; exact EReal.coe_ne_bot _ hlower

/-- **Non-polyhedrality of the contact locus on `ceTri1`**: the set of points in
`ceTri1` where $f^{\star\star}(x) = f(x)$ is bounded by the circular arc $(x_0 - 1)^2 + x_1^2 = 11$
and is not a convex polyhedron. -/
theorem not_isConvexPolyhedron_ceTri1_contactLocus :
    ¬ TauCeti.IsConvexPolyhedron {x ∈ ceTri1 |
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) cePLQFun) x =
      cePLQFun x} := fun hpoly ↦ by
  have hmid := hpoly.convex (ceArcPoint_mem_contactLocus (y := 1 / 10) ⟨by norm_num, le_rfl⟩)
    (ceArcPoint_mem_contactLocus (y := -1 / 10) ⟨le_rfl, by norm_num⟩)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r, hr_lt, hle, -⟩ := ceArcPoint_midpoint_strict_gap
  rw [hmid.2, cePLQFun_of_mem_ceTri1 hmid.1, EReal.coe_le_coe_iff] at hle; linarith

/-- **Non-polyhedrality of the quadratic piece locus on `ceDomain`**: the set
$\{x \in \mathrm{ceDomain} \mid (f^{\star\star}(x)).\mathrm{toReal} = x_0^2 + x_1^2\}$ is not a
convex polyhedron. -/
theorem not_isConvexPolyhedron_ceDomain_quadContactLocus :
    ¬ TauCeti.IsConvexPolyhedron {x ∈ ceDomain |
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) cePLQFun) x).toReal =
      (x 0) ^ 2 + (x 1) ^ 2} := fun hpoly ↦ by
  have hmem : ∀ {y : ℝ}, y ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10) →
      ceArcPoint y ∈ {x ∈ ceDomain |
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) cePLQFun) x).toReal =
        (x 0) ^ 2 + (x 1) ^ 2} := fun hy ↦ by
    obtain ⟨htri1, heq⟩ := ceArcPoint_mem_contactLocus hy
    exact ⟨Or.inl htri1, by rw [heq, cePLQFun_of_mem_ceTri1 htri1, EReal.toReal_coe]⟩
  have hmid := hpoly.convex (hmem (y := 1 / 10) ⟨by norm_num, le_rfl⟩)
    (hmem (y := -1 / 10) ⟨le_rfl, by norm_num⟩)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r, hr_lt, hle, hne_bot⟩ := ceArcPoint_midpoint_strict_gap
  rw [← EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top r) hle) hne_bot,
    EReal.coe_le_coe_iff, hmid.2] at hle
  linarith

end Papers.arxiv_2609_19343
