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

import PaperLib.Analysis.PolyhedralBanach.Polytope
import PaperLib.Geometry.Convex.Zonotope
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Theorem 1: Effective Domain of the Biconjugate

Formalizes Theorem 1 (`\label{Thm-1}`, lines 542–544) of Tanmaya Karmarkar and Yves Lucet,
*"Computing the convex envelope of bivariate piecewise linear-quadratic functions in linear time"*,
`arXiv:2609.19343v1` (`biconjugate.tex`):

- **Positive Theorem 1 under Section 2 standing hypotheses (`thm1_polyhedral_biconjugate_domain`)**:
  whenever `f : ℝ² → ℝ ∪ {+∞}` satisfies `IsPLQ f`, `TauCeti.IsProper f`, and `effectiveDom f`
  admits a polyhedral subdivision (`biconjugate.tex:165–170`), `effectiveDom (f^{**})` admits a
  finite polyhedral subdivision without assuming boundedness: either `f^*` is finite somewhere and
  `effectiveDom (f^{**}) = effectiveDom f` via Hahn–Banach separation, or `f^* ≡ +∞` so
  `f^{**} ≡ -∞` and `effectiveDom (f^{**}) = Set.univ`.
- **Bounded-piece characterization and joint non-vacuity**: `thm1_joint_standing_nonvacuity`
  exhibits a proper PLQ function whose domain and biconjugate domain admit polyhedral
  subdivisions, and `isPolyhedralSubdivision_biconjugate_of_bounded_PLQ` proves that whenever all
  PLQ pieces `R i` are bounded convex polyhedra (compact polytopes),
  `effectiveDom (f^{**}) = convexHull ℝ (effectiveDom f)` is a compact convex polyhedron admitting
  a polyhedral subdivision.
- **Section 2 domain-subdivision sharpness (`biconjugate.tex:165–170, 814`)**: `thm1RefutationFun`,
  given by $f(x) = \min(x_0^2 + \delta_{\{y \mid y_1 = 0\}}(x),\; \delta_{\{(0, 1)\}}(x))$, is a
  proper, nonnegative PLQ function (`isPLQ_thm1RefutationFun`, `isProper_thm1RefutationFun`) whose
  non-convex disconnected domain fails the §2 subdivision hypothesis and whose biconjugate effective
  domain fails to be closed (`not_isClosed_effectiveDom_biconjugate_thm1RefutationFun`), proving
  `not_polyhedral_biconjugate_domain_without_convex_subdivision`.

## Main declarations

- `Papers.arxiv_2609_19343.thm1_polyhedral_biconjugate_domain`,
  `Papers.arxiv_2609_19343.thm1_joint_standing_nonvacuity`,
  `Papers.arxiv_2609_19343.isPolyhedralSubdivision_biconjugate_of_bounded_PLQ`.
- `Papers.arxiv_2609_19343.thm1RefutationFun`,
  `Papers.arxiv_2609_19343.thm1RefutationFun_def`,
  `Papers.arxiv_2609_19343.thm1RefutationFun_apply`,
  `Papers.arxiv_2609_19343.isPLQ_thm1RefutationFun`,
  `Papers.arxiv_2609_19343.isProper_thm1RefutationFun`,
  `Papers.arxiv_2609_19343.fenchelConjugate_thm1RefutationFun`,
  `Papers.arxiv_2609_19343.effectiveDom_biconjugate_thm1RefutationFun`,
  `Papers.arxiv_2609_19343.not_isClosed_effectiveDom_biconjugate_thm1RefutationFun`,
  `Papers.arxiv_2609_19343.not_polyhedral_biconjugate_domain_without_convex_subdivision`.

## Source correspondence

Anchored to Theorem 1 (`\label{Thm-1}`, lines 542–544) and Section 2 standing domain-subdivision
hypotheses (lines 165–170, 814) of `biconjugate.tex`
(`arXiv:2609.19343v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19343

open Set Filter Topology VariationalAnalysis
open scoped RealInnerProductSpace Pointwise

private noncomputable def affPlanarThm1 (a b c : ℝ) : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
  a • (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).toContinuousAffineMap +
    b • (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) c

private lemma affPlanarThm1_apply (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    affPlanarThm1 a b c x = a * x 0 + b * x 1 + c := rfl

private noncomputable def symmCLMThm1 (a b c : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ vec2 (a * x 0 + b * x 1) (b * x 0 + c * x 1)
      map_add' := fun x y ↦ ext_vec2 (by simp only [vec2_zero, PiLp.add_apply]; ring)
        (by simp only [vec2_one, PiLp.add_apply]; ring)
      map_smul' := fun r x ↦ ext_vec2
        (by simp only [vec2_zero, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
        (by simp only [vec2_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }

private lemma symmCLMThm1_apply (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    symmCLMThm1 a b c x = vec2 (a * x 0 + b * x 1) (b * x 0 + c * x 1) := rfl

private lemma isSelfAdjoint_symmCLMThm1 (a b c : ℝ) : IsSelfAdjoint (symmCLMThm1 a b c) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change inner ℝ (symmCLMThm1 a b c x) y = inner ℝ x (symmCLMThm1 a b c y)
  rw [symmCLMThm1_apply, symmCLMThm1_apply, inner_vec2, inner_vec2, vec2_zero, vec2_one,
    vec2_zero, vec2_one]
  ring

private lemma continuous_finset_inf_real {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have hid : (fun x ↦ (insert a t).inf' hs (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (t.inf' ht (fun i ↦ f i x)) := by
        ext x; exact Finset.inf'_insert ht (fun i ↦ f i x)
      rw [hid]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
    · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst hte
      simpa using hf a (Finset.mem_insert_self a ∅)

/-- Proper, nonnegative PLQ function whose conjugate domain is parabolic and whose biconjugate
effective domain fails to be closed:
$f(x) = \min(x_0^2 + \delta_{\{y \mid y_1 = 0\}}(x),\; \delta_{\{(0, 1)\}}(x))$. -/
noncomputable def thm1RefutationFun (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  min (((x 0) ^ 2 : ℝ) + charIndicator {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0} x)
    ((0 : ℝ) + charIndicator ({vec2 0 1} : Set (EuclideanSpace ℝ (Fin 2))) x)

theorem thm1RefutationFun_def : thm1RefutationFun = fun x : EuclideanSpace ℝ (Fin 2) ↦
    min (((x 0) ^ 2 : ℝ) + charIndicator {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0} x)
      ((0 : ℝ) + charIndicator ({vec2 0 1} : Set (EuclideanSpace ℝ (Fin 2))) x) := (rfl)

@[simp, grind =]
theorem thm1RefutationFun_apply (x : EuclideanSpace ℝ (Fin 2)) : thm1RefutationFun x =
    min (((x 0) ^ 2 : ℝ) + charIndicator {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0} x)
      ((0 : ℝ) + charIndicator ({vec2 0 1} : Set (EuclideanSpace ℝ (Fin 2))) x) := (rfl)

/-- `thm1RefutationFun` satisfies `IsPLQ` with two closed convex polyhedral pieces. -/
theorem isPLQ_thm1RefutationFun : IsPLQ thm1RefutationFun := by
  let P₁ : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 1 = 0}
  let P₂ : Set (EuclideanSpace ℝ (Fin 2)) := {vec2 0 1}
  have hP₁ : TauCeti.IsConvexPolyhedron P₁ := by
    convert TauCeti.isConvexPolyhedron_setOf_forall
      ![affPlanarThm1 0 1 0, affPlanarThm1 0 (-1) 0] using 1
    ext x
    simp only [P₁, Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, affPlanarThm1_apply]
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; linarith
  have hP₂ : TauCeti.IsConvexPolyhedron P₂ := by
    convert TauCeti.isConvexPolyhedron_setOf_forall
      ![affPlanarThm1 1 0 0, affPlanarThm1 (-1) 0 0,
        affPlanarThm1 0 1 (-1), affPlanarThm1 0 (-1) 1] using 1
    ext x
    simp only [P₂, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ,
      Fin.forall_fin_zero, and_true, Matrix.cons_val_zero, Matrix.cons_val_succ,
      affPlanarThm1_apply]
    constructor
    · rintro rfl; simp
    · intro ⟨h1, h2, h3, h4⟩; exact ext_vec2 (by simp; linarith) (by simp; linarith)
  rw [isPLQ_iff]
  refine ⟨2, ![P₁, P₂], ![symmCLMThm1 2 0 0, symmCLMThm1 0 0 0], ![0, 0], ![0, 0],
    fun i ↦ ?_, fun i ↦ ?_, fun i x hx ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases i <;> assumption
  · fin_cases i <;> exact isSelfAdjoint_symmCLMThm1 _ _ _
  · fin_cases i
    · have hx1 : x ∈ {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0} := hx
      have hx2 : x ∉ ({vec2 0 1} : Set (EuclideanSpace ℝ (Fin 2))) := fun hmem ↦ by
        rw [Set.mem_singleton_iff] at hmem
        have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hmem
        simp only [vec2_one] at h1
        have hx1' : x 1 = 0 := hx1
        linarith
      rw [thm1RefutationFun_apply, charIndicator_of_mem hx1, charIndicator_of_notMem hx2,
        add_zero, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), min_top_right,
        quadAffineFun_apply]
      change (((x 0) ^ 2 : ℝ) : EReal) = ((1 / 2 * inner ℝ x (symmCLMThm1 2 0 0 x) +
        inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) x + 0 : ℝ) : EReal)
      simp only [symmCLMThm1_apply, inner_vec2, vec2_zero, vec2_one, inner_zero_left,
        EReal.coe_eq_coe_iff]
      ring
    · have hx2 : x ∈ ({vec2 0 1} : Set (EuclideanSpace ℝ (Fin 2))) := hx
      have hx2' : x = vec2 0 1 := Set.mem_singleton_iff.mp hx2
      have hx1 : x ∉ {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0} := fun hmem ↦ by
        simp only [Set.mem_ofPred_eq, hx2', vec2_one] at hmem
        norm_num at hmem
      rw [thm1RefutationFun_apply, charIndicator_of_notMem hx1, charIndicator_of_mem hx2,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), add_zero, min_top_left,
        quadAffineFun_apply]
      change ((0 : ℝ) : EReal) = ((1 / 2 * inner ℝ x (symmCLMThm1 0 0 0 x) +
        inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) x + 0 : ℝ) : EReal)
      simp only [symmCLMThm1_apply, inner_vec2, vec2_zero, vec2_one, inner_zero_left,
        EReal.coe_eq_coe_iff]
      ring
  · have hx1 : x ∉ {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0} := hx 0
    have hx2 : x ∉ ({vec2 0 1} : Set (EuclideanSpace ℝ (Fin 2))) := hx 1
    rw [thm1RefutationFun_apply, charIndicator_of_notMem hx1, charIndicator_of_notMem hx2,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), min_self]

/-- `thm1RefutationFun` is proper (`TauCeti.IsProper`). -/
theorem isProper_thm1RefutationFun : TauCeti.IsProper thm1RefutationFun := by
  rw [isProper_iff_nonempty_effectiveDom]
  refine ⟨isPLQ_thm1RefutationFun.ne_bot, ⟨vec2 0 0, ?_⟩⟩
  rw [mem_effectiveDom_iff, thm1RefutationFun_apply,
    charIndicator_of_mem (by simp : (vec2 0 0) ∈ {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0})]
  simp

/-- Closed-form conjugate of `thm1RefutationFun`:
$(\mathrm{thm1RefutationFun})^\star(s) = \max(s_0^2 / 4,\; s_1)$. -/
theorem fenchelConjugate_thm1RefutationFun (s : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) thm1RefutationFun s =
      ((max ((s 0) ^ 2 / 4) (s 1) : ℝ) : EReal) := by
  let f1 : EuclideanSpace ℝ (Fin 2) → EReal :=
    fun x ↦ (((x 0) ^ 2 : ℝ) : EReal) + charIndicator {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0} x
  let f2 : EuclideanSpace ℝ (Fin 2) → EReal :=
    fun x ↦ ((0 : ℝ) : EReal) + charIndicator ({vec2 0 1} : Set (EuclideanSpace ℝ (Fin 2))) x
  have hmin : thm1RefutationFun = fun x ↦ ⨅ i : Fin 2, ![f1, f2] i x := by
    ext x
    refine le_antisymm ?_ (le_min (iInf_le _ 0) (iInf_le _ 1))
    refine le_iInf fun i ↦ ?_
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  rw [hmin, fenchelConjugate_iInf]
  have hc1 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f1 s =
      (((s 0) ^ 2 / 4 : ℝ) : EReal) := by
    rw [TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun x ↦ ?_) ?_
    · by_cases hx : x 1 = 0
      · have hx_mem : x ∈ {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0} := hx
        have hf1 : f1 x = (((x 0) ^ 2 : ℝ) : EReal) := by
          dsimp only [f1]; rw [charIndicator_of_mem hx_mem, add_zero]
        rw [hf1, innerₗ_apply_apply, inner_vec2, ← EReal.coe_sub, EReal.coe_le_coe_iff, hx]
        nlinarith [sq_nonneg (x 0 - s 0 / 2)]
      · have hf1 : f1 x = ⊤ := by
          dsimp only [f1]
          rw [charIndicator_of_notMem (by simpa using hx),
            EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        rw [hf1, EReal.sub_top]; exact bot_le
    · refine le_trans ?_ (le_iSup (fun x ↦
        ((innerₗ (EuclideanSpace ℝ (Fin 2)) x s : ℝ) : EReal) - f1 x) (vec2 (s 0 / 2) 0))
      have h0_mem : vec2 (s 0 / 2) 0 ∈ {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0} := by simp
      have hf1 : f1 (vec2 (s 0 / 2) 0) = (((s 0 / 2) ^ 2 : ℝ) : EReal) := by
        dsimp only [f1]; rw [charIndicator_of_mem h0_mem, add_zero]; simp
      rw [hf1, innerₗ_apply_apply, inner_vec2, vec2_zero, vec2_one, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      linarith
  have hc2 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f2 s =
      ((s 1 : ℝ) : EReal) := by
    rw [TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun x ↦ ?_) ?_
    · by_cases hx : x = vec2 0 1
      · subst hx; simp [f2, charIndicator_of_mem, innerₗ_apply_apply, inner_vec2]
      · have hf2 : f2 x = ⊤ := by
          dsimp only [f2]
          rw [charIndicator_of_notMem (by simpa using hx),
            EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        rw [hf2, EReal.sub_top]; exact bot_le
    · refine le_trans ?_ (le_iSup (fun x ↦
        ((innerₗ (EuclideanSpace ℝ (Fin 2)) x s : ℝ) : EReal) - f2 x) (vec2 0 1))
      simp [f2, charIndicator_of_mem, innerₗ_apply_apply, inner_vec2]
  refine le_antisymm (iSup_le fun i ↦ ?_) ?_
  · fin_cases i
    · change TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f1 s ≤ _
      rw [hc1, EReal.coe_le_coe_iff]; exact le_max_left _ _
    · change TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f2 s ≤ _
      rw [hc2, EReal.coe_le_coe_iff]; exact le_max_right _ _
  · rcases le_total ((s 0) ^ 2 / 4) (s 1) with hle | hge
    · rw [max_eq_right hle, ← hc2]
      exact le_iSup (fun i ↦ TauCeti.fenchelConjugate _ (![f1, f2] i) s) 1
    · rw [max_eq_left hge, ← hc1]
      exact le_iSup (fun i ↦ TauCeti.fenchelConjugate _ (![f1, f2] i) s) 0

/-- Exact effective domain of `(thm1RefutationFun)**`:
$\mathrm{dom}(f^{\star\star}) = \{x \mid (0 \le x_1 \land x_1 < 1) \lor (x_0 = 0 \land x_1 = 1)\}$,
which fails to contain $(x_0, 1)$ for $x_0 \ne 0$ and hence is not closed. -/
theorem effectiveDom_biconjugate_thm1RefutationFun :
    effectiveDom
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) thm1RefutationFun)) =
      {x : EuclideanSpace ℝ (Fin 2) | (0 ≤ x 1 ∧ x 1 < 1) ∨ (x 0 = 0 ∧ x 1 = 1)} := by
  ext x
  rw [mem_effectiveDom_iff, Set.mem_ofPred_eq, TauCeti.fenchelConjugate_apply]
  have hfun : (fun s : EuclideanSpace ℝ (Fin 2) ↦
      ((innerₗ (EuclideanSpace ℝ (Fin 2)) s x : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) thm1RefutationFun s) =
      fun s ↦ ((s 0 * x 0 + s 1 * x 1 - max ((s 0) ^ 2 / 4) (s 1) : ℝ) : EReal) := by
    ext s; rw [fenchelConjugate_thm1RefutationFun, innerₗ_apply_apply, inner_vec2, ← EReal.coe_sub]
  rw [hfun]
  constructor
  · intro hlt
    by_contra hnot
    rw [not_or] at hnot
    have htop : (⨆ s : EuclideanSpace ℝ (Fin 2),
        ((s 0 * x 0 + s 1 * x 1 - max ((s 0) ^ 2 / 4) (s 1) : ℝ) : EReal)) = ⊤ := by
      rw [EReal.eq_top_iff_forall_lt]
      intro M
      rcases lt_trichotomy (x 1) 0 with hx1_neg | hx1_zero | hx1_pos
      · let n : ℝ := (max M 0 + 1) / (-x 1)
        have hn_pos : 0 < n := div_pos (by positivity) (neg_pos.mpr hx1_neg)
        let s₀ : EuclideanSpace ℝ (Fin 2) := vec2 0 (-n)
        refine lt_of_lt_of_le ?_ (le_iSup (fun s : EuclideanSpace ℝ (Fin 2) ↦
          ((s 0 * x 0 + s 1 * x 1 - max ((s 0) ^ 2 / 4) (s 1) : ℝ) : EReal)) s₀)
        rw [EReal.coe_lt_coe_iff]
        simp only [s₀, vec2_zero, vec2_one, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div,
          zero_add]
        rw [max_eq_left (by linarith : -n ≤ 0)]
        have hmul : (-n) * x 1 = max M 0 + 1 := by
          dsimp only [n]; field_simp [hx1_neg.ne]
        linarith [le_max_left M 0]
      · exfalso; exact hnot.1 ⟨hx1_zero.ge, by linarith⟩
      · rcases lt_trichotomy (x 1) 1 with hx1_lt1 | hx1_eq1 | hx1_gt1
        · exact absurd ⟨hx1_pos.le, hx1_lt1⟩ hnot.1
        · have hx0_ne : x 0 ≠ 0 := fun h0 ↦ hnot.2 ⟨h0, hx1_eq1⟩
          let n : ℝ := (max M 0 + 1) / x 0
          let s₀ : EuclideanSpace ℝ (Fin 2) := vec2 n (n ^ 2 / 4)
          refine lt_of_lt_of_le ?_ (le_iSup (fun s : EuclideanSpace ℝ (Fin 2) ↦
            ((s 0 * x 0 + s 1 * x 1 - max ((s 0) ^ 2 / 4) (s 1) : ℝ) : EReal)) s₀)
          rw [EReal.coe_lt_coe_iff]
          simp only [s₀, vec2_zero, vec2_one, max_self, hx1_eq1, mul_one]
          have hmul : n * x 0 = max M 0 + 1 := div_mul_cancel₀ _ hx0_ne
          linarith [le_max_left M 0]
        · let n : ℝ := (max M 0 + 1) / (x 1 - 1)
          have hn_pos : 0 < n := div_pos (by positivity) (by linarith)
          let s₀ : EuclideanSpace ℝ (Fin 2) := vec2 0 n
          refine lt_of_lt_of_le ?_ (le_iSup (fun s : EuclideanSpace ℝ (Fin 2) ↦
            ((s 0 * x 0 + s 1 * x 1 - max ((s 0) ^ 2 / 4) (s 1) : ℝ) : EReal)) s₀)
          rw [EReal.coe_lt_coe_iff]
          simp only [s₀, vec2_zero, vec2_one, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div,
            zero_add]
          rw [max_eq_right hn_pos.le]
          have hmul : n * x 1 - n = max M 0 + 1 := by
            have hid : n * x 1 - n = n * (x 1 - 1) := by ring
            rw [hid]; exact div_mul_cancel₀ _ (by linarith)
          linarith [le_max_left M 0]
    exact hlt.ne htop
  · rintro (⟨hx1_nn, hx1_lt1⟩ | ⟨hx0_eq, hx1_eq⟩)
    · have hbd : (⨆ s : EuclideanSpace ℝ (Fin 2),
          ((s 0 * x 0 + s 1 * x 1 - max ((s 0) ^ 2 / 4) (s 1) : ℝ) : EReal)) ≤
          (((x 0) ^ 2 / (1 - x 1) : ℝ) : EReal) := by
        refine iSup_le fun s ↦ EReal.coe_le_coe_iff.mpr ?_
        have h1 : s 1 * x 1 ≤ max ((s 0) ^ 2 / 4) (s 1) * x 1 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hx1_nn
        have h2 : (1 - x 1) * ((s 0) ^ 2 / 4) ≤ (1 - x 1) * max ((s 0) ^ 2 / 4) (s 1) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
        have hquad : s 0 * x 0 - (1 - x 1) * ((s 0) ^ 2 / 4) ≤ (x 0) ^ 2 / (1 - x 1) := by
          have hden : 0 < 1 - x 1 := by linarith
          rw [le_div_iff₀ hden]
          nlinarith [sq_nonneg ((1 - x 1) * s 0 / 2 - x 0)]
        linarith
      exact lt_of_le_of_lt hbd (EReal.coe_lt_top _)
    · have hbd : (⨆ s : EuclideanSpace ℝ (Fin 2),
          ((s 0 * x 0 + s 1 * x 1 - max ((s 0) ^ 2 / 4) (s 1) : ℝ) : EReal)) ≤
          ((0 : ℝ) : EReal) := by
        refine iSup_le fun s ↦ EReal.coe_le_coe_iff.mpr ?_
        rw [hx0_eq, hx1_eq, mul_zero, mul_one, zero_add]
        linarith [le_max_right ((s 0) ^ 2 / 4) (s 1)]
      exact lt_of_le_of_lt hbd (EReal.coe_lt_top _)

/-- The effective domain of `(thm1RefutationFun)**` is not closed in $\mathbb{R}^2$. -/
theorem not_isClosed_effectiveDom_biconjugate_thm1RefutationFun :
    ¬ IsClosed (effectiveDom
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) thm1RefutationFun))) := by
  intro hcl
  rw [effectiveDom_biconjugate_thm1RefutationFun] at hcl
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ vec2 1 (1 - 1 / ((k : ℝ) + 2))
  have hmem : ∀ k : ℕ, seq k ∈
      {x : EuclideanSpace ℝ (Fin 2) | (0 ≤ x 1 ∧ x 1 < 1) ∨ (x 0 = 0 ∧ x 1 = 1)} := fun k ↦ by
    left; simp only [seq, vec2_one]
    have hden : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hle1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := (div_le_one hden).mpr hk1
    exact ⟨by linarith, by linarith [div_pos one_pos hden]⟩
  have hlim : Filter.Tendsto seq Filter.atTop (𝓝 (vec2 1 1)) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 1)
      convert h0 using 1
      ext k; simp [Function.comp_apply, one_div]; ring
    have hcoord : Filter.Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) Filter.atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv
    have hvec : Filter.Tendsto (fun k : ℕ ↦ vec2 1 0 + (1 - 1 / ((k : ℝ) + 2)) • vec2 0 1)
        Filter.atTop (𝓝 (vec2 1 0 + (1 : ℝ) • vec2 0 1)) :=
      tendsto_const_nhds.add (hcoord.smul tendsto_const_nhds)
    convert hvec using 1
    · ext k i; fin_cases i <;> simp [seq]
    · congr 1; ext i; fin_cases i <;> simp
  have h11 := hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem)
  simp only [Set.mem_ofPred_eq, vec2_zero, vec2_one] at h11
  rcases h11 with ⟨-, hlt⟩ | ⟨h0, -⟩
  · norm_num at hlt
  · norm_num at h0

/-- **Section 2 domain-subdivision sharpness (`biconjugate.tex:165–170, 814`)**: omitting §2's
standing hypothesis that `effectiveDom f` is a convex polyhedral subdivision allows
`thm1RefutationFun` (a proper, nonnegative PLQ function on `{y | y 1 = 0} ∪ {(0, 1)}`) to have a
non-closed biconjugate effective domain admitting no finite polyhedral subdivision. -/
theorem not_polyhedral_biconjugate_domain_without_convex_subdivision :
    ¬ (∀ f : EuclideanSpace ℝ (Fin 2) → EReal, IsPLQ f → TauCeti.IsProper f →
      ∃ (m : ℕ) (P : Fin m → Set (EuclideanSpace ℝ (Fin 2))),
        IsPolyhedralSubdivision P (effectiveDom
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f)))) := by
  intro h
  obtain ⟨m, P, hsub⟩ := h thm1RefutationFun isPLQ_thm1RefutationFun isProper_thm1RefutationFun
  rcases isPolyhedralSubdivision_iff.mp hsub with ⟨-, hcov, hpoly, -⟩
  have hcl : IsClosed (effectiveDom
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) thm1RefutationFun))) := by
    rw [hcov]; exact isClosed_iUnion_of_finite fun i ↦ (hpoly i).isClosed
  exact not_isClosed_effectiveDom_biconjugate_thm1RefutationFun hcl

/-- Joint standing-hypothesis non-vacuity witness for `\label{Thm-1}` (`IsPLQ`, `TauCeti.IsProper`,
and `IsPolyhedralSubdivision` of `effectiveDom f` satisfied simultaneously on `(x₀² + x₁²)` over
`ℝ²`). -/
theorem thm1_joint_standing_nonvacuity :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EReal,
      IsPLQ f ∧ TauCeti.IsProper f ∧
      (∃ (m₀ : ℕ) (P₀ : Fin m₀ → Set (EuclideanSpace ℝ (Fin 2))),
        IsPolyhedralSubdivision P₀ (effectiveDom f)) ∧
      ∃ (m : ℕ) (P : Fin m → Set (EuclideanSpace ℝ (Fin 2))),
        IsPolyhedralSubdivision P (effectiveDom
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f))) := by
  let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ (((x 0) ^ 2 + (x 1) ^ 2 : ℝ) : EReal)
  have hf_plq : IsPLQ f := by
    rw [isPLQ_iff]
    refine ⟨1, fun _ ↦ Set.univ, fun _ ↦ symmCLMThm1 2 0 2, fun _ ↦ 0, fun _ ↦ 0,
      fun _ ↦ TauCeti.isConvexPolyhedron_univ, fun _ ↦ isSelfAdjoint_symmCLMThm1 2 0 2,
      fun _ x _ ↦ ?_, fun x hx ↦ absurd (Set.mem_univ x) (hx 0)⟩
    rw [quadAffineFun_apply, symmCLMThm1_apply, inner_vec2, vec2_zero, vec2_one, inner_zero_left]
    dsimp only [f]
    rw [add_zero, EReal.coe_eq_coe_iff]
    ring
  have hf_prop : TauCeti.IsProper f :=
    isProper_iff_nonempty_effectiveDom.mpr
      ⟨hf_plq.ne_bot, ⟨0, by dsimp only [f]; rw [mem_effectiveDom_iff]; exact EReal.coe_lt_top _⟩⟩
  have hdom_f : effectiveDom f = Set.univ := by
    ext x
    simp only [mem_effectiveDom_iff, Set.mem_univ, iff_true, f]
    exact EReal.coe_lt_top _
  have hdom : effectiveDom (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f)) = Set.univ := by
    ext x
    simp only [mem_effectiveDom_iff, Set.mem_univ, iff_true]
    have hle := flip_innerₗ (F := EuclideanSpace ℝ (Fin 2)) ▸
      TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin 2))) f x
    exact lt_of_le_of_lt hle (EReal.coe_lt_top _)
  refine ⟨f, hf_plq, hf_prop, ⟨1, fun _ ↦ Set.univ, ?_⟩, 1, fun _ ↦ Set.univ, ?_⟩
  · rw [hdom_f, isPolyhedralSubdivision_iff]
    exact ⟨convex_univ, by ext; simp, fun _ ↦ TauCeti.isConvexPolyhedron_univ, fun j k hjk ↦
      absurd (Fin.eq_zero j ▸ Fin.eq_zero k ▸ rfl) hjk⟩
  · rw [hdom, isPolyhedralSubdivision_iff]
    exact ⟨convex_univ, by ext; simp, fun _ ↦ TauCeti.isConvexPolyhedron_univ, fun j k hjk ↦
      absurd (Fin.eq_zero j ▸ Fin.eq_zero k ▸ rfl) hjk⟩

/-- **Theorem 1 (`\label{Thm-1}`, lines 542–544)**: under the standing Section 2 assumptions
(`biconjugate.tex:165–170`) that `f : ℝ² → ℝ ∪ {+∞}` is proper, PLQ, and `effectiveDom f` admits a
polyhedral subdivision (in particular is closed and convex, without assuming boundedness),
`effectiveDom (f^{**})` admits a finite polyhedral subdivision: either `f^*` is finite somewhere
and `effectiveDom (f^{**}) = effectiveDom f` (inheriting the subdivision of `effectiveDom f`), or
`f^* ≡ +∞` so `f^{**} ≡ -∞` and `effectiveDom (f^{**}) = Set.univ`. -/
theorem thm1_polyhedral_biconjugate_domain
    {f : EuclideanSpace ℝ (Fin 2) → EReal}
    (hf : IsPLQ f) (hprop : TauCeti.IsProper f)
    (hdom_sub : ∃ (m₀ : ℕ) (P₀ : Fin m₀ → Set (EuclideanSpace ℝ (Fin 2))),
      IsPolyhedralSubdivision P₀ (effectiveDom f)) :
    ∃ (m : ℕ) (P : Fin m → Set (EuclideanSpace ℝ (Fin 2))),
      IsPolyhedralSubdivision P (effectiveDom
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f))) := by
  let B := innerₗ (EuclideanSpace ℝ (Fin 2))
  let f_conj := TauCeti.fenchelConjugate B f
  let f_bi := TauCeti.fenchelConjugate B f_conj
  obtain ⟨m₀, P₀, hsub₀⟩ := hdom_sub
  by_cases hex : ∃ y₀ : EuclideanSpace ℝ (Fin 2), f_conj y₀ ≠ ⊤
  · obtain ⟨y₀, hy₀_ntop⟩ := hex
    obtain ⟨x₀, hx₀⟩ := nonempty_effectiveDom_of_isProper hprop
    have hy₀_nbot : f_conj y₀ ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot B (mem_effectiveDom_iff.mp hx₀).ne y₀
    set M₀ : ℝ := (f_conj y₀).toReal
    have hM₀ : TauCeti.fenchelConjugate B f y₀ = (M₀ : EReal) :=
      (EReal.coe_toReal hy₀_ntop hy₀_nbot).symm
    have hdom_eq : effectiveDom f_bi = effectiveDom f := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · by_contra hnot
        obtain ⟨ℓ, u, hlt_u, hgt_u⟩ :=
          geometric_hahn_banach_point_closed (isPolyhedralSubdivision_iff.mp hsub₀).1
            hf.isClosed_effectiveDom hnot
        have hx_top : f_bi x = ⊤ := by
          rw [EReal.eq_top_iff_forall_lt]
          intro K
          let b₀ : ℝ := inner ℝ x y₀ - M₀
          let c : ℝ := (max (K - b₀) 0 + 1) / (u - ℓ x)
          have hc_pos : 0 < c := div_pos (by positivity) (by linarith)
          let y₁ : EuclideanSpace ℝ (Fin 2) :=
            y₀ - c • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ℓ)
          have hminor : ∀ z : EuclideanSpace ℝ (Fin 2),
              ((B z y₁ + (c * u - M₀) : ℝ) : EReal) ≤ f z := fun z ↦ by
            by_cases hz : z ∈ effectiveDom f
            · have hz_u : u < ℓ z := hgt_u z hz
              have hsub_conj := TauCeti.sub_le_fenchelConjugate B f z y₀
              rw [hM₀] at hsub_conj
              have hfz_eq : f z = (((f z).toReal : ℝ) : EReal) :=
                (EReal.coe_toReal (mem_effectiveDom_iff.mp hz).ne (hf.ne_bot z)).symm
              rw [hfz_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub_conj
              have hle_z : ((B z y₀ - M₀ : ℝ) : EReal) ≤ f z := by
                rw [hfz_eq, EReal.coe_le_coe_iff]; linarith
              have hinner_z : B z y₁ = B z y₀ - c * ℓ z := by
                simp only [B, innerₗ_apply_apply, y₁, inner_sub_right, real_inner_smul_right]
                have hdual : inner ℝ z
                    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ℓ) = ℓ z := by
                  rw [real_inner_comm]
                  exact InnerProductSpace.toDual_symm_apply
                rw [hdual]
              have hlt_minor : B z y₁ + (c * u - M₀) ≤ B z y₀ - M₀ := by
                rw [hinner_z]
                nlinarith
              exact (EReal.coe_le_coe_iff.mpr hlt_minor).trans hle_z
            · rw [mem_effectiveDom_iff, not_lt, top_le_iff] at hz
              rw [hz]; exact le_top
          have hge := flip_innerₗ (F := EuclideanSpace ℝ (Fin 2)) ▸
            TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate B hminor x
          have hx_val : B x y₁ + (c * u - M₀) = b₀ + c * (u - ℓ x) := by
            simp only [B, innerₗ_apply_apply, y₁, b₀, inner_sub_right, real_inner_smul_right]
            have hdual : inner ℝ x
                ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ℓ) = ℓ x := by
              rw [real_inner_comm]
              exact InnerProductSpace.toDual_symm_apply
            rw [hdual]; ring
          have hcmul : c * (u - ℓ x) = max (K - b₀) 0 + 1 := div_mul_cancel₀ _ (by linarith)
          have hK_lt : (K : EReal) < ((B x y₁ + (c * u - M₀) : ℝ) : EReal) := by
            rw [hx_val, hcmul, EReal.coe_lt_coe_iff]
            linarith [le_max_left (K - b₀) 0]
          exact lt_of_lt_of_le hK_lt hge
        rw [mem_effectiveDom_iff, hx_top] at hx
        exact lt_irrefl _ hx
      · rw [mem_effectiveDom_iff] at hx ⊢
        have hle := flip_innerₗ (F := EuclideanSpace ℝ (Fin 2)) ▸
          TauCeti.fenchelConjugate_flip_fenchelConjugate_le B f x
        exact lt_of_le_of_lt hle hx
    exact ⟨m₀, P₀, hdom_eq ▸ hsub₀⟩
  · push Not at hex
    have htop_fun : f_conj = fun _ ↦ ⊤ := funext hex
    have hdom_univ : effectiveDom f_bi = Set.univ := by
      ext x
      simp only [mem_effectiveDom_iff, Set.mem_univ, iff_true]
      change TauCeti.fenchelConjugate B f_conj x < ⊤
      rw [htop_fun]
      change TauCeti.fenchelConjugate B (⊤ : EuclideanSpace ℝ (Fin 2) → EReal) x < ⊤
      rw [TauCeti.fenchelConjugate_top]
      exact bot_lt_top
    refine ⟨1, fun _ ↦ Set.univ, ?_⟩
    rw [hdom_univ, isPolyhedralSubdivision_iff]
    exact ⟨convex_univ, by ext; simp, fun _ ↦ TauCeti.isConvexPolyhedron_univ, fun j k hjk ↦
      absurd (Fin.eq_zero j ▸ Fin.eq_zero k ▸ rfl) hjk⟩

/-- **Bounded-piece domain characterization for PLQ functions**: for any proper PLQ function whose
pieces `R i` are bounded convex polyhedra (compact polytopes), the effective domain of the
biconjugate equals `convexHull ℝ (effectiveDom f)`, which is a compact convex polyhedron and
hence admits a polyhedral subdivision. -/
theorem isPolyhedralSubdivision_biconjugate_of_bounded_PLQ
    {m : ℕ} {R : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    {Q : Fin m → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))}
    {q : Fin m → EuclideanSpace ℝ (Fin 2)} {κ : Fin m → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EReal}
    (hR_poly : ∀ i, TauCeti.IsConvexPolyhedron (R i))
    (hR_bdd : ∀ i, Bornology.IsBounded (R i))
    (hf : ∀ x, f x = ⨅ i, ((quadAffineFun (Q i) (q i) (κ i) x : EReal) + charIndicator (R i) x))
    (hprop : TauCeti.IsProper f) :
    let dom2 := effectiveDom
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f))
    dom2 = convexHull ℝ (effectiveDom f) ∧
      TauCeti.IsConvexPolyhedron dom2 ∧
      IsPolyhedralSubdivision (fun _ : Fin 1 ↦ dom2) dom2 := by
  classical
  intro dom2
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_zero
    obtain ⟨x₀, hx₀⟩ := nonempty_effectiveDom_of_isProper hprop
    rw [mem_effectiveDom_iff, hf x₀] at hx₀
    simp at hx₀
  have hdom_f : effectiveDom f = ⋃ i : Fin m, R i := by
    ext x; rw [mem_effectiveDom_iff, hf x]
    constructor
    · intro hlt
      by_contra hnot; rw [Set.mem_iUnion, not_exists] at hnot
      have htop : (⨅ i, ((quadAffineFun (Q i) (q i) (κ i) x : EReal) + charIndicator (R i) x)) =
          ⊤ := eq_top_iff.mpr (le_iInf fun i ↦ by
        rw [charIndicator_of_notMem (hnot i), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)])
      exact hlt.ne htop
    · rintro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact lt_of_le_of_lt ((iInf_le _ i).trans_eq (by rw [charIndicator_of_mem hi, add_zero]))
        (EReal.coe_lt_top _)
  have hverts : ∀ i : Fin m,
      ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), R i = convexHull ℝ (S : Set _) := fun i ↦ by
    by_cases hne : (R i).Nonempty
    · have hcomp : Convex.IsCompactPolyhedron (R i) :=
        ⟨hne, Metric.isCompact_of_isClosed_isBounded (hR_poly i).isClosed (hR_bdd i), hR_poly i⟩
      obtain ⟨S, hS⟩ := (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hcomp).2
      exact ⟨S, hS.symm⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, by simp⟩
  choose S hS using hverts
  let U : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.biUnion S
  have hhull_eq : convexHull ℝ (effectiveDom f) = convexHull ℝ (U : Set _) := by
    rw [hdom_f]
    refine Set.Subset.antisymm (convexHull_min (Set.iUnion_subset fun i x hx ↦ ?_)
      (convex_convexHull ℝ _)) (convexHull_min (fun x hx ↦ ?_) (convex_convexHull ℝ _))
    · rw [hS i] at hx
      exact (convexHull_mono (fun y hy ↦ Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩))) hx
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
      exact subset_convexHull ℝ _ (Set.mem_iUnion.mpr
        ⟨i, by rw [hS i]; exact subset_convexHull ℝ _ hi⟩)
  have hU_ne : (U : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := nonempty_effectiveDom_of_isProper hprop
    have hx₀_hull : x₀ ∈ convexHull ℝ (U : Set _) := hhull_eq ▸ subset_convexHull ℝ _ hx₀
    by_contra hUe
    rw [Set.not_nonempty_iff_eq_empty.mp hUe, convexHull_empty] at hx₀_hull
    exact hx₀_hull
  have hHull_polytope : Convex.IsPolytope (convexHull ℝ (effectiveDom f)) := by
    rw [hhull_eq]; exact Convex.isPolytope_convexHull_finset U
  have hHull_comp_poly : Convex.IsCompactPolyhedron (convexHull ℝ (effectiveDom f)) :=
    Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
      ⟨hhull_eq ▸ ⟨hU_ne.some, subset_convexHull ℝ _ hU_ne.some_mem⟩, hHull_polytope⟩
  have hHull_poly : TauCeti.IsConvexPolyhedron (convexHull ℝ (effectiveDom f)) :=
    hHull_comp_poly.isConvexPolyhedron
  have hdom_f_comp : IsCompact (effectiveDom f) := by
    rw [hdom_f]
    exact isCompact_iUnion fun i ↦
      Metric.isCompact_of_isClosed_isBounded (hR_poly i).isClosed (hR_bdd i)
  have hM : ∃ M : ℝ, ∀ x ∈ effectiveDom f, ((M : ℝ) : EReal) ≤ f x := by
    let g_min : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩)
        fun i ↦ quadAffineFun (Q i) (q i) (κ i) x
    have hg_cont : Continuous g_min :=
      continuous_finset_inf_real Finset.univ _ _ fun i _ ↦ continuous_quadAffineFun _ _ _
    obtain ⟨x_m, -, hx_m⟩ :=
      hdom_f_comp.exists_isMinOn (nonempty_effectiveDom_of_isProper hprop) hg_cont.continuousOn
    refine ⟨g_min x_m, fun x hx ↦ ?_⟩
    rw [hf x]
    refine le_iInf fun i ↦ ?_
    by_cases hxR : x ∈ R i
    · rw [charIndicator_of_mem hxR, add_zero, EReal.coe_le_coe_iff]
      exact (hx_m hx).trans (Finset.inf'_le (fun j ↦ quadAffineFun (Q j) (q j) (κ j) x)
        (Finset.mem_univ i))
    · rw [charIndicator_of_notMem hxR, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  obtain ⟨M, hM_le⟩ := hM
  have hdom_eq : dom2 = convexHull ℝ (effectiveDom f) := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · by_contra hnot
      obtain ⟨ℓ, u, hlt_u, hgt_u⟩ := geometric_hahn_banach_point_closed hHull_poly.convex
        hHull_poly.isClosed hnot
      have hx_top : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f) x = ⊤ := by
        rw [EReal.eq_top_iff_forall_lt]
        intro K
        let c : ℝ := (max (K - M) 0 + 1) / (u - ℓ x)
        have hc_pos : 0 < c := div_pos (by positivity) (by linarith)
        let y₀ : EuclideanSpace ℝ (Fin 2) := (InnerProductSpace.toDual ℝ _).symm ((-c) • ℓ)
        have hminor : ∀ z : EuclideanSpace ℝ (Fin 2),
            ((innerₗ (EuclideanSpace ℝ (Fin 2)) z y₀ + (M + c * u) : ℝ) : EReal) ≤ f z := fun z ↦ by
          by_cases hz : z ∈ effectiveDom f
          · have hz_u : u < ℓ z := hgt_u z (subset_convexHull ℝ _ hz)
            have hinner : innerₗ (EuclideanSpace ℝ (Fin 2)) z y₀ = -c * ℓ z := by
              rw [innerₗ_apply_apply, real_inner_comm]
              change InnerProductSpace.toDual ℝ _ y₀ z = -c * ℓ z
              simp [y₀]
            refine le_trans ?_ (hM_le z hz)
            rw [EReal.coe_le_coe_iff, hinner]
            nlinarith
          · rw [mem_effectiveDom_iff, not_lt, top_le_iff] at hz
            rw [hz]; exact le_top
        have hge := flip_innerₗ (F := EuclideanSpace ℝ (Fin 2)) ▸
          TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate
            (innerₗ (EuclideanSpace ℝ (Fin 2))) hminor x
        have hx_val : innerₗ (EuclideanSpace ℝ (Fin 2)) x y₀ + (M + c * u) =
            M + c * (u - ℓ x) := by
          rw [innerₗ_apply_apply, real_inner_comm]
          change InnerProductSpace.toDual ℝ _ y₀ x + (M + c * u) = M + c * (u - ℓ x)
          simp [y₀]; ring
        have hcmul : c * (u - ℓ x) = max (K - M) 0 + 1 := div_mul_cancel₀ _ (by linarith)
        have hK_lt : (K : EReal) <
            ((innerₗ (EuclideanSpace ℝ (Fin 2)) x y₀ + (M + c * u) : ℝ) : EReal) := by
          rw [hx_val, hcmul, EReal.coe_lt_coe_iff]
          linarith [le_max_left (K - M) 0]
        exact lt_of_lt_of_le hK_lt hge
      rw [mem_effectiveDom_iff, hx_top] at hx
      exact lt_irrefl _ hx
    · rw [mem_effectiveDom_iff]
      rw [hhull_eq, Finset.convexHull_eq] at hx
      rcases hx with ⟨w, hw_nn, hw_sum, rfl⟩
      have hconv_epi := TauCeti.convex_epigraph_fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f)
      have hpt : ∀ y ∈ U, ∃ r : ℝ,
          TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f) y ≤ (r : EReal) := by
        intro y hy
        obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hy
        have hy_R : y ∈ R i := by rw [hS i]; exact subset_convexHull ℝ _ hi
        have hy_dom : y ∈ effectiveDom f := by rw [hdom_f]; exact Set.mem_iUnion.mpr ⟨i, hy_R⟩
        have hy_lt : f y < ⊤ := mem_effectiveDom_iff.mp hy_dom
        let r : ℝ := (f y).toReal
        have hfy : f y = (r : EReal) :=
          (EReal.coe_toReal hy_lt.ne ((isProper_iff_nonempty_effectiveDom.mp hprop).1 y)).symm
        have hle := flip_innerₗ (F := EuclideanSpace ℝ (Fin 2)) ▸
          TauCeti.fenchelConjugate_flip_fenchelConjugate_le
            (innerₗ (EuclideanSpace ℝ (Fin 2))) f y
        exact ⟨r, hle.trans_eq hfy⟩
      choose r hr using hpt
      have hsum_epi : U.centerMass w (fun y ↦ (y, if hy : y ∈ U then r y hy else 0)) ∈
          {p : EuclideanSpace ℝ (Fin 2) × ℝ |
            TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
              (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f) p.1 ≤
              (p.2 : EReal)} := by
        refine hconv_epi.centerMass_mem (fun y hy ↦ hw_nn y hy) (by linarith) (fun y hy ↦ ?_)
        simp only [Set.mem_ofPred_eq]
        split_ifs
        exact hr y hy
      have hfst : (U.centerMass w (fun y ↦ (y, if hy : y ∈ U then r y hy else 0))).1 =
          U.centerMass w id := by
        simp only [Finset.centerMass, hw_sum, inv_one, one_smul, Prod.fst_sum, Prod.smul_fst,
          id_eq]
      rw [Set.mem_ofPred_eq, hfst] at hsum_epi
      exact lt_of_le_of_lt hsum_epi (EReal.coe_lt_top _)
  refine ⟨hdom_eq, hdom_eq ▸ hHull_poly, ?_⟩
  rw [isPolyhedralSubdivision_iff]
  refine ⟨(hdom_eq ▸ hHull_poly).convex, by ext; simp, fun _ ↦ hdom_eq ▸ hHull_poly,
    fun j k hjk ↦ absurd (Fin.eq_zero j ▸ Fin.eq_zero k ▸ rfl) hjk⟩

end Papers.arxiv_2609_19343

end
