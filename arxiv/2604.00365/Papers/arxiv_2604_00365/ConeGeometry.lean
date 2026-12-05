module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Huy Chieu, Nguyen Thi Quynh Trang, and Nguyen Thi Hai Yen, "Revisiting the Constant-Rank
Constraint Qualification for Second-Order Cone Programs", arXiv:2604.00365 (v1),
https://arxiv.org/abs/2604.00365. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Second-Order Cone Geometry, Tangents, Normals, Faces, and Reduction (`arXiv:2604.00365`, §2)

Geometric, variational, facial, and $C^2$ natural-reduction preliminaries for Lorentz second-order
cones $\mathcal{Q}(E) = \{(v_0, v_r) \in \mathbb{R} \times E \mid \lVert v_r \rVert \le v_0\}$,
supporting Chieu, Trang, and Yen, *"Revisiting the Constant-Rank Constraint Qualification for
Second-Order Cone Programs"* (`arXiv:2604.00365`).

## Main declarations

- **Coordinate bridge, boundary, and reflected vector**:
  `Papers.«arxiv-2604.00365».socCoordEquivFin`, `Papers.«arxiv-2604.00365».socNonzeroBoundary`,
  `Papers.«arxiv-2604.00365».mem_socNonzeroBoundary_iff`,
  `Papers.«arxiv-2604.00365».socNonzeroBoundary_subset`,
  `Papers.«arxiv-2604.00365».fst_pos_of_mem_socNonzeroBoundary`,
  `Papers.«arxiv-2604.00365».snd_ne_zero_of_mem_socNonzeroBoundary`,
  `Papers.«arxiv-2604.00365».socNonzeroBoundary_eq_empty_of_subsingleton`,
  `Papers.«arxiv-2604.00365».mem_secondOrderCone_trichotomy`,
  `Papers.«arxiv-2604.00365».socReflected`,
  `Papers.«arxiv-2604.00365».inner_socReflected_self_of_mem_socNonzeroBoundary`,
  `Papers.«arxiv-2604.00365».socReflected_neg_mem_secondOrderCone`.
- **Exact tangent, limiting normal, and distance formulas**:
  `Papers.«arxiv-2604.00365».posTangentConeAt_secondOrderCone_interior`,
  `Papers.«arxiv-2604.00365».posTangentConeAt_secondOrderCone_zero`,
  `Papers.«arxiv-2604.00365».posTangentConeAt_secondOrderCone_boundary`,
  `Papers.«arxiv-2604.00365».innerLimitingNormalCone_secondOrderCone_interior`,
  `Papers.«arxiv-2604.00365».innerLimitingNormalCone_secondOrderCone_zero`,
  `Papers.«arxiv-2604.00365».innerLimitingNormalCone_secondOrderCone_boundary`,
  `Papers.«arxiv-2604.00365».infDist_secondOrderCone_eq_norm_sub_proj`,
  `Papers.«arxiv-2604.00365».infDist_secondOrderCone_of_mem`,
  `Papers.«arxiv-2604.00365».infDist_secondOrderCone_of_neg_mem`,
  `Papers.«arxiv-2604.00365».infDist_secondOrderCone_of_notMem`.
- **Faces and $C^2$ natural reduction**:
  `Papers.«arxiv-2604.00365».isFaceOf_positive_real_iff`,
  `Papers.«arxiv-2604.00365».isFaceOf_iff_nonempty_convex_isExtreme`,
  `Papers.«arxiv-2604.00365».contDiffOn_socEigenMin`,
  `Papers.«arxiv-2604.00365».hasStrictFDerivAt_norm_inner`,
  `Papers.«arxiv-2604.00365».hasStrictFDerivAt_socEigenMin`,
  `Papers.«arxiv-2604.00365».fderiv_socEigenMin_adjoint_one`,
  `Papers.«arxiv-2604.00365».fderiv_socEigenMin_adjoint_one_of_mem_socNonzeroBoundary`,
  `Papers.«arxiv-2604.00365».socNaturalReduction_isC2`.

## Source correspondence

- `2CTY_2026Mar29_Submision.tex` Section 2 (Preliminaries):
  faces, $\mathrm{bd}^+(\mathcal{Q}_m)$, `\eqref{t2ocone}` (`posTangentConeAt_secondOrderCone_*`),
  `\eqref{n2ocone}` (`innerLimitingNormalCone_secondOrderCone_*`), natural $C^2$ reduction
  (`socNaturalReduction_isC2`), and `\eqref{h312}` (`infDist_secondOrderCone_*`).
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2604_00365

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

/-! ### 1. Coordinate Bridge, Nonzero Boundary, and Reflected Vector -/

section CoordinateBridge

/-- Linear isometric equivalence between `EuclideanSpace ℝ (Fin (d + 1))` and
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`, splitting off the leading coordinate. -/
noncomputable def socCoordEquivFin (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) where
  toFun v := WithLp.toLp 2 (v 0, WithLp.toLp 2 fun i : Fin d ↦ v i.succ)
  invFun z := WithLp.toLp 2 (Fin.cons z.fst z.snd.ofLp)
  left_inv v := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  right_inv z := by
    refine prodLp_ext ?_ ?_
    · simp
    · ext i; simp
  map_add' u v := by
    refine prodLp_ext ?_ ?_
    · simp
    · ext i; simp
  map_smul' c v := by
    refine prodLp_ext ?_ ?_
    · simp
    · ext i; simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp [Real.norm_eq_abs, sq_abs]

lemma socCoordEquivFin_def (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    socCoordEquivFin d v = WithLp.toLp 2 (v 0, WithLp.toLp 2 fun i : Fin d ↦ v i.succ) := rfl

@[simp, grind =] lemma socCoordEquivFin_apply_fst (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    (socCoordEquivFin d v).fst = v 0 := rfl

@[simp, grind =] lemma socCoordEquivFin_apply_snd (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1)))
    (i : Fin d) : (socCoordEquivFin d v).snd i = v i.succ := rfl

@[simp, grind =] lemma socCoordEquivFin_symm_apply (d : ℕ)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    (socCoordEquivFin d).symm z = WithLp.toLp 2 (Fin.cons z.fst z.snd.ofLp) := rfl

end CoordinateBridge

section Reflected

/-- The reflected Lorentz boundary vector $\tilde x = (-x_0, x_r)$ for $x = (x_0, x_r)$. -/
def socReflected {E : Type*} (z : WithLp 2 (ℝ × E)) : WithLp 2 (ℝ × E) :=
  WithLp.toLp 2 (-z.fst, z.snd)

lemma socReflected_def {E : Type*} (z : WithLp 2 (ℝ × E)) :
    socReflected z = WithLp.toLp 2 (-z.fst, z.snd) := rfl

@[simp, grind =] lemma socReflected_fst {E : Type*} (z : WithLp 2 (ℝ × E)) :
    (socReflected z).fst = -z.fst := rfl

@[simp, grind =] lemma socReflected_snd {E : Type*} (z : WithLp 2 (ℝ × E)) :
    (socReflected z).snd = z.snd := rfl

@[simp] lemma socReflected_socReflected {E : Type*} (z : WithLp 2 (ℝ × E)) :
    socReflected (socReflected z) = z := prodLp_ext (neg_neg _) rfl

lemma socReflected_ne_zero_iff {E : Type*} [AddCommGroup E] {z : WithLp 2 (ℝ × E)} :
    socReflected z ≠ 0 ↔ z ≠ 0 := by
  refine ⟨fun h hz ↦ h ?_, fun h hr ↦ h ?_⟩
  · subst hz
    exact prodLp_ext (by simp) rfl
  · have hf := congrArg (fun w : WithLp 2 (ℝ × E) ↦ w.fst) hr
    have hs := congrArg (fun w : WithLp 2 (ℝ × E) ↦ w.snd) hr
    simp only [socReflected_fst, socReflected_snd, WithLp.zero_fst, WithLp.zero_snd, neg_eq_zero]
      at hf hs
    exact prodLp_ext hf hs

end Reflected

section Boundary

/-- The nonzero boundary
$\mathrm{bd}^+(\mathcal{Q}(E)) := \mathrm{bd}(\mathcal{Q}(E)) \setminus \{0\}$
of the Lorentz second-order cone `ProperCone.secondOrderCone E`. -/
def socNonzeroBoundary (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (WithLp 2 (ℝ × E)) :=
  frontier (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) \ {0}

lemma socNonzeroBoundary_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    socNonzeroBoundary E =
      frontier (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) \ {0} := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp, grind =] lemma mem_socNonzeroBoundary_iff {z : WithLp 2 (ℝ × E)} :
    z ∈ socNonzeroBoundary E ↔ z ≠ 0 ∧ ‖z.snd‖ = z.fst := by
  rw [socNonzeroBoundary_def, Set.mem_sdiff, Set.mem_singleton_iff,
    (ProperCone.secondOrderCone E).isClosed.frontier_eq, Set.mem_sdiff,
    SetLike.mem_coe, ProperCone.mem_secondOrderCone_iff,
    ProperCone.mem_interior_secondOrderCone_iff, not_lt]
  exact ⟨fun ⟨⟨hle, hge⟩, hne⟩ ↦ ⟨hne, le_antisymm hle hge⟩,
    fun ⟨hne, heq⟩ ↦ ⟨⟨heq.le, heq.ge⟩, hne⟩⟩

lemma socNonzeroBoundary_subset :
    socNonzeroBoundary E ⊆ (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) :=
  fun _ hz ↦ ProperCone.mem_secondOrderCone_iff.mpr (mem_socNonzeroBoundary_iff.mp hz).2.le

/-- Every point on `socNonzeroBoundary E` has strictly positive leading coordinate. -/
theorem fst_pos_of_mem_socNonzeroBoundary {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ socNonzeroBoundary E) : 0 < z.fst :=
  ProperCone.fst_pos_of_mem_secondOrderCone (socNonzeroBoundary_subset hz)
    (mem_socNonzeroBoundary_iff.mp hz).1

/-- Every point on `socNonzeroBoundary E` has nonzero spatial component. -/
theorem snd_ne_zero_of_mem_socNonzeroBoundary {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ socNonzeroBoundary E) : z.snd ≠ 0 := by
  intro hsnd
  have hfst := fst_pos_of_mem_socNonzeroBoundary hz
  have heq := (mem_socNonzeroBoundary_iff.mp hz).2
  rw [hsnd, norm_zero] at heq
  linarith

/-- When `E` is subsingleton ($m = 1$), `socNonzeroBoundary E` is empty. -/
theorem socNonzeroBoundary_eq_empty_of_subsingleton [Subsingleton E] :
    socNonzeroBoundary E = ∅ := by
  ext z
  simp only [mem_socNonzeroBoundary_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hne heq
  apply hne
  have hsnd : z.snd = 0 := Subsingleton.elim _ _
  exact prodLp_ext (by simpa [hsnd] using heq.symm) hsnd

/-- Exhaustive decomposition of `ProperCone.secondOrderCone E` into `{0}`, its interior, and
`socNonzeroBoundary E`. -/
theorem mem_secondOrderCone_trichotomy {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ ProperCone.secondOrderCone E) :
    z = 0 ∨ z ∈ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) ∨
      z ∈ socNonzeroBoundary E := by
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  · by_cases hint : z ∈ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))
    · exact Or.inr (Or.inl hint)
    · rw [ProperCone.mem_interior_secondOrderCone_iff, not_lt] at hint
      exact Or.inr (Or.inr (mem_socNonzeroBoundary_iff.mpr
        ⟨hz0, le_antisymm (ProperCone.mem_secondOrderCone_iff.mp hz) hint⟩))

end Boundary

section ReflectedInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every nonzero boundary vector `x ∈ socNonzeroBoundary E` is orthogonal to `socReflected x`. -/
theorem inner_socReflected_self_of_mem_socNonzeroBoundary {x : WithLp 2 (ℝ × E)}
    (hx : x ∈ socNonzeroBoundary E) : ⟪socReflected x, x⟫_ℝ = 0 := by
  have heq : ‖x.snd‖ = x.fst := (mem_socNonzeroBoundary_iff.mp hx).2
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, socReflected_fst,
    socReflected_snd, real_inner_self_eq_norm_sq, heq, RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- For any `x ∈ ProperCone.secondOrderCone E`, `-socReflected x` also belongs to the cone. -/
theorem socReflected_neg_mem_secondOrderCone {x : WithLp 2 (ℝ × E)}
    (hx : x ∈ ProperCone.secondOrderCone E) : -socReflected x ∈ ProperCone.secondOrderCone E := by
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.neg_snd, WithLp.neg_fst, socReflected_snd,
    socReflected_fst, norm_neg, neg_neg]
  exact ProperCone.mem_secondOrderCone_iff.mp hx

end ReflectedInner

/-! ### 2. Exact Tangent Cone, Normal Cone, and Distance Formulas -/

section TangentAndNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At an interior point of `ProperCone.secondOrderCone E`, the positive tangent cone is the
entire ambient space. -/
theorem posTangentConeAt_secondOrderCone_interior {x : WithLp 2 (ℝ × E)}
    (hx : x ∈ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))) :
    posTangentConeAt (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) x = Set.univ :=
  tangentConeAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)

/-- At the vertex `0`, the positive tangent cone to `ProperCone.secondOrderCone E` equals the
cone itself. -/
theorem posTangentConeAt_secondOrderCone_zero :
    posTangentConeAt (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) 0 =
      ProperCone.secondOrderCone E := by
  have h := VariationalAnalysis.posTangentConeAt_cone_eq (E := WithLp 2 (ℝ × E))
    (ProperCone.secondOrderCone E).isClosed
    (fun c hc v hv ↦ (ProperCone.secondOrderCone E).smul_mem hv hc) 0
  simpa using h

/-- At a nonzero boundary point `x ∈ socNonzeroBoundary E`, the positive tangent cone to
`ProperCone.secondOrderCone E` equals `{x' | ⟪socReflected x, x'⟫_ℝ ≤ 0}`. -/
theorem posTangentConeAt_secondOrderCone_boundary {x : WithLp 2 (ℝ × E)}
    (hx : x ∈ socNonzeroBoundary E) :
    posTangentConeAt (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) x =
      {x' | ⟪socReflected x, x'⟫_ℝ ≤ 0} := by
  have hxQ : x ∈ ProperCone.secondOrderCone E := socNonzeroBoundary_subset hx
  have hnorm_eq : ‖x.snd‖ = x.fst := (mem_socNonzeroBoundary_iff.mp hx).2
  have hx0_pos : 0 < x.fst := fst_pos_of_mem_socNonzeroBoundary hx
  have hxne : x ≠ 0 := (mem_socNonzeroBoundary_iff.mp hx).1
  have hclosed_half : IsClosed {x' : WithLp 2 (ℝ × E) | ⟪socReflected x, x'⟫_ℝ ≤ 0} :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  refine Subset.antisymm ?_ ?_
  · rw [VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex
      (ProperCone.secondOrderCone E).convex hxQ]
    refine closure_minimal ?_ hclosed_half
    rintro _ ⟨t, ht, y, hy, rfl⟩
    rw [Set.mem_ofPred_eq, inner_smul_right, inner_sub_right,
      inner_socReflected_self_of_mem_socNonzeroBoundary hx, sub_zero]
    refine mul_nonpos_of_nonneg_of_nonpos ht ?_
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, socReflected_fst,
      socReflected_snd, RCLike.inner_apply, RCLike.conj_to_real]
    have hcs : ⟪x.snd, y.snd⟫_ℝ ≤ ‖x.snd‖ * ‖y.snd‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm x.snd y.snd)
    have hy_le : ‖y.snd‖ ≤ y.fst := ProperCone.mem_secondOrderCone_iff.mp hy
    nlinarith [norm_nonneg x.snd, norm_nonneg y.snd]
  · have hstrict : ∀ w : WithLp 2 (ℝ × E), ⟪socReflected x, w⟫_ℝ < 0 →
        w ∈ posTangentConeAt (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) x := by
      intro w hw
      have hdot : 0 < x.fst * w.fst - ⟪x.snd, w.snd⟫_ℝ := by
        simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, socReflected_fst,
          socReflected_snd, RCLike.inner_apply, RCLike.conj_to_real] at hw
        linarith
      let C : ℝ := |w.fst ^ 2 - ‖w.snd‖ ^ 2| + 1
      have hC_pos : 0 < C := by positivity
      let t₀ : ℝ := min (x.fst / (|w.fst| + 1))
        ((x.fst * w.fst - ⟪x.snd, w.snd⟫_ℝ) / C)
      have ht₀_pos : 0 < t₀ :=
        lt_min (div_pos hx0_pos (by positivity)) (div_pos hdot hC_pos)
      refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
        (ξ := fun t : ℝ ↦ x + t • w) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
        have htfst : 0 < (x + t • w).fst := by
          rw [WithLp.add_fst, WithLp.smul_fst, smul_eq_mul]
          have hlt : t < x.fst / (|w.fst| + 1) := ht.2.trans_le (min_le_left _ _)
          rw [lt_div_iff₀ (by positivity)] at hlt
          nlinarith [ht.1, abs_nonneg w.fst, neg_abs_le w.fst]
        have hquad : ‖(x + t • w).snd‖ ^ 2 ≤ (x + t • w).fst ^ 2 := by
          rw [WithLp.add_snd, WithLp.smul_snd, WithLp.add_fst, WithLp.smul_fst, smul_eq_mul,
            norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.1.le]
          have h1 : x.fst ^ 2 = ‖x.snd‖ ^ 2 := by rw [hnorm_eq]
          have h2 : 0 ≤ t * (w.fst ^ 2 - ‖w.snd‖ ^ 2) +
              2 * (x.fst * w.fst - ⟪x.snd, w.snd⟫_ℝ) := by
            have ht2 : t < (x.fst * w.fst - ⟪x.snd, w.snd⟫_ℝ) / C :=
              ht.2.trans_le (min_le_right _ _)
            have htC : t * C ≤ x.fst * w.fst - ⟪x.snd, w.snd⟫_ℝ :=
              (lt_div_iff₀ hC_pos).mp ht2 |>.le
            have hle : -C ≤ w.fst ^ 2 - ‖w.snd‖ ^ 2 := by
              dsimp [C]; linarith [neg_abs_le (w.fst ^ 2 - ‖w.snd‖ ^ 2)]
            linarith [mul_le_mul_of_nonneg_left hle ht.1.le]
          have hmul := mul_nonneg ht.1.le h2
          have hexp : (x.fst + t * w.fst) ^ 2 -
              (‖x.snd‖ ^ 2 + 2 * ⟪x.snd, t • w.snd⟫_ℝ + (t * ‖w.snd‖) ^ 2) =
              t * (t * (w.fst ^ 2 - ‖w.snd‖ ^ 2) + 2 * (x.fst * w.fst - ⟪x.snd, w.snd⟫_ℝ)) := by
            rw [inner_smul_right, ← h1]; ring
          linarith [hmul, hexp]
        exact ProperCone.mem_secondOrderCone_iff.mpr
          ((sq_le_sq₀ (norm_nonneg _) htfst.le).mp hquad)
      · have hconst : (fun t : ℝ ↦ t⁻¹ • ((x + t • w) - x)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ w := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
        exact tendsto_const_nhds.congr' hconst.symm
    intro x' hx'
    rcases lt_or_eq_of_le (Set.mem_ofPred_eq.mp hx') with hlt | heq
    · exact hstrict x' hlt
    · have href_ne : socReflected x ≠ 0 := socReflected_ne_zero_iff.mpr hxne
      have href_pos : 0 < ‖socReflected x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr href_ne)
      have hseq : ∀ k : ℕ, x' - (1 / ((k : ℝ) + 1)) • socReflected x ∈
          posTangentConeAt (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) x := by
        intro k
        refine hstrict _ ?_
        rw [inner_sub_right, inner_smul_right, heq, real_inner_self_eq_norm_sq, zero_sub]
        exact neg_lt_zero.mpr (mul_pos (by positivity) href_pos)
      have hlim :
          Tendsto (fun k : ℕ ↦ x' - (1 / ((k : ℝ) + 1)) • socReflected x) atTop (𝓝 x') := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • socReflected x) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
            (socReflected x)
        simpa using tendsto_const_nhds.sub h1
      exact (VariationalAnalysis.isClosed_posTangentConeAt _ x).mem_of_tendsto hlim
        (Eventually.of_forall hseq)

/-- At an interior point of `ProperCone.secondOrderCone E`, the limiting normal cone is `{0}`. -/
theorem innerLimitingNormalCone_secondOrderCone_interior {x : WithLp 2 (ℝ × E)}
    (hx : x ∈ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))) :
    VariationalAnalysis.innerLimitingNormalCone
      (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) x = {0} := by
  ext v
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
    VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex
      (ProperCone.secondOrderCone E).convex (interior_subset hx),
    VariationalAnalysis.frechetNormalCone_eq_singleton_zero_of_mem_nhds
      (mem_interior_iff_mem_nhds.mp hx),
    Set.mem_singleton_iff, Set.mem_singleton_iff]
  simpa [map_zero] using (innerSL_inj (𝕜 := ℝ) (x := v) (y := (0 : WithLp 2 (ℝ × E))))

/-- At `0`, the limiting normal cone to `ProperCone.secondOrderCone E` equals
`-(ProperCone.secondOrderCone E : Set _)` when `[CompleteSpace E]`. -/
theorem innerLimitingNormalCone_secondOrderCone_zero [CompleteSpace E] :
    VariationalAnalysis.innerLimitingNormalCone
      (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) 0 =
      -(ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := by
  ext v
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
    VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex
      (ProperCone.secondOrderCone E).convex (ProperCone.secondOrderCone E).zero_mem,
    VariationalAnalysis.mem_frechetNormalCone_iff_of_convex
      (ProperCone.secondOrderCone E).convex (ProperCone.secondOrderCone E).zero_mem,
    Set.mem_neg, SetLike.mem_coe, ProperCone.isSelfDual_secondOrderCone.mem_iff_forall_inner_nonneg]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have h0 := h y hy
    simp only [innerSL_apply_apply, sub_zero] at h0
    rw [inner_neg_left, neg_nonneg]
    exact h0
  · simp only [innerSL_apply_apply, sub_zero]
    have hy0 := h y hy
    rwa [inner_neg_left, neg_nonneg] at hy0

/-- At a nonzero boundary point `x ∈ socNonzeroBoundary E`, the limiting normal cone to
`ProperCone.secondOrderCone E` equals the ray `{v | ∃ t ≥ 0, v = t • socReflected x}`. -/
theorem innerLimitingNormalCone_secondOrderCone_boundary {x : WithLp 2 (ℝ × E)}
    (hx : x ∈ socNonzeroBoundary E) :
    VariationalAnalysis.innerLimitingNormalCone
      (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) x =
      {v | ∃ t : ℝ, 0 ≤ t ∧ v = t • socReflected x} := by
  have hxQ : x ∈ ProperCone.secondOrderCone E := socNonzeroBoundary_subset hx
  have hx0_pos : 0 < x.fst := fst_pos_of_mem_socNonzeroBoundary hx
  have hnorm_eq : ‖x.snd‖ = x.fst := (mem_socNonzeroBoundary_iff.mp hx).2
  have href_ne : socReflected x ≠ 0 :=
    socReflected_ne_zero_iff.mpr (mem_socNonzeroBoundary_iff.mp hx).1
  ext v
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
    VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex
      (ProperCone.secondOrderCone E).convex hxQ,
    VariationalAnalysis.mem_frechetNormalCone_iff_of_convex
      (ProperCone.secondOrderCone E).convex hxQ]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have htan : ∀ w : WithLp 2 (ℝ × E), ⟪socReflected x, w⟫_ℝ = 0 → ⟪v, w⟫_ℝ = 0 := by
      intro w hw
      have hw1 : w ∈ posTangentConeAt (ProperCone.secondOrderCone E : Set _) x := by
        rw [posTangentConeAt_secondOrderCone_boundary hx]; exact hw.le
      have hw2 : -w ∈ posTangentConeAt (ProperCone.secondOrderCone E : Set _) x := by
        rw [posTangentConeAt_secondOrderCone_boundary hx, Set.mem_ofPred_eq, inner_neg_right, hw,
          neg_zero]
      have hsub : ∀ z ∈ posTangentConeAt (ProperCone.secondOrderCone E : Set _) x,
          ⟪v, z⟫_ℝ ≤ 0 := fun z hz ↦
        VariationalAnalysis.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
          ((VariationalAnalysis.mem_frechetNormalCone_iff_of_convex
            (ProperCone.secondOrderCone E).convex hxQ).mpr h) hz
      exact le_antisymm (hsub w hw1)
        (by have := hsub (-w) hw2; rw [inner_neg_right] at this; linarith)
    let t : ℝ := ⟪v, socReflected x⟫_ℝ / ‖socReflected x‖ ^ 2
    have hv_eq : v = t • socReflected x := by
      have horth : ⟪socReflected x, v - t • socReflected x⟫_ℝ = 0 := by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
        dsimp [t]
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr href_ne)), sub_self]
      have hself : ⟪v - t • socReflected x, v - t • socReflected x⟫_ℝ = 0 := by
        have h1 := htan _ horth
        rw [inner_sub_left, inner_smul_left, h1, horth, mul_zero, sub_zero]
      exact sub_eq_zero.mp (real_inner_self_nonpos.mp hself.le)
    have ht_nonneg : 0 ≤ t := by
      have hy : x + WithLp.toLp 2 (1, (0 : E)) ∈ ProperCone.secondOrderCone E := by
        simp only [ProperCone.mem_secondOrderCone_iff, WithLp.add_snd, WithLp.add_fst,
          WithLp.toLp_snd, WithLp.toLp_fst, add_zero]
        linarith [hnorm_eq]
      have hy0 := h _ hy
      simp only [innerSL_apply_apply] at hy0
      rw [hv_eq, add_sub_cancel_left, inner_smul_left] at hy0
      simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, socReflected_fst,
        socReflected_snd, inner_zero_right, add_zero, RCLike.inner_apply,
        RCLike.conj_to_real] at hy0
      have hmul : 0 ≤ t * x.fst := by linarith
      exact nonneg_of_mul_nonneg_left hmul hx0_pos
    exact ⟨t, ht_nonneg, hv_eq⟩
  · rintro ⟨t, ht, rfl⟩ y hy
    simp only [innerSL_apply_apply]
    rw [inner_smul_left, inner_sub_right, inner_socReflected_self_of_mem_socNonzeroBoundary hx,
      sub_zero]
    refine mul_nonpos_of_nonneg_of_nonpos ht ?_
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, socReflected_fst,
      socReflected_snd, RCLike.inner_apply, RCLike.conj_to_real]
    have hcs : ⟪x.snd, y.snd⟫_ℝ ≤ ‖x.snd‖ * ‖y.snd‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm x.snd y.snd)
    have hy_le : ‖y.snd‖ ≤ y.fst := ProperCone.mem_secondOrderCone_iff.mp hy
    nlinarith [norm_nonneg x.snd, norm_nonneg y.snd]

/-- The Euclidean distance to `ProperCone.secondOrderCone E` equals the norm of `y - K.proj y`. -/
theorem infDist_secondOrderCone_eq_norm_sub_proj [CompleteSpace E] (y : WithLp 2 (ℝ × E)) :
    Metric.infDist y (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) =
      ‖y - (ProperCone.secondOrderCone E).proj y‖ := by
  rw [ProperCone.norm_sub_proj_eq_iInf, Metric.infDist_eq_iInf]
  have hne : (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))).Nonempty :=
    ⟨0, (ProperCone.secondOrderCone E).zero_mem⟩
  let _ : Nonempty ↥(ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := hne.to_subtype
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun w ↦ ?_
    rw [← dist_eq_norm]
    exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ w
  · refine le_ciInf fun w ↦ ?_
    rw [dist_eq_norm]
    exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ w

/-- The Euclidean distance from any point `y ∈ ProperCone.secondOrderCone E` to the cone is `0`. -/
theorem infDist_secondOrderCone_of_mem {y : WithLp 2 (ℝ × E)}
    (hy : y ∈ ProperCone.secondOrderCone E) :
    Metric.infDist y (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) = 0 :=
  Metric.infDist_zero_of_mem hy

/-- For `-y ∈ ProperCone.secondOrderCone E`, the Euclidean distance from `y` to the cone is
`‖y‖`. -/
theorem infDist_secondOrderCone_of_neg_mem [CompleteSpace E] {y : WithLp 2 (ℝ × E)}
    (hy : -y ∈ ProperCone.secondOrderCone E) :
    Metric.infDist y (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) = ‖y‖ := by
  rw [infDist_secondOrderCone_eq_norm_sub_proj,
    ProperCone.secondOrderCone_proj_of_le_neg_norm (by
      have h := ProperCone.mem_secondOrderCone_iff.mp hy
      rw [WithLp.neg_snd, WithLp.neg_fst, norm_neg] at h; linarith),
    sub_zero]

/-- When neither `y` nor `-y` belongs to `ProperCone.secondOrderCone E`, the Euclidean distance
from `y` to the cone equals `(√2 / 2) * (‖y.snd‖ - y.fst)`. -/
theorem infDist_secondOrderCone_of_notMem [CompleteSpace E] {y : WithLp 2 (ℝ × E)}
    (hy1 : y ∉ ProperCone.secondOrderCone E) (hy2 : -y ∉ ProperCone.secondOrderCone E) :
    Metric.infDist y (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) =
      (√2 / 2) * (‖y.snd‖ - y.fst) := by
  have hlt1 : y.fst < ‖y.snd‖ :=
    lt_of_not_ge (fun h ↦ hy1 (ProperCone.mem_secondOrderCone_iff.mpr h))
  have hlt2 : -‖y.snd‖ < y.fst := by
    have hnot : ¬ ‖(-y).snd‖ ≤ (-y).fst := fun h ↦ hy2 (ProperCone.mem_secondOrderCone_iff.mpr h)
    rw [WithLp.neg_snd, WithLp.neg_fst, norm_neg, not_le] at hnot
    linarith
  have hnorm_pos : 0 < ‖y.snd‖ := by linarith
  rw [infDist_secondOrderCone_eq_norm_sub_proj,
    ProperCone.secondOrderCone_proj_of_abs_lt_norm hlt2 hlt1]
  have hdiff : y - ((y.fst + ‖y.snd‖) / 2) • WithLp.toLp 2 (1, ‖y.snd‖⁻¹ • y.snd) =
      ((y.fst - ‖y.snd‖) / 2) • WithLp.toLp 2 (1, -(‖y.snd‖⁻¹ • y.snd)) := by
    refine prodLp_ext ?_ ?_
    · simp; ring
    · simp only [WithLp.sub_snd, WithLp.smul_snd, WithLp.toLp_snd, smul_neg, smul_smul]
      rw [show -(((y.fst - ‖y.snd‖) / 2 * ‖y.snd‖⁻¹) • y.snd) =
          (-((y.fst - ‖y.snd‖) / 2 * ‖y.snd‖⁻¹)) • y.snd by rw [neg_smul]]
      calc y.snd - ((y.fst + ‖y.snd‖) / 2 * ‖y.snd‖⁻¹) • y.snd
          = (1 : ℝ) • y.snd - ((y.fst + ‖y.snd‖) / 2 * ‖y.snd‖⁻¹) • y.snd := by rw [one_smul]
        _ = (1 - (y.fst + ‖y.snd‖) / 2 * ‖y.snd‖⁻¹) • y.snd := (sub_smul _ _ _).symm
        _ = (-((y.fst - ‖y.snd‖) / 2 * ‖y.snd‖⁻¹)) • y.snd := by
              congr 1; field_simp; ring
  have hunit : ‖WithLp.toLp 2 ((1 : ℝ), -(‖y.snd‖⁻¹ • y.snd))‖ = √2 := by
    have hsq : ‖WithLp.toLp 2 ((1 : ℝ), -(‖y.snd‖⁻¹ • y.snd))‖ ^ 2 = 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
      change ‖(1 : ℝ)‖ ^ 2 + ‖-(‖y.snd‖⁻¹ • y.snd)‖ ^ 2 = 2
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), hunit]
  ring

end TangentAndNormal

/-! ### 3. Facial Structure and Natural $C^2$ Reduction Calculus -/

section FacesAndReduction

/-- The pointed cone `PointedCone.positive ℝ ℝ` ($\mathbb{R}_+$) has only the two faces `⊥` and
`PointedCone.positive ℝ ℝ`. -/
theorem isFaceOf_positive_real_iff {F : PointedCone ℝ ℝ} :
    F.IsFaceOf (PointedCone.positive ℝ ℝ) ↔ F = ⊥ ∨ F = PointedCone.positive ℝ ℝ := by
  refine ⟨fun hF ↦ ?_, ?_⟩
  · by_cases h0 : F = ⊥
    · exact Or.inl h0
    · refine Or.inr (le_antisymm hF.le fun x hx ↦ ?_)
      obtain ⟨y, hyF, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      have hy_pos : 0 < y := lt_of_le_of_ne (hF.le hyF) hy0.symm
      rw [show x = (x / y) • y by rw [smul_eq_mul, div_mul_cancel₀ _ hy_pos.ne']]
      exact F.smul_mem (div_nonneg hx hy_pos.le) hyF
  · rintro (rfl | rfl)
    · refine ⟨bot_le, fun {x y a} hx hy ha hxy ↦ ?_⟩
      change 0 ≤ x at hx
      change 0 ≤ y at hy
      change a * x + y = 0 at hxy
      change x = 0
      nlinarith
    · exact PointedCone.IsFaceOf.refl _

/-- Equivalence between Mathlib's `PointedCone.IsFaceOf` and the textbook definition of a face of a
pointed cone (`F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ (C : Set M) F`). -/
theorem isFaceOf_iff_nonempty_convex_isExtreme {M : Type*} [AddCommGroup M] [Module ℝ M]
    {C : PointedCone ℝ M} {F : Set M} :
    (∃ F' : PointedCone ℝ M, (F' : Set M) = F ∧ F'.IsFaceOf C) ↔
      F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ (C : Set M) F := by
  refine ⟨?_, ?_⟩
  · rintro ⟨F', rfl, hF'⟩
    exact ⟨⟨0, F'.zero_mem⟩, F'.convex, hF'.isExtreme⟩
  · rintro ⟨⟨x₀, hx₀⟩, hFconv, hFext⟩
    have hx₀C : x₀ ∈ C := hFext.1 hx₀
    have h0F : (0 : M) ∈ F := by
      have hmid : (1 / 2 : ℝ) • (0 : M) + (1 / 2 : ℝ) • ((2 : ℝ) • x₀) = x₀ := by module
      have hseg : x₀ ∈ openSegment ℝ (0 : M) ((2 : ℝ) • x₀) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
      exact hFext.2 C.zero_mem (C.smul_mem (by norm_num) hx₀C) hx₀ hseg
    have hsmul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ F, c • x ∈ F := by
      intro c hc x hx
      rcases eq_or_lt_of_le hc with rfl | hcpos
      · simpa using h0F
      · rcases le_or_gt c 1 with hle | hlt
        · have hcomb := hFconv h0F hx (sub_nonneg.mpr hle) hcpos.le (by ring)
          simpa using hcomb
        · have hc_inv : 0 < c⁻¹ := inv_pos.mpr hcpos
          have h1c : 0 < 1 - c⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlt)
          have hseg : x ∈ openSegment ℝ (0 : M) (c • x) :=
            ⟨1 - c⁻¹, c⁻¹, h1c, hc_inv, by ring, by
              rw [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]⟩
          exact hFext.right_mem_of_mem_openSegment C.zero_mem (C.smul_mem hc (hFext.1 hx)) hx hseg
    have hadd : ∀ x ∈ F, ∀ y ∈ F, x + y ∈ F := fun x hx y hy ↦ by
      have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ F :=
        hFconv hx hy (by norm_num) (by norm_num) (by norm_num)
      simpa [smul_add, smul_smul] using hsmul 2 (by norm_num) _ hmid
    let F' : PointedCone ℝ M :=
      { carrier := F
        zero_mem' := h0F
        add_mem' := fun hx hy ↦ hadd _ hx _ hy
        smul_mem' := fun c _ hx ↦ hsmul c.1 c.2 _ hx }
    refine ⟨F', rfl, ⟨hFext.1, fun {x y a} hx hy ha haxy ↦ ?_⟩⟩
    let b : ℝ := 1 / (a + 1)
    have hbpos : 0 < b := by positivity
    have h1b : 1 - b = b * a := by dsimp [b]; field_simp; ring
    have heq_combo : (1 - b) • x + b • y = b • (a • x + y) := by
      rw [h1b]
      module
    have hcomb : (1 - b) • x + b • y ∈ F := heq_combo ▸ hsmul b hbpos.le _ haxy
    have hseg : (1 - b) • x + b • y ∈ openSegment ℝ x y :=
      ⟨1 - b, b, sub_pos.mpr (by dsimp [b]; rw [div_lt_one (by linarith)]; linarith), hbpos,
        by ring, rfl⟩
    exact hFext.left_mem_of_mem_openSegment hx hy hcomb hseg

section ReductionCalculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiffAt_norm_snd {y : WithLp 2 (ℝ × E)} (hy : y.snd ≠ 0) :
    ContDiffAt ℝ 2 (fun z : WithLp 2 (ℝ × E) ↦ ‖z.snd‖) y :=
  (contDiffAt_norm ℝ hy).comp y (WithLp.sndL 2 ℝ ℝ E).contDiff.contDiffAt

/-- Smoothness of `ProperCone.socEigenMin` on `{y | y.snd ≠ 0}`. -/
theorem contDiffOn_socEigenMin :
    ContDiffOn ℝ 2 (ProperCone.socEigenMin (E := E)) {y : WithLp 2 (ℝ × E) | y.snd ≠ 0} :=
  fun y hy ↦ ((WithLp.fstL 2 ℝ ℝ E).contDiff.contDiffAt (x := y).sub
    (contDiffAt_norm_snd hy)).contDiffWithinAt

/-- Strict Fréchet derivative of `‖·‖` at a nonzero point in a real inner product space. -/
theorem hasStrictFDerivAt_norm_inner {x : E} (hx : x ≠ 0) :
    HasStrictFDerivAt (fun z : E ↦ ‖z‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hsqrt := (hasStrictFDerivAt_norm_sq x).sqrt hpos.ne'
  have heq : (fun z : E ↦ √(‖z‖ ^ 2)) = fun z : E ↦ ‖z‖ :=
    funext fun z ↦ Real.sqrt_sq (norm_nonneg z)
  rw [heq] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
  rw [Real.sqrt_sq (norm_nonneg x)]
  ring

/-- Strict Fréchet derivative of `ProperCone.socEigenMin` at any `y` with `y.snd ≠ 0`. -/
theorem hasStrictFDerivAt_socEigenMin {y : WithLp 2 (ℝ × E)} (hy : y.snd ≠ 0) :
    HasStrictFDerivAt (ProperCone.socEigenMin (E := E))
      (WithLp.fstL 2 ℝ ℝ E -
        (innerSL ℝ (‖y.snd‖⁻¹ • y.snd)).comp (WithLp.sndL 2 ℝ ℝ E)) y :=
  ((WithLp.fstL 2 ℝ ℝ E).hasStrictFDerivAt (x := y)).sub
    ((hasStrictFDerivAt_norm_inner hy).comp y ((WithLp.sndL 2 ℝ ℝ E).hasStrictFDerivAt (x := y)))

/-- Adjoint of `fderiv ℝ ProperCone.socEigenMin y` evaluated at `1 : ℝ`. -/
theorem fderiv_socEigenMin_adjoint_one [CompleteSpace E] {y : WithLp 2 (ℝ × E)} (hy : y.snd ≠ 0) :
    (fderiv ℝ (ProperCone.socEigenMin (E := E)) y).adjoint 1 =
      WithLp.toLp 2 (1, -(‖y.snd‖⁻¹ • y.snd)) := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, (hasStrictFDerivAt_socEigenMin hy).hasFDerivAt.fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, WithLp.fstL_apply, WithLp.sndL_apply,
    innerSL_apply_apply, RCLike.inner_apply, RCLike.conj_to_real, WithLp.prod_inner_apply,
    WithLp.ofLp_fst, WithLp.ofLp_snd, inner_neg_right, real_inner_comm w.snd]
  ring

/-- At a nonzero boundary point `y ∈ socNonzeroBoundary E`, the adjoint of
`fderiv ℝ ProperCone.socEigenMin y` sends `1` to `-(y.fst)⁻¹ • socReflected y`. -/
theorem fderiv_socEigenMin_adjoint_one_of_mem_socNonzeroBoundary [CompleteSpace E]
    {y : WithLp 2 (ℝ × E)} (hy : y ∈ socNonzeroBoundary E) :
    (fderiv ℝ (ProperCone.socEigenMin (E := E)) y).adjoint 1 =
      -(y.fst)⁻¹ • socReflected y := by
  have hy_snd : y.snd ≠ 0 := snd_ne_zero_of_mem_socNonzeroBoundary hy
  have hy_fst : y.fst ≠ 0 := (fst_pos_of_mem_socNonzeroBoundary hy).ne'
  have hnorm : ‖y.snd‖ = y.fst := (mem_socNonzeroBoundary_iff.mp hy).2
  rw [fderiv_socEigenMin_adjoint_one hy_snd, hnorm]
  refine prodLp_ext ?_ ?_
  · simp [hy_fst]
  · simp

/-- Natural $C^2$ reduction verification: at any `yBar ∈ ProperCone.secondOrderCone E`, each of the
three natural reduction triples `(𝒩, Ξ, C)` satisfies $C^2$ smoothness on `𝒩`, `Ξ yBar = 0`,
surjectivity of `fderiv ℝ Ξ yBar`, and local cone equivalence `𝒬 ∩ 𝒩 = {y ∈ 𝒩 | Ξ y ∈ C}`. -/
theorem socNaturalReduction_isC2 {yBar : WithLp 2 (ℝ × E)} :
    (yBar ∈ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) →
      let 𝒩 := interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))
      let Ξ : WithLp 2 (ℝ × E) → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
      IsOpen 𝒩 ∧ yBar ∈ 𝒩 ∧ ContDiffOn ℝ 2 Ξ 𝒩 ∧ Ξ yBar = 0 ∧
        Function.Surjective (fderiv ℝ Ξ yBar) ∧
        ((ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) ∩ 𝒩 =
          {y ∈ 𝒩 | Ξ y ∈ (⊥ : PointedCone ℝ (EuclideanSpace ℝ (Fin 0)))})) ∧
    (yBar = 0 →
      let 𝒩 : Set (WithLp 2 (ℝ × E)) := Set.univ
      let Ξ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := id
      IsOpen 𝒩 ∧ yBar ∈ 𝒩 ∧ ContDiffOn ℝ 2 Ξ 𝒩 ∧ Ξ yBar = 0 ∧
        Function.Surjective (fderiv ℝ Ξ yBar) ∧
        ((ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) ∩ 𝒩 =
          {y ∈ 𝒩 | Ξ y ∈ (ProperCone.secondOrderCone E).toPointedCone})) ∧
    (yBar ∈ socNonzeroBoundary E →
      let 𝒩 : Set (WithLp 2 (ℝ × E)) := {y | y.snd ≠ 0}
      let Ξ : WithLp 2 (ℝ × E) → ℝ := ProperCone.socEigenMin
      IsOpen 𝒩 ∧ yBar ∈ 𝒩 ∧ ContDiffOn ℝ 2 Ξ 𝒩 ∧ Ξ yBar = 0 ∧
        Function.Surjective (fderiv ℝ Ξ yBar) ∧
        ((ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) ∩ 𝒩 =
          {y ∈ 𝒩 | Ξ y ∈ PointedCone.positive ℝ ℝ})) := by
  refine ⟨fun hint ↦ ?_, fun h0 ↦ ?_, fun hbd ↦ ?_⟩
  · refine ⟨isOpen_interior, hint, contDiffOn_const, rfl,
      fun z ↦ ⟨0, by simp [Subsingleton.elim z 0]⟩, ?_⟩
    ext y; simp [interior_subset]
  · refine ⟨isOpen_univ, Set.mem_univ _, contDiffOn_id, h0, fun z ↦ ⟨z, by simp⟩, ?_⟩
    ext y; simp
  · refine ⟨isOpen_ne.preimage (WithLp.sndL 2 ℝ ℝ E).continuous,
      snd_ne_zero_of_mem_socNonzeroBoundary hbd, contDiffOn_socEigenMin, ?_, ?_, ?_⟩
    · rw [ProperCone.socEigenMin_apply, (mem_socNonzeroBoundary_iff.mp hbd).2, sub_self]
    · have hy_snd := snd_ne_zero_of_mem_socNonzeroBoundary hbd
      have hderiv := (hasStrictFDerivAt_socEigenMin hy_snd).hasFDerivAt.fderiv
      intro r
      refine ⟨WithLp.toLp 2 (r, (0 : E)), ?_⟩
      rw [hderiv]
      simp
    · ext y
      simp only [Set.mem_inter_iff, SetLike.mem_coe, ProperCone.mem_secondOrderCone_iff,
        Set.mem_ofPred_eq, PointedCone.mem_positive, ProperCone.socEigenMin_apply, sub_nonneg,
        and_comm]

end ReductionCalculus

end FacesAndReduction

end Papers.arxiv_2604_00365
