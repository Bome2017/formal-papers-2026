module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoxing Sun, Jinchuan Hou, Xiaofei Qi,
   "Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra",
   arXiv:2610.33422, https://arxiv.org/abs/2610.33422. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33422.Defs
public import Papers.arxiv_2610_33422.MatrixStrongGraphTwoDimProps

import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.Characterizations
import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.TwoDimNum
import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.TwoDimStrong
import PaperLib.Analysis.Matrix.NumericalRange
import Papers.arxiv_2610_33422.Properties

/-!
# Two-Dimensional Matrix Strong Numerical Radius Orthograph (`arXiv:2610.33422`, Section 4)

This module formalizes the graph-theoretic theorems of the two-dimensional (`n = 2`) part of
Section 4 of Shaoxing Sun, Jinchuan Hou, and Xiaofei Qi, *Orthograph related to mutual (strong)
numerical radius orthogonality on operator algebra* (`arXiv:2610.33422`), characterizing isolated
vertices, connectedness, connected components, and the exact diameter `4` of
`matStrongNINumRadiusGraph 2`.

## Main declarations

- `Papers.arxiv_2610_33422.thm_3_3_isolated_iff`,
  `Papers.arxiv_2610_33422.thm_3_3_connected`,
  `Papers.arxiv_2610_33422.thm_3_3_components`: isolated vertices (`IsUnit p.rep`),
  connectedness of `matStrongNINumRadiusGraph 2`, and connected components of
  `matStrongNumRadiusGraph 2`.
- `Papers.arxiv_2610_33422.thm_3_6`: `SimpleGraph.ediam (matStrongNINumRadiusGraph 2) = 4`.

## Source correspondence

- `orthograph-SQH.tex`, Section 4 (lines 682–827):
  - `\label{prop3.3}` (lines 712–715): `thm_3_3_isolated_iff`, `thm_3_3_connected`,
    `thm_3_3_components`.
  - `\label{th3.6}` (lines 782–827): `thm_3_6`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace LinearAlgebra.Projectivization Matrix Matrix.Norms.L2Operator
open scoped ComplexConjugate
open Filter

namespace Papers.arxiv_2610_33422

/-! ### Graph Walk and Isolation Helpers -/

section WalkHelpers

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {x : E} (h : ‖x‖ ^ 2 = 1) :
    ‖x‖ = 1 := by
  nlinarith [norm_nonneg x]

private lemma inner_self_unit {n : ℕ} {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) :
    ⟪x, x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]

private lemma matNI_edist_le_one_of_eq_or_adj {n : ℕ}
    {u v : Matrix.nonInvertibleProjSet ℂ (Fin n)}
    (h : u = v ∨ (matStrongNINumRadiusGraph n).Adj u v) :
    (matStrongNINumRadiusGraph n).edist u v ≤ 1 := by
  rcases h with rfl | hadj
  · simp
  · exact (matStrongNINumRadiusGraph n).edist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)

private lemma matNI_eq_or_adj_of_mats {n : ℕ} {A B : ComplexMat n}
    (hA : A ≠ 0) (hB : B ≠ 0) (hAnot : ¬ IsUnit A) (hBnot : ¬ IsUnit B)
    (horth : matMutualStrongNumRadiusOrth A B) :
    let u : Matrix.nonInvertibleProjSet ℂ (Fin n) :=
      ⟨Projectivization.mk ℂ A hA, (Matrix.mem_nonInvertibleProjSet_mk _).mpr hAnot⟩
    let v : Matrix.nonInvertibleProjSet ℂ (Fin n) :=
      ⟨Projectivization.mk ℂ B hB, (Matrix.mem_nonInvertibleProjSet_mk _).mpr hBnot⟩
    u = v ∨ (matStrongNINumRadiusGraph n).Adj u v := by
  intro u v
  by_cases heq : u = v
  · exact Or.inl heq
  · refine Or.inr ?_
    rw [matStrongNINumRadiusGraph_eq, SimpleGraph.comap_adj]
    dsimp only [Function.Embedding.coe_subtype, u, v]
    rw [Matrix.strongNumRadiusOrthograph_adj_mk]
    rw [matMutualStrongNumRadiusOrth_iff] at horth
    exact ⟨fun h ↦ heq (Subtype.ext h), horth.1, horth.2⟩

private lemma matNI_proj_mk_rep_eq_self {n : ℕ} (p : Matrix.nonInvertibleProjSet ℂ (Fin n)) :
    (⟨Projectivization.mk ℂ p.1.rep p.1.rep_ne_zero,
      (Matrix.mem_nonInvertibleProjSet_mk _).mpr
        (Matrix.mem_nonInvertibleProjSet_iff_rep.mp p.2)⟩ :
      Matrix.nonInvertibleProjSet ℂ (Fin n)) = p :=
  Subtype.ext p.1.mk_rep

private lemma matNI_edist_le_four_of_refl_adj4 {n : ℕ}
    {p r₁ r₂ r₃ q : Matrix.nonInvertibleProjSet ℂ (Fin n)}
    (h1 : p = r₁ ∨ (matStrongNINumRadiusGraph n).Adj p r₁)
    (h2 : r₁ = r₂ ∨ (matStrongNINumRadiusGraph n).Adj r₁ r₂)
    (h3 : r₂ = r₃ ∨ (matStrongNINumRadiusGraph n).Adj r₂ r₃)
    (h4 : r₃ = q ∨ (matStrongNINumRadiusGraph n).Adj r₃ q) :
    (matStrongNINumRadiusGraph n).edist p q ≤ 4 := by
  calc (matStrongNINumRadiusGraph n).edist p q
      ≤ (matStrongNINumRadiusGraph n).edist p r₁ +
          (matStrongNINumRadiusGraph n).edist r₁ q :=
        (matStrongNINumRadiusGraph n).edist_triangle
    _ ≤ (matStrongNINumRadiusGraph n).edist p r₁ +
          ((matStrongNINumRadiusGraph n).edist r₁ r₂ +
            (matStrongNINumRadiusGraph n).edist r₂ q) :=
        add_le_add le_rfl (matStrongNINumRadiusGraph n).edist_triangle
    _ ≤ (matStrongNINumRadiusGraph n).edist p r₁ +
          ((matStrongNINumRadiusGraph n).edist r₁ r₂ +
            ((matStrongNINumRadiusGraph n).edist r₂ r₃ +
              (matStrongNINumRadiusGraph n).edist r₃ q)) :=
        add_le_add le_rfl (add_le_add le_rfl (matStrongNINumRadiusGraph n).edist_triangle)
    _ ≤ 1 + (1 + (1 + 1)) :=
        add_le_add (matNI_edist_le_one_of_eq_or_adj h1)
          (add_le_add (matNI_edist_le_one_of_eq_or_adj h2)
            (add_le_add (matNI_edist_le_one_of_eq_or_adj h3)
              (matNI_edist_le_one_of_eq_or_adj h4)))
    _ = 4 := by norm_num

private lemma matNI_edist_le_three_of_refl_adj3 {n : ℕ}
    {p r₁ r₂ q : Matrix.nonInvertibleProjSet ℂ (Fin n)}
    (h1 : p = r₁ ∨ (matStrongNINumRadiusGraph n).Adj p r₁)
    (h2 : r₁ = r₂ ∨ (matStrongNINumRadiusGraph n).Adj r₁ r₂)
    (h3 : r₂ = q ∨ (matStrongNINumRadiusGraph n).Adj r₂ q) :
    (matStrongNINumRadiusGraph n).edist p q ≤ 3 := by
  calc (matStrongNINumRadiusGraph n).edist p q
      ≤ (matStrongNINumRadiusGraph n).edist p r₁ +
          (matStrongNINumRadiusGraph n).edist r₁ q :=
        (matStrongNINumRadiusGraph n).edist_triangle
    _ ≤ (matStrongNINumRadiusGraph n).edist p r₁ +
          ((matStrongNINumRadiusGraph n).edist r₁ r₂ +
            (matStrongNINumRadiusGraph n).edist r₂ q) :=
        add_le_add le_rfl (matStrongNINumRadiusGraph n).edist_triangle
    _ ≤ 1 + (1 + 1) :=
        add_le_add (matNI_edist_le_one_of_eq_or_adj h1)
          (add_le_add (matNI_edist_le_one_of_eq_or_adj h2)
            (matNI_edist_le_one_of_eq_or_adj h3))
    _ = 3 := by norm_num

private lemma matNI_edist_le_two_of_refl_adj2 {n : ℕ}
    {p r₁ q : Matrix.nonInvertibleProjSet ℂ (Fin n)}
    (h1 : p = r₁ ∨ (matStrongNINumRadiusGraph n).Adj p r₁)
    (h2 : r₁ = q ∨ (matStrongNINumRadiusGraph n).Adj r₁ q) :
    (matStrongNINumRadiusGraph n).edist p q ≤ 2 := by
  calc (matStrongNINumRadiusGraph n).edist p q
      ≤ (matStrongNINumRadiusGraph n).edist p r₁ +
          (matStrongNINumRadiusGraph n).edist r₁ q :=
        (matStrongNINumRadiusGraph n).edist_triangle
    _ ≤ 1 + 1 :=
        add_le_add (matNI_edist_le_one_of_eq_or_adj h1) (matNI_edist_le_one_of_eq_or_adj h2)
    _ = 2 := by norm_num

private lemma mat_isolated_of_isUnit {n : ℕ} {p : ℙ ℂ (ComplexMat n)} (hunit : IsUnit p.rep) :
    ∀ q : ℙ ℂ (ComplexMat n), ¬ (matStrongNumRadiusGraph n).Adj p q := by
  intro q hadj
  rw [matStrongNumRadiusGraph_eq, ← p.mk_rep, ← q.mk_rep,
    Matrix.strongNumRadiusOrthograph_adj_mk] at hadj
  have hclm : Matrix.IsStrongNumericalRadiusOrthogonal q.rep p.rep := hadj.2.2
  rw [← Matrix.isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff] at hclm
  have hunit_clm : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℂ) p.rep) :=
    hunit.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toMonoidHom
  obtain ⟨u, hu⟩ := hunit_clm
  have hright : ∃ R : BoundedOp (EuclideanSpace ℂ (Fin n)),
      (Matrix.toEuclideanCLM (𝕜 := ℂ) p.rep) * R = 1 :=
    ⟨(u⁻¹ : _), by rw [← hu]; exact u.mul_inv⟩
  open ContinuousLinearMap in
  have hq0_clm : Matrix.toEuclideanCLM (𝕜 := ℂ) q.rep = 0 :=
    ((forall_isStrongNumericalRadiusOrthogonal_imp_eq_zero_iff_exists_rightInverse
      (Matrix.toEuclideanCLM (𝕜 := ℂ) p.rep)).mpr hright)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) q.rep) hclm
  exact q.rep_ne_zero
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective (by simpa using hq0_clm))

private lemma eq_of_reachable_of_isolated {V : Type*} {G : SimpleGraph V} {u v : V}
    (hiso : ∀ w : V, ¬ G.Adj u w) (hr : G.Reachable u v) : u = v := by
  obtain ⟨w⟩ := hr
  cases w with
  | nil => rfl
  | cons hadj _ => exact False.elim (hiso _ hadj)

end WalkHelpers

/-! ### Isolated Vertices, Components, and Diameter -/

section GraphResults

private lemma matStrongNINumRadiusGraph_edist_le_four_aux
    (p q : Matrix.nonInvertibleProjSet ℂ (Fin 2)) :
    (matStrongNINumRadiusGraph 2).edist p q ≤ 4 := by
  let A := p.1.rep
  let B := q.1.rep
  have hA_not : ¬ IsUnit A := Matrix.mem_nonInvertibleProjSet_iff_rep.mp p.2
  have hB_not : ¬ IsUnit B := Matrix.mem_nonInvertibleProjSet_iff_rep.mp q.2
  have hA_ne : A ≠ 0 := p.1.rep_ne_zero
  have hB_ne : B ≠ 0 := q.1.rep_ne_zero
  by_cases hA2 : A ^ 2 = 0
  · by_cases hB2 : B ^ 2 = 0
    · rcases prop_3_5_aux hA2 hB2 hA_ne hB_ne with
        horth | ⟨C, hC_not, -, hC_ne, hAC, hCB⟩
      · have hstep := matNI_eq_or_adj_of_mats hA_ne hB_ne hA_not hB_not horth
        rw [matNI_proj_mk_rep_eq_self p, matNI_proj_mk_rep_eq_self q] at hstep
        exact (matNI_edist_le_one_of_eq_or_adj hstep).trans (by decide)
      · have h1 := matNI_eq_or_adj_of_mats hA_ne hC_ne hA_not hC_not hAC
        have h2 := matNI_eq_or_adj_of_mats hC_ne hB_ne hC_not hB_not hCB
        rw [matNI_proj_mk_rep_eq_self p] at h1
        rw [matNI_proj_mk_rep_eq_self q] at h2
        exact (matNI_edist_le_two_of_refl_adj2 h1 h2).trans (by decide)
    · obtain ⟨C₁, hC₁_not, hC₁_sq, hC₁_ne, hBC₁⟩ := prop_3_2_one_aux hB_not hB2
      have hC₁B : matMutualStrongNumRadiusOrth C₁ B := by
        rw [matMutualStrongNumRadiusOrth_iff] at hBC₁ ⊢; exact ⟨hBC₁.2, hBC₁.1⟩
      rcases prop_3_5_aux hA2 hC₁_sq hA_ne hC₁_ne with
        horth | ⟨C₂, hC₂_not, -, hC₂_ne, hAC₂, hC₂C₁⟩
      · have h1 := matNI_eq_or_adj_of_mats hA_ne hC₁_ne hA_not hC₁_not horth
        have h2 := matNI_eq_or_adj_of_mats hC₁_ne hB_ne hC₁_not hB_not hC₁B
        rw [matNI_proj_mk_rep_eq_self p] at h1
        rw [matNI_proj_mk_rep_eq_self q] at h2
        exact (matNI_edist_le_two_of_refl_adj2 h1 h2).trans (by decide)
      · have h1 := matNI_eq_or_adj_of_mats hA_ne hC₂_ne hA_not hC₂_not hAC₂
        have h2 := matNI_eq_or_adj_of_mats hC₂_ne hC₁_ne hC₂_not hC₁_not hC₂C₁
        have h3 := matNI_eq_or_adj_of_mats hC₁_ne hB_ne hC₁_not hB_not hC₁B
        rw [matNI_proj_mk_rep_eq_self p] at h1
        rw [matNI_proj_mk_rep_eq_self q] at h3
        exact (matNI_edist_le_three_of_refl_adj3 h1 h2 h3).trans (by decide)
  · by_cases hB2 : B ^ 2 = 0
    · obtain ⟨C₁, hC₁_not, hC₁_sq, hC₁_ne, hAC₁⟩ := prop_3_2_one_aux hA_not hA2
      rcases prop_3_5_aux hC₁_sq hB2 hC₁_ne hB_ne with
        horth | ⟨C₂, hC₂_not, -, hC₂_ne, hC₁C₂, hC₂B⟩
      · have h1 := matNI_eq_or_adj_of_mats hA_ne hC₁_ne hA_not hC₁_not hAC₁
        have h2 := matNI_eq_or_adj_of_mats hC₁_ne hB_ne hC₁_not hB_not horth
        rw [matNI_proj_mk_rep_eq_self p] at h1
        rw [matNI_proj_mk_rep_eq_self q] at h2
        exact (matNI_edist_le_two_of_refl_adj2 h1 h2).trans (by decide)
      · have h1 := matNI_eq_or_adj_of_mats hA_ne hC₁_ne hA_not hC₁_not hAC₁
        have h2 := matNI_eq_or_adj_of_mats hC₁_ne hC₂_ne hC₁_not hC₂_not hC₁C₂
        have h3 := matNI_eq_or_adj_of_mats hC₂_ne hB_ne hC₂_not hB_not hC₂B
        rw [matNI_proj_mk_rep_eq_self p] at h1
        rw [matNI_proj_mk_rep_eq_self q] at h3
        exact (matNI_edist_le_three_of_refl_adj3 h1 h2 h3).trans (by decide)
    · obtain ⟨C₁, hC₁_not, hC₁_sq, hC₁_ne, hAC₁⟩ := prop_3_2_one_aux hA_not hA2
      obtain ⟨C₂, hC₂_not, hC₂_sq, hC₂_ne, hBC₂⟩ := prop_3_2_one_aux hB_not hB2
      have hC₂B : matMutualStrongNumRadiusOrth C₂ B := by
        rw [matMutualStrongNumRadiusOrth_iff] at hBC₂ ⊢; exact ⟨hBC₂.2, hBC₂.1⟩
      rcases prop_3_5_aux hC₁_sq hC₂_sq hC₁_ne hC₂_ne with
        horth | ⟨C₃, hC₃_not, -, hC₃_ne, hC₁C₃, hC₃C₂⟩
      · have h1 := matNI_eq_or_adj_of_mats hA_ne hC₁_ne hA_not hC₁_not hAC₁
        have h2 := matNI_eq_or_adj_of_mats hC₁_ne hC₂_ne hC₁_not hC₂_not horth
        have h3 := matNI_eq_or_adj_of_mats hC₂_ne hB_ne hC₂_not hB_not hC₂B
        rw [matNI_proj_mk_rep_eq_self p] at h1
        rw [matNI_proj_mk_rep_eq_self q] at h3
        exact (matNI_edist_le_three_of_refl_adj3 h1 h2 h3).trans (by decide)
      · have h1 := matNI_eq_or_adj_of_mats hA_ne hC₁_ne hA_not hC₁_not hAC₁
        have h2 := matNI_eq_or_adj_of_mats hC₁_ne hC₃_ne hC₁_not hC₃_not hC₁C₃
        have h3 := matNI_eq_or_adj_of_mats hC₃_ne hC₂_ne hC₃_not hC₂_not hC₃C₂
        have h4 := matNI_eq_or_adj_of_mats hC₂_ne hB_ne hC₂_not hB_not hC₂B
        rw [matNI_proj_mk_rep_eq_self p] at h1
        rw [matNI_proj_mk_rep_eq_self q] at h4
        exact matNI_edist_le_four_of_refl_adj4 h1 h2 h3 h4

/-- **Theorem 4.5 (`\label{prop3.3}`, isolated vertices)**: a vertex `p` of
`matStrongNumRadiusGraph 2` is isolated if and only if `IsUnit p.rep`. -/
theorem thm_3_3_isolated_iff (p : ℙ ℂ (ComplexMat 2)) :
    (∀ q : ℙ ℂ (ComplexMat 2), ¬ (matStrongNumRadiusGraph 2).Adj p q) ↔ IsUnit p.rep := by
  refine ⟨fun hiso ↦ ?_, mat_isolated_of_isUnit⟩
  by_contra hnot
  by_cases hp2 : p.rep ^ 2 = 0
  · obtain ⟨B, -, hB2, horth⟩ := prop_3_2_two_aux hp2 p.rep_ne_zero
    have hBne : B ≠ 0 := fun h0 ↦ hB2 (by rw [h0, zero_pow (by decide)])
    let q : ℙ ℂ (ComplexMat 2) := Projectivization.mk ℂ B hBne
    have hne : p ≠ q := by
      intro heq
      rw [← p.mk_rep, Projectivization.mk_eq_mk_iff] at heq
      obtain ⟨c, hc⟩ := heq
      have hsq : p.rep ^ 2 = (c : ℂ) ^ 2 • B ^ 2 := by
        rw [← hc, Units.smul_def, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← sq]
      rw [hp2] at hsq
      have h0 := smul_eq_zero.mp hsq.symm
      exact hB2 (h0.resolve_left (pow_ne_zero 2 c.ne_zero))
    rw [matMutualStrongNumRadiusOrth_iff] at horth
    refine hiso q ?_
    rw [matStrongNumRadiusGraph_eq, ← p.mk_rep, Matrix.strongNumRadiusOrthograph_adj_mk]
    exact ⟨fun h ↦ hne (by rw [← p.mk_rep, h]), horth.1, horth.2⟩
  · obtain ⟨B, -, hB2, hBne, horth⟩ := prop_3_2_one_aux hnot hp2
    let q : ℙ ℂ (ComplexMat 2) := Projectivization.mk ℂ B hBne
    have hne : p ≠ q := by
      intro heq
      rw [← p.mk_rep, Projectivization.mk_eq_mk_iff] at heq
      obtain ⟨c, hc⟩ := heq
      have hsq : p.rep ^ 2 = (c : ℂ) ^ 2 • B ^ 2 := by
        rw [← hc, Units.smul_def, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← sq]
      rw [hB2, smul_zero] at hsq
      exact hp2 hsq
    rw [matMutualStrongNumRadiusOrth_iff] at horth
    refine hiso q ?_
    rw [matStrongNumRadiusGraph_eq, ← p.mk_rep, Matrix.strongNumRadiusOrthograph_adj_mk]
    exact ⟨fun h ↦ hne (by rw [← p.mk_rep, h]), horth.1, horth.2⟩

/-- **Theorem 4.5 (`\label{prop3.3}`, connectedness)**: the induced subgraph
`matStrongNINumRadiusGraph 2` on singular `2 × 2` matrix rays is connected. -/
theorem thm_3_3_connected : (matStrongNINumRadiusGraph 2).Connected := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := !₂[0, 1]
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0
    simp [e₁] at h
  have he₀ : ‖e₀‖ = 1 :=
    norm_eq_one_of_sq (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀])
  have he₁ : ‖e₁‖ = 1 :=
    norm_eq_one_of_sq (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁])
  let v₀ : Matrix.nonInvertibleProjSet ℂ (Fin 2) :=
    ⟨Projectivization.mk ℂ (Matrix.rankOne ℂ e₀ e₁) (rankOne_ne_zero_of_unit he₀ he₁),
      (Matrix.mem_nonInvertibleProjSet_mk _).mpr (rankOne_not_isUnit_finTwo he₁_ne)⟩
  have : Nonempty (Matrix.nonInvertibleProjSet ℂ (Fin 2)) := ⟨v₀⟩
  refine SimpleGraph.Connected.mk fun p q ↦ ?_
  have hlt_top : (matStrongNINumRadiusGraph 2).edist p q ≠ ⊤ :=
    ne_top_of_le_ne_top (by decide) (matStrongNINumRadiusGraph_edist_le_four_aux p q)
  obtain ⟨w⟩ := (matStrongNINumRadiusGraph 2).exists_walk_of_edist_ne_top hlt_top
  exact ⟨w⟩

/-- **Theorem 4.5 (`\label{prop3.3}`, connected components)**: every connected component of
`matStrongNumRadiusGraph 2` is either a singleton `{p}` with `IsUnit p.rep` or the full singular
vertex set `Matrix.nonInvertibleProjSet ℂ (Fin 2)`. -/
theorem thm_3_3_components (c : (matStrongNumRadiusGraph 2).ConnectedComponent) :
    (∃ p : ℙ ℂ (ComplexMat 2), IsUnit p.rep ∧ c.supp = {p}) ∨
      c.supp = Matrix.nonInvertibleProjSet ℂ (Fin 2) := by
  let p := c.out
  have hc : c = (matStrongNumRadiusGraph 2).connectedComponentMk p := c.out_eq.symm
  by_cases hunit : IsUnit p.rep
  · left
    refine ⟨p, hunit, ?_⟩
    ext q
    rw [hc, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq, Set.mem_singleton_iff]
    exact ⟨fun hr ↦ (eq_of_reachable_of_isolated (mat_isolated_of_isUnit hunit) hr.symm).symm,
      fun hq ↦ hq ▸ SimpleGraph.Reachable.refl q⟩
  · right
    ext q
    rw [hc, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq, Matrix.mem_nonInvertibleProjSet_iff_rep]
    refine ⟨fun hr hqunit ↦ hunit ?_, fun hqnot ↦ ?_⟩
    · have heq := eq_of_reachable_of_isolated (mat_isolated_of_isUnit hqunit) hr
      rw [heq] at hqunit
      exact hqunit
    · let up : Matrix.nonInvertibleProjSet ℂ (Fin 2) :=
        ⟨p, Matrix.mem_nonInvertibleProjSet_iff_rep.mpr hunit⟩
      let uq : Matrix.nonInvertibleProjSet ℂ (Fin 2) :=
        ⟨q, Matrix.mem_nonInvertibleProjSet_iff_rep.mpr hqnot⟩
      obtain ⟨w⟩ := thm_3_3_connected.preconnected up uq
      let f : matStrongNINumRadiusGraph 2 →g matStrongNumRadiusGraph 2 :=
        { toFun := Subtype.val
          map_rel' := fun h ↦ by
            rw [matStrongNINumRadiusGraph_eq, SimpleGraph.comap_adj] at h
            exact h }
      exact ⟨(w.map f).reverse⟩

private lemma rankOne_self_strongOrth_imp_inner_eq_zero
    {a z' w' : EuclideanSpace ℂ (Fin 2)} {c : ℂ} (ha : ‖a‖ = 1) (hc : c ≠ 0) (hw' : w' ≠ 0)
    (horth : matStrongNumRadiusOrth (Matrix.rankOne ℂ a a) (c • Matrix.rankOne ℂ z' w')) :
    ⟪z', a⟫_ℂ = 0 := by
  have hsq_ne : (Matrix.rankOne ℂ a a) ^ 2 ≠ 0 := by
    rw [sq, Matrix.rankOne_mul_rankOne, inner_self_unit ha, one_smul]
    exact rankOne_ne_zero_of_unit ha ha
  rw [matStrongNumRadiusOrth_iff] at horth
  obtain ⟨z, hz, hz_max, hz_ker⟩ :=
    (Matrix.isStrongNumericalRadiusOrthogonal_finTwo_of_sq_ne_zero hsq_ne).mp horth
  have hw_one : (Matrix.rankOne ℂ a a).numericalRadius = 1 := by
    rw [← Matrix.numericalRadius_toEuclideanCLM, Matrix.toEuclideanCLM_rankOne,
      ContinuousLinearMap.numericalRadius_rankOne, ha, inner_self_unit ha, norm_one]
    norm_num
  have hAz : (Matrix.rankOne ℂ a a).toEuclideanLin z = ⟪a, z⟫_ℂ • a := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_rankOne,
      InnerProductSpace.rankOne_apply]
  have hnorm_inner : ‖⟪a, z⟫_ℂ‖ = 1 := by
    have h1 : ‖⟪z, (Matrix.rankOne ℂ a a).toEuclideanLin z⟫_ℂ‖ = ‖⟪a, z⟫_ℂ‖ ^ 2 := by
      rw [hAz, inner_smul_right, ← inner_conj_symm a z, ← Complex.star_def, norm_mul, norm_star,
        sq]
    rw [hz_max, hw_one] at h1
    exact norm_eq_one_of_sq h1.symm
  have hz_eq : z = ⟪a, z⟫_ℂ • a := eq_smul_of_norm_inner_eq_one ha hz hnorm_inner
  have hz_ker' : (Matrix.rankOne ℂ z' w')ᴴ *ᵥ z.ofLp = 0 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mulVec] at hz_ker
    exact (smul_eq_zero.mp hz_ker).resolve_left (star_ne_zero.mpr hc)
  rw [rankOne_conjTranspose_mulVec_eq_zero_iff hw', hz_eq, inner_smul_right, mul_eq_zero] at hz_ker'
  exact hz_ker'.resolve_left (norm_ne_zero_iff.mp (by rw [hnorm_inner]; exact one_ne_zero))

private lemma matNI1_rankOne_self_of_mutual_rankOne_self
    {a : EuclideanSpace ℂ (Fin 2)} {C : ComplexMat 2}
    (ha : ‖a‖ = 1) (hC_not : ¬ IsUnit C) (hC_sq : C ^ 2 ≠ 0) (hC_norm : ‖C‖ = 1)
    (horth : matMutualStrongNumRadiusOrth (Matrix.rankOne ℂ a a) C) :
    ∃ (ω : ℂ) (z : EuclideanSpace ℂ (Fin 2)),
      ‖ω‖ = 1 ∧ ‖z‖ = 1 ∧ C = ω • Matrix.rankOne ℂ z z ∧ ⟪z, a⟫_ℂ = 0 := by
  have hA_not : ¬ IsUnit (Matrix.rankOne ℂ a a) :=
    rankOne_not_isUnit_finTwo (norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero))
  have hA_sq : (Matrix.rankOne ℂ a a) ^ 2 ≠ 0 := by
    rw [sq, Matrix.rankOne_mul_rankOne, inner_self_unit ha, one_smul]
    exact rankOne_ne_zero_of_unit ha ha
  have hA_norm : ‖Matrix.rankOne ℂ a a‖ = 1 := by rw [norm_rankOne, ha, mul_one]
  have htr : ‖Matrix.trace C‖ = 1 := by
    have h := prop_3_4_aux hA_not hA_sq hC_not hC_sq hA_norm hC_norm horth
    rw [trace_rankOne, inner_self_unit ha, norm_one] at h
    exact h.symm
  obtain ⟨α, β, z, w, hz, hw, hzw, hsum, hC_eq, -⟩ :=
    singular_finTwo_unitNorm_rankOne_decomp hC_not hC_norm
  have hα_norm : ‖α‖ = 1 := by
    rw [hC_eq, trace_rankOne, inner_add_left, inner_smul_left, inner_smul_left, inner_self_unit hz,
      inner_eq_zero_symm.mpr hzw, mul_one, mul_zero, add_zero, ← Complex.star_def, norm_star] at htr
    exact htr
  have hβ0 : β = 0 := by
    rw [hα_norm, one_pow] at hsum
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg β])
  have hC_eq' : C = star α • Matrix.rankOne ℂ z z := by
    rw [hC_eq, hβ0, zero_smul, add_zero, rankOne_smul_right]
  have hω_ne : star α ≠ 0 :=
    star_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hα_norm]; exact one_ne_zero))
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have horth' : matStrongNumRadiusOrth (Matrix.rankOne ℂ a a) (star α • Matrix.rankOne ℂ z z) := by
    rw [← hC_eq']
    exact matStrongNumRadiusOrth_iff.mpr (matMutualStrongNumRadiusOrth_iff.mp horth).1
  refine ⟨star α, z, by simpa using hα_norm, hz, hC_eq',
    rankOne_self_strongOrth_imp_inner_eq_zero ha hω_ne hz_ne horth'⟩

private lemma no_path3_rankOne_self_NI2_NI1
    {a b : EuclideanSpace ℂ (Fin 2)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ ≠ 0)
    {C₁ C₂ : ComplexMat 2}
    (hC₁_sq : C₁ ^ 2 = 0) (hC₁_norm : ‖C₁‖ = 1)
    (hC₂_not : ¬ IsUnit C₂) (hC₂_sq : C₂ ^ 2 ≠ 0) (hC₂_norm : ‖C₂‖ = 1)
    (h1 : matMutualStrongNumRadiusOrth (Matrix.rankOne ℂ a a) C₁)
    (h2 : matMutualStrongNumRadiusOrth C₁ C₂)
    (h3 : matMutualStrongNumRadiusOrth C₂ (Matrix.rankOne ℂ b b)) : False := by
  have hC₁_ne : C₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hC₁_norm; exact zero_ne_one hC₁_norm
  obtain ⟨c₁, w, z, hc₁, hw, hz, -, hC₁_eq⟩ :=
    matTwo_sq_eq_zero_rankOne_decomp hC₁_ne hC₁_sq
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hwa : ⟪w, a⟫_ℂ = 0 := by
    rw [hC₁_eq] at h1
    exact rankOne_self_strongOrth_imp_inner_eq_zero ha hc₁ hz_ne
      (matStrongNumRadiusOrth_iff.mpr (matMutualStrongNumRadiusOrth_iff.mp h1).1)
  have h3' : matMutualStrongNumRadiusOrth (Matrix.rankOne ℂ b b) C₂ := by
    rw [matMutualStrongNumRadiusOrth_iff] at h3 ⊢; exact ⟨h3.2, h3.1⟩
  obtain ⟨ω₂, v, hω₂, hv, hC₂_eq, hvb⟩ :=
    matNI1_rankOne_self_of_mutual_rankOne_self hb hC₂_not hC₂_sq hC₂_norm h3'
  have hω₂_ne : ω₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hω₂]; exact one_ne_zero)
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have h2' : matStrongNumRadiusOrth (Matrix.rankOne ℂ v v) (c₁ • Matrix.rankOne ℂ w z) := by
    have h := (matMutualStrongNumRadiusOrth_iff.mp h2).2
    rw [hC₂_eq, hC₁_eq, Matrix.isStrongNumericalRadiusOrthogonal_smul_left_iff hω₂_ne] at h
    exact matStrongNumRadiusOrth_iff.mpr h
  have hwv : ⟪w, v⟫_ℂ = 0 := rankOne_self_strongOrth_imp_inner_eq_zero hv hc₁ hz_ne h2'
  have hnorm_av : ‖⟪a, v⟫_ℂ‖ = 1 := by
    have h := orthonormal_finTwo_norm_sq_sum ha hw (inner_eq_zero_symm.mpr hwa) v
    rw [hv, one_pow, hwv, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    exact norm_eq_one_of_sq h
  have hv_eq : v = ⟪a, v⟫_ℂ • a := eq_smul_of_norm_inner_eq_one ha hv hnorm_av
  rw [hv_eq, inner_smul_left, mul_eq_zero] at hvb
  have hab0 : ⟪a, b⟫_ℂ = 0 := hvb.resolve_left (star_ne_zero.mpr (norm_ne_zero_iff.mp (by
    rw [hnorm_av]; exact one_ne_zero)))
  exact hab hab0

/-- **Theorem 4.8**: the singular strong numerical radius orthograph
`matStrongNINumRadiusGraph 2` has diameter `4`. -/
theorem thm_3_6 : (matStrongNINumRadiusGraph 2).ediam = 4 := by
  refine ediam_eq_of_le_of_exists_gt (d := 3) ?_ ?_
  · rw [SimpleGraph.ediam_le_iff]
    exact matStrongNINumRadiusGraph_edist_le_four_aux
  · let e₀ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
    let e₁ : EuclideanSpace ℂ (Fin 2) := !₂[0, 1]
    have he₀ : ‖e₀‖ = 1 :=
      norm_eq_one_of_sq (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀])
    have he₁ : ‖e₁‖ = 1 :=
      norm_eq_one_of_sq (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁])
    have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, e₀, e₁]
      simp
    let u : EuclideanSpace ℂ (Fin 2) := ((4 / 5 : ℝ) : ℂ) • e₀ + ((3 / 5 : ℝ) : ℂ) • e₁
    have hu : ‖u‖ = 1 := norm_eq_one_of_sq (by
      have horth : ⟪((4 / 5 : ℝ) : ℂ) • e₀, ((3 / 5 : ℝ) : ℂ) • e₁⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, he₀₁, mul_zero, mul_zero]
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      rw [← sq] at h
      simp only [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5), he₀, he₁, mul_one] at h
      linarith)
    have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀]; exact one_ne_zero)
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    let A : ComplexMat 2 := Matrix.rankOne ℂ e₀ e₀
    let B : ComplexMat 2 := Matrix.rankOne ℂ u u
    have hA_ne : A ≠ 0 := rankOne_ne_zero_of_unit he₀ he₀
    have hB_ne : B ≠ 0 := rankOne_ne_zero_of_unit hu hu
    have hA_not : ¬ IsUnit A := rankOne_not_isUnit_finTwo he₀_ne
    have hB_not : ¬ IsUnit B := rankOne_not_isUnit_finTwo hu_ne
    let p : Matrix.nonInvertibleProjSet ℂ (Fin 2) :=
      ⟨Projectivization.mk ℂ A hA_ne, (Matrix.mem_nonInvertibleProjSet_mk _).mpr hA_not⟩
    let q : Matrix.nonInvertibleProjSet ℂ (Fin 2) :=
      ⟨Projectivization.mk ℂ B hB_ne, (Matrix.mem_nonInvertibleProjSet_mk _).mpr hB_not⟩
    have he₀u : ⟪e₀, u⟫_ℂ = ((4 / 5 : ℝ) : ℂ) := by
      dsimp only [u]
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_unit he₀, he₀₁,
        mul_one, mul_zero, add_zero]
    have he₁u : ⟪e₁, u⟫_ℂ = ((3 / 5 : ℝ) : ℂ) := by
      dsimp only [u]
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_eq_zero_symm.mpr he₀₁,
        inner_self_unit he₁, mul_zero, zero_add, mul_one]
    have he₀u_ne : ⟪e₀, u⟫_ℂ ≠ 0 := by rw [he₀u]; norm_num
    refine ⟨p, q, ?_⟩
    simp only [Nat.cast_ofNat]
    rw [three_lt_edist_iff_no_path3, two_lt_edist_iff_no_path2]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro hpq
      have hmk : Projectivization.mk ℂ A hA_ne = Projectivization.mk ℂ B hB_ne :=
        congrArg Subtype.val hpq
      rw [Projectivization.mk_eq_mk_iff] at hmk
      obtain ⟨c, hc⟩ := hmk
      have happly := congrArg (fun M : ComplexMat 2 ↦ M.toEuclideanLin e₁) hc
      simp only [Units.smul_def, map_smul, LinearMap.smul_apply] at happly
      have hAe₁ : A.toEuclideanLin e₁ = 0 := by
        rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_rankOne,
          InnerProductSpace.rankOne_apply, he₀₁, zero_smul]
      have hBe₁ : B.toEuclideanLin e₁ = ⟪u, e₁⟫_ℂ • u := by
        rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_rankOne,
          InnerProductSpace.rankOne_apply]
      rw [hAe₁, hBe₁, smul_smul] at happly
      have h0 := (smul_eq_zero.mp happly).resolve_right hu_ne
      have hue₁_ne : ⟪u, e₁⟫_ℂ ≠ 0 := by
        rw [← inner_conj_symm u e₁, he₁u]
        norm_num
      exact mul_ne_zero c.ne_zero hue₁_ne h0
    · intro hadj
      rw [matStrongNINumRadiusGraph_eq, SimpleGraph.comap_adj] at hadj
      dsimp only [Function.Embedding.coe_subtype, p, q] at hadj
      rw [Matrix.strongNumRadiusOrthograph_adj_mk] at hadj
      have h1 : matStrongNumRadiusOrth A B := matStrongNumRadiusOrth_iff.mpr hadj.2.1
      have hz := rankOne_self_strongOrth_imp_inner_eq_zero he₀ one_ne_zero hu_ne
        (by simpa [B] using h1)
      rw [← inner_conj_symm u e₀, he₀u] at hz
      norm_num at hz
    · intro r ⟨hpr, hrq⟩
      rw [matStrongNINumRadiusGraph_eq, SimpleGraph.comap_adj] at hpr hrq
      dsimp only [Function.Embedding.coe_subtype, p, q] at hpr hrq
      conv at hpr => arg 3; rw [← r.1.mk_rep]
      conv at hrq => arg 2; rw [← r.1.mk_rep]
      rw [Matrix.strongNumRadiusOrthograph_adj_mk] at hpr hrq
      let C := r.1.rep
      have hC_not : ¬ IsUnit C := Matrix.mem_nonInvertibleProjSet_iff_rep.mp r.2
      have hC_ne : C ≠ 0 := r.1.rep_ne_zero
      obtain ⟨c, α, β, z', w', hc, hz', hw', hzw', hsum', hC_eq, -⟩ :=
        singular_finTwo_rankOne_decomp hC_not hC_ne
      have hv'_ne : α • z' + β • w' ≠ 0 := norm_ne_zero_iff.mp (by
        have horth' : ⟪α • z', β • w'⟫_ℂ = 0 := by
          rw [inner_smul_left, inner_smul_right, hzw', mul_zero, mul_zero]
        have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth'
        simp only [← sq, norm_smul, hz', hw', mul_one] at h
        have h1 : ‖α • z' + β • w'‖ = 1 := norm_eq_one_of_sq (by linarith)
        rw [h1]; exact one_ne_zero)
      have hAC : matStrongNumRadiusOrth A (c • Matrix.rankOne ℂ z' (α • z' + β • w')) := by
        rw [← hC_eq]; exact matStrongNumRadiusOrth_iff.mpr hpr.2.1
      have hBC : matStrongNumRadiusOrth B (c • Matrix.rankOne ℂ z' (α • z' + β • w')) := by
        rw [← hC_eq]; exact matStrongNumRadiusOrth_iff.mpr hrq.2.2
      have hz'e₀ : ⟪z', e₀⟫_ℂ = 0 := rankOne_self_strongOrth_imp_inner_eq_zero he₀ hc hv'_ne hAC
      have hz'u : ⟪z', u⟫_ℂ = 0 := rankOne_self_strongOrth_imp_inner_eq_zero hu hc hv'_ne hBC
      have hnorm_e₁z' : ‖⟪e₁, z'⟫_ℂ‖ = 1 := by
        have h := orthonormal_finTwo_norm_sq_sum he₀ he₁ he₀₁ z'
        rw [hz', one_pow, norm_inner_symm e₀ z', hz'e₀, norm_zero,
          zero_pow (by decide : 2 ≠ 0), zero_add] at h
        exact norm_eq_one_of_sq h
      have hz'_eq : z' = ⟪e₁, z'⟫_ℂ • e₁ := eq_smul_of_norm_inner_eq_one he₁ hz' hnorm_e₁z'
      rw [hz'_eq, inner_smul_left, mul_eq_zero] at hz'u
      have he₁u0 := hz'u.resolve_left (star_ne_zero.mpr (norm_ne_zero_iff.mp (by
        rw [hnorm_e₁z']; exact one_ne_zero)))
      rw [he₁u] at he₁u0
      norm_num at he₁u0
    · intro r₁ r₂ ⟨hp1, h12, h2q⟩
      have unitize : ∀ s : Matrix.nonInvertibleProjSet ℂ (Fin 2),
          ∃ (M : ComplexMat 2) (hnot : ¬ IsUnit M) (hne : M ≠ 0), ‖M‖ = 1 ∧
            (⟨Projectivization.mk ℂ M hne,
              (Matrix.mem_nonInvertibleProjSet_mk _).mpr hnot⟩ :
              Matrix.nonInvertibleProjSet ℂ (Fin 2)) = s := by
        intro s
        have hs_ne : s.1.rep ≠ 0 := s.1.rep_ne_zero
        have hs_not : ¬ IsUnit s.1.rep := Matrix.mem_nonInvertibleProjSet_iff_rep.mp s.2
        have hsn_pos : 0 < ‖s.1.rep‖ := norm_pos_iff.mpr hs_ne
        let sc : ℂ := ((‖s.1.rep‖ : ℝ)⁻¹ : ℂ)
        have hsc_ne : sc ≠ 0 := by
          dsimp only [sc]
          exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hsn_pos.ne')
        let M : ComplexMat 2 := sc • s.1.rep
        have hM_not : ¬ IsUnit M := fun huM ↦ hs_not (by
          have hu' : IsUnit (Units.mk0 ((‖s.1.rep‖ : ℝ) : ℂ)
              (Complex.ofReal_ne_zero.mpr hsn_pos.ne') • M) :=
            huM.smul (Units.mk0 ((‖s.1.rep‖ : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr hsn_pos.ne'))
          dsimp only [M, sc] at hu'
          rwa [Units.smul_def, Units.val_mk0, smul_smul,
            mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hsn_pos.ne'), one_smul] at hu')
        have hM_norm : ‖M‖ = 1 := by
          dsimp only [M, sc]
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsn_pos.le,
            inv_mul_cancel₀ hsn_pos.ne']
        have hM_ne : M ≠ 0 := smul_ne_zero hsc_ne hs_ne
        have hmk : (⟨Projectivization.mk ℂ M hM_ne,
            (Matrix.mem_nonInvertibleProjSet_mk _).mpr hM_not⟩ :
            Matrix.nonInvertibleProjSet ℂ (Fin 2)) = s := by
          apply Subtype.ext
          rw [← s.1.mk_rep, Projectivization.mk_eq_mk_iff]
          exact ⟨Units.mk0 sc hsc_ne, rfl⟩
        exact ⟨M, hM_not, hM_ne, hM_norm, hmk⟩
      obtain ⟨C₁, hC₁_not, hC₁_ne, hC₁_norm, hmk₁⟩ := unitize r₁
      obtain ⟨C₂, hC₂_not, hC₂_ne, hC₂_norm, hmk₂⟩ := unitize r₂
      rw [← hmk₁] at hp1 h12
      rw [← hmk₂] at h12 h2q
      rw [matStrongNINumRadiusGraph_eq, SimpleGraph.comap_adj] at hp1 h12 h2q
      dsimp only [Function.Embedding.coe_subtype, p, q] at hp1 h12 h2q
      rw [Matrix.strongNumRadiusOrthograph_adj_mk] at hp1 h12 h2q
      have hAC₁ : matMutualStrongNumRadiusOrth A C₁ := matMutualStrongNumRadiusOrth_iff.mpr hp1.2
      have hC₁C₂ : matMutualStrongNumRadiusOrth C₁ C₂ := matMutualStrongNumRadiusOrth_iff.mpr h12.2
      have hC₂B : matMutualStrongNumRadiusOrth C₂ B := matMutualStrongNumRadiusOrth_iff.mpr h2q.2
      by_cases hC₁_sq : C₁ ^ 2 = 0
      · by_cases hC₂_sq : C₂ ^ 2 = 0
        · obtain ⟨c₁, w₁, z₁, hc₁, hw₁, hz₁, hwz₁, hC₁_eq⟩ :=
            matTwo_sq_eq_zero_rankOne_decomp hC₁_ne hC₁_sq
          obtain ⟨c₂, w₂, z₂, hc₂, hw₂, hz₂, -, hC₂_eq⟩ :=
            matTwo_sq_eq_zero_rankOne_decomp hC₂_ne hC₂_sq
          have hz₁_ne : z₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₁]; exact one_ne_zero)
          have hz₂_ne : z₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₂]; exact one_ne_zero)
          have hw₁e₀ : ⟪w₁, e₀⟫_ℂ = 0 := by
            rw [hC₁_eq] at hAC₁
            exact rankOne_self_strongOrth_imp_inner_eq_zero he₀ hc₁ hz₁_ne
              (matStrongNumRadiusOrth_iff.mpr (matMutualStrongNumRadiusOrth_iff.mp hAC₁).1)
          have hw₂u : ⟪w₂, u⟫_ℂ = 0 := by
            rw [hC₂_eq] at hC₂B
            exact rankOne_self_strongOrth_imp_inner_eq_zero hu hc₂ hz₂_ne
              (matStrongNumRadiusOrth_iff.mpr (matMutualStrongNumRadiusOrth_iff.mp hC₂B).2)
          have hnorm_e₁w₁ : ‖⟪e₁, w₁⟫_ℂ‖ = 1 := by
            have h := orthonormal_finTwo_norm_sq_sum he₀ he₁ he₀₁ w₁
            rw [hw₁, one_pow, norm_inner_symm e₀ w₁, hw₁e₀, norm_zero,
              zero_pow (by decide : 2 ≠ 0), zero_add] at h
            exact norm_eq_one_of_sq h
          have hw₁_eq : w₁ = ⟪e₁, w₁⟫_ℂ • e₁ := eq_smul_of_norm_inner_eq_one he₁ hw₁ hnorm_e₁w₁
          have hz₁e₁ : ⟪z₁, e₁⟫_ℂ = 0 := by
            rw [hw₁_eq, inner_smul_left, mul_eq_zero] at hwz₁
            exact inner_eq_zero_symm.mpr (hwz₁.resolve_left (star_ne_zero.mpr (norm_ne_zero_iff.mp
              (by rw [hnorm_e₁w₁]; exact one_ne_zero))))
          have hnorm_e₀z₁ : ‖⟪e₀, z₁⟫_ℂ‖ = 1 := by
            have h := orthonormal_finTwo_norm_sq_sum he₀ he₁ he₀₁ z₁
            rw [hz₁, one_pow, norm_inner_symm e₁ z₁, hz₁e₁, norm_zero,
              zero_pow (by decide : 2 ≠ 0), add_zero] at h
            exact norm_eq_one_of_sq h
          have hz₁_eq : z₁ = ⟪e₀, z₁⟫_ℂ • e₀ := eq_smul_of_norm_inner_eq_one he₀ hz₁ hnorm_e₀z₁
          have h12' :
              matStrongNumRadiusOrth (Matrix.rankOne ℂ e₁ e₀) (Matrix.rankOne ℂ w₂ z₂) := by
            have h := (matMutualStrongNumRadiusOrth_iff.mp hC₁C₂).1
            rw [hC₁_eq, hC₂_eq, hw₁_eq, hz₁_eq, rankOne_smul_left, rankOne_smul_right,
              smul_smul, smul_smul] at h
            have hsc1 : c₁ * ⟪e₁, w₁⟫_ℂ * star ⟪e₀, z₁⟫_ℂ ≠ 0 :=
              mul_ne_zero
                (mul_ne_zero hc₁ (norm_ne_zero_iff.mp (by rw [hnorm_e₁w₁]; exact one_ne_zero)))
                (star_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hnorm_e₀z₁]; exact one_ne_zero)))
            rw [Matrix.isStrongNumericalRadiusOrthogonal_smul_left_iff hsc1,
              Matrix.isStrongNumericalRadiusOrthogonal_smul_right_iff hc₂] at h
            exact matStrongNumRadiusOrth_iff.mpr h
          rw [matStrongNumRadiusOrth_iff,
            ← Matrix.isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff,
            Matrix.toEuclideanCLM_rankOne] at h12'
          have hle := (ContinuousLinearMap.isStrongNumericalRadiusOrthogonal_rankOne_iff_norm_le
            he₁ he₀ (inner_eq_zero_symm.mpr he₀₁) _).mp h12' |>.2
          rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_rankOne,
            Matrix.toEuclideanCLM_rankOne, InnerProductSpace.rankOne_apply,
            InnerProductSpace.rankOne_apply, norm_smul, norm_smul, hz₂, mul_one, mul_one] at hle
          have hw₂_sq : ‖⟪w₂, e₁⟫_ℂ‖ ^ 2 + ‖⟪w₂, e₀⟫_ℂ‖ ^ 2 = 1 := by
            have h := orthonormal_finTwo_norm_sq_sum he₁ he₀ (inner_eq_zero_symm.mpr he₀₁) w₂
            rwa [hw₂, one_pow, norm_inner_symm e₁ w₂, norm_inner_symm e₀ w₂] at h
          have hw₂u_eq : (4 / 5 : ℂ) * ⟪w₂, e₀⟫_ℂ + (3 / 5 : ℂ) * ⟪w₂, e₁⟫_ℂ = 0 := by
            have h := orthonormal_finTwo_expand he₀ he₁ he₀₁ w₂
            have hinner : ⟪w₂, u⟫_ℂ =
                (4 / 5 : ℂ) * ⟪w₂, e₀⟫_ℂ + (3 / 5 : ℂ) * ⟪w₂, e₁⟫_ℂ := by
              conv_lhs => rw [h]
              rw [inner_add_left, inner_smul_left, inner_smul_left, he₀u, he₁u,
                inner_conj_symm w₂ e₀, inner_conj_symm w₂ e₁]
              push_cast; ring
            rw [hw₂u] at hinner
            exact hinner.symm
          have hnorm_eq : (4 / 5 : ℝ) * ‖⟪w₂, e₀⟫_ℂ‖ = (3 / 5 : ℝ) * ‖⟪w₂, e₁⟫_ℂ‖ := by
            have h1 : (4 / 5 : ℂ) * ⟪w₂, e₀⟫_ℂ = -((3 / 5 : ℂ) * ⟪w₂, e₁⟫_ℂ) :=
              eq_neg_of_add_eq_zero_left hw₂u_eq
            have h2 := congrArg norm h1
            simp only [norm_neg, norm_mul] at h2
            simpa only [show ‖(4 / 5 : ℂ)‖ = (4 / 5 : ℝ) by norm_num,
              show ‖(3 / 5 : ℂ)‖ = (3 / 5 : ℝ) by norm_num] using h2
          nlinarith [norm_nonneg ⟪w₂, e₀⟫_ℂ, norm_nonneg ⟪w₂, e₁⟫_ℂ]
        · exact no_path3_rankOne_self_NI2_NI1 he₀ hu he₀u_ne
            hC₁_sq hC₁_norm hC₂_not hC₂_sq hC₂_norm hAC₁ hC₁C₂ hC₂B
      · by_cases hC₂_sq : C₂ ^ 2 = 0
        · have hBC₂ : matMutualStrongNumRadiusOrth B C₂ := by
            rw [matMutualStrongNumRadiusOrth_iff] at hC₂B ⊢; exact ⟨hC₂B.2, hC₂B.1⟩
          have hC₂C₁ : matMutualStrongNumRadiusOrth C₂ C₁ := by
            rw [matMutualStrongNumRadiusOrth_iff] at hC₁C₂ ⊢; exact ⟨hC₁C₂.2, hC₁C₂.1⟩
          have hC₁A : matMutualStrongNumRadiusOrth C₁ A := by
            rw [matMutualStrongNumRadiusOrth_iff] at hAC₁ ⊢; exact ⟨hAC₁.2, hAC₁.1⟩
          have hue₀_ne : ⟪u, e₀⟫_ℂ ≠ 0 := by
            rw [← inner_conj_symm u e₀, he₀u]; norm_num
          exact no_path3_rankOne_self_NI2_NI1 hu he₀ hue₀_ne
            hC₂_sq hC₂_norm hC₁_not hC₁_sq hC₁_norm hBC₂ hC₂C₁ hC₁A
        · obtain ⟨ω₁, z₁, hω₁, hz₁, hC₁_eq, hz₁e₀⟩ :=
            matNI1_rankOne_self_of_mutual_rankOne_self he₀ hC₁_not hC₁_sq hC₁_norm hAC₁
          have hBC₂ : matMutualStrongNumRadiusOrth B C₂ := by
            rw [matMutualStrongNumRadiusOrth_iff] at hC₂B ⊢; exact ⟨hC₂B.2, hC₂B.1⟩
          obtain ⟨ω₂, z₂, hω₂, hz₂, hC₂_eq, hz₂u⟩ :=
            matNI1_rankOne_self_of_mutual_rankOne_self hu hC₂_not hC₂_sq hC₂_norm hBC₂
          have hω₁_ne : ω₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hω₁]; exact one_ne_zero)
          have hω₂_ne : ω₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hω₂]; exact one_ne_zero)
          have hz₂_ne : z₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₂]; exact one_ne_zero)
          have h12' :
              matStrongNumRadiusOrth (Matrix.rankOne ℂ z₁ z₁) (ω₂ • Matrix.rankOne ℂ z₂ z₂) := by
            have h := (matMutualStrongNumRadiusOrth_iff.mp hC₁C₂).1
            rw [hC₁_eq, hC₂_eq, Matrix.isStrongNumericalRadiusOrthogonal_smul_left_iff hω₁_ne] at h
            exact matStrongNumRadiusOrth_iff.mpr h
          have hz₂z₁ : ⟪z₂, z₁⟫_ℂ = 0 :=
            rankOne_self_strongOrth_imp_inner_eq_zero hz₁ hω₂_ne hz₂_ne h12'
          have hnorm_e₀z₂ : ‖⟪e₀, z₂⟫_ℂ‖ = 1 := by
            have h := orthonormal_finTwo_norm_sq_sum he₀ hz₁ (inner_eq_zero_symm.mpr hz₁e₀) z₂
            rw [hz₂, one_pow, norm_inner_symm z₁ z₂, hz₂z₁, norm_zero,
              zero_pow (by decide : 2 ≠ 0), add_zero] at h
            exact norm_eq_one_of_sq h
          have hz₂_eq : z₂ = ⟪e₀, z₂⟫_ℂ • e₀ := eq_smul_of_norm_inner_eq_one he₀ hz₂ hnorm_e₀z₂
          rw [hz₂_eq, inner_smul_left, mul_eq_zero] at hz₂u
          exact he₀u_ne (hz₂u.resolve_left (star_ne_zero.mpr (norm_ne_zero_iff.mp (by
            rw [hnorm_e₀z₂]; exact one_ne_zero))))

end GraphResults

end Papers.arxiv_2610_33422
