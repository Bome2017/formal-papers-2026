module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Huy Chieu, Nguyen Thi Quynh Trang, and Nguyen Thi Hai Yen, "Revisiting the Constant-Rank
Constraint Qualification for Second-Order Cone Programs", arXiv:2604.00365 (v1),
https://arxiv.org/abs/2604.00365. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_00365.ConeGeometry

/-!
# SOCP Feasible Sets and Constraint Qualification Definitions (`arXiv:2604.00365`, Section 2)

Feasible sets, linearized tangent cones, normal-cone images, lineality spaces, nondegeneracy,
Robinson's constraint qualification (RCQ), the metric subregularity constraint qualification (MSCQ),
the facial constant rank (FCR) property, and the constant rank constraint qualification (CRCQ) for
second-order cone systems $g(x) \in \mathcal{Q}(E)$, supporting Chieu, Trang, and Yen, *"Revisiting
the Constant-Rank Constraint Qualification for Second-Order Cone Programs"* (`arXiv:2604.00365`).

## Main declarations

- **Feasible set, normal-cone image, linearized cone, and lineality space**:
  `Papers.«arxiv-2604.00365».socFeasibleSet`,
  `Papers.«arxiv-2604.00365».isClosed_socFeasibleSet_of_continuous`,
  `Papers.«arxiv-2604.00365».convex_socFeasibleSet_affine`,
  `Papers.«arxiv-2604.00365».socLinearizedCone`,
  `Papers.«arxiv-2604.00365».socLinearizedCone_interior`,
  `Papers.«arxiv-2604.00365».socLinearizedCone_zero`,
  `Papers.«arxiv-2604.00365».socLinearizedCone_boundary`,
  `Papers.«arxiv-2604.00365».socNormalConeImage`,
  `Papers.«arxiv-2604.00365».socLinealitySpace`,
  `Papers.«arxiv-2604.00365».socLinealitySpace_interior`,
  `Papers.«arxiv-2604.00365».socLinealitySpace_zero`,
  `Papers.«arxiv-2604.00365».socLinealitySpace_boundary`.
- **Constraint qualifications**:
  `Papers.«arxiv-2604.00365».socNonDegenerate`,
  `Papers.«arxiv-2604.00365».socNonDegenerate_of_mem_interior`,
  `Papers.«arxiv-2604.00365».socNonDegenerate_zero_iff`,
  `Papers.«arxiv-2604.00365».socNonDegenerate_boundary_iff`,
  `Papers.«arxiv-2604.00365».socRCQ`, `Papers.«arxiv-2604.00365».socMSCQ`,
  `Papers.«arxiv-2604.00365».socHasFCR`,
  `Papers.«arxiv-2604.00365».socHasFCR_of_notMem`, `Papers.«arxiv-2604.00365».socHasCRCQ`.

## Source correspondence

- `2CTY_2026Mar29_Submision.tex` Section 2 (Preliminaries):
  feasible set $\Omega$, nondegeneracy, RCQ, MSCQ, $L_\Omega(\bar x)$ (`socLinearizedCone` and its
  three-branch representation), `\eqref{setHx}` (`socNormalConeImage`), FCR (`socHasFCR`), and CRCQ
  (`socHasCRCQ`).
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2604_00365

/-! ### 1. Feasible Set, Linearized Cone, and Normal-Cone Image -/

section FeasibleSet

/-- The feasible set $\Omega := \{x \in X \mid g(x) \in \mathcal{Q}(E)\}$ of a second-order cone
constraint `g : X → WithLp 2 (ℝ × E)`. -/
def socFeasibleSet {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : X → WithLp 2 (ℝ × E)) : Set X :=
  {x | g x ∈ ProperCone.secondOrderCone E}

lemma socFeasibleSet_def {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : X → WithLp 2 (ℝ × E)) :
    socFeasibleSet g = {x | g x ∈ ProperCone.secondOrderCone E} := rfl

@[simp, grind =] lemma mem_socFeasibleSet_iff {X E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : X → WithLp 2 (ℝ × E)} {x : X} :
    x ∈ socFeasibleSet g ↔ g x ∈ ProperCone.secondOrderCone E := Iff.rfl

/-- For any continuous constraint mapping `g`, `socFeasibleSet g` is closed. -/
theorem isClosed_socFeasibleSet_of_continuous {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : X → WithLp 2 (ℝ × E)} (hg : Continuous g) :
    IsClosed (socFeasibleSet g) :=
  (ProperCone.secondOrderCone E).isClosed.preimage hg

/-- For any affine constraint `x ↦ A x + b`, `socFeasibleSet (fun x ↦ A x + b)` is convex. -/
theorem convex_socFeasibleSet_affine {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : X →L[ℝ] WithLp 2 (ℝ × E)) (b : WithLp 2 (ℝ × E)) :
    Convex ℝ (socFeasibleSet fun x ↦ A x + b) := by
  intro x hx y hy u v hu hv huv
  rw [mem_socFeasibleSet_iff] at hx hy ⊢
  have hcomb : A (u • x + v • y) + b = u • (A x + b) + v • (A y + b) := by
    rw [map_add, map_smul, map_smul]
    calc u • A x + v • A y + b
        = u • A x + v • A y + (u + v) • b := by rw [huv, one_smul]
      _ = u • (A x + b) + v • (A y + b) := by simp only [add_smul, smul_add]; abel
  rw [hcomb]
  exact (ProperCone.secondOrderCone E).convex hx hy hu hv huv

end FeasibleSet

section Linearized

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linearized tangent cone $L_\Omega(\bar x) := \{d \in X \mid \nabla g(\bar x) d \in
T_{\mathcal{Q}(E)}(g(\bar x))\}$. -/
noncomputable def socLinearizedCone (g : X → WithLp 2 (ℝ × E)) (xBar : X) : Set X :=
  {d | fderiv ℝ g xBar d ∈
    posTangentConeAt (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) (g xBar)}

lemma socLinearizedCone_def (g : X → WithLp 2 (ℝ × E)) (xBar : X) :
    socLinearizedCone g xBar = {d | fderiv ℝ g xBar d ∈
      posTangentConeAt (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) (g xBar)} := rfl

@[simp, grind =] lemma mem_socLinearizedCone_iff {g : X → WithLp 2 (ℝ × E)} {xBar d : X} :
    d ∈ socLinearizedCone g xBar ↔
      fderiv ℝ g xBar d ∈
        posTangentConeAt (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) (g xBar) :=
  Iff.rfl

/-- When `g xBar` lies in the interior of `ProperCone.secondOrderCone E`, the linearized tangent
cone `socLinearizedCone g xBar` is the entire space `Set.univ`. -/
theorem socLinearizedCone_interior {g : X → WithLp 2 (ℝ × E)} {xBar : X}
    (h : g xBar ∈ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))) :
    socLinearizedCone g xBar = Set.univ := by
  ext d; simp [posTangentConeAt_secondOrderCone_interior h]

/-- When `g xBar = 0`, the linearized tangent cone `socLinearizedCone g xBar` equals
`{d | fderiv ℝ g xBar d ∈ ProperCone.secondOrderCone E}`. -/
theorem socLinearizedCone_zero {g : X → WithLp 2 (ℝ × E)} {xBar : X} (h : g xBar = 0) :
    socLinearizedCone g xBar = {d | fderiv ℝ g xBar d ∈ ProperCone.secondOrderCone E} := by
  ext d; simp [h, posTangentConeAt_secondOrderCone_zero]

/-- At a nonzero boundary point `g xBar ∈ socNonzeroBoundary E` where `g` is differentiable,
`socLinearizedCone g xBar` equals `{d | 0 ≤ fderiv ℝ (ProperCone.socEigenMin ∘ g) xBar d}`. -/
theorem socLinearizedCone_boundary [CompleteSpace E] {g : X → WithLp 2 (ℝ × E)} {xBar : X}
    (hg : DifferentiableAt ℝ g xBar) (h : g xBar ∈ socNonzeroBoundary E) :
    socLinearizedCone g xBar =
      {d | 0 ≤ fderiv ℝ (fun x ↦ ProperCone.socEigenMin (g x)) xBar d} := by
  have hy_snd := snd_ne_zero_of_mem_socNonzeroBoundary h
  have hcomp : fderiv ℝ (fun x ↦ ProperCone.socEigenMin (g x)) xBar =
      (fderiv ℝ (ProperCone.socEigenMin (E := E)) (g xBar)).comp (fderiv ℝ g xBar) :=
    fderiv_comp xBar (hasStrictFDerivAt_socEigenMin hy_snd).differentiableAt hg
  ext d
  rw [mem_socLinearizedCone_iff, posTangentConeAt_secondOrderCone_boundary h, Set.mem_ofPred_eq,
    Set.mem_ofPred_eq, hcomp, ContinuousLinearMap.comp_apply]
  have hadj : -((g xBar).fst)⁻¹ * ⟪socReflected (g xBar), fderiv ℝ g xBar d⟫_ℝ =
      fderiv ℝ (ProperCone.socEigenMin (E := E)) (g xBar) (fderiv ℝ g xBar d) := by
    have h1 := ContinuousLinearMap.adjoint_inner_left
      (fderiv ℝ (ProperCone.socEigenMin (E := E)) (g xBar)) (fderiv ℝ g xBar d) (1 : ℝ)
    rw [fderiv_socEigenMin_adjoint_one_of_mem_socNonzeroBoundary h, inner_smul_left] at h1
    simpa [RCLike.inner_apply, RCLike.conj_to_real, real_inner_comm] using h1
  have hpos : 0 < (g xBar).fst := fst_pos_of_mem_socNonzeroBoundary h
  have hinv_pos : 0 < ((g xBar).fst)⁻¹ := inv_pos.mpr hpos
  constructor
  · intro hle
    rw [← hadj, neg_mul]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hinv_pos.le hle)
  · intro hge
    rw [← hadj] at hge
    have hmul := mul_nonpos_of_nonneg_of_nonpos hpos.le (neg_nonpos.mpr hge)
    rwa [neg_mul, neg_neg, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

end Linearized

section NormalImage

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The normal-cone image $H(\bar x) := \nabla g(\bar x)^* [N_{\mathcal{Q}(E)}(g(\bar x))]$. -/
noncomputable def socNormalConeImage (g : X → WithLp 2 (ℝ × E)) (xBar : X) : Set X :=
  (fderiv ℝ g xBar).adjoint ''
    VariationalAnalysis.innerLimitingNormalCone
      (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) (g xBar)

lemma socNormalConeImage_def (g : X → WithLp 2 (ℝ × E)) (xBar : X) :
    socNormalConeImage g xBar = (fderiv ℝ g xBar).adjoint ''
      VariationalAnalysis.innerLimitingNormalCone
        (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) (g xBar) := rfl

@[simp, grind =] lemma mem_socNormalConeImage_iff {g : X → WithLp 2 (ℝ × E)} {xBar v : X} :
    v ∈ socNormalConeImage g xBar ↔
      ∃ y ∈ VariationalAnalysis.innerLimitingNormalCone
        (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) (g xBar),
        (fderiv ℝ g xBar).adjoint y = v := Iff.rfl

end NormalImage

/-! ### 2. Lineality Space and Nondegeneracy -/

section LinealityAndNonDegeneracy

/-- The lineality space $\mathrm{lin}(T_{\mathcal{Q}(E)}(y)) = T_{\mathcal{Q}(E)}(y) \cap
(-T_{\mathcal{Q}(E)}(y))$ as a submodule of `WithLp 2 (ℝ × E)`. -/
def socLinealitySpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : WithLp 2 (ℝ × E)) : Submodule ℝ (WithLp 2 (ℝ × E)) :=
  Submodule.span ℝ (posTangentConeAt (ProperCone.secondOrderCone E : Set _) y ∩
    -(posTangentConeAt (ProperCone.secondOrderCone E : Set _) y))

lemma socLinealitySpace_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : WithLp 2 (ℝ × E)) :
    socLinealitySpace y = Submodule.span ℝ
      (posTangentConeAt (ProperCone.secondOrderCone E : Set _) y ∩
        -(posTangentConeAt (ProperCone.secondOrderCone E : Set _) y)) := rfl

/-- At an interior point of `ProperCone.secondOrderCone E`, the lineality space is `⊤`. -/
theorem socLinealitySpace_interior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y : WithLp 2 (ℝ × E)}
    (hy : y ∈ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))) :
    socLinealitySpace y = ⊤ := by
  rw [socLinealitySpace_def, posTangentConeAt_secondOrderCone_interior hy, Set.neg_univ,
    Set.inter_univ, Submodule.span_univ]

/-- At the vertex `0`, the lineality space of `ProperCone.secondOrderCone E` is `⊥`. -/
theorem socLinealitySpace_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    socLinealitySpace (0 : WithLp 2 (ℝ × E)) = ⊥ := by
  rw [socLinealitySpace_def, posTangentConeAt_secondOrderCone_zero,
    ProperCone.isSalient_iff_inter_neg_eq_singleton.mp ProperCone.isSalient_secondOrderCone]
  simp

/-- At a nonzero boundary point `y ∈ socNonzeroBoundary E`, the lineality space equals the
orthogonal hyperplane `(ℝ ∙ socReflected y)ᗮ`. -/
theorem socLinealitySpace_boundary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y : WithLp 2 (ℝ × E)} (hy : y ∈ socNonzeroBoundary E) :
    socLinealitySpace y = (Submodule.span ℝ {socReflected y})ᗮ := by
  rw [socLinealitySpace_def, posTangentConeAt_secondOrderCone_boundary hy]
  have hinter : {x' : WithLp 2 (ℝ × E) | ⟪socReflected y, x'⟫_ℝ ≤ 0} ∩
      -{x' : WithLp 2 (ℝ × E) | ⟪socReflected y, x'⟫_ℝ ≤ 0} =
      ((Submodule.span ℝ {socReflected y})ᗮ : Set (WithLp 2 (ℝ × E))) := by
    ext x'
    simp only [Set.mem_inter_iff, Set.mem_neg, Set.mem_ofPred_eq, inner_neg_right, neg_nonpos,
      SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
      real_inner_comm x' (socReflected y)]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
  rw [hinter, Submodule.span_eq]

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The nondegeneracy condition at `xBar`: $\mathrm{Im}(\nabla g(\bar x)) +
\mathrm{lin}(T_{\mathcal{Q}(E)}(g(\bar x))) = \mathbb{R} \times E$. -/
def socNonDegenerate (g : X → WithLp 2 (ℝ × E)) (xBar : X) : Prop :=
  LinearMap.range (fderiv ℝ g xBar).toLinearMap ⊔ socLinealitySpace (g xBar) = ⊤

lemma socNonDegenerate_def (g : X → WithLp 2 (ℝ × E)) (xBar : X) :
    socNonDegenerate g xBar =
      (LinearMap.range (fderiv ℝ g xBar).toLinearMap ⊔ socLinealitySpace (g xBar) = ⊤) := rfl

@[simp, grind =] lemma socNonDegenerate_iff {g : X → WithLp 2 (ℝ × E)} {xBar : X} :
    socNonDegenerate g xBar ↔
      LinearMap.range (fderiv ℝ g xBar).toLinearMap ⊔ socLinealitySpace (g xBar) = ⊤ := Iff.rfl

/-- Nondegeneracy holds automatically whenever `g xBar` lies in the interior of
`ProperCone.secondOrderCone E`. -/
theorem socNonDegenerate_of_mem_interior (g : X → WithLp 2 (ℝ × E)) {xBar : X}
    (hx : g xBar ∈ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))) :
    socNonDegenerate g xBar := by
  rw [socNonDegenerate_iff, socLinealitySpace_interior hx, sup_top_eq]

/-- At the vertex `g xBar = 0`, nondegeneracy holds iff `fderiv ℝ g xBar` is surjective. -/
theorem socNonDegenerate_zero_iff (g : X → WithLp 2 (ℝ × E)) {xBar : X} (hx : g xBar = 0) :
    socNonDegenerate g xBar ↔ Function.Surjective (fderiv ℝ g xBar) := by
  rw [socNonDegenerate_iff, hx, socLinealitySpace_zero, sup_bot_eq,
    LinearMap.range_eq_top]
  rfl

/-- At a nonzero boundary point `g xBar ∈ socNonzeroBoundary E` (with `g` differentiable at
`xBar`), nondegeneracy holds iff `fderiv ℝ (fun x ↦ ProperCone.socEigenMin (g x)) xBar ≠ 0`. -/
theorem socNonDegenerate_boundary_iff [CompleteSpace E] {g : X → WithLp 2 (ℝ × E)} {xBar : X}
    (hg : DifferentiableAt ℝ g xBar) (hx : g xBar ∈ socNonzeroBoundary E) :
    socNonDegenerate g xBar ↔ fderiv ℝ (fun x ↦ ProperCone.socEigenMin (g x)) xBar ≠ 0 := by
  have hy_snd := snd_ne_zero_of_mem_socNonzeroBoundary hx
  have hcomp : fderiv ℝ (fun x ↦ ProperCone.socEigenMin (g x)) xBar =
      (fderiv ℝ (ProperCone.socEigenMin (E := E)) (g xBar)).comp (fderiv ℝ g xBar) :=
    fderiv_comp xBar (hasStrictFDerivAt_socEigenMin hy_snd).differentiableAt hg
  have hker_lin : LinearMap.ker (fderiv ℝ (ProperCone.socEigenMin (E := E)) (g xBar)).toLinearMap =
      socLinealitySpace (g xBar) := by
    rw [socLinealitySpace_boundary hx]
    ext z
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hadj : -((g xBar).fst)⁻¹ * ⟪z, socReflected (g xBar)⟫_ℝ =
        fderiv ℝ (ProperCone.socEigenMin (E := E)) (g xBar) z := by
      have h1 := ContinuousLinearMap.adjoint_inner_left
        (fderiv ℝ (ProperCone.socEigenMin (E := E)) (g xBar)) z (1 : ℝ)
      rw [fderiv_socEigenMin_adjoint_one_of_mem_socNonzeroBoundary hx, inner_smul_left,
        RCLike.conj_to_real] at h1
      simpa only [RCLike.inner_apply, RCLike.conj_to_real, mul_one, real_inner_comm] using h1
    have hpos_ne := (fst_pos_of_mem_socNonzeroBoundary hx).ne'
    have hinv_ne : ((g xBar).fst)⁻¹ ≠ 0 := inv_ne_zero hpos_ne
    rw [← hadj]
    simp [hinv_ne]
  rw [socNonDegenerate_iff, ← hker_lin]
  let L := fderiv ℝ (ProperCone.socEigenMin (E := E)) (g xBar)
  have hL_ne : L ≠ 0 := by
    intro h0
    have heval := DFunLike.congr_fun h0 (WithLp.toLp 2 (1, (0 : E)))
    have hderiv := (hasStrictFDerivAt_socEigenMin hy_snd).hasFDerivAt.fderiv
    dsimp [L] at heval
    rw [hderiv] at heval
    simp at heval
  have hL_surj : Function.Surjective L := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hL_ne
    exact fun r ↦ ⟨(r / L v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  constructor
  · intro hsup h0
    have hle : LinearMap.range (fderiv ℝ g xBar).toLinearMap ≤ LinearMap.ker L.toLinearMap := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      have hx0 := DFunLike.congr_fun h0 x
      rwa [hcomp, ContinuousLinearMap.comp_apply] at hx0
    have hsup' : LinearMap.ker L.toLinearMap = ⊤ := by
      rw [← hsup, sup_eq_right.mpr hle]
    obtain ⟨z, hz⟩ := hL_surj (1 : ℝ)
    have hmem : z ∈ LinearMap.ker L.toLinearMap := hsup' ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    change L z = 0 at hmem
    linarith
  · intro hne
    obtain ⟨d, hd⟩ := DFunLike.ne_iff.mp hne
    rw [hcomp, ContinuousLinearMap.comp_apply] at hd
    rw [eq_top_iff]
    intro z _
    let c : ℝ := L z / L (fderiv ℝ g xBar d)
    have hker : z - c • fderiv ℝ g xBar d ∈ LinearMap.ker L.toLinearMap := by
      rw [LinearMap.mem_ker]
      change L (z - c • fderiv ℝ g xBar d) = 0
      rw [map_sub, map_smul, smul_eq_mul]
      dsimp [c]
      rw [div_mul_cancel₀ _ hd, sub_self]
    have heq : z = c • fderiv ℝ g xBar d + (z - c • fderiv ℝ g xBar d) := by abel
    rw [heq]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ c (LinearMap.mem_range_self _ d)) hker

end LinealityAndNonDegeneracy

/-! ### 3. Robinson's Constraint Qualification and Metric Subregularity -/

section RCQDef

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Robinson constraint qualification (RCQ) at `xBar`:
$0 \in \mathrm{int}(g(\bar x) + \mathrm{Im}(\nabla g(\bar x)) - \mathcal{Q}(E))$. -/
def socRCQ (g : X → WithLp 2 (ℝ × E)) (xBar : X) : Prop :=
  (0 : WithLp 2 (ℝ × E)) ∈ interior
    {z | ∃ x : X, ∃ q ∈ ProperCone.secondOrderCone E, z = g xBar + fderiv ℝ g xBar x - q}

lemma socRCQ_def (g : X → WithLp 2 (ℝ × E)) (xBar : X) :
    socRCQ g xBar = ((0 : WithLp 2 (ℝ × E)) ∈ interior
      {z | ∃ x : X, ∃ q ∈ ProperCone.secondOrderCone E,
        z = g xBar + fderiv ℝ g xBar x - q}) := rfl

@[simp, grind =] lemma socRCQ_iff {g : X → WithLp 2 (ℝ × E)} {xBar : X} :
    socRCQ g xBar ↔ (0 : WithLp 2 (ℝ × E)) ∈ interior
      {z | ∃ x : X, ∃ q ∈ ProperCone.secondOrderCone E,
        z = g xBar + fderiv ℝ g xBar x - q} := Iff.rfl

end RCQDef

section MSCQDef

variable {X E : Type*} [NormedAddCommGroup X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The metric subregularity constraint qualification (MSCQ) at `xBar`:
`xBar ∈ Ω` and there exist `κ, r > 0` with `dist(x, Ω) ≤ κ * dist(g(x), 𝒬(E))`
for all `x ∈ closedBall xBar r`. -/
def socMSCQ (g : X → WithLp 2 (ℝ × E)) (xBar : X) : Prop :=
  xBar ∈ socFeasibleSet g ∧
    ∃ κ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar r,
      Metric.infDist x (socFeasibleSet g) ≤
        κ * Metric.infDist (g x) (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))

lemma socMSCQ_def (g : X → WithLp 2 (ℝ × E)) (xBar : X) :
    socMSCQ g xBar = (xBar ∈ socFeasibleSet g ∧
      ∃ κ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar r,
        Metric.infDist x (socFeasibleSet g) ≤
          κ * Metric.infDist (g x) (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))) := rfl

@[simp, grind =] lemma socMSCQ_iff {g : X → WithLp 2 (ℝ × E)} {xBar : X} :
    socMSCQ g xBar ↔ xBar ∈ socFeasibleSet g ∧
      ∃ κ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar r,
        Metric.infDist x (socFeasibleSet g) ≤
          κ * Metric.infDist (g x) (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) :=
  Iff.rfl

end MSCQDef

/-! ### 4. Facial Constant Rank (FCR) and CRCQ -/

section FCRAndCRCQ

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The facial constant rank (FCR) property for `g` at `xBar` via the natural reduction
`(\mathcal{U}, \mathcal{G}, \mathcal{C})`: on a neighborhood `V ∈ 𝓝 xBar` inside the reduction
domain, $\dim \nabla \mathcal{G}(x)^*(F^\perp)$ is constant across `x ∈ V` for every face
$F \unlhd \mathcal{C}$. -/
def socHasFCR (g : X → WithLp 2 (ℝ × E)) (xBar : X) : Prop :=
  (g xBar ∈ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) ∧
    ∃ V ∈ 𝓝 xBar, V ⊆ g ⁻¹' interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) ∧
      ∀ F : PointedCone ℝ (EuclideanSpace ℝ (Fin 0)), F.IsFaceOf ⊥ → ∀ x ∈ V,
        Module.finrank ℝ (Submodule.map
          (fderiv ℝ (fun _ : X ↦ (0 : EuclideanSpace ℝ (Fin 0))) x).adjoint.toLinearMap
          (Submodule.span ℝ (F : Set (EuclideanSpace ℝ (Fin 0))))ᗮ) =
        Module.finrank ℝ (Submodule.map
          (fderiv ℝ (fun _ : X ↦ (0 : EuclideanSpace ℝ (Fin 0))) xBar).adjoint.toLinearMap
          (Submodule.span ℝ (F : Set (EuclideanSpace ℝ (Fin 0))))ᗮ)) ∨
  (g xBar = 0 ∧
    ∃ V ∈ 𝓝 xBar,
      ∀ F : PointedCone ℝ (WithLp 2 (ℝ × E)),
        F.IsFaceOf (ProperCone.secondOrderCone E).toPointedCone → ∀ x ∈ V,
        Module.finrank ℝ (Submodule.map (fderiv ℝ g x).adjoint.toLinearMap
          (Submodule.span ℝ (F : Set (WithLp 2 (ℝ × E))))ᗮ) =
        Module.finrank ℝ (Submodule.map (fderiv ℝ g xBar).adjoint.toLinearMap
          (Submodule.span ℝ (F : Set (WithLp 2 (ℝ × E))))ᗮ)) ∨
  (g xBar ∈ socNonzeroBoundary E ∧
    ∃ V ∈ 𝓝 xBar, V ⊆ {x | (g x).snd ≠ 0} ∧
      ∀ F : PointedCone ℝ ℝ, F.IsFaceOf (PointedCone.positive ℝ ℝ) → ∀ x ∈ V,
        Module.finrank ℝ (Submodule.map
          (fderiv ℝ (fun y ↦ ProperCone.socEigenMin (g y)) x).adjoint.toLinearMap
          (Submodule.span ℝ (F : Set ℝ))ᗮ) =
        Module.finrank ℝ (Submodule.map
          (fderiv ℝ (fun y ↦ ProperCone.socEigenMin (g y)) xBar).adjoint.toLinearMap
          (Submodule.span ℝ (F : Set ℝ))ᗮ))

lemma socHasFCR_def (g : X → WithLp 2 (ℝ × E)) (xBar : X) :
    socHasFCR g xBar =
      ((g xBar ∈ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) ∧
        ∃ V ∈ 𝓝 xBar, V ⊆ g ⁻¹' interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) ∧
          ∀ F : PointedCone ℝ (EuclideanSpace ℝ (Fin 0)), F.IsFaceOf ⊥ → ∀ x ∈ V,
            Module.finrank ℝ (Submodule.map
              (fderiv ℝ (fun _ : X ↦ (0 : EuclideanSpace ℝ (Fin 0))) x).adjoint.toLinearMap
              (Submodule.span ℝ (F : Set (EuclideanSpace ℝ (Fin 0))))ᗮ) =
            Module.finrank ℝ (Submodule.map
              (fderiv ℝ (fun _ : X ↦ (0 : EuclideanSpace ℝ (Fin 0))) xBar).adjoint.toLinearMap
              (Submodule.span ℝ (F : Set (EuclideanSpace ℝ (Fin 0))))ᗮ)) ∨
      (g xBar = 0 ∧
        ∃ V ∈ 𝓝 xBar,
          ∀ F : PointedCone ℝ (WithLp 2 (ℝ × E)),
            F.IsFaceOf (ProperCone.secondOrderCone E).toPointedCone → ∀ x ∈ V,
            Module.finrank ℝ (Submodule.map (fderiv ℝ g x).adjoint.toLinearMap
              (Submodule.span ℝ (F : Set (WithLp 2 (ℝ × E))))ᗮ) =
            Module.finrank ℝ (Submodule.map (fderiv ℝ g xBar).adjoint.toLinearMap
              (Submodule.span ℝ (F : Set (WithLp 2 (ℝ × E))))ᗮ)) ∨
      (g xBar ∈ socNonzeroBoundary E ∧
        ∃ V ∈ 𝓝 xBar, V ⊆ {x | (g x).snd ≠ 0} ∧
          ∀ F : PointedCone ℝ ℝ, F.IsFaceOf (PointedCone.positive ℝ ℝ) → ∀ x ∈ V,
            Module.finrank ℝ (Submodule.map
              (fderiv ℝ (fun y ↦ ProperCone.socEigenMin (g y)) x).adjoint.toLinearMap
              (Submodule.span ℝ (F : Set ℝ))ᗮ) =
            Module.finrank ℝ (Submodule.map
              (fderiv ℝ (fun y ↦ ProperCone.socEigenMin (g y)) xBar).adjoint.toLinearMap
              (Submodule.span ℝ (F : Set ℝ))ᗮ))) := rfl

lemma socHasFCR_iff {g : X → WithLp 2 (ℝ × E)} {xBar : X} :
    socHasFCR g xBar ↔
      (g xBar ∈ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) ∧
        ∃ V ∈ 𝓝 xBar, V ⊆ g ⁻¹' interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) ∧
          ∀ F : PointedCone ℝ (EuclideanSpace ℝ (Fin 0)), F.IsFaceOf ⊥ → ∀ x ∈ V,
            Module.finrank ℝ (Submodule.map
              (fderiv ℝ (fun _ : X ↦ (0 : EuclideanSpace ℝ (Fin 0))) x).adjoint.toLinearMap
              (Submodule.span ℝ (F : Set (EuclideanSpace ℝ (Fin 0))))ᗮ) =
            Module.finrank ℝ (Submodule.map
              (fderiv ℝ (fun _ : X ↦ (0 : EuclideanSpace ℝ (Fin 0))) xBar).adjoint.toLinearMap
              (Submodule.span ℝ (F : Set (EuclideanSpace ℝ (Fin 0))))ᗮ)) ∨
      (g xBar = 0 ∧
        ∃ V ∈ 𝓝 xBar,
          ∀ F : PointedCone ℝ (WithLp 2 (ℝ × E)),
            F.IsFaceOf (ProperCone.secondOrderCone E).toPointedCone → ∀ x ∈ V,
            Module.finrank ℝ (Submodule.map (fderiv ℝ g x).adjoint.toLinearMap
              (Submodule.span ℝ (F : Set (WithLp 2 (ℝ × E))))ᗮ) =
            Module.finrank ℝ (Submodule.map (fderiv ℝ g xBar).adjoint.toLinearMap
              (Submodule.span ℝ (F : Set (WithLp 2 (ℝ × E))))ᗮ)) ∨
      (g xBar ∈ socNonzeroBoundary E ∧
        ∃ V ∈ 𝓝 xBar, V ⊆ {x | (g x).snd ≠ 0} ∧
          ∀ F : PointedCone ℝ ℝ, F.IsFaceOf (PointedCone.positive ℝ ℝ) → ∀ x ∈ V,
            Module.finrank ℝ (Submodule.map
              (fderiv ℝ (fun y ↦ ProperCone.socEigenMin (g y)) x).adjoint.toLinearMap
              (Submodule.span ℝ (F : Set ℝ))ᗮ) =
            Module.finrank ℝ (Submodule.map
              (fderiv ℝ (fun y ↦ ProperCone.socEigenMin (g y)) xBar).adjoint.toLinearMap
              (Submodule.span ℝ (F : Set ℝ))ᗮ)) := Iff.rfl

/-- An infeasible point `xBar ∉ socFeasibleSet g` cannot satisfy `socHasFCR g xBar`. -/
theorem socHasFCR_of_notMem {g : X → WithLp 2 (ℝ × E)} {xBar : X}
    (hx : xBar ∉ socFeasibleSet g) : ¬ socHasFCR g xBar := by
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  · exact hx (mem_socFeasibleSet_iff.mpr (interior_subset h))
  · exact hx (by rw [mem_socFeasibleSet_iff, h]; exact (ProperCone.secondOrderCone E).zero_mem)
  · exact hx (mem_socFeasibleSet_iff.mpr (socNonzeroBoundary_subset h))

/-- The constant rank constraint qualification (CRCQ) at `xBar`: FCR holds at `xBar` and the
normal-cone image $H(\bar x)$ is closed. -/
def socHasCRCQ (g : X → WithLp 2 (ℝ × E)) (xBar : X) : Prop :=
  socHasFCR g xBar ∧ IsClosed (socNormalConeImage g xBar)

lemma socHasCRCQ_def (g : X → WithLp 2 (ℝ × E)) (xBar : X) :
    socHasCRCQ g xBar = (socHasFCR g xBar ∧ IsClosed (socNormalConeImage g xBar)) := rfl

@[simp, grind =] lemma socHasCRCQ_iff {g : X → WithLp 2 (ℝ × E)} {xBar : X} :
    socHasCRCQ g xBar ↔ socHasFCR g xBar ∧ IsClosed (socNormalConeImage g xBar) := Iff.rfl

end FCRAndCRCQ

end Papers.arxiv_2604_00365
