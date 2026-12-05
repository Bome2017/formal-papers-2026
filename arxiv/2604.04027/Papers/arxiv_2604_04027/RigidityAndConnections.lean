module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Cao, Lihua Xie, "Element-based
   Formation Control: a Unified Perspective from Continuum Mechanics", arXiv:2604.04027 (v1),
   https://arxiv.org/abs/2604.04027v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Geometry.Euclidean.RigidMotion
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2604_04027.Defs
public import Papers.arxiv_2604_04027.EquilibriaAndInvariance

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Infinitesimal Rigidity and Connections with Classical Formation Control

Connections between element-based continuum formation control and classical displacement-,
distance-, bearing-, angle-, and ratio-of-distance (RoD) control (`arXiv:2604.04027v1`,
Sec. IV-C), proved under standard Lean axioms.

## Main declarations

- **Connectivity and infinitesimal rigidity**: `commGraph_connected`,
  `isInfinitesimallyRigid_commGraph`, `orthogLineProj`, `IsInfinitesimalBearingFlex`,
  `IsInfinitesimallyBearingRigid`, `isInfinitesimallyBearingRigid_commGraph`,
  `angleCosDeriv`, `angleCosDerivCLM`, `hasFDerivAt_angleCos`, `IsInfinitesimalAngleFlex`,
  `IsInfinitesimallyAngleRigid`, `isInfinitesimallyAngleRigid_commGraph`, `rodSqDeriv`,
  `rodSqDerivCLM`, `hasFDerivAt_rodSq`, `IsInfinitesimalRoDFlex`, `IsInfinitesimallyRoDRigid`,
  `isInfinitesimallyRoDRigid_commGraph`.
- **Rigidity connections**: `shapeStiffness`, `edgeDispError`,
  `psiT_deformationGrad_eq_sum_shapeStiffness`, `norm_greenStVenant_le_of_psiTR`,
  `tendsto_greenStVenant_zero_of_tendsto_psiTR_zero`,
  `dist_sq_sub_eq_greenStVenant_deformationGrad`,
  `orthogProjMatrix`, `norm_orthogLineProj_sub_sq_eq_deviatoric`, `deviatoricCauchyGreen`,
  `angleErrorFirstOrder`, `angleErrorFirstOrder_of_inner_eq_zero`,
  `isLittleO_angleCos_rightCauchyGreen`, `rodErrorFirstOrder`, `anisotropy_eq_frobenius_inner`,
  `isLittleO_rodSq_rightCauchyGreen`.

## Source correspondence

- `main.tex` (`arXiv:2604.04027v1`), Section IV-C:
  Lemma 4, Proposition 1,
  Proposition 2, Proposition 3,
  and Proposition 4.

## Formalization Notes

- In Section IV-C (`main.tex:609`), `Psi_TRS(F_e) → 0` does not imply `D_e → 0` without a norm
  bound on `F_e`; `tendsto_deviatoricCauchyGreen_zero_of_tendsto_psiTRS_zero` includes the eventual
  bound `‖M x‖ ≤ B`.
- In Proposition 4(1) (`\label{prop:angle}`, eq. (15)), the first-order Taylor expansion of the
  edge-pair angle cosine omits the diagonal-strain self-dot contribution when `⟪u, v⟫ ≠ 0`;
  `angleErrorFirstOrder` and `isLittleO_angleCos_rightCauchyGreen` state and prove the exact
  first-order asymptotic, reducing to eq. (15) when `⟪u, v⟫ = 0`. See
  `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2604_04027
open Matrix Asymptotics Filter Elasticity
open scoped Matrix.Norms.Frobenius InnerProductSpace

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Mat(" d ")" => Matrix (Fin d) (Fin d) ℝ
local notation "SO(" d ")" => specialOrthogonalGroup (Fin d) ℝ

private lemma toEuc_one {d : ℕ} (x : Euc(d)) : (1 : Mat(d)).toEuclideanLin x = x := by
  simp [toEuclideanLin, Matrix.toLpLin_one]
private lemma toEuc_smul_one {d : ℕ} (c : ℝ) (x : Euc(d)) :
    (c • (1 : Mat(d))).toEuclideanLin x = c • x := by
  rw [map_smul, LinearMap.smul_apply, toEuc_one]
private lemma inner_toEuc_left {d : ℕ} (A : Mat(d)) (x y : Euc(d)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin, toLpLin_apply,
    dotProduct_mulVec, mulVec_transpose]
private lemma inner_sub_smul_one {d : ℕ} (x y : Euc(d)) (A : Mat(d)) (c : ℝ) :
    ⟪x, (A - c • (1 : Mat(d))).toEuclideanLin y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ - c * ⟪x, y⟫_ℝ := by
  rw [map_sub, LinearMap.sub_apply, toEuc_smul_one, inner_sub_right, inner_smul_right]
private lemma hasFDerivAt_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x ^ 2)⁻¹ • (g x • f' - f x • g')) x := by
  have h := HasFDerivAt.mul hf ((hasDerivAt_inv hgx).comp_hasFDerivAt x hg)
  rw [show (f * ((fun y : ℝ ↦ y⁻¹) ∘ g)) = fun y ↦ f y / g y from
    funext fun y ↦ (div_eq_mul_inv (f y) (g y)).symm] at h
  exact h.congr_fderiv (by
    ext v; simp only [Function.comp_apply, add_apply, smul_apply, sub_apply, neg_smul, neg_apply,
      smul_eq_mul]; field_simp [hgx]; ring)

/-! ### 1. Connectivity and Infinitesimal Rigidity of Simplicial Formations -/
section InfinitesimalRigidity
variable {V E : Type*} {d : ℕ}

/-- Under `DualGraphConnected`, the 1-skeleton communication graph `F.commGraph` is connected. -/
theorem commGraph_connected [DecidableEq V] [NeZero d] {F : SimplicialFormation V E d}
    (hconn : DualGraphConnected F) : F.commGraph.Connected := by
  rw [dualGraphConnected_iff] at hconn; obtain ⟨e₀⟩ := hconn.nonempty
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨F.verts e₀ 0⟩ }
  obtain ⟨e₁, hu⟩ := F.covers u; obtain ⟨e₂, hv⟩ := F.covers v
  have hr {e : E} {x y : V} (hx : x ∈ Set.range (F.verts e)) (hy : y ∈ Set.range (F.verts e)) :
      F.commGraph.Reachable x y := by
    classical exact if h : x = y then h ▸ SimpleGraph.Reachable.refl _
      else SimpleGraph.Adj.reachable (F.commGraph_adj_iff.mpr ⟨h, e, hx, hy⟩)
  suffices ∀ {b : E}, Relation.ReflTransGen F.dualGraph.Adj e₁ b → ∀ y,
      y ∈ Set.range (F.verts b) → F.commGraph.Reachable u y from
    this ((F.dualGraph.reachable_iff_reflTransGen e₁ e₂).mp (hconn.preconnected e₁ e₂)) v hv
  intro b h; induction h with
  | refl => exact fun _ hy ↦ hr hu hy
  | tail _ hadj ih =>
    intro _ hy; obtain ⟨w, h₁, h₂⟩ := exists_mem_inter_of_adj hadj; exact (ih w h₁).trans (hr h₂ hy)

private abbrev elemEdge (F : SimplicialFormation V E d) (q : V → Euc(d)) (e : E) (k : Fin d) :=
  q (F.verts e k.succ) - q (F.verts e 0)
private lemma defGrad_verts {F : SimplicialFormation V E d} {q : V → Euc(d)}
    (hq : NonDegenerateReference F q) (u : V → Euc(d)) (e : E) (i j : Fin (d + 1)) :
    (deformationGrad F q u e).toEuclideanLin (q (F.verts e i) - q (F.verts e j)) =
      u (F.verts e i) - u (F.verts e j) :=
  deformationGrad_toEuclideanLin_sub hq u e ⟨i, rfl⟩ ⟨j, rfl⟩
private lemma commGraph_adj_verts {F : SimplicialFormation V E d} {q : V → Euc(d)}
    (hq : NonDegenerateReference F q) (e : E) {i j : Fin (d + 1)} (hij : i ≠ j) :
    F.commGraph.Adj (F.verts e i) (F.verts e j) :=
  F.commGraph_adj_iff.mpr ⟨fun h ↦ hij (hq.verts_injective e h), e, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
private lemma shapeCol_ne_zero {F : SimplicialFormation V E d} {q : V → Euc(d)}
    (hq : NonDegenerateReference F q) (e : E) (k : Fin d) : elemEdge F q e k ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ Fin.succ_ne_zero k ((nonDegenerateReference_iff.mp hq e).injective h)
private lemma li_pair {F : SimplicialFormation V E d} {q : V → Euc(d)}
    (hq : NonDegenerateReference F q) (e : E) {k l : Fin d} (hkl : k ≠ l) {a b : ℝ}
    (hab : a • elemEdge F q e k + b • elemEdge F q e l = 0) : a = 0 ∧ b = 0 :=
  have hli := ((affineIndependent_iff_linearIndependent_vsub ℝ (fun i ↦ q (F.verts e i)) 0).mp
    (nonDegenerateReference_iff.mp hq e)).comp ![⟨k.succ, Fin.succ_ne_zero k⟩,
      ⟨l.succ, Fin.succ_ne_zero l⟩] (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all)
  have h0 := Fintype.linearIndependent_iff.mp hli ![a, b]
    (by simpa [Fin.sum_univ_two, vsub_eq_sub, elemEdge] using hab)
  ⟨h0 0, h0 1⟩
private lemma eq_of_inner_shapeCols {F : SimplicialFormation V E d} {q : V → Euc(d)}
    (hq : NonDegenerateReference F q) (e : E) {A B : Mat(d)}
    (h : ∀ k l : Fin d, ⟪elemEdge F q e k, A.toEuclideanLin (elemEdge F q e l)⟫_ℝ =
      ⟪elemEdge F q e k, B.toEuclideanLin (elemEdge F q e l)⟫_ℝ) : A = B := by
  set S := shapeMatrix F q e; have hdet := isUnit_iff_ne_zero.mpr (det_shapeMatrix_ne_zero hq e)
  have hdetT : IsUnit Sᵀ.det := by rwa [det_transpose]
  have hmul (M : Mat(d)) (k l : Fin d) :
      (Sᵀ * M * S) k l = ⟪elemEdge F q e k, M.toEuclideanLin (elemEdge F q e l)⟫_ℝ := by
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply, shapeMatrix_apply, elemEdge,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, toEuclideanLin,
      toLpLin_apply, mulVec, PiLp.sub_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc (M : Mat(d)) : Sᵀ⁻¹ * (Sᵀ * M * S) * S⁻¹ = M := by
    rw [← mul_assoc Sᵀ⁻¹ (Sᵀ * M) S, ← mul_assoc Sᵀ⁻¹ Sᵀ M, nonsing_inv_mul _ hdetT, one_mul,
      mul_assoc, mul_nonsing_inv _ hdet, mul_one]
  rw [← hc A, show Sᵀ * A * S = Sᵀ * B * S by ext k l; rw [hmul A, hmul B, h k l], hc B]
private lemma skewSymm_of_symm {F : SimplicialFormation V E d} {q : V → Euc(d)}
    (hq : NonDegenerateReference F q) (e : E) {B : Mat(d)}
    (hsym : ∀ k l : Fin d, ⟪elemEdge F q e k, B.toEuclideanLin (elemEdge F q e l)⟫_ℝ +
      ⟪elemEdge F q e l, B.toEuclideanLin (elemEdge F q e k)⟫_ℝ = 0) : Bᵀ = -B := by
  have h0 : B + Bᵀ = 0 := eq_of_inner_shapeCols hq e fun k l ↦ by
    rw [map_add, LinearMap.add_apply, inner_add_right, ← inner_toEuc_left,
      real_inner_comm (elemEdge F q e l), hsym k l, map_zero, LinearMap.zero_apply,
      inner_zero_right]
  ext r c; exact eq_neg_of_add_eq_zero_left (congrFun (congrFun h0 c) r)
private lemma skewSymm_of_quad_zero {F : SimplicialFormation V E d} {q : V → Euc(d)}
    (hq : NonDegenerateReference F q) (e : E) {B : Mat(d)}
    (hd0 : ∀ k : Fin d, ⟪elemEdge F q e k, B.toEuclideanLin (elemEdge F q e k)⟫_ℝ = 0)
    (hd1 : ∀ k l : Fin d, k ≠ l → ⟪elemEdge F q e l - elemEdge F q e k,
      B.toEuclideanLin (elemEdge F q e l - elemEdge F q e k)⟫_ℝ = 0) : Bᵀ = -B :=
  skewSymm_of_symm hq e fun k l ↦ by
    by_cases hkl : k = l; · rw [hkl, hd0 l, add_zero]
    · have hs := hd1 k l hkl
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hd0 k, hd0 l] at hs; linarith
private lemma exists_global_defGrad [DecidableEq V] [NeZero d] {F : SimplicialFormation V E d}
    {q : V → Euc(d)} (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F)
    (u : V → Euc(d)) (hstep : ∀ {e₁ e₂ : E} (P : Submodule ℝ Euc(d)), d - 1 ≤ Module.finrank ℝ P →
      (∀ x ∈ P, (deformationGrad F q u e₁).toEuclideanLin x =
        (deformationGrad F q u e₂).toEuclideanLin x) →
      deformationGrad F q u e₁ = deformationGrad F q u e₂) :
    ∃ e₀ : E, ∃ t : Euc(d), ∀ i : V, u i = (deformationGrad F q u e₀).toEuclideanLin (q i) + t :=
  let hu (e : E) (i : V) (hi : i ∈ Set.range (F.verts e)) :=
    eq_deformationGrad_affine_on_elem hq u e hi
  let ⟨e₀, hall⟩ := exists_global_affine_of_local_affine hconn hu fun _ _ hadj ↦
    let ⟨P, hP, heq⟩ := exists_hyperplane_eq_of_adj hq hu hadj; hstep P hP heq
  ⟨e₀, _, hall⟩

/-- Infinitesimal distance (Asimow--Roth) rigidity of `(F.commGraph, q)`. -/
theorem isInfinitesimallyRigid_commGraph [DecidableEq V] {F : SimplicialFormation V E d}
    {q : V → Euc(d)} (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F) :
    EuclideanGeometry.IsInfinitesimallyRigid F.commGraph q := by
  rw [EuclideanGeometry.isInfinitesimallyRigid_iff]; refine le_antisymm ?_
    (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap F.commGraph q)
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · intro u _; rw [show u = 0 from funext fun _ ↦ Subsingleton.elim _ _]; exact Submodule.zero_mem _
  · have : NeZero d := ⟨hd_pos.ne'⟩; intro u hu
    rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hu
    have hΩ (e : E) : (deformationGrad F q u e)ᵀ = -deformationGrad F q u e :=
      skewSymm_of_quad_zero hq e
        (fun m ↦ by rw [elemEdge, defGrad_verts hq u e m.succ 0]
                    exact hu _ _ (commGraph_adj_verts hq e (Fin.succ_ne_zero m)))
        (fun k l hkl ↦ by
          rw [show elemEdge F q e l - elemEdge F q e k = q (F.verts e l.succ) -
              q (F.verts e k.succ) by simp [elemEdge], defGrad_verts hq u e l.succ k.succ]
          exact hu _ _ (commGraph_adj_verts hq e (Fin.succ_inj.not.mpr hkl.symm)))
    obtain ⟨e₀, t₀, hall⟩ := exists_global_defGrad hq hconn u fun P hP heq ↦
      eq_of_skewSymm_of_eq_on_hyperplane hP (hΩ _) (hΩ _) heq
    rw [EuclideanGeometry.mem_trivialFlexSubmodule_iff]
    refine ⟨_, EuclideanGeometry.isInfinitesimalRigidMotion_of_skewSymmetric_add_const ?_ t₀,
      funext fun i ↦ (hall i).symm⟩
    rw [EuclideanGeometry.isSkewSymmetricLinearMap_iff]; intro x y
    rw [inner_toEuc_left, hΩ e₀, map_neg, LinearMap.neg_apply, inner_neg_right, neg_add_cancel]

/-- Orthogonal projector `w ↦ w - (⟪v, w⟫ / ‖v‖^2) v` onto `(ℝ ∙ v)ᗮ` (`P_v^⊥` in eq. (14)). -/
def orthogLineProj (v : Euc(d)) : Euc(d) →ₗ[ℝ] Euc(d) where
  toFun w := w - (⟪v, w⟫_ℝ / ‖v‖ ^ 2) • v
  map_add' x y := by rw [inner_add_right, add_div, add_smul]; abel
  map_smul' c x := by simp [inner_smul_right, mul_div_assoc, mul_smul, smul_sub]
theorem orthogLineProj_def (v : Euc(d)) :
    ⇑(orthogLineProj v) = fun w ↦ w - (⟪v, w⟫_ℝ / ‖v‖ ^ 2) • v := by ext w; simp [orthogLineProj]
@[simp, grind =] theorem orthogLineProj_apply (v w : Euc(d)) :
    orthogLineProj v w = w - (⟪v, w⟫_ℝ / ‖v‖ ^ 2) • v := by simp [orthogLineProj]
theorem orthogLineProj_self (v : Euc(d)) : orthogLineProj v v = 0 := by
  by_cases hv : v = 0; · subst hv; simp
  · rw [orthogLineProj_apply, real_inner_self_eq_norm_sq,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)), one_smul, sub_self]
theorem orthogLineProj_eq_zero_iff {v w : Euc(d)} : orthogLineProj v w = 0 ↔ ∃ c : ℝ, w = c • v :=
  ⟨fun h ↦ ⟨⟪v, w⟫_ℝ / ‖v‖ ^ 2, sub_eq_zero.mp (by rwa [← orthogLineProj_apply])⟩,
   fun ⟨c, hc⟩ ↦ by rw [hc, map_smul, orthogLineProj_self, smul_zero]⟩

/-- An infinitesimal bearing flex satisfies `P_{q_j - q_i}^⊥ (u_j - u_i) = 0` along `G`. -/
def IsInfinitesimalBearingFlex (G : SimpleGraph V) (q u : V → Euc(d)) : Prop :=
  ∀ i j : V, G.Adj i j → orthogLineProj (q j - q i) (u j - u i) = 0
theorem isInfinitesimalBearingFlex_def (G : SimpleGraph V) (q u : V → Euc(d)) :
    IsInfinitesimalBearingFlex G q u = (∀ i j : V, G.Adj i j →
      orthogLineProj (q j - q i) (u j - u i) = 0) := by simp [IsInfinitesimalBearingFlex]
@[simp, grind =] theorem isInfinitesimalBearingFlex_iff {G : SimpleGraph V} {q u : V → Euc(d)} :
    IsInfinitesimalBearingFlex G q u ↔ ∀ i j : V, G.Adj i j →
      orthogLineProj (q j - q i) (u j - u i) = 0 := by simp [IsInfinitesimalBearingFlex]

/-- Infinitesimal bearing rigidity: every bearing flex is a global scaling + translation. -/
def IsInfinitesimallyBearingRigid (G : SimpleGraph V) (q : V → Euc(d)) : Prop := ∀ u : V → Euc(d),
  IsInfinitesimalBearingFlex G q u ↔ ∃ s : ℝ, ∃ t : Euc(d), ∀ i, u i = s • q i + t
theorem isInfinitesimallyBearingRigid_def (G : SimpleGraph V) (q : V → Euc(d)) :
    IsInfinitesimallyBearingRigid G q = (∀ u : V → Euc(d), IsInfinitesimalBearingFlex G q u ↔
      ∃ s : ℝ, ∃ t : Euc(d), ∀ i, u i = s • q i + t) := by simp [IsInfinitesimallyBearingRigid]
@[simp, grind =] theorem isInfinitesimallyBearingRigid_iff {G : SimpleGraph V} {q : V → Euc(d)} :
    IsInfinitesimallyBearingRigid G q ↔ ∀ u : V → Euc(d), IsInfinitesimalBearingFlex G q u ↔
      ∃ s : ℝ, ∃ t : Euc(d), ∀ i, u i = s • q i + t := by simp [IsInfinitesimallyBearingRigid]

/-- Infinitesimal bearing rigidity of `(F.commGraph, q)` in dimension `2 ≤ d`. -/
theorem isInfinitesimallyBearingRigid_commGraph [DecidableEq V] (hd : 2 ≤ d)
    {F : SimplicialFormation V E d} {q : V → Euc(d)} (hq : NonDegenerateReference F q)
    (hconn : DualGraphConnected F) : IsInfinitesimallyBearingRigid F.commGraph q := by
  have : NeZero d := ⟨by omega⟩; intro u; refine ⟨fun hu ↦ ?_, fun ⟨s, t, hu⟩ i j _ ↦ ?_⟩
  · have hA (e : E) : ∃ s : ℝ, deformationGrad F q u e = s • (1 : Mat(d)) := by
      set Ae := deformationGrad F q u e
      have hc_ex (k : Fin d) : ∃ c : ℝ,
          Ae.toEuclideanLin (elemEdge F q e k) = c • elemEdge F q e k :=
        orthogLineProj_eq_zero_iff.mp <| by
          rw [elemEdge, defGrad_verts hq u e k.succ 0]
          exact hu _ _ (commGraph_adj_verts hq e (Fin.succ_ne_zero k).symm)
      choose c hc using hc_ex; let k₀ : Fin d := ⟨0, by omega⟩
      have hc_const (k : Fin d) : c k = c k₀ := by
        by_cases hk : k = k₀; · rw [hk]
        · obtain ⟨ckl, hckl⟩ := orthogLineProj_eq_zero_iff.mp (show
              orthogLineProj (elemEdge F q e k - elemEdge F q e k₀)
                (Ae.toEuclideanLin (elemEdge F q e k - elemEdge F q e k₀)) = 0 by
            rw [show elemEdge F q e k - elemEdge F q e k₀ = q (F.verts e k.succ) -
                q (F.verts e k₀.succ) by simp [elemEdge], defGrad_verts hq u e k.succ k₀.succ]
            exact hu _ _ (commGraph_adj_verts hq e (Ne.symm (Fin.succ_inj.not.mpr hk))))
          rw [map_sub, hc k, hc k₀] at hckl
          have heq : (c k - ckl) • elemEdge F q e k + (ckl - c k₀) • elemEdge F q e k₀ = 0 := by
            ext r; have hr := congrArg (fun z : Euc(d) ↦ z r) hckl; dsimp at hr ⊢; linarith
          have hab := li_pair hq e hk heq; linarith [hab.1, hab.2]
      exact ⟨c k₀, eq_of_inner_shapeCols hq e fun k l ↦ by rw [hc l, hc_const l, toEuc_smul_one]⟩
    choose s hs_eq using hA
    obtain ⟨e₀, t₀, hall⟩ := exists_global_defGrad hq hconn u fun {e₁ e₂} P hP heq ↦ by
      rw [hs_eq e₁, hs_eq e₂] at heq ⊢; rw [eq_of_smul_one_of_eq_on_hyperplane hd hP heq]
    exact ⟨s e₀, t₀, fun i ↦ by have hi := hall i; rwa [hs_eq e₀, toEuc_smul_one] at hi⟩
  · rw [show u j - u i = s • (q j - q i) by rw [hu j, hu i]; simp [smul_sub],
      map_smul, orthogLineProj_self, smul_zero]

/-- An infinitesimal similarity motion has the form `u_i = (s I + Ω) q_i + t` with `Ωᵀ = -Ω`. -/
def IsInfinitesimalSimilarityMotion (q u : V → Euc(d)) : Prop := ∃ s : ℝ, ∃ Ω : Mat(d),
  Ωᵀ = -Ω ∧ ∃ t : Euc(d), ∀ i : V, u i = (s • (1 : Mat(d)) + Ω).toEuclideanLin (q i) + t
theorem isInfinitesimalSimilarityMotion_def (q u : V → Euc(d)) :
    IsInfinitesimalSimilarityMotion q u = (∃ s : ℝ, ∃ Ω : Mat(d), Ωᵀ = -Ω ∧ ∃ t : Euc(d),
      ∀ i : V, u i = (s • (1 : Mat(d)) + Ω).toEuclideanLin (q i) + t) := by
  simp [IsInfinitesimalSimilarityMotion]
@[simp, grind =] theorem isInfinitesimalSimilarityMotion_iff {q u : V → Euc(d)} :
    IsInfinitesimalSimilarityMotion q u ↔ ∃ s : ℝ, ∃ Ω : Mat(d), Ωᵀ = -Ω ∧ ∃ t : Euc(d),
      ∀ i : V, u i = (s • (1 : Mat(d)) + Ω).toEuclideanLin (q i) + t := by
  simp [IsInfinitesimalSimilarityMotion]

/-- Directional derivative of the angle cosine `⟪a, b⟫ / (‖a‖ ‖b‖)` along `(da, db)`. -/
def angleCosDeriv (a b da db : Euc(d)) : ℝ := (⟪da, b⟫_ℝ + ⟪a, db⟫_ℝ) / (‖a‖ * ‖b‖) -
  (⟪a, b⟫_ℝ / (‖a‖ * ‖b‖)) * (⟪a, da⟫_ℝ / ‖a‖ ^ 2 + ⟪b, db⟫_ℝ / ‖b‖ ^ 2)
theorem angleCosDeriv_def (a b da db : Euc(d)) : angleCosDeriv a b da db =
    (⟪da, b⟫_ℝ + ⟪a, db⟫_ℝ) / (‖a‖ * ‖b‖) - (⟪a, b⟫_ℝ / (‖a‖ * ‖b‖)) *
      (⟪a, da⟫_ℝ / ‖a‖ ^ 2 + ⟪b, db⟫_ℝ / ‖b‖ ^ 2) := by simp [angleCosDeriv]
@[simp, grind =] theorem angleCosDeriv_apply (a b da db : Euc(d)) : angleCosDeriv a b da db =
    (⟪da, b⟫_ℝ + ⟪a, db⟫_ℝ) / (‖a‖ * ‖b‖) - (⟪a, b⟫_ℝ / (‖a‖ * ‖b‖)) *
      (⟪a, da⟫_ℝ / ‖a‖ ^ 2 + ⟪b, db⟫_ℝ / ‖b‖ ^ 2) := by simp [angleCosDeriv]

/-- Continuous linear map `u ↦ angleCosDeriv (q_j - q_i) (q_k - q_i) (u_j - u_i) (u_k - u_i)`. -/
def angleCosDerivCLM (q : V → Euc(d)) (i j k : V) : (V → Euc(d)) →L[ℝ] ℝ :=
  let a := q j - q i; let b := q k - q i
  let P (v : V) : (V → Euc(d)) →L[ℝ] Euc(d) := ContinuousLinearMap.proj v
  (‖a‖ * ‖b‖)⁻¹ • ((innerSL ℝ b).comp (P j - P i) + (innerSL ℝ a).comp (P k - P i)) -
    (⟪a, b⟫_ℝ / (‖a‖ * ‖b‖)) • ((‖a‖ ^ 2)⁻¹ • (innerSL ℝ a).comp (P j - P i) +
      (‖b‖ ^ 2)⁻¹ • (innerSL ℝ b).comp (P k - P i))
@[simp] theorem angleCosDerivCLM_apply (q : V → Euc(d)) (i j k : V) (u : V → Euc(d)) :
    angleCosDerivCLM q i j k u = angleCosDeriv (q j - q i) (q k - q i) (u j - u i) (u k - u i) := by
  simp only [angleCosDerivCLM, angleCosDeriv_apply, sub_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_comm (q k - q i)]; ring

private lemma hasFDerivAt_norm_clm [Finite V] (q : V → Euc(d))
    (L : (V → Euc(d)) →L[ℝ] Euc(d)) (hq : L q ≠ 0) :
    HasFDerivAt (fun p ↦ ‖L p‖) ((‖L q‖)⁻¹ • (innerSL ℝ (L q)).comp L) q := by
  let _ : Fintype V := Fintype.ofFinite V; have hne := norm_ne_zero_iff.mpr hq
  have hc := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hne)).comp_hasFDerivAt q L.hasFDerivAt.norm_sq
  rw [show ((fun x ↦ Real.sqrt x) ∘ fun p ↦ ‖L p‖ ^ 2) = fun p ↦ ‖L p‖ from
    funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)] at hc
  exact hc.congr_fderiv (by
    ext u; simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      Real.sqrt_sq (norm_nonneg _), nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]; field_simp [hne])

/-- `angleCosDerivCLM` is the exact Fréchet derivative of the edge-pair cosine functional. -/
theorem hasFDerivAt_angleCos [Finite V] (q : V → Euc(d)) {i j k : V}
    (hij : q j ≠ q i) (hik : q k ≠ q i) :
    HasFDerivAt (fun p : V → Euc(d) ↦ ⟪p j - p i, p k - p i⟫_ℝ / (‖p j - p i‖ * ‖p k - p i‖))
      (angleCosDerivCLM q i j k) q := by
  let _ : Fintype V := Fintype.ofFinite V
  let P (v : V) : (V → Euc(d)) →L[ℝ] Euc(d) := ContinuousLinearMap.proj v
  let Lj := P j - P i; let Lk := P k - P i
  have ha := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hij)
  have hb := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hik)
  exact (hasFDerivAt_div (HasFDerivAt.inner (𝕜 := ℝ) Lj.hasFDerivAt Lk.hasFDerivAt)
    ((hasFDerivAt_norm_clm q Lj (sub_ne_zero.mpr hij)).mul
      (hasFDerivAt_norm_clm q Lk (sub_ne_zero.mpr hik))) (mul_ne_zero ha hb)).congr_fderiv (by
    ext u; rw [angleCosDerivCLM_apply, angleCosDeriv_apply]
    simp only [Lj, Lk, P, Pi.mul_apply, add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [ha, hb]; ring)

/-- An infinitesimal angle flex preserves all triangle angle cosines to first order. -/
def IsInfinitesimalAngleFlex (G : SimpleGraph V) (q u : V → Euc(d)) : Prop :=
  ∀ i j k : V, G.Adj i j → G.Adj i k → G.Adj j k →
    angleCosDeriv (q j - q i) (q k - q i) (u j - u i) (u k - u i) = 0
theorem isInfinitesimalAngleFlex_def (G : SimpleGraph V) (q u : V → Euc(d)) :
    IsInfinitesimalAngleFlex G q u = (∀ i j k : V, G.Adj i j → G.Adj i k → G.Adj j k →
      angleCosDeriv (q j - q i) (q k - q i) (u j - u i) (u k - u i) = 0) := by
  simp [IsInfinitesimalAngleFlex]
@[simp, grind =] theorem isInfinitesimalAngleFlex_iff {G : SimpleGraph V} {q u : V → Euc(d)} :
    IsInfinitesimalAngleFlex G q u ↔ ∀ i j k : V, G.Adj i j → G.Adj i k → G.Adj j k →
      angleCosDeriv (q j - q i) (q k - q i) (u j - u i) (u k - u i) = 0 := by
  simp [IsInfinitesimalAngleFlex]

/-- Infinitesimal angle rigidity: every angle flex is an infinitesimal similarity motion. -/
def IsInfinitesimallyAngleRigid (G : SimpleGraph V) (q : V → Euc(d)) : Prop :=
  ∀ u : V → Euc(d), IsInfinitesimalAngleFlex G q u ↔ IsInfinitesimalSimilarityMotion q u
theorem isInfinitesimallyAngleRigid_def (G : SimpleGraph V) (q : V → Euc(d)) :
    IsInfinitesimallyAngleRigid G q = (∀ u : V → Euc(d), IsInfinitesimalAngleFlex G q u ↔
      IsInfinitesimalSimilarityMotion q u) := by simp [IsInfinitesimallyAngleRigid]
@[simp, grind =] theorem isInfinitesimallyAngleRigid_iff {G : SimpleGraph V} {q : V → Euc(d)} :
    IsInfinitesimallyAngleRigid G q ↔ ∀ u : V → Euc(d), IsInfinitesimalAngleFlex G q u ↔
      IsInfinitesimalSimilarityMotion q u := by simp [IsInfinitesimallyAngleRigid]

/-- Directional derivative of the squared distance ratio `‖a‖^2 / ‖b‖^2` along `(da, db)`. -/
def rodSqDeriv (a b da db : Euc(d)) : ℝ :=
  2 * (‖b‖ ^ 2 * ⟪a, da⟫_ℝ - ‖a‖ ^ 2 * ⟪b, db⟫_ℝ) / ‖b‖ ^ 4
theorem rodSqDeriv_def (a b da db : Euc(d)) : rodSqDeriv a b da db =
    2 * (‖b‖ ^ 2 * ⟪a, da⟫_ℝ - ‖a‖ ^ 2 * ⟪b, db⟫_ℝ) / ‖b‖ ^ 4 := by simp [rodSqDeriv]
@[simp, grind =] theorem rodSqDeriv_apply (a b da db : Euc(d)) : rodSqDeriv a b da db =
    2 * (‖b‖ ^ 2 * ⟪a, da⟫_ℝ - ‖a‖ ^ 2 * ⟪b, db⟫_ℝ) / ‖b‖ ^ 4 := by simp [rodSqDeriv]

/-- Continuous linear map `u ↦ rodSqDeriv (q_j - q_i) (q_k - q_i) (u_j - u_i) (u_k - u_i)`. -/
def rodSqDerivCLM (q : V → Euc(d)) (i j k : V) : (V → Euc(d)) →L[ℝ] ℝ :=
  let a := q j - q i; let b := q k - q i
  let P (v : V) : (V → Euc(d)) →L[ℝ] Euc(d) := ContinuousLinearMap.proj v
  (2 / ‖b‖ ^ 4 : ℝ) • ((‖b‖ ^ 2) • (innerSL ℝ a).comp (P j - P i) -
    (‖a‖ ^ 2) • (innerSL ℝ b).comp (P k - P i))
@[simp] theorem rodSqDerivCLM_apply (q : V → Euc(d)) (i j k : V) (u : V → Euc(d)) :
    rodSqDerivCLM q i j k u = rodSqDeriv (q j - q i) (q k - q i) (u j - u i) (u k - u i) := by
  simp only [rodSqDerivCLM, rodSqDeriv_apply, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply,
    smul_eq_mul]; ring

/-- `rodSqDerivCLM` is the exact Fréchet derivative of `p ↦ ‖p_j - p_i‖^2 / ‖p_k - p_i‖^2`. -/
theorem hasFDerivAt_rodSq [Finite V] (q : V → Euc(d)) {i j k : V} (hik : q k ≠ q i) :
    HasFDerivAt (fun p : V → Euc(d) ↦ ‖p j - p i‖ ^ 2 / ‖p k - p i‖ ^ 2)
      (rodSqDerivCLM q i j k) q := by
  let _ : Fintype V := Fintype.ofFinite V
  let P (v : V) : (V → Euc(d)) →L[ℝ] Euc(d) := ContinuousLinearMap.proj v
  let Lj := P j - P i; let Lk := P k - P i
  have hb : ‖Lk q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hik))
  exact (hasFDerivAt_div Lj.hasFDerivAt.norm_sq Lk.hasFDerivAt.norm_sq hb).congr_fderiv (by
    ext u; rw [rodSqDerivCLM_apply, rodSqDeriv_apply]
    simp only [Lj, Lk, P, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.proj_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hik)]; ring)

/-- An infinitesimal RoD flex preserves squared distance ratios across adjacent triples. -/
def IsInfinitesimalRoDFlex (G : SimpleGraph V) (q u : V → Euc(d)) : Prop :=
  ∀ i j k : V, G.Adj i j → G.Adj i k → j ≠ k →
    rodSqDeriv (q j - q i) (q k - q i) (u j - u i) (u k - u i) = 0
theorem isInfinitesimalRoDFlex_def (G : SimpleGraph V) (q u : V → Euc(d)) :
    IsInfinitesimalRoDFlex G q u = (∀ i j k : V, G.Adj i j → G.Adj i k → j ≠ k →
      rodSqDeriv (q j - q i) (q k - q i) (u j - u i) (u k - u i) = 0) := by
  simp [IsInfinitesimalRoDFlex]
@[simp, grind =] theorem isInfinitesimalRoDFlex_iff {G : SimpleGraph V} {q u : V → Euc(d)} :
    IsInfinitesimalRoDFlex G q u ↔ ∀ i j k : V, G.Adj i j → G.Adj i k → j ≠ k →
      rodSqDeriv (q j - q i) (q k - q i) (u j - u i) (u k - u i) = 0 := by
  simp [IsInfinitesimalRoDFlex]

/-- Infinitesimal RoD rigidity: every RoD flex is an infinitesimal similarity motion. -/
def IsInfinitesimallyRoDRigid (G : SimpleGraph V) (q : V → Euc(d)) : Prop :=
  ∀ u : V → Euc(d), IsInfinitesimalRoDFlex G q u ↔ IsInfinitesimalSimilarityMotion q u
theorem isInfinitesimallyRoDRigid_def (G : SimpleGraph V) (q : V → Euc(d)) :
    IsInfinitesimallyRoDRigid G q = (∀ u : V → Euc(d), IsInfinitesimalRoDFlex G q u ↔
      IsInfinitesimalSimilarityMotion q u) := by simp [IsInfinitesimallyRoDRigid]
@[simp, grind =] theorem isInfinitesimallyRoDRigid_iff {G : SimpleGraph V} {q : V → Euc(d)} :
    IsInfinitesimallyRoDRigid G q ↔ ∀ u : V → Euc(d), IsInfinitesimalRoDFlex G q u ↔
      IsInfinitesimalSimilarityMotion q u := by simp [IsInfinitesimallyRoDRigid]

private lemma inner_skew_self {Ω : Mat(d)} (hΩ : Ωᵀ = -Ω) (x : Euc(d)) :
    ⟪x, Ω.toEuclideanLin x⟫_ℝ = 0 := by
  have h := inner_toEuc_left Ω x x; rw [hΩ, map_neg, LinearMap.neg_apply, inner_neg_right,
    real_inner_comm] at h; linarith
private lemma inner_shift_zero {A : Mat(d)} {w : Euc(d)} (hw : w ≠ 0) :
    ⟪w, (A - (⟪w, A.toEuclideanLin w⟫_ℝ / ‖w‖ ^ 2) • (1 : Mat(d))).toEuclideanLin w⟫_ℝ = 0 := by
  rw [inner_sub_smul_one, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)), sub_self]
private lemma sim_sub_eq {q u : V → Euc(d)} {s : ℝ} {Ω : Mat(d)} {t : Euc(d)}
    (hu : ∀ i : V, u i = (s • (1 : Mat(d)) + Ω).toEuclideanLin (q i) + t) (i j : V) :
    u j - u i = s • (q j - q i) + Ω.toEuclideanLin (q j - q i) := by
  rw [hu j, hu i, show (s • (1 : Mat(d)) + Ω).toEuclideanLin (q j) + t -
      ((s • (1 : Mat(d)) + Ω).toEuclideanLin (q i) + t) =
      (s • (1 : Mat(d)) + Ω).toEuclideanLin (q j - q i) by rw [map_sub]; abel,
    map_add, LinearMap.add_apply, toEuc_smul_one]
private lemma simMotion_of_local [DecidableEq V] (hd : 2 ≤ d)
    {F : SimplicialFormation V E d} {q u : V → Euc(d)} (hq : NonDegenerateReference F q)
    (hconn : DualGraphConnected F) (hloc : ∀ e : E, ∃ s : ℝ, ∃ Ω : Mat(d), Ωᵀ = -Ω ∧
      deformationGrad F q u e = s • (1 : Mat(d)) + Ω) : IsInfinitesimalSimilarityMotion q u := by
  have : NeZero d := ⟨by omega⟩; choose s Ω hΩ hF_eq using hloc
  obtain ⟨e₀, t₀, hall⟩ := exists_global_defGrad hq hconn u fun {e₁ e₂} P hP heq ↦ by
    rw [hF_eq e₁, hF_eq e₂] at heq ⊢
    obtain ⟨h1, h2⟩ := eq_of_smul_one_add_skewSymm_of_eq_on_hyperplane hd hP (hΩ e₁) (hΩ e₂) heq
    rw [h1, h2]
  exact ⟨s e₀, Ω e₀, hΩ e₀, t₀, fun i ↦ by have hi := hall i; rwa [hF_eq e₀] at hi⟩
private lemma angleCosDeriv_add_smul (a b da db : Euc(d)) (s : ℝ) :
    angleCosDeriv a b (da + s • a) (db + s • b) = angleCosDeriv a b da db := by
  by_cases ha : a = 0; · simp [ha]
  · by_cases hb : b = 0; · simp [hb]
    · simp only [angleCosDeriv_apply, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr ha, norm_ne_zero_iff.mpr hb]; ring
private lemma angleCosDeriv_eq_zero_of_left {x y : Euc(d)} {B : Mat(d)} (hx : x ≠ 0) (hy : y ≠ 0)
    (hx0 : ⟪x, B.toEuclideanLin x⟫_ℝ = 0)
    (h : angleCosDeriv x y (B.toEuclideanLin x) (B.toEuclideanLin y) = 0) :
    (⟪B.toEuclideanLin x, y⟫_ℝ + ⟪x, B.toEuclideanLin y⟫_ℝ) * ‖y‖ ^ 2 =
      ⟪x, y⟫_ℝ * ⟪y, B.toEuclideanLin y⟫_ℝ := by
  rw [angleCosDeriv_apply, hx0, zero_div, zero_add] at h
  have hm := congrArg (· * (‖x‖ * ‖y‖) * ‖y‖ ^ 2) h
  field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hy] at hm; linear_combination hm
private lemma angleCosDeriv_quad_zero {a b : Euc(d)}
    (hli : ∀ c₁ c₂ : ℝ, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0) {B : Mat(d)}
    (ha0 : ⟪a, B.toEuclideanLin a⟫_ℝ = 0)
    (eq1 : angleCosDeriv a b (B.toEuclideanLin a) (B.toEuclideanLin b) = 0)
    (eq2 : angleCosDeriv (-a) (b - a) (B.toEuclideanLin (-a)) (B.toEuclideanLin (b - a)) = 0) :
    ⟪b, B.toEuclideanLin b⟫_ℝ = 0 := by
  have ha : a ≠ 0 := fun h ↦ by have h1 := (hli 1 0 (by simp [h])).1; norm_num at h1
  have hba : b - a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have h1 := (hli 1 (-1) (by simp [← h])).1; norm_num at h1
  set w : Euc(d) := (‖a‖ ^ 2) • b - ⟪a, b⟫_ℝ • a
  have hw_pos : 0 < ⟪w, w⟫_ℝ := real_inner_self_eq_norm_sq w ▸ sq_pos_of_pos (norm_pos_iff.mpr
    fun hw0 ↦ (norm_ne_zero_iff.mpr ha) <| sq_eq_zero_iff.mp
      (hli (-⟪a, b⟫_ℝ) (‖a‖ ^ 2) (by rw [neg_smul, add_comm]; exact hw0)).2)
  have hgram : 0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 := by
    have hw_eq : ⟪w, w⟫_ℝ = ‖a‖ ^ 2 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2) := by
      simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm b a]; ring
    nlinarith [sq_nonneg ‖a‖]
  have hb : b ≠ 0 := fun h ↦ by simp [h] at hgram
  set S := ⟪B.toEuclideanLin a, b⟫_ℝ + ⟪a, B.toEuclideanLin b⟫_ℝ
  set Qb := ⟪b, B.toEuclideanLin b⟫_ℝ
  have h1 : S * ‖b‖ ^ 2 = ⟪a, b⟫_ℝ * Qb := angleCosDeriv_eq_zero_of_left ha hb ha0 eq1
  have he2 := angleCosDeriv_eq_zero_of_left (neg_ne_zero.mpr ha) hba
    (by rw [map_neg, inner_neg_left, inner_neg_right, neg_neg, ha0]) eq2
  have hBa : ⟪B.toEuclideanLin a, a⟫_ℝ = 0 := by rw [real_inner_comm, ha0]
  simp only [map_neg, map_sub, inner_neg_left, inner_sub_left, inner_sub_right, norm_sub_sq_real,
    real_inner_self_eq_norm_sq, ha0, hBa] at he2
  rw [show ⟪b, a⟫_ℝ = ⟪a, b⟫_ℝ from real_inner_comm a b,
    show ⟪b, B.toEuclideanLin a⟫_ℝ = ⟪B.toEuclideanLin a, b⟫_ℝ from real_inner_comm _ _] at he2
  have hpoly : Qb * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2) = 0 := by
    dsimp only [S, Qb] at h1; linear_combination -‖b‖ ^ 2 * he2 + (⟪a, b⟫_ℝ - ‖b‖ ^ 2) * h1
  exact (mul_eq_zero.mp hpoly).resolve_right hgram.ne'

/-- Infinitesimal angle rigidity of `(F.commGraph, q)` in dimension `2 ≤ d`. -/
theorem isInfinitesimallyAngleRigid_commGraph [DecidableEq V] (hd : 2 ≤ d)
    {F : SimplicialFormation V E d} {q : V → Euc(d)} (hq : NonDegenerateReference F q)
    (hconn : DualGraphConnected F) : IsInfinitesimallyAngleRigid F.commGraph q := by
  intro u; refine ⟨fun hu ↦ simMotion_of_local hd hq hconn fun e ↦ ?_, ?_⟩
  · set A := deformationGrad F q u e; let v := elemEdge F q e; let k₀ : Fin d := ⟨0, by omega⟩
    let s := ⟪v k₀, A.toEuclideanLin (v k₀)⟫_ℝ / ‖v k₀‖ ^ 2; set B := A - s • (1 : Mat(d))
    have hB_edge (i j m : Fin (d + 1)) (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
        angleCosDeriv (q (F.verts e j) - q (F.verts e i)) (q (F.verts e m) - q (F.verts e i))
          (B.toEuclideanLin (q (F.verts e j) - q (F.verts e i)))
          (B.toEuclideanLin (q (F.verts e m) - q (F.verts e i))) = 0 := by
      have hlin (x : Euc(d)) : B.toEuclideanLin x = A.toEuclideanLin x + (-s) • x := by
        simp [B, sub_eq_add_neg]
      rw [hlin, hlin, angleCosDeriv_add_smul, defGrad_verts hq u e j i, defGrad_verts hq u e m i]
      exact hu _ _ _ (commGraph_adj_verts hq e hij) (commGraph_adj_verts hq e him)
        (commGraph_adj_verts hq e hjm)
    have hBk₀ : ⟪v k₀, B.toEuclideanLin (v k₀)⟫_ℝ = 0 :=
      inner_shift_zero (shapeCol_ne_zero hq e k₀)
    have hB_diag (k : Fin d) : ⟪v k, B.toEuclideanLin (v k)⟫_ℝ = 0 := by
      by_cases hk : k = k₀; · exact hk ▸ hBk₀
      · refine angleCosDeriv_quad_zero (fun c₁ c₂ h ↦ li_pair hq e (Ne.symm hk) h) hBk₀
          (hB_edge 0 k₀.succ k.succ (Fin.succ_ne_zero k₀).symm (Fin.succ_ne_zero k).symm
            (Fin.succ_inj.not.mpr (Ne.symm hk))) ?_
        simpa only [v, elemEdge, show q (F.verts e 0) - q (F.verts e k₀.succ) =
            -(q (F.verts e k₀.succ) - q (F.verts e 0)) by abel,
          show q (F.verts e k.succ) - q (F.verts e k₀.succ) = (q (F.verts e k.succ) -
            q (F.verts e 0)) - (q (F.verts e k₀.succ) - q (F.verts e 0)) by abel] using
          hB_edge k₀.succ 0 k.succ (Fin.succ_ne_zero k₀) (Fin.succ_inj.not.mpr (Ne.symm hk))
            (Fin.succ_ne_zero k).symm
    refine ⟨s, B, skewSymm_of_symm hq e fun k l ↦ ?_, by simp [B]⟩
    by_cases hkl : k = l; · rw [hkl, hB_diag l, add_zero]
    · have h0 := hB_edge 0 k.succ l.succ (Fin.succ_ne_zero k).symm (Fin.succ_ne_zero l).symm
        (Fin.succ_inj.not.mpr hkl)
      rw [angleCosDeriv_apply, show ⟪v k, B.toEuclideanLin (v k)⟫_ℝ = 0 from hB_diag k,
        show ⟪v l, B.toEuclideanLin (v l)⟫_ℝ = 0 from hB_diag l, zero_div, zero_div, add_zero,
        mul_zero, sub_zero, div_eq_zero_iff] at h0
      have hne := mul_ne_zero (norm_ne_zero_iff.mpr (shapeCol_ne_zero hq e k))
        (norm_ne_zero_iff.mpr (shapeCol_ne_zero hq e l))
      linarith [h0.resolve_right hne, real_inner_comm (B.toEuclideanLin (v k)) (v l)]
  · rintro ⟨s, Ω, hΩ, t, hu⟩ i j k _ _ _; rw [sim_sub_eq hu i j, sim_sub_eq hu i k]
    rw [add_comm (s • _), add_comm (s • _), angleCosDeriv_add_smul, angleCosDeriv_apply]
    have hskew : ⟪Ω.toEuclideanLin (q j - q i), q k - q i⟫_ℝ +
        ⟪q j - q i, Ω.toEuclideanLin (q k - q i)⟫_ℝ = 0 := by
      rw [inner_toEuc_left, hΩ, map_neg, LinearMap.neg_apply, inner_neg_right, neg_add_cancel]
    rw [inner_skew_self hΩ _, inner_skew_self hΩ _, hskew]; simp

/-- Infinitesimal ratio-of-distance (RoD) rigidity of `(F.commGraph, q)` in dimension `2 ≤ d`. -/
theorem isInfinitesimallyRoDRigid_commGraph [DecidableEq V] (hd : 2 ≤ d)
    {F : SimplicialFormation V E d} {q : V → Euc(d)} (hq : NonDegenerateReference F q)
    (hconn : DualGraphConnected F) : IsInfinitesimallyRoDRigid F.commGraph q := by
  intro u; refine ⟨fun hu ↦ simMotion_of_local hd hq hconn fun e ↦ ?_, ?_⟩
  · set A := deformationGrad F q u e; let v := elemEdge F q e; let k₀ : Fin d := ⟨0, by omega⟩
    let s := ⟪v k₀, A.toEuclideanLin (v k₀)⟫_ℝ / ‖v k₀‖ ^ 2; set B := A - s • (1 : Mat(d))
    let dq (i j : Fin (d + 1)) := q (F.verts e j) - q (F.verts e i)
    have hrod_pair {i j m : Fin (d + 1)} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
        ‖dq i m‖ ^ 2 * ⟪dq i j, B.toEuclideanLin (dq i j)⟫_ℝ =
          ‖dq i j‖ ^ 2 * ⟪dq i m, B.toEuclideanLin (dq i m)⟫_ℝ := by
      have h0 := hu (F.verts e i) (F.verts e j) (F.verts e m) (commGraph_adj_verts hq e hij)
        (commGraph_adj_verts hq e him) (fun h ↦ hjm (hq.verts_injective e h))
      rw [← defGrad_verts hq u e j i, ← defGrad_verts hq u e m i, rodSqDeriv_apply] at h0
      have hqm : dq i m ≠ 0 := sub_ne_zero.mpr
        fun hq_eq ↦ him ((nonDegenerateReference_iff.mp hq e).injective hq_eq.symm)
      have hA := (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 4 (norm_ne_zero_iff.mpr hqm))
      simp only [B, inner_sub_smul_one, real_inner_self_eq_norm_sq]; dsimp only [dq] at *; linarith
    have hk₀ : ⟪v k₀, B.toEuclideanLin (v k₀)⟫_ℝ = 0 :=
      inner_shift_zero (shapeCol_ne_zero hq e k₀)
    have hB_diag (k : Fin d) : ⟪v k, B.toEuclideanLin (v k)⟫_ℝ = 0 := by
      by_cases hk : k = k₀; · exact hk ▸ hk₀
      · have hr := hrod_pair (Fin.succ_ne_zero k).symm (Fin.succ_ne_zero k₀).symm
          (Fin.succ_inj.not.mpr hk)
        dsimp only [dq] at hr; rw [hk₀, mul_zero] at hr
        exact (mul_eq_zero.mp hr).resolve_left
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr (shapeCol_ne_zero hq e k₀)))
    refine ⟨s, B, skewSymm_of_quad_zero hq e hB_diag fun k l hkl ↦ ?_, by simp [B]⟩
    have hr := hrod_pair (Fin.succ_ne_zero k) (Fin.succ_inj.not.mpr hkl) (Fin.succ_ne_zero l).symm
    rw [show dq k.succ 0 = -v k by simp [dq, v, elemEdge],
      show dq k.succ l.succ = v l - v k by simp [dq, v, elemEdge],
      norm_neg, map_neg, inner_neg_left, inner_neg_right, neg_neg, hB_diag k, mul_zero] at hr
    exact (mul_eq_zero.mp hr.symm).resolve_left
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (shapeCol_ne_zero hq e k)))
  · rintro ⟨s, Ω, hΩ, t, hu⟩ i j k _ _ _
    rw [sim_sub_eq hu i j, sim_sub_eq hu i k, rodSqDeriv_apply]
    simp only [inner_add_right, inner_smul_right, inner_skew_self hΩ, add_zero,
      real_inner_self_eq_norm_sq]; ring

end InfinitesimalRigidity

/-! ### 2. Connection to Displacement-Based Control (Proposition 1) -/
section DisplacementControl
variable {V E : Type*} {d : ℕ}

/-- Element shape stiffness matrix `Γ_e = (S_{e,ref}ᵀ S_{e,ref})⁻¹`. -/
def shapeStiffness (F : SimplicialFormation V E d) (q : V → Euc(d)) (e : E) : Mat(d) :=
  ((shapeMatrix F q e)ᵀ * shapeMatrix F q e)⁻¹
theorem shapeStiffness_def (F : SimplicialFormation V E d) (q : V → Euc(d)) (e : E) :
    shapeStiffness F q e = ((shapeMatrix F q e)ᵀ * shapeMatrix F q e)⁻¹ := by simp [shapeStiffness]
@[simp, grind =] theorem shapeStiffness_apply (F : SimplicialFormation V E d) (q : V → Euc(d))
    (e : E) (j k : Fin d) : shapeStiffness F q e j k =
      ((shapeMatrix F q e)ᵀ * shapeMatrix F q e)⁻¹ j k := by simp [shapeStiffness]

/-- Displacement error `δ_k = (p_{e_{k+1}} - p_{e_0}) - (q_{e_{k+1}} - q_{e_0})` of edge `k`. -/
def edgeDispError (F : SimplicialFormation V E d) (q p : V → Euc(d)) (e : E) (k : Fin d) :
    Euc(d) := (p (F.verts e k.succ) - p (F.verts e 0)) - (q (F.verts e k.succ) - q (F.verts e 0))
theorem edgeDispError_def (F : SimplicialFormation V E d) (q p : V → Euc(d)) (e : E) (k : Fin d) :
    edgeDispError F q p e k = (p (F.verts e k.succ) - p (F.verts e 0)) -
      (q (F.verts e k.succ) - q (F.verts e 0)) := by simp [edgeDispError]
@[simp, grind =] theorem edgeDispError_apply (F : SimplicialFormation V E d) (q p : V → Euc(d))
    (e : E) (k r : Fin d) : edgeDispError F q p e k r = (p (F.verts e k.succ) r -
      p (F.verts e 0) r) - (q (F.verts e k.succ) r - q (F.verts e 0) r) := by simp [edgeDispError]

/-- Exact quadratic-form form of `psiT (deformationGrad F q p e)` via `shapeStiffness`. -/
theorem psiT_deformationGrad_eq_sum_shapeStiffness {F : SimplicialFormation V E d}
    {q : V → Euc(d)} (hq : NonDegenerateReference F q) (p : V → Euc(d)) (e : E) :
    psiT (deformationGrad F q p e) = ∑ j : Fin d, ∑ k : Fin d,
      shapeStiffness F q e j k * ⟪edgeDispError F q p e j, edgeDispError F q p e k⟫_ℝ := by
  set Sq := shapeMatrix F q e; set Δ := shapeMatrix F p e - Sq
  have hdet := isUnit_iff_ne_zero.mpr (det_shapeMatrix_ne_zero hq e)
  have hdetT : IsUnit Sqᵀ.det := by rwa [det_transpose]
  have hinv : shapeStiffness F q e = Sq⁻¹ * Sq⁻¹ᵀ := by
    have hmul : (Sqᵀ * Sq) * (Sq⁻¹ * Sq⁻¹ᵀ) = 1 := by
      rw [transpose_nonsing_inv, mul_assoc, ← mul_assoc Sq Sq⁻¹ Sqᵀ⁻¹, mul_nonsing_inv Sq hdet,
        one_mul, mul_nonsing_inv Sqᵀ hdetT]
    rw [shapeStiffness_def, ← mul_one (Sqᵀ * Sq)⁻¹, ← hmul, ← mul_assoc,
      nonsing_inv_mul _ (by rw [det_mul]; exact hdetT.mul hdet), one_mul]
  rw [psiT_def, show deformationGrad F q p e - 1 = Δ * Sq⁻¹ by
      rw [deformationGrad_def, sub_mul, mul_nonsing_inv Sq hdet],
    frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_mul,
    show Sq⁻¹ᵀ * Δᵀ * (Δ * Sq⁻¹) = (Sq⁻¹ᵀ * (Δᵀ * Δ)) * Sq⁻¹ by simp only [mul_assoc],
    trace_mul_comm, ← mul_assoc, ← hinv, trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1; rw [real_inner_comm]
  simp only [transpose_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    edgeDispError_apply, Δ, Sq, Matrix.sub_apply, shapeMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end DisplacementControl

/-! ### 3. Connection to Distance-Based Control (Proposition 2) -/
section DistanceControl
variable {V E : Type*} {d : ℕ}

private lemma frob_transpose (A : Mat(d)) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, frobenius_norm_conjTranspose]
private lemma norm_projTR_eq_sqrt (M : Mat(d)) : ‖projTR M‖ = Real.sqrt d := by
  have hsq : ‖projTR M‖ ^ 2 = (d : ℝ) := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
      (mem_orthogonalGroup_iff' (Fin d) ℝ).mp (projTR_mem_orthogonalGroup M), trace_one,
      Fintype.card_fin]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Quantitative Frobenius bound of the Green--Lagrange strain tensor in terms of `psiTR`. -/
theorem norm_greenStVenant_le_of_psiTR (M : Mat(d)) :
    ‖greenStVenant M‖ ≤ (1 / 2 : ℝ) * (‖M‖ + Real.sqrt d) * Real.sqrt (psiTR M) := by
  set R := projTR M
  have hR : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp (projTR_mem_orthogonalGroup M)
  rw [show greenStVenant M = (1 / 2 : ℝ) • (Mᵀ * (M - R) + (M - R)ᵀ * R) by
      rw [greenStVenant_def]; congr 1; rw [mul_sub, transpose_sub, sub_mul, hR]; abel,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    psiTR_def, Real.sqrt_sq (norm_nonneg _)]
  have h1 : ‖Mᵀ * (M - R) + (M - R)ᵀ * R‖ ≤ ‖M‖ * ‖M - R‖ + ‖M - R‖ * Real.sqrt d :=
    (norm_add_le _ _).trans (add_le_add
      ((frobenius_norm_mul Mᵀ (M - R)).trans_eq (by rw [frob_transpose]))
      ((frobenius_norm_mul (M - R)ᵀ R).trans_eq (by rw [frob_transpose, norm_projTR_eq_sqrt])))
  linarith

/-- Vanishing rotation-invariant energy `psiTR` forces `Matrix.greenStVenant` to tend to `0`. -/
theorem tendsto_greenStVenant_zero_of_tendsto_psiTR_zero {α : Type*} {l : Filter α}
    {M : α → Mat(d)} (h : Tendsto (fun x ↦ psiTR (M x)) l (nhds 0)) :
    Tendsto (fun x ↦ greenStVenant (M x)) l (nhds 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hsqrt : Tendsto (fun x ↦ Real.sqrt (psiTR (M x))) l (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto).comp h
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    (by simpa using ((hsqrt.add_const (2 * Real.sqrt d)).const_mul (1 / 2 : ℝ)).mul hsqrt)
  have htri := norm_add_le (M x - projTR (M x)) (projTR (M x))
  rw [sub_add_cancel, norm_projTR_eq_sqrt, ← Real.sqrt_sq (norm_nonneg (M x - projTR (M x))),
    ← psiTR_def] at htri
  exact (norm_greenStVenant_le_of_psiTR (M x)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

/-- Squared length distortion equals twice the quadratic form of `Matrix.greenStVenant`. -/
theorem norm_toEuclideanLin_sq_sub_eq_greenStVenant (M : Mat(d)) (v : Euc(d)) :
    ‖M.toEuclideanLin v‖ ^ 2 - ‖v‖ ^ 2 = 2 * ⟪v, (greenStVenant M).toEuclideanLin v⟫_ℝ := by
  rw [← inner_rightCauchyGreen_toEuclideanLin M v, rightCauchyGreen_def,
    ← real_inner_self_eq_norm_sq v, greenStVenant_def, map_smul, map_sub, LinearMap.smul_apply,
    LinearMap.sub_apply, inner_smul_right, inner_sub_right, toEuc_one]; ring

/-- Squared edge-distance error on element `e` is a projection of `greenStVenant F_e`. -/
theorem dist_sq_sub_eq_greenStVenant_deformationGrad {F : SimplicialFormation V E d}
    {q : V → Euc(d)} (hq : NonDegenerateReference F q) (p : V → Euc(d)) (e : E) {i j : V}
    (hi : i ∈ Set.range (F.verts e)) (hj : j ∈ Set.range (F.verts e)) :
    ‖p j - p i‖ ^ 2 - ‖q j - q i‖ ^ 2 = 2 * ⟪q j - q i,
      (greenStVenant (deformationGrad F q p e)).toEuclideanLin (q j - q i)⟫_ℝ := by
  rw [← deformationGrad_toEuclideanLin_sub hq p e hj hi]
  exact norm_toEuclideanLin_sq_sub_eq_greenStVenant _ _

end DistanceControl

/-! ### 4. Connection to Bearing-Based Control (Proposition 3) -/
section BearingControl
variable {V E : Type*} {d : ℕ}

/-- Convergence of `Elasticity.deviatoric (M x)` to `0` is equivalent to `psiTS (M x) → 0`. -/
theorem tendsto_deviatoric_zero_iff_tendsto_psiTS_zero {α : Type*} {l : Filter α}
    {M : α → Mat(d)} :
    Tendsto (fun x ↦ deviatoric (M x)) l (nhds 0) ↔ Tendsto (fun x ↦ psiTS (M x)) l (nhds 0) := by
  simp_rw [psiTS_eq_frobenius_deviatoric]
  refine ⟨fun h ↦ by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp h).pow 2,
    fun h ↦ tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.continuousAt.tendsto).comp h

/-- Matrix orthogonal projector `P_v^⊥ = I - (1 / ‖v‖^2) v vᵀ`. -/
def orthogProjMatrix (v : Euc(d)) : Mat(d) := 1 - (‖v‖ ^ 2)⁻¹ • vecMulVec v.ofLp v.ofLp
theorem orthogProjMatrix_def (v : Euc(d)) :
    orthogProjMatrix v = 1 - (‖v‖ ^ 2)⁻¹ • vecMulVec v.ofLp v.ofLp := by simp [orthogProjMatrix]
@[simp, grind =] theorem orthogProjMatrix_apply (v : Euc(d)) (r c : Fin d) :
    orthogProjMatrix v r c = (1 : Mat(d)) r c - (‖v‖ ^ 2)⁻¹ * (v.ofLp r * v.ofLp c) := by
  simp [orthogProjMatrix, vecMulVec_apply]

/-- `orthogProjMatrix v` represents the linear projector `orthogLineProj v` on `ℝ^d`. -/
theorem orthogProjMatrix_toEuclideanLin (v : Euc(d)) :
    (orthogProjMatrix v).toEuclideanLin = orthogLineProj v := by
  ext w r; simp only [orthogProjMatrix_def, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply, toLpLin_apply, mulVec,
    dotProduct, vecMulVec_apply, orthogLineProj_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [show (∑ c : Fin d, v.ofLp r * v.ofLp c * w.ofLp c) =
      v.ofLp r * ∑ c : Fin d, w.ofLp c * v.ofLp c by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, div_eq_inv_mul]; ring

/-- Projecting `M v` orthogonally to `v` depends only on `Elasticity.deviatoric M`. -/
theorem orthogLineProj_toEuclideanLin_eq_deviatoric (M : Mat(d)) (v : Euc(d)) :
    orthogLineProj v (M.toEuclideanLin v) =
      orthogLineProj v ((deviatoric M).toEuclideanLin v) := by
  rw [deviatoric_def, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, toEuc_one, map_sub, map_smul, map_smul, orthogLineProj_self,
    smul_zero, smul_zero, sub_zero]

/-- Squared bearing error on element `e` equals the projected deviatoric deformation gradient. -/
theorem norm_orthogLineProj_sub_sq_eq_deviatoric {F : SimplicialFormation V E d}
    {q : V → Euc(d)} (hq : NonDegenerateReference F q) (p : V → Euc(d)) (e : E) {i j : V}
    (hi : i ∈ Set.range (F.verts e)) (hj : j ∈ Set.range (F.verts e)) :
    ‖orthogLineProj (q j - q i) (p j - p i)‖ ^ 2 = ‖orthogLineProj (q j - q i)
      ((deviatoric (deformationGrad F q p e)).toEuclideanLin (q j - q i))‖ ^ 2 := by
  rw [← deformationGrad_toEuclideanLin_sub hq p e hj hi,
    orthogLineProj_toEuclideanLin_eq_deviatoric]

end BearingControl

/-! ### 5. Connection to Angle and Ratio-of-Distance Control (Proposition 4) -/
section AngleAndRoDControl
variable {V E : Type*} {d : ℕ}

private lemma norm_rightCauchyGreen_sub_le (P M : Mat(d)) :
    ‖rightCauchyGreen M - Pᵀ * P‖ ≤ (2 * ‖P‖ + ‖M - P‖) * ‖M - P‖ := by
  set E := M - P
  rw [show rightCauchyGreen M - Pᵀ * P = Pᵀ * E + Eᵀ * P + Eᵀ * E by
    rw [rightCauchyGreen_def, show M = P + E by simp [E], transpose_add, add_mul, mul_add,
      mul_add]; abel]
  have h1 := norm_add_le (Pᵀ * E + Eᵀ * P) (Eᵀ * E); have h2 := norm_add_le (Pᵀ * E) (Eᵀ * P)
  have h3 := (frobenius_norm_mul Pᵀ E).trans_eq (by rw [frob_transpose])
  have h4 := (frobenius_norm_mul Eᵀ P).trans_eq (by rw [frob_transpose])
  have h5 := (frobenius_norm_mul Eᵀ E).trans_eq (by rw [frob_transpose]); linarith

/-- Deviatoric right Cauchy--Green tensor `D_e = C_e - (tr(C_e) / d) I` with `C_e = F_eᵀ F_e`. -/
def deviatoricCauchyGreen (M : Mat(d)) : Mat(d) := deviatoric (rightCauchyGreen M)
theorem deviatoricCauchyGreen_def (M : Mat(d)) :
    deviatoricCauchyGreen M = deviatoric (rightCauchyGreen M) := by simp [deviatoricCauchyGreen]
@[simp, grind =] theorem deviatoricCauchyGreen_apply (M : Mat(d)) (r c : Fin d) :
    deviatoricCauchyGreen M r c = deviatoric (rightCauchyGreen M) r c := by
  simp [deviatoricCauchyGreen]
theorem isSymm_deviatoricCauchyGreen (M : Mat(d)) : (deviatoricCauchyGreen M).IsSymm :=
  isSymm_deviatoric (isSymm_rightCauchyGreen M)

/-- Quantitative Frobenius bound on `deviatoricCauchyGreen M` in terms of `psiTRS M`. -/
theorem norm_deviatoricCauchyGreen_le_of_psiTRS (M : Mat(d)) :
    ‖deviatoricCauchyGreen M‖ ≤ (2 * ‖M‖ + Real.sqrt (psiTRS M)) * Real.sqrt (psiTRS M) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [show deviatoricCauchyGreen M = 0 from Subsingleton.elim _ _, norm_zero]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  · have : NeZero d := ⟨hd_pos.ne'⟩; have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
    set P := projTRS M
    have hPtP : Pᵀ * P = (scaleTRS M ^ 2) • (1 : Mat(d)) := by
      rw [show P = scaleTRS M • projTR M from projTRS_def M, transpose_smul, smul_mul_smul,
        (mem_orthogonalGroup_iff' (Fin d) ℝ).mp (projTR_mem_orthogonalGroup M), sq]
    have hP_le : ‖P‖ ≤ ‖M‖ := by
      have hnn := psiTRS_nonneg M; rw [psiTRS_eq_trace_formula] at hnn
      have hP_sq : ‖P‖ ^ 2 = ((projTR M)ᵀ * M).trace ^ 2 / (d : ℝ) := by
        rw [show P = scaleTRS M • projTR M from projTRS_def M, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs, norm_projTR_eq_sqrt, Real.sq_sqrt (Nat.cast_nonneg d), scaleTRS_def]
        field_simp [show (d : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hd_pos.ne']
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    have hpyth := frobenius_norm_sq_eq_trace_add_deviatoric (rightCauchyGreen M - Pᵀ * P)
    rw [hPtP, deviatoric_sub, deviatoric_smul, deviatoric_one, smul_zero, sub_zero,
      ← deviatoricCauchyGreen_def] at hpyth
    have htr_nn : 0 ≤ (Fintype.card (Fin d) : ℝ)⁻¹ *
        (rightCauchyGreen M - (scaleTRS M ^ 2) • (1 : Mat(d))).trace ^ 2 := by positivity
    have hdev : ‖deviatoricCauchyGreen M‖ ≤ ‖rightCauchyGreen M - Pᵀ * P‖ := by
      rw [hPtP]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    rw [psiTRS_def, Real.sqrt_sq (norm_nonneg _)]
    exact (hdev.trans (norm_rightCauchyGreen_sub_le P M)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (M - P)))

/-- Zero similarity-distortion energy `psiTRS M = 0` forces `deviatoricCauchyGreen M = 0`. -/
theorem deviatoricCauchyGreen_eq_zero_of_psiTRS_eq_zero {M : Mat(d)} (h : psiTRS M = 0) :
    deviatoricCauchyGreen M = 0 := by
  have hle := norm_deviatoricCauchyGreen_le_of_psiTRS M
  rw [h, Real.sqrt_zero, mul_zero] at hle; exact norm_le_zero_iff.mp hle

/-- Bounded `‖M x‖` with `psiTRS (M x) → 0` implies `deviatoricCauchyGreen (M x) → 0`. -/
theorem tendsto_deviatoricCauchyGreen_zero_of_tendsto_psiTRS_zero {α : Type*} {l : Filter α}
    {M : α → Mat(d)} {B : ℝ} (hB : ∀ᶠ x in l, ‖M x‖ ≤ B)
    (h : Tendsto (fun x ↦ psiTRS (M x)) l (nhds 0)) :
    Tendsto (fun x ↦ deviatoricCauchyGreen (M x)) l (nhds 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hsqrt : Tendsto (fun x ↦ Real.sqrt (psiTRS (M x))) l (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto).comp h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (show Tendsto (fun x ↦ (2 * max B 0 + Real.sqrt (psiTRS (M x))) * Real.sqrt (psiTRS (M x)))
      l (nhds 0) by simpa using (tendsto_const_nhds.add hsqrt).mul hsqrt)
  filter_upwards [hB] with x hx; have hx' : ‖M x‖ ≤ max B 0 := hx.trans (le_max_left B 0)
  exact (norm_deviatoricCauchyGreen_le_of_psiTRS (M x)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

/-- Rank-one outer-product matrix `(u vᵀ)_{r, c} = u_r v_c`. -/
def outerVec (u v : Euc(d)) : Mat(d) := Matrix.of fun r c ↦ u r * v c
theorem outerVec_def (u v : Euc(d)) : outerVec u v = Matrix.of fun r c ↦ u r * v c := by
  simp [outerVec]
@[simp, grind =] theorem outerVec_apply (u v : Euc(d)) (r c : Fin d) :
    outerVec u v r c = u r * v c := by simp [outerVec]

/-- Frobenius inner product against `outerVec u v` evaluates the bilinear form `⟪u, D v⟫`. -/
theorem frobenius_inner_outerVec_right (D : Mat(d)) (u v : Euc(d)) :
    ⟪D, outerVec u v⟫_ℝ = ⟪u, D.toEuclideanLin v⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul]; simp only [outerVec_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, toEuclideanLin,
    toLpLin_apply, mulVec]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def quadFormCLM (u v : Euc(d)) :=
  LinearMap.mkContinuous
    { toFun := fun (C : Mat(d)) ↦ ⟪u, C.toEuclideanLin v⟫_ℝ
      map_add' := fun (A B : Mat(d)) ↦ by rw [map_add, LinearMap.add_apply, inner_add_right]
      map_smul' := fun (c : ℝ) (A : Mat(d)) ↦ by
        rw [map_smul, LinearMap.smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
    ‖outerVec u v‖ fun C ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, ← frobenius_inner_outerVec_right, Real.norm_eq_abs,
        mul_comm]; exact abs_real_inner_le_norm C (outerVec u v)
@[simp] private lemma quadFormCLM_apply (u v : Euc(d)) (C : Mat(d)) :
    quadFormCLM u v C = ⟪u, C.toEuclideanLin v⟫_ℝ := rfl
private lemma quadFormCLM_smul_one (x y : Euc(d)) (c : ℝ) :
    quadFormCLM x y (c • (1 : Mat(d))) = c * ⟪x, y⟫_ℝ := by
  rw [quadFormCLM_apply, toEuc_smul_one, inner_smul_right]

/-- Repaired trace-free first-order angle cosine error functional in `D`. -/
def angleErrorFirstOrder (s : ℝ) (u v : Euc(d)) (D : Mat(d)) : ℝ :=
  let uHat : Euc(d) := ‖u‖⁻¹ • u; let vHat : Euc(d) := ‖v‖⁻¹ • v
  (1 / s ^ 2) * (⟪uHat, D.toEuclideanLin vHat⟫_ℝ -
    (⟪uHat, vHat⟫_ℝ / 2) * (⟪uHat, D.toEuclideanLin uHat⟫_ℝ + ⟪vHat, D.toEuclideanLin vHat⟫_ℝ))
theorem angleErrorFirstOrder_def (s : ℝ) (u v : Euc(d)) (D : Mat(d)) :
    angleErrorFirstOrder s u v D = (1 / s ^ 2) * (⟪‖u‖⁻¹ • u, D.toEuclideanLin (‖v‖⁻¹ • v)⟫_ℝ -
      (⟪‖u‖⁻¹ • u, ‖v‖⁻¹ • v⟫_ℝ / 2) * (⟪‖u‖⁻¹ • u, D.toEuclideanLin (‖u‖⁻¹ • u)⟫_ℝ +
        ⟪‖v‖⁻¹ • v, D.toEuclideanLin (‖v‖⁻¹ • v)⟫_ℝ)) := by simp [angleErrorFirstOrder]
@[simp, grind =] theorem angleErrorFirstOrder_apply (s : ℝ) (u v : Euc(d)) (D : Mat(d)) :
    angleErrorFirstOrder s u v D = (1 / s ^ 2) * (⟪‖u‖⁻¹ • u, D.toEuclideanLin (‖v‖⁻¹ • v)⟫_ℝ -
      (⟪‖u‖⁻¹ • u, ‖v‖⁻¹ • v⟫_ℝ / 2) * (⟪‖u‖⁻¹ • u, D.toEuclideanLin (‖u‖⁻¹ • u)⟫_ℝ +
        ⟪‖v‖⁻¹ • v, D.toEuclideanLin (‖v‖⁻¹ • v)⟫_ℝ)) := by simp [angleErrorFirstOrder]

/-- On orthogonal reference edges `⟪u, v⟫ = 0`, `angleErrorFirstOrder` reduces to eq. (15). -/
theorem angleErrorFirstOrder_of_inner_eq_zero (s : ℝ) {u v : Euc(d)} (huv : ⟪u, v⟫_ℝ = 0)
    (D : Mat(d)) : angleErrorFirstOrder s u v D =
      (1 / (s ^ 2 * ‖u‖ * ‖v‖)) * ⟪u, D.toEuclideanLin v⟫_ℝ := by
  rw [angleErrorFirstOrder_apply]
  simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, huv, mul_zero,
    zero_div, zero_mul, sub_zero]; ring

/-- Trace-free invariance of `angleErrorFirstOrder` under scalar shifts of `C`. -/
theorem angleErrorFirstOrder_deviatoric (s : ℝ) {u v : Euc(d)} (hu : u ≠ 0) (hv : v ≠ 0)
    (C : Mat(d)) : angleErrorFirstOrder s u v (deviatoric C) =
      angleErrorFirstOrder s u v (C - s ^ 2 • (1 : Mat(d))) := by
  have hn1 {w : Euc(d)} (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_pow]
  have hscalar (A : Mat(d)) (c : ℝ) :
      angleErrorFirstOrder s u v (A - c • (1 : Mat(d))) = angleErrorFirstOrder s u v A := by
    rw [angleErrorFirstOrder_apply, angleErrorFirstOrder_apply, inner_sub_smul_one,
      inner_sub_smul_one, inner_sub_smul_one, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hn1 hu, hn1 hv]; ring
  rw [deviatoric_def, smul_smul, hscalar, hscalar]

private lemma hasFDerivAt_sqrt_quadForm {s : ℝ} (hs : 0 < s) {w : Euc(d)} (hw : w ≠ 0) :
    Real.sqrt (quadFormCLM w w (s ^ 2 • (1 : Mat(d)))) = s * ‖w‖ ∧
      HasFDerivAt ((fun x ↦ Real.sqrt x) ∘ ⇑(quadFormCLM w w))
        ((2 * s * ‖w‖)⁻¹ • quadFormCLM w w) (s ^ 2 • (1 : Mat(d))) := by
  have hw0 : quadFormCLM w w (s ^ 2 • (1 : Mat(d))) = (s * ‖w‖) ^ 2 := by
    rw [quadFormCLM_smul_one, real_inner_self_eq_norm_sq]; ring
  have hpos : 0 < s * ‖w‖ := mul_pos hs (norm_pos_iff.mpr hw)
  have hd : HasDerivAt (fun x ↦ Real.sqrt x) (2 * s * ‖w‖)⁻¹ ((s * ‖w‖) ^ 2) := by
    convert Real.hasDerivAt_sqrt (sq_pos_of_pos hpos).ne' using 1
    rw [Real.sqrt_sq hpos.le, one_div, mul_assoc]
  exact ⟨by rw [hw0, Real.sqrt_sq hpos.le],
    (hw0 ▸ hd).comp_hasFDerivAt _ (quadFormCLM w w).hasFDerivAt⟩

/-- First-order asymptotic expansion of the Cauchy--Green angle cosine around `s^2 • 1`. -/
theorem isLittleO_angleCos_sub_angleErrorFirstOrder {s : ℝ} (hs : 0 < s) {u v : Euc(d)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (fun C : Mat(d) ↦ ⟪u, C.toEuclideanLin v⟫_ℝ /
        (Real.sqrt ⟪u, C.toEuclideanLin u⟫_ℝ * Real.sqrt ⟪v, C.toEuclideanLin v⟫_ℝ) -
      ⟪‖u‖⁻¹ • u, ‖v‖⁻¹ • v⟫_ℝ -
      angleErrorFirstOrder s u v (deviatoric C)) =o[nhds (s ^ 2 • (1 : Mat(d)))]
    (fun C ↦ ‖C - s ^ 2 • (1 : Mat(d))‖) := by
  let C₀ : Mat(d) := s ^ 2 • 1
  have hu_ne := norm_ne_zero_iff.mpr hu; have hv_ne := norm_ne_zero_iff.mpr hv
  obtain ⟨hCu', hdu⟩ := hasFDerivAt_sqrt_quadForm hs hu
  obtain ⟨hCv', hdv⟩ := hasFDerivAt_sqrt_quadForm hs hv
  have hdf := hasFDerivAt_div ((quadFormCLM u v).hasFDerivAt : HasFDerivAt _ _ C₀) (hdu.mul hdv)
    (by change Real.sqrt (quadFormCLM u u C₀) * Real.sqrt (quadFormCLM v v C₀) ≠ 0
        rw [hCu', hCv']; exact mul_ne_zero (mul_ne_zero hs.ne' hu_ne) (mul_ne_zero hs.ne' hv_ne))
  refine hdf.isLittleO.norm_right.congr' (Eventually.of_forall fun C ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  simp only [Pi.mul_apply, Function.comp_apply, add_apply, smul_apply, sub_apply, smul_eq_mul]
  rw [hCu', hCv', quadFormCLM_smul_one, angleErrorFirstOrder_deviatoric s hu hv C,
    angleErrorFirstOrder_apply]
  simp only [quadFormCLM_apply, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  field_simp [hs.ne', hu_ne, hv_ne]; ring

/-- Exact expression of the deformed bearing cosine `g_{ij}ᵀ g_{ik}` via `rightCauchyGreen`. -/
theorem angleCos_deformationGrad_eq_cauchyGreen {F : SimplicialFormation V E d} {q : V → Euc(d)}
    (hq : NonDegenerateReference F q) (p : V → Euc(d)) (e : E) {i j k : V}
    (hi : i ∈ Set.range (F.verts e)) (hj : j ∈ Set.range (F.verts e))
    (hk : k ∈ Set.range (F.verts e)) :
    let Ce := rightCauchyGreen (deformationGrad F q p e)
    let u := q j - q i; let v := q k - q i
    ⟪‖p j - p i‖⁻¹ • (p j - p i), ‖p k - p i‖⁻¹ • (p k - p i)⟫_ℝ = ⟪u, Ce.toEuclideanLin v⟫_ℝ /
      (Real.sqrt ⟪u, Ce.toEuclideanLin u⟫_ℝ * Real.sqrt ⟪v, Ce.toEuclideanLin v⟫_ℝ) := by
  intro Ce u v
  have hpj := (deformationGrad_toEuclideanLin_sub hq p e hj hi).symm
  have hpk := (deformationGrad_toEuclideanLin_sub hq p e hk hi).symm
  have hCu : Real.sqrt ⟪u, Ce.toEuclideanLin u⟫_ℝ = ‖p j - p i‖ := by
    rw [hpj, inner_rightCauchyGreen_toEuclideanLin, Real.sqrt_sq (norm_nonneg _)]
  have hCv : Real.sqrt ⟪v, Ce.toEuclideanLin v⟫_ℝ = ‖p k - p i‖ := by
    rw [hpk, inner_rightCauchyGreen_toEuclideanLin, Real.sqrt_sq (norm_nonneg _)]
  have hCuv : ⟪u, Ce.toEuclideanLin v⟫_ℝ = ⟪p j - p i, p k - p i⟫_ℝ := by
    rw [hpj, hpk, inner_toEuc_left]; change ⟪u, (toLpLin 2 2 (rightCauchyGreen _)) v⟫_ℝ = _
    rw [rightCauchyGreen_def, toLpLin_mul (p := 2) (q := 2) (r := 2), LinearMap.comp_apply]
  rw [hCu, hCv, hCuv, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring

/-- Exact expression of the squared distance ratio `‖p_j - p_i‖^2 / ‖p_k - p_i‖^2` via `C_e`. -/
theorem rodSq_deformationGrad_eq_cauchyGreen {F : SimplicialFormation V E d} {q : V → Euc(d)}
    (hq : NonDegenerateReference F q) (p : V → Euc(d)) (e : E) {i j k : V}
    (hi : i ∈ Set.range (F.verts e)) (hj : j ∈ Set.range (F.verts e))
    (hk : k ∈ Set.range (F.verts e)) :
    let Ce := rightCauchyGreen (deformationGrad F q p e)
    let u := q j - q i; let v := q k - q i
    ‖p j - p i‖ ^ 2 / ‖p k - p i‖ ^ 2 =
      ⟪u, Ce.toEuclideanLin u⟫_ℝ / ⟪v, Ce.toEuclideanLin v⟫_ℝ := by
  intro Ce u v; rw [← deformationGrad_toEuclideanLin_sub hq p e hj hi,
    ← deformationGrad_toEuclideanLin_sub hq p e hk hi,
    inner_rightCauchyGreen_toEuclideanLin, inner_rightCauchyGreen_toEuclideanLin]

/-- First-order ratio-of-distance (RoD) error functional in `D`. -/
def rodErrorFirstOrder (s : ℝ) (u v : Euc(d)) (D : Mat(d)) : ℝ := (‖u‖ ^ 2 / (s ^ 2 * ‖v‖ ^ 2)) *
  (⟪u, D.toEuclideanLin u⟫_ℝ / ‖u‖ ^ 2 - ⟪v, D.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2)
theorem rodErrorFirstOrder_def (s : ℝ) (u v : Euc(d)) (D : Mat(d)) :
    rodErrorFirstOrder s u v D = (‖u‖ ^ 2 / (s ^ 2 * ‖v‖ ^ 2)) *
      (⟪u, D.toEuclideanLin u⟫_ℝ / ‖u‖ ^ 2 - ⟪v, D.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2) := by
  simp [rodErrorFirstOrder]
@[simp, grind =] theorem rodErrorFirstOrder_apply (s : ℝ) (u v : Euc(d)) (D : Mat(d)) :
    rodErrorFirstOrder s u v D = (‖u‖ ^ 2 / (s ^ 2 * ‖v‖ ^ 2)) *
      (⟪u, D.toEuclideanLin u⟫_ℝ / ‖u‖ ^ 2 - ⟪v, D.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2) := by
  simp [rodErrorFirstOrder]

/-- Frobenius inner-product representation of the anisotropy term in `rodErrorFirstOrder`. -/
theorem anisotropy_eq_frobenius_inner (D : Mat(d)) (u v : Euc(d)) :
    ⟪u, D.toEuclideanLin u⟫_ℝ / ‖u‖ ^ 2 - ⟪v, D.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2 =
      ⟪D, (‖u‖ ^ 2)⁻¹ • outerVec u u - (‖v‖ ^ 2)⁻¹ • outerVec v v⟫_ℝ := by
  rw [inner_sub_right, real_inner_comm ((‖u‖ ^ 2)⁻¹ • outerVec u u) D, frobenius_inner_smul_left,
    real_inner_comm ((‖v‖ ^ 2)⁻¹ • outerVec v v) D, frobenius_inner_smul_left,
    real_inner_comm D (outerVec u u), real_inner_comm D (outerVec v v),
    frobenius_inner_outerVec_right, frobenius_inner_outerVec_right, div_eq_inv_mul,
    div_eq_inv_mul]; simp only [RCLike.conj_to_real]

/-- Trace-free invariance of `rodErrorFirstOrder` under scalar shifts of `C`. -/
theorem rodErrorFirstOrder_deviatoric (s : ℝ) {u v : Euc(d)} (hu : u ≠ 0) (hv : v ≠ 0)
    (C : Mat(d)) : rodErrorFirstOrder s u v (deviatoric C) =
      rodErrorFirstOrder s u v (C - s ^ 2 • (1 : Mat(d))) := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hscalar (A : Mat(d)) (c : ℝ) :
      rodErrorFirstOrder s u v (A - c • (1 : Mat(d))) = rodErrorFirstOrder s u v A := by
    rw [rodErrorFirstOrder_apply, rodErrorFirstOrder_apply, inner_sub_smul_one,
      inner_sub_smul_one, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, sub_div,
      mul_div_cancel_right₀ c hu2, sub_div, mul_div_cancel_right₀ c hv2]; ring
  rw [deviatoric_def, smul_smul, hscalar, hscalar]

/-- First-order asymptotic expansion of the squared RoD ratio around `s^2 • 1`. -/
theorem isLittleO_rodSq_sub_rodErrorFirstOrder {s : ℝ} (hs : 0 < s) {u v : Euc(d)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (fun C : Mat(d) ↦ ⟪u, C.toEuclideanLin u⟫_ℝ / ⟪v, C.toEuclideanLin v⟫_ℝ - ‖u‖ ^ 2 / ‖v‖ ^ 2 -
      rodErrorFirstOrder s u v (deviatoric C)) =o[nhds (s ^ 2 • (1 : Mat(d)))]
    (fun C ↦ ‖C - s ^ 2 • (1 : Mat(d))‖) := by
  let C₀ : Mat(d) := s ^ 2 • 1
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hdf := hasFDerivAt_div ((quadFormCLM u u).hasFDerivAt : HasFDerivAt _ _ C₀)
    ((quadFormCLM v v).hasFDerivAt : HasFDerivAt _ _ C₀)
    (by rw [quadFormCLM_smul_one, real_inner_self_eq_norm_sq]; positivity)
  refine hdf.isLittleO.norm_right.congr' (Eventually.of_forall fun C ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  simp only [smul_apply, sub_apply, smul_eq_mul, rodErrorFirstOrder_deviatoric s hu hv C,
    rodErrorFirstOrder_apply]
  rw [quadFormCLM_smul_one, quadFormCLM_smul_one, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]; simp only [quadFormCLM_apply]
  field_simp [hs.ne', hu2, hv2]; ring

private lemma tendsto_and_isBigO_rightCauchyGreen (s : ℝ) {R : Mat(d)}
    (hR : R ∈ orthogonalGroup (Fin d) ℝ) :
    Tendsto rightCauchyGreen (nhds (s • R)) (nhds (s ^ 2 • (1 : Mat(d)))) ∧
      (fun M : Mat(d) ↦ ‖rightCauchyGreen M - s ^ 2 • (1 : Mat(d))‖) =O[nhds (s • R)]
        (fun M ↦ ‖M - s • R‖) := by
  let M₀ : Mat(d) := s • R
  have hM₀ : M₀ᵀ * M₀ = s ^ 2 • (1 : Mat(d)) := by
    rw [transpose_smul, smul_mul_smul, (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hR, sq]
  refine ⟨?_, IsBigO.of_bound (2 * ‖M₀‖ + 1) ?_⟩
  · have hcont : Continuous (rightCauchyGreen : Mat(d) → Mat(d)) := by
      rw [show (rightCauchyGreen : Mat(d) → Mat(d)) = fun M ↦ Mᵀ * M from
        funext Matrix.rightCauchyGreen_def]
      exact continuous_id.matrix_transpose.matrix_mul continuous_id
    have ht := hcont.tendsto M₀; rwa [Matrix.rightCauchyGreen_def, hM₀] at ht
  · filter_upwards [Metric.ball_mem_nhds M₀ zero_lt_one] with M hM
    have hE_lt : ‖M - M₀‖ ≤ 1 := (Metric.mem_ball.mp hM).le
    have hb := (hM₀ ▸ norm_rightCauchyGreen_sub_le M₀ M).trans (mul_le_mul_of_nonneg_right
      (show 2 * ‖M₀‖ + ‖M - M₀‖ ≤ 2 * ‖M₀‖ + 1 by linarith) (norm_nonneg (M - M₀)))
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hb

/-- First-order expansion of the deformed angle cosine as `M → s • R` (`R ∈ SO(d)`). -/
theorem isLittleO_angleCos_rightCauchyGreen {s : ℝ} (hs : 0 < s) {R : Mat(d)} (hR : R ∈ SO(d))
    {u v : Euc(d)} (hu : u ≠ 0) (hv : v ≠ 0) :
    (fun M : Mat(d) ↦ ⟪u, (rightCauchyGreen M).toEuclideanLin v⟫_ℝ /
        (Real.sqrt ⟪u, (rightCauchyGreen M).toEuclideanLin u⟫_ℝ *
          Real.sqrt ⟪v, (rightCauchyGreen M).toEuclideanLin v⟫_ℝ) -
      ⟪‖u‖⁻¹ • u, ‖v‖⁻¹ • v⟫_ℝ -
      angleErrorFirstOrder s u v (deviatoricCauchyGreen M)) =o[nhds (s • R)]
    (fun M ↦ ‖M - s • R‖) := by
  obtain ⟨ht, hO⟩ :=
    tendsto_and_isBigO_rightCauchyGreen s (mem_specialOrthogonalGroup_iff.mp hR).1
  exact ((isLittleO_angleCos_sub_angleErrorFirstOrder hs hu hv).comp_tendsto ht).trans_isBigO hO

/-- First-order expansion of the squared RoD ratio as `M → s • R` (`R ∈ SO(d)`). -/
theorem isLittleO_rodSq_rightCauchyGreen {s : ℝ} (hs : 0 < s) {R : Mat(d)} (hR : R ∈ SO(d))
    {u v : Euc(d)} (hu : u ≠ 0) (hv : v ≠ 0) :
    (fun M : Mat(d) ↦ ⟪u, (rightCauchyGreen M).toEuclideanLin u⟫_ℝ /
      ⟪v, (rightCauchyGreen M).toEuclideanLin v⟫_ℝ - ‖u‖ ^ 2 / ‖v‖ ^ 2 -
      rodErrorFirstOrder s u v (deviatoricCauchyGreen M)) =o[nhds (s • R)]
    (fun M ↦ ‖M - s • R‖) := by
  obtain ⟨ht, hO⟩ :=
    tendsto_and_isBigO_rightCauchyGreen s (mem_specialOrthogonalGroup_iff.mp hR).1
  exact ((isLittleO_rodSq_sub_rodErrorFirstOrder hs hu hv).comp_tendsto ht).trans_isBigO hO

end AngleAndRoDControl
end Papers.arxiv_2604_04027
end
