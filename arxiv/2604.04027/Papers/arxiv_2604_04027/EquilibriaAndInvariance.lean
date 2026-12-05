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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2604_04027.Defs

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Target Manifold Equilibria, Centroid Invariance, and Coordinate-Free Implementation

Equilibrium characterizations of distortion energies across connected dual simplicial graphs,
centroid conservation under internal Piola--Kirchhoff stress fields, and coordinate-free local
body-frame implementation of rotation- and similarity-invariant controllers under standard Lean
axioms.

## Main declarations

- **Target equilibria**: `mem_manifoldT_iff_forall_psiT_eq_zero`,
  `mem_manifoldTR_iff_forall_psiTR_eq_zero`, `mem_manifoldTS_iff_forall_psiTS_eq_zero`,
  `mem_manifoldTRS_or_const_iff_forall_psiTRS_eq_zero`, `mem_manifoldTRS_of_forall_psiTRS_eq_zero`,
  `mem_manifoldTRS_of_forall_psiTRS_eq_zero_of_exists_det_pos`.
- **Centroid invariance**: `formationCentroid`, `sum_controlField_eq_zero`,
  `hasDerivAt_formationCentroid_eq_zero`, `formationCentroid_eq_of_hasDerivAt_controlField`.
- **Coordinate-free local frames**: `localRelPos`, `localShapeMatrix`, `localDeformationGrad`,
  `localAgentControl`, `localAgentControl_congr_neighbors`, `localAgentControl_stressTR_eq`,
  `localAgentControl_stressTRS_eq`.

## Source correspondence

- `main.tex` (`arXiv:2604.04027v1`), Section IV-A, Lemma 1; Section IV-B, Lemma 2 and Lemma 3.

## Formalization Notes

- In Lemma 1 for `Ψ_TRS`, collapsed configurations `p_i = t` satisfy
  `F_e(p) = 0` and `Ψ_TRS(0) = 0` while `s > 0` in `ℳ_TRS`;
  `mem_manifoldTRS_or_const_iff_forall_psiTRS_eq_zero` proves the exact dichotomy.
- In Lemma 3, left-`SO(d)` covariance fails at singular matrices for
  `Proj_TR` and `P_TR` (e.g. `0` in `d = 2`) and for `P_TRS` (e.g. rank-1 `diag(1, 0, 0)` in
  `d = 3`); `localAgentControl_stressTR_eq` and `localAgentControl_stressTRS_eq` hold on
  `{p | ∀ e, 0 < det(F_e(p))}`. See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_04027

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Mat(" d ")" => Matrix (Fin d) (Fin d) ℝ
local notation "SO(" d ")" => specialOrthogonalGroup (Fin d) ℝ

/-! ### 1. Hyperplane Rigidity and Dual-Graph Affine Gluing -/

section HyperplaneEngine
variable {V E : Type*} {d : ℕ}

theorem exists_mem_inter_of_adj [DecidableEq V] [NeZero d] {F : SimplicialFormation V E d}
    {e₁ e₂ : E} (hadj : F.dualGraph.Adj e₁ e₂) :
    ∃ v₀ : V, v₀ ∈ Set.range (F.verts e₁) ∧ v₀ ∈ Set.range (F.verts e₂) := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp
    (lt_of_lt_of_le (NeZero.pos d) (F.dualGraph_adj_iff.mp hadj).2)
  rw [Finset.mem_inter, F.mem_vertexSet_iff, F.mem_vertexSet_iff] at hv₀; exact ⟨v₀, hv₀⟩

theorem finrank_span_sub_inter_vertexSet_ge [DecidableEq V]
    {F : SimplicialFormation V E d} {q : V → Euc(d)} (hq : NonDegenerateReference F q)
    {e₁ e₂ : E} (hadj : F.dualGraph.Adj e₁ e₂) {v₀ : V}
    (hv₀ : v₀ ∈ F.vertexSet e₁ ∩ F.vertexSet e₂) :
    d - 1 ≤ Module.finrank ℝ (Submodule.span ℝ
      ((fun v ↦ q v - q v₀) '' (↑(F.vertexSet e₁ ∩ F.vertexSet e₂) : Set V))) := by
  set S : Finset V := F.vertexSet e₁ ∩ F.vertexSet e₂
  obtain ⟨k₀, hk₀⟩ := F.mem_vertexSet_iff.mp (Finset.mem_of_mem_inter_left hv₀)
  let K : Finset (Fin (d + 1)) := Finset.univ.filter fun k ↦ F.verts e₁ k ∈ S
  have hK_img : K.image (F.verts e₁) = S := by
    ext v; simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨k, hk, hvk⟩ ↦ hvk ▸ hk, fun hvS ↦ ?_⟩
    obtain ⟨k, rfl⟩ := F.mem_vertexSet_iff.mp (Finset.mem_of_mem_inter_left hvS)
    exact ⟨k, hvS, rfl⟩
  have hK_card : d ≤ K.card := by
    have h1 : d ≤ S.card := (F.dualGraph_adj_iff.mp hadj).2
    rwa [← hK_img, Finset.card_image_of_injective _ (hq.verts_injective e₁)] at h1
  have hk₀_mem : k₀ ∈ K := by simp [K, hk₀, hv₀]
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ
    (fun k : Fin (d + 1) ↦ q (F.verts e₁ k)) k₀).mp (nonDegenerateReference_iff.mp hq e₁)
  let emb : {k : Fin (d + 1) // k ∈ K.erase k₀} → {k : Fin (d + 1) // k ≠ k₀} :=
    fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
  let g : {k : Fin (d + 1) // k ∈ K.erase k₀} → Euc(d) := fun x ↦ q (F.verts e₁ x.1) - q v₀
  have hli_g : LinearIndependent ℝ g := by
    have hg : g = (fun y : {k : Fin (d + 1) // k ≠ k₀} ↦
        q (F.verts e₁ y.1) - q (F.verts e₁ k₀)) ∘ emb := by ext x; simp [g, emb, hk₀]
    exact hg ▸ hli.comp emb fun _ _ h ↦ Subtype.ext (by simpa [emb] using h)
  have hsub : Set.range g ⊆ (fun v ↦ q v - q v₀) '' (↑S : Set V) := fun _ ⟨x, hx⟩ ↦
    hx ▸ ⟨F.verts e₁ x.1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase x.2)).2, rfl⟩
  have hmono := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) hsub)
  rw [finrank_span_eq_card hli_g, Fintype.card_coe, Finset.card_erase_of_mem hk₀_mem] at hmono
  omega

private lemma transpose_mem_specialOrthogonalGroup {Q : Mat(d)} (hQ : Q ∈ SO(d)) :
    Qᵀ ∈ SO(d) := by
  obtain ⟨hQ_orth, hQ_det⟩ := mem_specialOrthogonalGroup_iff.mp hQ
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  exact ⟨by simpa using (mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ_orth,
    by rw [det_transpose, hQ_det]⟩
private lemma toEuclideanLin_transpose_mul_self {Q : Mat(d)}
    (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) (x : Euc(d)) :
    Qᵀ.toEuclideanLin (Q.toEuclideanLin x) = x := by
  simpa [toEuclideanLin, Matrix.toLpLin_one, (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ] using
    congrArg (fun L : Euc(d) →ₗ[ℝ] Euc(d) ↦ L x)
      (Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) Qᵀ Q).symm
private lemma inner_toEuclideanLin_mul_left (A : Mat(d)) (x y : Euc(d)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin,
    toLpLin_apply, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
private lemma inner_toEuclideanLin_of_mem_orthogonalGroup {Q : Mat(d)}
    (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) (x y : Euc(d)) :
    ⟪Q.toEuclideanLin x, Q.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [inner_toEuclideanLin_mul_left, toEuclideanLin_transpose_mul_self hQ]
private lemma norm_toEuclideanLin_of_mem_orthogonalGroup {Q : Mat(d)}
    (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) (x : Euc(d)) : ‖Q.toEuclideanLin x‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_toEuclideanLin_of_mem_orthogonalGroup hQ]
private lemma exists_nonzero_mem_of_finrank_pos {P : Submodule ℝ Euc(d)}
    (hP : 1 ≤ Module.finrank ℝ P) : ∃ x ∈ P, x ≠ 0 :=
  (Submodule.ne_bot_iff P).mp fun hbot ↦ by rw [hbot, finrank_bot] at hP; omega
private lemma eq_top_or_exists_unit_normal {P : Submodule ℝ Euc(d)}
    (hP : d - 1 ≤ Module.finrank ℝ P) : P = ⊤ ∨ ∃ u : Euc(d),
      u ∈ Pᗮ ∧ ‖u‖ = 1 ∧ ⟪u, u⟫_ℝ = 1 ∧ Pᗮ = ℝ ∙ u ∧ ∀ z, z - ⟪u, z⟫_ℝ • u ∈ P := by
  have hsum : Module.finrank ℝ P + Module.finrank ℝ Pᗮ = d := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal P
  rcases Nat.eq_zero_or_eq_succ_pred (Module.finrank ℝ Pᗮ) with h0 | h1
  · exact Or.inl (Submodule.eq_top_of_finrank_eq (by rw [finrank_euclideanSpace_fin]; omega))
  · right; have hfr1 : Module.finrank ℝ Pᗮ = 1 := by omega
    obtain ⟨w, hwP, hw_ne⟩ := exists_nonzero_mem_of_finrank_pos (P := Pᗮ) (by omega)
    let u : Euc(d) := ‖w‖⁻¹ • w; have huP : u ∈ Pᗮ := Pᗮ.smul_mem _ hwP
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have hu_inner : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hspan : Pᗮ = ℝ ∙ u := eq_span_singleton_of_mem_of_finrank_eq_one hfr1 huP hu_ne
    refine ⟨u, huP, hu_norm, hu_inner, hspan, fun z ↦ ?_⟩
    rw [← Submodule.orthogonal_orthogonal P, hspan,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      hu_inner, mul_one, sub_self]

/-- Special orthogonal matrices agreeing on a subspace of dimension at least `d - 1` coincide. -/
theorem eq_of_mem_specialOrthogonalGroup_of_eq_on_hyperplane {P : Submodule ℝ Euc(d)}
    (hP : d - 1 ≤ Module.finrank ℝ P) {R₁ R₂ : Mat(d)} (hR₁ : R₁ ∈ SO(d)) (hR₂ : R₂ ∈ SO(d))
    (heq : ∀ x ∈ P, R₁.toEuclideanLin x = R₂.toEuclideanLin x) : R₁ = R₂ := by
  let R : Mat(d) := R₂ᵀ * R₁
  obtain ⟨hR_orth, hR_det⟩ := mem_specialOrthogonalGroup_iff.mp
    (Submonoid.mul_mem _ (transpose_mem_specialOrthogonalGroup hR₂) hR₁)
  have hR₂_orth := (mem_specialOrthogonalGroup_iff.mp hR₂).1
  have hR_fix : ∀ x ∈ P, R.toEuclideanLin x = x := fun x hx ↦ by
    simpa [R, toEuclideanLin, heq x hx] using toEuclideanLin_transpose_mul_self hR₂_orth x
  suffices hall : ∀ z : Euc(d), R.toEuclideanLin z = z by
    have hR1 : R₂ᵀ * R₁ = 1 := toEuclideanLin.injective <| LinearMap.ext fun z ↦ by
      rw [show R₂ᵀ * R₁ = R from rfl, hall z]; simp [toEuclideanLin, Matrix.toLpLin_one]
    rw [← one_mul R₁, ← (mem_orthogonalGroup_iff (Fin d) ℝ).mp hR₂_orth, mul_assoc, hR1, mul_one]
  rcases eq_top_or_exists_unit_normal hP with rfl | ⟨u, huP, hu_norm, hu_inner, hspan, hdecomp⟩
  · exact fun z ↦ hR_fix z Submodule.mem_top
  · have hRu_mem : R.toEuclideanLin u ∈ Pᗮ := (Submodule.mem_orthogonal' P _).mpr fun y hy ↦ by
      rw [← hR_fix y hy, inner_toEuclideanLin_of_mem_orthogonalGroup hR_orth]
      exact (Submodule.mem_orthogonal' P u).mp huP y hy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hRu_mem)
    have hc_abs : |c| = 1 := by
      have hn := norm_toEuclideanLin_of_mem_orthogonalGroup hR_orth u
      rwa [← hc, norm_smul, Real.norm_eq_abs, hu_norm, mul_one] at hn
    rcases (abs_eq (zero_le_one' ℝ)).mp hc_abs with rfl | rfl
    · intro z; have hz := hR_fix (z - ⟪u, z⟫_ℝ • u) (hdecomp z)
      rw [map_sub, map_smul, ← hc, one_smul] at hz; exact sub_left_inj.mp hz
    · exfalso; let A : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ -2 * u.ofLp i
      let B : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ u.ofLp j
      have hR_mat : R = 1 + A * B := toEuclideanLin.injective <| LinearMap.ext fun z ↦ by
        have hz := hR_fix (z - ⟪u, z⟫_ℝ • u) (hdecomp z)
        rw [map_sub, map_smul, ← hc, neg_one_smul] at hz
        ext i; have hi := congrArg (fun v : Euc(d) ↦ v.ofLp i) hz
        simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, A, B, toEuclideanLin,
          toLpLin_apply, Matrix.mulVec, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
          Fin.sum_univ_one, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi ⊢
        have hsum : ∑ x : Fin d, -2 * u.ofLp i * u.ofLp x * z.ofLp x =
            -2 * u.ofLp i * ∑ x : Fin d, z.ofLp x * u.ofLp x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
        linarith
      have hdet_neg : R.det = -1 := by
        rw [hR_mat, Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
        simp only [A, B, Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.mul_apply,
          Matrix.of_apply]
        have hsum_sq : ∑ x : Fin d, u.ofLp x * (-2 * u.ofLp x) =
            -2 * ∑ x : Fin d, u.ofLp x * u.ofLp x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hu_inner
        linarith
      linarith

theorem eq_of_skewSymm_of_eq_on_hyperplane {P : Submodule ℝ Euc(d)}
    (hP : d - 1 ≤ Module.finrank ℝ P) {Ω₁ Ω₂ : Mat(d)} (hΩ₁ : Ω₁ᵀ = -Ω₁) (hΩ₂ : Ω₂ᵀ = -Ω₂)
    (heq : ∀ x ∈ P, Ω₁.toEuclideanLin x = Ω₂.toEuclideanLin x) : Ω₁ = Ω₂ := by
  set Δ : Mat(d) := Ω₁ - Ω₂
  have hΔ_skew : Δᵀ = -Δ := by
    ext i j; have h1 := congrFun (congrFun hΩ₁ i) j; have h2 := congrFun (congrFun hΩ₂ i) j
    simp only [Δ, Matrix.sub_apply, Matrix.transpose_apply, Matrix.neg_apply] at h1 h2 ⊢; linarith
  have hΔ_self (x : Euc(d)) : ⟪Δ.toEuclideanLin x, x⟫_ℝ = 0 := by
    have h := inner_toEuclideanLin_mul_left Δ x x
    rw [hΔ_skew, map_neg, LinearMap.neg_apply, inner_neg_right, real_inner_comm] at h
    rw [real_inner_comm]; linarith
  have hΔ_zero : ∀ x ∈ P, Δ.toEuclideanLin x = 0 := fun x hx ↦ by
    simp [Δ, map_sub, LinearMap.sub_apply, heq x hx]
  suffices hall : ∀ z : Euc(d), Δ.toEuclideanLin z = 0 from
    sub_eq_zero.mp <| toEuclideanLin.injective <| LinearMap.ext fun z ↦ by
      rw [hall z, map_zero]; rfl
  rcases eq_top_or_exists_unit_normal hP with rfl | ⟨u, _, _, _, _, hdecomp⟩
  · exact fun z ↦ hΔ_zero z Submodule.mem_top
  · have hΔu : Δ.toEuclideanLin u = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp; set z := Δ.toEuclideanLin u
      have hp : ⟪z, z - ⟪u, z⟫_ℝ • u⟫_ℝ = 0 := by
        rw [inner_toEuclideanLin_mul_left, hΔ_skew, map_neg, LinearMap.neg_apply,
          hΔ_zero _ (hdecomp z), neg_zero, inner_zero_right]
      rwa [inner_sub_right, inner_smul_right, hΔ_self u, mul_zero, sub_zero] at hp
    intro z; simpa [map_sub, map_smul, hΔu] using hΔ_zero (z - ⟪u, z⟫_ℝ • u) (hdecomp z)

theorem eq_of_smul_one_of_eq_on_hyperplane (hd : 2 ≤ d) {P : Submodule ℝ Euc(d)}
    (hP : d - 1 ≤ Module.finrank ℝ P) {s₁ s₂ : ℝ}
    (heq : ∀ x ∈ P, (s₁ • (1 : Mat(d))).toEuclideanLin x = (s₂ • (1 : Mat(d))).toEuclideanLin x) :
    s₁ = s₂ := by
  obtain ⟨x, hxP, hx_ne⟩ := exists_nonzero_mem_of_finrank_pos (P := P) (by omega)
  have hx := heq x hxP; simp only [map_smul, LinearMap.smul_apply, toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.id_apply] at hx
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hx, sub_self])).resolve_right hx_ne)

theorem eq_of_nonneg_smul_specialOrthogonal_of_eq_on_hyperplane (hd : 2 ≤ d)
    {P : Submodule ℝ Euc(d)} (hP : d - 1 ≤ Module.finrank ℝ P) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) {R₁ R₂ : Mat(d)} (hR₁ : R₁ ∈ SO(d)) (hR₂ : R₂ ∈ SO(d))
    (heq : ∀ x ∈ P, (s₁ • R₁).toEuclideanLin x = (s₂ • R₂).toEuclideanLin x) :
    s₁ = s₂ ∧ s₁ • R₁ = s₂ • R₂ ∧ (0 < s₁ → R₁ = R₂) := by
  obtain ⟨x, hxP, hx_ne⟩ := exists_nonzero_mem_of_finrank_pos (P := P) (by omega)
  have hnorm := congrArg norm (heq x hxP)
  simp only [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
    norm_toEuclideanLin_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hR₁).1,
    norm_toEuclideanLin_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hR₂).1,
    abs_of_nonneg hs₁, abs_of_nonneg hs₂] at hnorm
  have hs_eq : s₁ = s₂ := mul_right_cancel₀ (norm_ne_zero_iff.mpr hx_ne) hnorm; subst hs_eq
  have hpos_imp : 0 < s₁ → R₁ = R₂ := fun hs_pos ↦
    eq_of_mem_specialOrthogonalGroup_of_eq_on_hyperplane hP hR₁ hR₂ fun y hy ↦
      smul_right_injective _ hs_pos.ne' (by simpa [map_smul] using heq y hy)
  refine ⟨rfl, ?_, hpos_imp⟩
  rcases eq_or_lt_of_le hs₁ with rfl | hpos; · simp
  · rw [hpos_imp hpos]

theorem eq_of_smul_one_add_skewSymm_of_eq_on_hyperplane (hd : 2 ≤ d)
    {P : Submodule ℝ Euc(d)} (hP : d - 1 ≤ Module.finrank ℝ P) {s₁ s₂ : ℝ} {Ω₁ Ω₂ : Mat(d)}
    (hΩ₁ : Ω₁ᵀ = -Ω₁) (hΩ₂ : Ω₂ᵀ = -Ω₂)
    (heq : ∀ x ∈ P, (s₁ • (1 : Mat(d)) + Ω₁).toEuclideanLin x =
      (s₂ • (1 : Mat(d)) + Ω₂).toEuclideanLin x) : s₁ = s₂ ∧ Ω₁ = Ω₂ := by
  have hskew {Ω : Mat(d)} (hΩ : Ωᵀ = -Ω) (x : Euc(d)) : ⟪x, Ω.toEuclideanLin x⟫_ℝ = 0 := by
    have h := inner_toEuclideanLin_mul_left Ω x x
    rw [hΩ, map_neg, LinearMap.neg_apply, inner_neg_right, real_inner_comm] at h; linarith
  obtain ⟨x, hxP, hx_ne⟩ := exists_nonzero_mem_of_finrank_pos (P := P) (by omega)
  have hinner := congrArg (fun v ↦ ⟪x, v⟫_ℝ) (heq x hxP)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.id_apply, inner_add_right, inner_smul_right,
    hskew hΩ₁ x, hskew hΩ₂ x, add_zero] at hinner
  have hs_eq : s₁ = s₂ := mul_right_cancel₀ (inner_self_ne_zero.mpr hx_ne) hinner; subst hs_eq
  exact ⟨rfl, eq_of_skewSymm_of_eq_on_hyperplane hP hΩ₁ hΩ₂ fun y hy ↦
    by simpa [map_add] using heq y hy⟩

theorem eq_deformationGrad_affine_on_elem {F : SimplicialFormation V E d} {q : V → Euc(d)}
    (hq : NonDegenerateReference F q) (p : V → Euc(d)) (e : E) {i : V}
    (hi : i ∈ Set.range (F.verts e)) :
    p i = (deformationGrad F q p e).toEuclideanLin (q i) +
      (p (F.verts e 0) - (deformationGrad F q p e).toEuclideanLin (q (F.verts e 0))) := by
  have hsub := deformationGrad_toEuclideanLin_sub hq p e hi ⟨0, rfl⟩
  rw [map_sub] at hsub; rw [← sub_add_cancel (p i) (p (F.verts e 0)), ← hsub]; abel
theorem exists_hyperplane_eq_of_adj [DecidableEq V] [NeZero d] {F : SimplicialFormation V E d}
    {q : V → Euc(d)} (hq : NonDegenerateReference F q) {p : V → Euc(d)}
    {A : E → Mat(d)} {t : E → Euc(d)}
    (hp : ∀ e, ∀ i ∈ Set.range (F.verts e), p i = (A e).toEuclideanLin (q i) + t e)
    {e₁ e₂ : E} (hadj : F.dualGraph.Adj e₁ e₂) :
    ∃ P : Submodule ℝ Euc(d), d - 1 ≤ Module.finrank ℝ P ∧
      ∀ x ∈ P, (A e₁).toEuclideanLin x = (A e₂).toEuclideanLin x := by
  obtain ⟨v₀, hv₀₁, hv₀₂⟩ := exists_mem_inter_of_adj hadj
  have hv₀_mem : v₀ ∈ F.vertexSet e₁ ∩ F.vertexSet e₂ :=
    Finset.mem_inter.mpr ⟨F.mem_vertexSet_iff.mpr hv₀₁, F.mem_vertexSet_iff.mpr hv₀₂⟩
  refine ⟨Submodule.span ℝ ((fun v ↦ q v - q v₀) '' ↑(F.vertexSet e₁ ∩ F.vertexSet e₂)),
    finrank_span_sub_inter_vertexSet_ge hq hadj hv₀_mem, fun x hx ↦ ?_⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
    (fun c _ _ hx ↦ by rw [map_smul, map_smul, hx]) hx
  rintro _ ⟨v, hv, rfl⟩; have hv' : v ∈ F.vertexSet e₁ ∩ F.vertexSet e₂ := hv
  rw [Finset.mem_inter, F.mem_vertexSet_iff, F.mem_vertexSet_iff] at hv'
  have h1 : (A e₁).toEuclideanLin (q v) - (A e₁).toEuclideanLin (q v₀) = p v - p v₀ := by
    rw [hp e₁ v hv'.1, hp e₁ v₀ hv₀₁]; abel
  have h2 : (A e₂).toEuclideanLin (q v) - (A e₂).toEuclideanLin (q v₀) = p v - p v₀ := by
    rw [hp e₂ v hv'.2, hp e₂ v₀ hv₀₂]; abel
  rw [map_sub, map_sub, h1, h2]

/-- Local affine maps agreeing linearly along `F.dualGraph` glue to a global affine map. -/
theorem exists_global_affine_of_local_affine [DecidableEq V] [NeZero d]
    {F : SimplicialFormation V E d} (hconn : DualGraphConnected F) {q p : V → Euc(d)}
    {A : E → Mat(d)} {t : E → Euc(d)}
    (hp : ∀ e, ∀ i ∈ Set.range (F.verts e), p i = (A e).toEuclideanLin (q i) + t e)
    (hA : ∀ e₁ e₂, F.dualGraph.Adj e₁ e₂ → A e₁ = A e₂) :
    ∃ e₀ : E, ∀ i : V, p i = (A e₀).toEuclideanLin (q i) + t e₀ := by
  rw [dualGraphConnected_iff] at hconn; obtain ⟨e₀⟩ := hconn.nonempty
  have hreach : ∀ e : E, A e = A e₀ ∧ t e = t e₀ := fun e ↦ by
    induction (F.dualGraph.reachable_iff_reflTransGen e₀ e).mp (hconn.preconnected e₀ e) with
    | refl => exact ⟨rfl, rfl⟩
    | tail _ hadj ih =>
      have hAe := hA _ _ hadj; obtain ⟨v₀, hv₁, hv₂⟩ := exists_mem_inter_of_adj hadj
      exact ⟨hAe.symm.trans ih.1,
        (add_left_cancel ((hAe ▸ hp _ v₀ hv₁).symm.trans (hp _ v₀ hv₂))).symm.trans ih.2⟩
  refine ⟨e₀, fun i ↦ ?_⟩; obtain ⟨e, hi⟩ := F.covers i
  rw [hp e i hi, (hreach e).1, (hreach e).2]
private lemma exists_global_affine_of_hyperplane_rigidity_priv [DecidableEq V] [NeZero d]
    {F : SimplicialFormation V E d} {q : V → Euc(d)} (hq : NonDegenerateReference F q)
    (hconn : DualGraphConnected F) {p : V → Euc(d)} {A : E → Mat(d)} {t : E → Euc(d)}
    (hp : ∀ e, ∀ i ∈ Set.range (F.verts e), p i = (A e).toEuclideanLin (q i) + t e)
    (hrig : ∀ P : Submodule ℝ Euc(d), d - 1 ≤ Module.finrank ℝ P →
      ∀ e₁ e₂, (∀ x ∈ P, (A e₁).toEuclideanLin x = (A e₂).toEuclideanLin x) → A e₁ = A e₂) :
    ∃ e₀ : E, ∀ i : V, p i = (A e₀).toEuclideanLin (q i) + t e₀ :=
  exists_global_affine_of_local_affine hconn hp fun e₁ e₂ hadj ↦
    let ⟨P, hP, heq⟩ := exists_hyperplane_eq_of_adj hq hp hadj; hrig P hP e₁ e₂ heq
end HyperplaneEngine

/-! ### 2. Zero-Energy Target Manifold Characterizations -/

section TargetEquilibria

theorem psiTRS_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) {M : Mat(d)} :
    psiTRS M = 0 ↔ ∃ s : ℝ, 0 ≤ s ∧ ∃ R ∈ SO(d), M = s • R := by
  refine ⟨fun h0 ↦ ?_, fun ⟨s, hs, R, hR, hM⟩ ↦ ?_⟩
  · rw [psiTRS_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, projTRS_def] at h0
    exact ⟨scaleTRS M, scaleTRS_nonneg hd M, projTR M, projTR_mem_specialOrthogonalGroup M, h0⟩
  · subst hM; rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp [psiTRS_def, projTRS_def, scaleTRS_def]
    · have hge := psiTRS_nonneg (s • R); rw [psiTRS_eq_sInf_similarity hd] at hge ⊢
      exact le_antisymm (csInf_le ⟨0, by rintro _ ⟨X, _, rfl⟩; exact sq_nonneg _⟩
        ⟨s • R, mem_similarityCone_iff.mpr ⟨s, hs_pos, R, hR, rfl⟩, by simp⟩) hge

variable {V E : Type*} [DecidableEq V] {d : ℕ} {F : SimplicialFormation V E d} {q : V → Euc(d)}

theorem mem_manifoldT_of_forall_psiT_eq_zero [NeZero d] (hq : NonDegenerateReference F q)
    (hconn : DualGraphConnected F) {p : Config V d}
    (hpsi : ∀ e : E, psiT (deformationGrad F q p.ofLp e) = 0) : p ∈ manifoldT q := by
  have hF (e : E) : deformationGrad F q p.ofLp e = 1 := psiT_eq_zero_iff.mp (hpsi e)
  obtain ⟨e₀, hall⟩ := exists_global_affine_of_local_affine hconn
    (fun e i hi ↦ eq_deformationGrad_affine_on_elem hq p.ofLp e hi)
    (fun e₁ e₂ _ ↦ by rw [hF e₁, hF e₂])
  refine mem_manifoldT_iff.mpr ⟨p.ofLp (F.verts e₀ 0) -
    (deformationGrad F q p.ofLp e₀).toEuclideanLin (q (F.verts e₀ 0)), fun i ↦ ?_⟩
  have hi := hall i; rw [hF e₀] at hi ⊢; simpa [toEuclideanLin, Matrix.toLpLin_one] using hi

/-- Exact zero-energy characterization of `manifoldT q`. -/
theorem mem_manifoldT_iff_forall_psiT_eq_zero [NeZero d] (hq : NonDegenerateReference F q)
    (hconn : DualGraphConnected F) {p : Config V d} :
    p ∈ manifoldT q ↔ ∀ e : E, psiT (deformationGrad F q p.ofLp e) = 0 :=
  ⟨fun hp e ↦ let ⟨t, ht⟩ := mem_manifoldT_iff.mp hp
    by rw [deformationGrad_affine hq (A := 1) (t := t) fun i _ ↦ by
         simpa [toEuclideanLin, Matrix.toLpLin_one] using ht i, psiT_one],
   mem_manifoldT_of_forall_psiT_eq_zero hq hconn⟩

theorem mem_manifoldTR_of_forall_psiTR_eq_zero [NeZero d] (hq : NonDegenerateReference F q)
    (hconn : DualGraphConnected F) {p : Config V d}
    (hpsi : ∀ e : E, psiTR (deformationGrad F q p.ofLp e) = 0) : p ∈ manifoldTR q := by
  have hSO (e : E) : deformationGrad F q p.ofLp e ∈ SO(d) := psiTR_eq_zero_iff.mp (hpsi e)
  obtain ⟨e₀, hall⟩ := exists_global_affine_of_hyperplane_rigidity_priv hq hconn
    (fun e i hi ↦ eq_deformationGrad_affine_on_elem hq p.ofLp e hi) fun P hP e₁ e₂ heq ↦
      eq_of_mem_specialOrthogonalGroup_of_eq_on_hyperplane hP (hSO e₁) (hSO e₂) heq
  exact mem_manifoldTR_iff.mpr ⟨deformationGrad F q p.ofLp e₀, hSO e₀, _, hall⟩

/-- Exact zero-energy characterization of `manifoldTR q`. -/
theorem mem_manifoldTR_iff_forall_psiTR_eq_zero [NeZero d] (hq : NonDegenerateReference F q)
    (hconn : DualGraphConnected F) {p : Config V d} :
    p ∈ manifoldTR q ↔ ∀ e : E, psiTR (deformationGrad F q p.ofLp e) = 0 :=
  ⟨fun hp e ↦ let ⟨R, hR, _, ht⟩ := mem_manifoldTR_iff.mp hp
    by rw [deformationGrad_affine hq fun i _ ↦ ht i]; exact psiTR_eq_zero_iff.mpr hR,
   mem_manifoldTR_of_forall_psiTR_eq_zero hq hconn⟩

theorem mem_manifoldTS_of_forall_psiTS_eq_zero (hd : 2 ≤ d) (hq : NonDegenerateReference F q)
    (hconn : DualGraphConnected F) {p : Config V d}
    (hpsi : ∀ e : E, psiTS (deformationGrad F q p.ofLp e) = 0) : p ∈ manifoldTS q := by
  have : NeZero d := ⟨by omega⟩; choose s hs_eq using fun e ↦ (psiTS_eq_zero_iff _).mp (hpsi e)
  obtain ⟨e₀, hall⟩ := exists_global_affine_of_hyperplane_rigidity_priv hq hconn
    (fun e i hi ↦ eq_deformationGrad_affine_on_elem hq p.ofLp e hi) fun P hP e₁ e₂ heq ↦ by
      rw [hs_eq e₁, hs_eq e₂] at heq ⊢; rw [eq_of_smul_one_of_eq_on_hyperplane hd hP heq]
  refine mem_manifoldTS_iff.mpr ⟨s e₀, p.ofLp (F.verts e₀ 0) -
    (deformationGrad F q p.ofLp e₀).toEuclideanLin (q (F.verts e₀ 0)), fun i ↦ ?_⟩
  have hi := hall i; rw [hs_eq e₀] at hi ⊢; simpa [toEuclideanLin, Matrix.toLpLin_one] using hi

/-- Exact zero-energy characterization of `manifoldTS q` in dimension `2 ≤ d`. -/
theorem mem_manifoldTS_iff_forall_psiTS_eq_zero (hd : 2 ≤ d) (hq : NonDegenerateReference F q)
    (hconn : DualGraphConnected F) {p : Config V d} :
    p ∈ manifoldTS q ↔ ∀ e : E, psiTS (deformationGrad F q p.ofLp e) = 0 :=
  ⟨fun hp e ↦ let ⟨s, t, ht⟩ := mem_manifoldTS_iff.mp hp
    by rw [deformationGrad_affine hq (A := s • 1) (t := t) fun i _ ↦ by
         simpa [toEuclideanLin, Matrix.toLpLin_one] using ht i]
       exact (psiTS_eq_zero_iff _).mpr ⟨s, rfl⟩,
   mem_manifoldTS_of_forall_psiTS_eq_zero hd hq hconn⟩

/-- Unconditional zero-energy dichotomy for `psiTRS` in dimension `2 ≤ d`. -/
theorem mem_manifoldTRS_or_const_iff_forall_psiTRS_eq_zero (hd : 2 ≤ d)
    (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F) {p : Config V d} :
    (∀ e : E, psiTRS (deformationGrad F q p.ofLp e) = 0) ↔
      p ∈ manifoldTRS q ∨ ∃ t : Euc(d), ∀ i : V, p.ofLp i = t := by
  have : NeZero d := ⟨by omega⟩; constructor
  · intro hpsi; choose s hs R hR hF_eq using fun e ↦ (psiTRS_eq_zero_iff hd).mp (hpsi e)
    obtain ⟨e₀, hall⟩ := exists_global_affine_of_hyperplane_rigidity_priv hq hconn
      (fun e i hi ↦ eq_deformationGrad_affine_on_elem hq p.ofLp e hi) fun P hP e₁ e₂ heq ↦ by
        rw [hF_eq e₁, hF_eq e₂] at heq ⊢
        exact (eq_of_nonneg_smul_specialOrthogonal_of_eq_on_hyperplane hd hP
          (hs e₁) (hs e₂) (hR e₁) (hR e₂) heq).2.1
    rcases eq_or_lt_of_le (hs e₀) with hs0 | hs_pos
    · exact Or.inr ⟨p.ofLp (F.verts e₀ 0), fun i ↦ by
        have hi := hall i; rw [hF_eq e₀, ← hs0] at hi; simpa using hi⟩
    · exact Or.inl <| mem_manifoldTRS_iff.mpr ⟨s e₀, hs_pos, R e₀, hR e₀, p.ofLp (F.verts e₀ 0) -
        (s e₀ • R e₀).toEuclideanLin (q (F.verts e₀ 0)), fun i ↦ by
        have hi := hall i; rwa [hF_eq e₀] at hi⟩
  · rintro (hp | ⟨t, ht⟩) e
    · obtain ⟨s, hs, R, hR, t, ht⟩ := mem_manifoldTRS_iff.mp hp
      rw [deformationGrad_affine hq fun i _ ↦ ht i]
      exact (psiTRS_eq_zero_iff hd).mpr ⟨s, hs.le, R, hR, rfl⟩
    · rw [deformationGrad_affine hq (A := 0) (t := t) fun i _ ↦ by simpa using ht i]
      exact (psiTRS_eq_zero_iff hd).mpr ⟨0, le_rfl, 1, OneMemClass.one_mem _, by simp⟩

/-- Non-collapsed configurations with zero `psiTRS` distortion belong to `manifoldTRS q`. -/
theorem mem_manifoldTRS_of_forall_psiTRS_eq_zero (hd : 2 ≤ d) (hq : NonDegenerateReference F q)
    (hconn : DualGraphConnected F) {p : Config V d} (hne : ¬ ∃ t : Euc(d), ∀ i : V, p.ofLp i = t)
    (hpsi : ∀ e : E, psiTRS (deformationGrad F q p.ofLp e) = 0) : p ∈ manifoldTRS q :=
  ((mem_manifoldTRS_or_const_iff_forall_psiTRS_eq_zero hd hq hconn).mp hpsi).resolve_right hne

theorem mem_manifoldTRS_of_forall_psiTRS_eq_zero_of_exists_ne_zero (hd : 2 ≤ d)
    (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F) {p : Config V d}
    (hne : ∃ e : E, deformationGrad F q p.ofLp e ≠ 0)
    (hpsi : ∀ e : E, psiTRS (deformationGrad F q p.ofLp e) = 0) : p ∈ manifoldTRS q :=
  mem_manifoldTRS_of_forall_psiTRS_eq_zero hd hq hconn (fun ⟨t, ht⟩ ↦ let ⟨e, he⟩ := hne
    he (deformationGrad_affine hq (A := 0) (t := t) fun i _ ↦ by simpa using ht i)) hpsi

theorem mem_manifoldTRS_of_forall_psiTRS_eq_zero_of_exists_det_pos (hd : 2 ≤ d)
    (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F) {p : Config V d}
    (hdet : ∃ e : E, 0 < (deformationGrad F q p.ofLp e).det)
    (hpsi : ∀ e : E, psiTRS (deformationGrad F q p.ofLp e) = 0) : p ∈ manifoldTRS q := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega); obtain ⟨e, he⟩ := hdet
  exact mem_manifoldTRS_of_forall_psiTRS_eq_zero_of_exists_ne_zero hd hq hconn
    ⟨e, fun h0 ↦ lt_irrefl (0 : ℝ) (by rwa [h0, Matrix.det_zero] at he)⟩ hpsi

end TargetEquilibria

/-! ### 3. Centroid Invariance -/

section CentroidInvariance
variable {V E : Type*} {d : ℕ}

/-- Arithmetic mean position `(card V)⁻¹ • ∑ i, p_i` of all agents in the formation. -/
def formationCentroid [Fintype V] (p : Config V d) : Euc(d) :=
  (Fintype.card V : ℝ)⁻¹ • ∑ i : V, p.ofLp i
theorem formationCentroid_def [Fintype V] : (formationCentroid : Config V d → Euc(d)) =
    fun p ↦ (Fintype.card V : ℝ)⁻¹ • ∑ i : V, p.ofLp i := by rfl
@[simp, grind =] theorem formationCentroid_apply [Fintype V] (p : Config V d) :
    formationCentroid p = (Fintype.card V : ℝ)⁻¹ • ∑ i : V, p.ofLp i := by rfl

theorem totalEnergy_translation [Fintype E] (F : SimplicialFormation V E d) (q : V → Euc(d))
    (w : E → ℝ) (Ψ : Mat(d) → ℝ) (p : Config V d) (t : Euc(d)) :
    totalEnergy F q w Ψ (WithLp.toLp 2 fun i ↦ p.ofLp i + t) = totalEnergy F q w Ψ p := by
  simp only [totalEnergy_def, deformationGrad_translation]
theorem sum_elemForce_eq_zero [Fintype V] [DecidableEq V] (F : SimplicialFormation V E d)
    (q : V → Euc(d)) (e : E) (P : Mat(d)) : ∑ i : V, (elemForce F q e P).ofLp i = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp; set v := ∑ i : V, (elemForce F q e P).ofLp i
  let u : Config V d := WithLp.toLp 2 fun _ : V ↦ v
  have hinner : ⟪elemForce F q e P, u⟫_ℝ = ⟪v, v⟫_ℝ := by rw [PiLp.inner_apply, sum_inner]
  have hu_eq : u.ofLp = fun i : V ↦ (0 : V → Euc(d)) i + v := by ext i r; simp [u]
  have h0 : deformationGrad F q (0 : V → Euc(d)) e = 0 := by
    simpa using deformationGrad_smul F q 0 (0 : V → Euc(d)) e
  rw [← hinner, inner_elemForce_eq, hu_eq, deformationGrad_translation, h0, inner_zero_right]
theorem sum_controlField_eq_zero [Fintype V] [DecidableEq V] [Fintype E]
    (F : SimplicialFormation V E d) (q : V → Euc(d)) (w : E → ℝ) (P_fn : Mat(d) → Mat(d))
    (p : Config V d) : ∑ i : V, (controlField F q w P_fn p).ofLp i = 0 := by
  rw [controlField_def]
  have hval (i : V) :
      (-(∑ e : E, w e • elemForce F q e (P_fn (deformationGrad F q p.ofLp e)))).ofLp i =
        -∑ e : E, w e • (elemForce F q e (P_fn (deformationGrad F q p.ofLp e))).ofLp i := by
    ext r; simp [Finset.sum_apply]
  simp_rw [hval, Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, sum_elemForce_eq_zero, smul_zero, Finset.sum_const_zero, neg_zero]
theorem formationCentroid_controlField_eq_zero [Fintype V] [DecidableEq V] [Fintype E]
    (F : SimplicialFormation V E d) (q : V → Euc(d)) (w : E → ℝ) (P_fn : Mat(d) → Mat(d))
    (p : Config V d) : formationCentroid (controlField F q w P_fn p) = 0 := by
  rw [formationCentroid_apply, sum_controlField_eq_zero, smul_zero]

private def formationCentroidCLM [Fintype V] : Config V d →L[ℝ] Euc(d) :=
  LinearMap.toContinuousLinearMap
    { toFun := formationCentroid
      map_add' := fun x y ↦ by
        ext r; simp [formationCentroid_apply, Finset.sum_apply, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext r; simp [formationCentroid_apply, Finset.sum_apply, Finset.mul_sum, mul_left_comm] }

section TrajectoryCentroid
variable [Fintype V] [DecidableEq V] [Fintype E]
variable {F : SimplicialFormation V E d} {q : V → Euc(d)} {w : E → ℝ} {P_fn : Mat(d) → Mat(d)}

theorem hasDerivWithinAt_formationCentroid_eq_zero {p : ℝ → Config V d} {s : Set ℝ} {t : ℝ}
    (hp : HasDerivWithinAt p (controlField F q w P_fn (p t)) s t) :
    HasDerivWithinAt (fun r ↦ formationCentroid (p r)) 0 s t := by
  have hclm := (formationCentroidCLM (V := V) (d := d)).hasFDerivAt.comp_hasDerivWithinAt t hp
  change HasDerivWithinAt (formationCentroidCLM ∘ p)
    (formationCentroid (controlField F q w P_fn (p t))) s t at hclm
  rwa [formationCentroid_controlField_eq_zero] at hclm
/-- Along any trajectory tangent to `controlField`, the formation centroid has zero derivative. -/
theorem hasDerivAt_formationCentroid_eq_zero {p : ℝ → Config V d} {t : ℝ}
    (hp : HasDerivAt p (controlField F q w P_fn (p t)) t) :
    HasDerivAt (fun r ↦ formationCentroid (p r)) 0 t := by
  rw [← hasDerivWithinAt_univ] at hp ⊢; exact hasDerivWithinAt_formationCentroid_eq_zero hp
theorem formationCentroid_eq_of_hasDerivWithinAt_controlField {p : ℝ → Config V d}
    (hp : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt p (controlField F q w P_fn (p t)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : formationCentroid (p t) = formationCentroid (p 0) := by
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r ↦ formationCentroid (p r)) (f' := fun _ ↦ 0) (C := 0)
    (fun r hr ↦ hasDerivWithinAt_formationCentroid_eq_zero (hp r hr))
    (fun _ _ ↦ by simp) (convex_Ici 0) (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip
/-- Centroid conservation on `[0, ∞)` along trajectories of the distributed control field. -/
theorem formationCentroid_eq_of_hasDerivAt_controlField {p : ℝ → Config V d}
    (hp : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt p (controlField F q w P_fn (p t)) t)
    {t : ℝ} (ht : 0 ≤ t) : formationCentroid (p t) = formationCentroid (p 0) :=
  formationCentroid_eq_of_hasDerivWithinAt_controlField (fun r hr ↦ (hp r hr).hasDerivWithinAt) ht
end TrajectoryCentroid
end CentroidInvariance

/-! ### 4. Coordinate-Free Body-Frame Implementation -/

section CoordinateFree
variable {V E : Type*} {d : ℕ}

private lemma frobenius_norm_sq_mul_left_of_mem_orthogonalGroup {Q : Mat(d)}
    (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) (M : Mat(d)) : ‖Q * M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_mul,
    show Mᵀ * Qᵀ * (Q * M) = Mᵀ * (Qᵀ * Q) * M by simp only [mul_assoc],
    (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ, mul_one]
private lemma trace_projTR_transpose_mul_left_of_mem_specialOrthogonalGroup {Q : Mat(d)}
    (hQ : Q ∈ SO(d)) (M : Mat(d)) :
    ((projTR (Q * M))ᵀ * (Q * M)).trace = ((projTR M)ᵀ * M).trace := by
  have hQtQ := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hQ).1
  refine le_antisymm ?_ ?_
  · simpa only [transpose_mul, transpose_transpose, mul_assoc] using
      trace_transpose_mul_le_projTR M (Submonoid.mul_mem _
        (transpose_mem_specialOrthogonalGroup hQ) (projTR_mem_specialOrthogonalGroup (Q * M)))
  · have hle := trace_transpose_mul_le_projTR (Q * M)
      (Submonoid.mul_mem _ hQ (projTR_mem_specialOrthogonalGroup M))
    rwa [show (Q * projTR M)ᵀ * (Q * M) = (projTR M)ᵀ * (Qᵀ * Q) * M by
      simp only [transpose_mul, mul_assoc], hQtQ, mul_one] at hle
private lemma trace_projTR_transpose_smul_of_pos {s : ℝ} (hs : 0 < s) (M : Mat(d)) :
    ((projTR (s • M))ᵀ * (s • M)).trace = s * ((projTR M)ᵀ * M).trace := by
  refine le_antisymm ?_ ?_
  · simpa [mul_smul_comm, trace_smul] using mul_le_mul_of_nonneg_left
      (trace_transpose_mul_le_projTR M (projTR_mem_specialOrthogonalGroup (s • M))) hs.le
  · simpa [mul_smul_comm, trace_smul] using
      trace_transpose_mul_le_projTR (s • M) (projTR_mem_specialOrthogonalGroup M)

/-- Left-`SO(d)` isotropy of `psiTR`. -/
theorem psiTR_mul_left_of_mem_specialOrthogonalGroup {Q : Mat(d)} (hQ : Q ∈ SO(d)) (M : Mat(d)) :
    psiTR (Q * M) = psiTR M := by
  rw [psiTR_eq_trace_formula, psiTR_eq_trace_formula,
    frobenius_norm_sq_mul_left_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hQ).1,
    trace_projTR_transpose_mul_left_of_mem_specialOrthogonalGroup hQ]
theorem scaleTRS_mul_left_of_mem_specialOrthogonalGroup {Q : Mat(d)} (hQ : Q ∈ SO(d))
    (M : Mat(d)) : scaleTRS (Q * M) = scaleTRS M := by
  rw [scaleTRS_def, scaleTRS_def,
    trace_projTR_transpose_mul_left_of_mem_specialOrthogonalGroup hQ]
/-- Left-`SO(d)` isotropy of `psiTRS`. -/
theorem psiTRS_mul_left_of_mem_specialOrthogonalGroup {Q : Mat(d)} (hQ : Q ∈ SO(d)) (M : Mat(d)) :
    psiTRS (Q * M) = psiTRS M := by
  rw [psiTRS_def, psiTRS_def, projTRS_def, projTRS_def,
    frobenius_sub_smul_sq_of_mem_orthogonalGroup (projTR_mem_orthogonalGroup (Q * M)),
    frobenius_sub_smul_sq_of_mem_orthogonalGroup (projTR_mem_orthogonalGroup M),
    frobenius_norm_sq_mul_left_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hQ).1,
    scaleTRS_mul_left_of_mem_specialOrthogonalGroup hQ,
    trace_projTR_transpose_mul_left_of_mem_specialOrthogonalGroup hQ]
theorem scaleTRS_smul_of_pos {s : ℝ} (hs : 0 < s) (M : Mat(d)) :
    scaleTRS (s • M) = s * scaleTRS M := by
  rw [scaleTRS_def, scaleTRS_def, trace_projTR_transpose_smul_of_pos hs, mul_div_assoc]
theorem psiTRS_smul_of_pos {s : ℝ} (hs : 0 < s) (M : Mat(d)) :
    psiTRS (s • M) = s ^ 2 * psiTRS M := by
  rw [psiTRS_def, psiTRS_def, projTRS_def, projTRS_def,
    frobenius_sub_smul_sq_of_mem_orthogonalGroup (projTR_mem_orthogonalGroup (s • M)),
    frobenius_sub_smul_sq_of_mem_orthogonalGroup (projTR_mem_orthogonalGroup M), norm_smul,
    Real.norm_eq_abs, abs_of_pos hs, mul_pow, scaleTRS_smul_of_pos hs,
    trace_projTR_transpose_smul_of_pos hs]; ring

private lemma eq_projTR_of_trace_ge_priv {M R : Mat(d)} (hdet : 0 < M.det) (hR : R ∈ SO(d))
    (htr : ((projTR M)ᵀ * M).trace ≤ (Rᵀ * M).trace) : R = projTR M := by
  obtain ⟨U, V, σ, hU, hV, hσ, hM⟩ := Matrix.exists_real_svd M
  have hMt : Mᵀ = V * Matrix.diagonal σ * Uᵀ := by
    rw [hM, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, mul_assoc]
  have hsing := Matrix.traceMaximizerSet_eq_singleton_of_svd_of_det_ne_zero hV hU hσ hMt
    (by rw [det_transpose]; exact hdet.ne')
  have hUV_orth : (U * Vᵀ)ᵀ * (U * Vᵀ) = 1 := by
    rw [transpose_mul, transpose_transpose, mul_assoc, ← mul_assoc Uᵀ U, hU, one_mul,
      mul_eq_one_comm.mp hV]
  have hUV_det : (U * Vᵀ).det = 1 := by
    have hprod_nn : 0 ≤ ∏ i : Fin d, σ i := Finset.prod_nonneg fun i _ ↦ hσ i
    have hM_det : M.det = (U * Vᵀ).det * ∏ i : Fin d, σ i := by
      rw [hM, det_mul, det_mul, det_diagonal, det_mul]; ring
    have hUV_pos : 0 < (U * Vᵀ).det := by
      by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hprod_nn]
    have h1 := congrArg Matrix.det hUV_orth; simp only [det_mul, det_transpose, det_one] at h1
    rcases sq_eq_one_iff.mp (show (U * Vᵀ).det ^ 2 = 1 by rw [det_mul, det_transpose]; nlinarith)
      with h_one | h_neg
    · exact h_one
    · linarith
  have hUV_SO : U * Vᵀ ∈ SO(d) := mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff' (Fin d) ℝ).mpr hUV_orth, hUV_det⟩
  have hUV_eq := (Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet M 1 hUV_orth).mpr
    (by rw [mul_one]; exact Matrix.mul_transpose_mem_traceMaximizerSet_of_svd hV hU hσ hMt)
  rw [Matrix.frobenius_sub_mul_sq_eq M 1 hUV_orth] at hUV_eq
  have heq_UV {W : Mat(d)} (hW : W ∈ SO(d)) (hW_ge : ((U * Vᵀ)ᵀ * M).trace ≤ (Wᵀ * M).trace) :
      W = U * Vᵀ := by
    have hW_orth :=
      (mem_orthogonalGroup_iff' (Fin d) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hW).1
    have hge := Matrix.frobenius_sub_mul_sq_ge M 1 hW_orth
    rw [Matrix.frobenius_sub_mul_sq_eq M 1 hW_orth] at hge
    have hcomm (A : Mat(d)) : (Aᵀ * M).trace = (Mᵀ * 1 * A).trace := by
      rw [mul_one, ← trace_transpose (Aᵀ * M), transpose_mul, transpose_transpose]
    rw [hcomm, hcomm] at hW_ge
    have hW_mem := (Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet M 1 hW_orth).mp
      (by rw [Matrix.frobenius_sub_mul_sq_eq M 1 hW_orth]; linarith)
    rwa [mul_one, hsing, Set.mem_singleton_iff] at hW_mem
  exact (heq_UV hR ((trace_transpose_mul_le_projTR M hUV_SO).trans htr)).trans
    (heq_UV (projTR_mem_specialOrthogonalGroup M) (trace_transpose_mul_le_projTR M hUV_SO)).symm

theorem projTR_mul_left_of_det_pos {Q M : Mat(d)} (hQ : Q ∈ SO(d)) (hdet : 0 < M.det) :
    projTR (Q * M) = Q * projTR M := by
  have hQM_det : 0 < (Q * M).det := by
    rw [det_mul, (mem_specialOrthogonalGroup_iff.mp hQ).2, one_mul]; exact hdet
  refine (eq_projTR_of_trace_ge_priv hQM_det
    (Submonoid.mul_mem _ hQ (projTR_mem_specialOrthogonalGroup M)) ?_).symm
  rw [trace_projTR_transpose_mul_left_of_mem_specialOrthogonalGroup hQ,
    show (Q * projTR M)ᵀ * (Q * M) = (projTR M)ᵀ * (Qᵀ * Q) * M by
      simp only [transpose_mul, mul_assoc],
    (mem_orthogonalGroup_iff' (Fin d) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hQ).1, mul_one]
theorem projTRS_mul_left_of_det_pos {Q M : Mat(d)} (hQ : Q ∈ SO(d)) (hdet : 0 < M.det) :
    projTRS (Q * M) = Q * projTRS M := by
  rw [projTRS_def, projTRS_def, scaleTRS_mul_left_of_mem_specialOrthogonalGroup hQ,
    projTR_mul_left_of_det_pos hQ hdet, mul_smul_comm]
/-- Left-`SO(d)` covariance of `stressTR` on `{M | 0 < M.det}`. -/
theorem stressTR_mul_left_of_det_pos {Q M : Mat(d)} (hQ : Q ∈ SO(d)) (hdet : 0 < M.det) :
    stressTR (Q * M) = Q * stressTR M := by
  rw [stressTR_def, stressTR_def, projTR_mul_left_of_det_pos hQ hdet, ← mul_sub, mul_smul_comm]
/-- Left-`SO(d)` covariance of `stressTRS` on `{M | 0 < M.det}`. -/
theorem stressTRS_mul_left_of_det_pos {Q M : Mat(d)} (hQ : Q ∈ SO(d)) (hdet : 0 < M.det) :
    stressTRS (Q * M) = Q * stressTRS M := by
  rw [stressTRS_def, stressTRS_def, projTRS_mul_left_of_det_pos hQ hdet, ← mul_sub, mul_smul_comm]
theorem projTR_smul_of_pos_of_det_pos {s : ℝ} (hs : 0 < s) {M : Mat(d)} (hdet : 0 < M.det) :
    projTR (s • M) = projTR M := by
  rcases Nat.eq_zero_or_pos d with rfl | hd; · exact Subsingleton.elim _ _
  · have hsM_det : 0 < (s • M).det := by
      rw [det_smul, Fintype.card_fin]; exact mul_pos (pow_pos hs d) hdet
    refine (eq_projTR_of_trace_ge_priv hsM_det (projTR_mem_specialOrthogonalGroup M) ?_).symm
    rw [trace_projTR_transpose_smul_of_pos hs, mul_smul_comm, trace_smul, smul_eq_mul]
theorem projTRS_smul_of_pos_of_det_pos {s : ℝ} (hs : 0 < s) {M : Mat(d)} (hdet : 0 < M.det) :
    projTRS (s • M) = s • projTRS M := by
  rw [projTRS_def, projTRS_def, scaleTRS_smul_of_pos hs, projTR_smul_of_pos_of_det_pos hs hdet,
    mul_smul]
theorem stressTRS_smul_of_pos_of_det_pos {s : ℝ} (hs : 0 < s) {M : Mat(d)} (hdet : 0 < M.det) :
    stressTRS (s • M) = s • stressTRS M := by
  rw [stressTRS_def, stressTRS_def, projTRS_smul_of_pos_of_det_pos hs hdet, ← smul_sub, smul_comm]

/-- Relative position `Q_i (p_j - p_i)` of agent `j` measured in agent `i`'s local body frame. -/
def localRelPos (Q : V → Mat(d)) (p : V → Euc(d)) (i j : V) : Euc(d) :=
  (Q i).toEuclideanLin (p j - p i)
theorem localRelPos_def (Q : V → Mat(d)) (p : V → Euc(d)) :
    localRelPos Q p = fun i j ↦ (Q i).toEuclideanLin (p j - p i) := by rfl
@[simp, grind =] theorem localRelPos_apply (Q : V → Mat(d)) (p : V → Euc(d)) (i j : V) :
    localRelPos Q p i j = (Q i).toEuclideanLin (p j - p i) := by rfl
theorem localRelPos_self (Q : V → Mat(d)) (p : V → Euc(d)) (i : V) :
    localRelPos Q p i i = 0 := by simp [localRelPos_apply]

/-- Element shape matrix constructed solely from an agent's local relative measurements. -/
def localShapeMatrix (F : SimplicialFormation V E d) (rel_i : V → Euc(d)) (e : E) : Mat(d) :=
  Matrix.of fun r k ↦ rel_i (F.verts e k.succ) r - rel_i (F.verts e 0) r
theorem localShapeMatrix_def (F : SimplicialFormation V E d) (rel_i : V → Euc(d)) (e : E) :
    localShapeMatrix F rel_i e =
      Matrix.of fun r k ↦ rel_i (F.verts e k.succ) r - rel_i (F.verts e 0) r := by rfl
@[simp, grind =] theorem localShapeMatrix_apply (F : SimplicialFormation V E d)
    (rel_i : V → Euc(d)) (e : E) (r k : Fin d) :
    localShapeMatrix F rel_i e r k = rel_i (F.verts e k.succ) r - rel_i (F.verts e 0) r := by rfl

/-- Element deformation gradient computed in an agent's local body frame from `rel_i` and `q`. -/
def localDeformationGrad (F : SimplicialFormation V E d) (q rel_i : V → Euc(d)) (e : E) :
    Mat(d) := localShapeMatrix F rel_i e * (shapeMatrix F q e)⁻¹
theorem localDeformationGrad_def (F : SimplicialFormation V E d) (q rel_i : V → Euc(d)) (e : E) :
    localDeformationGrad F q rel_i e =
      localShapeMatrix F rel_i e * (shapeMatrix F q e)⁻¹ := by rfl
@[simp, grind =] theorem localDeformationGrad_apply (F : SimplicialFormation V E d)
    (q rel_i : V → Euc(d)) (e : E) (r k : Fin d) : localDeformationGrad F q rel_i e r k =
      (localShapeMatrix F rel_i e * (shapeMatrix F q e)⁻¹) r k := by rfl

/-- Distributed control vector computed locally by agent `i` in its own body frame. -/
def localAgentControl [Fintype E] [DecidableEq V] (F : SimplicialFormation V E d) (q : V → Euc(d))
    (w : E → ℝ) (P_fn : Mat(d) → Mat(d)) (i : V) (rel_i : V → Euc(d)) : Euc(d) :=
  -∑ e : E, w e • (elemForce F q e (P_fn (localDeformationGrad F q rel_i e))).ofLp i
theorem localAgentControl_def [Fintype E] [DecidableEq V] (F : SimplicialFormation V E d)
    (q : V → Euc(d)) (w : E → ℝ) (P_fn : Mat(d) → Mat(d)) (i : V) (rel_i : V → Euc(d)) :
    localAgentControl F q w P_fn i rel_i =
      -∑ e : E, w e • (elemForce F q e (P_fn (localDeformationGrad F q rel_i e))).ofLp i := by rfl
@[simp, grind =] theorem localAgentControl_apply [Fintype E] [DecidableEq V]
    (F : SimplicialFormation V E d) (q : V → Euc(d)) (w : E → ℝ) (P_fn : Mat(d) → Mat(d))
    (i : V) (rel_i : V → Euc(d)) (r : Fin d) : localAgentControl F q w P_fn i rel_i r =
      (-∑ e : E, w e • (elemForce F q e (P_fn (localDeformationGrad F q rel_i e))).ofLp i) r := by
  rfl

theorem localAgentControl_congr_neighbors [Fintype E] [DecidableEq V]
    (F : SimplicialFormation V E d) (q : V → Euc(d)) (w : E → ℝ) (P_fn : Mat(d) → Mat(d)) (i : V)
    {rel₁ rel₂ : V → Euc(d)} (hrel : ∀ j : V, (j = i ∨ F.commGraph.Adj i j) → rel₁ j = rel₂ j) :
    localAgentControl F q w P_fn i rel₁ = localAgentControl F q w P_fn i rel₂ := by
  rw [localAgentControl_def, localAgentControl_def]; congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hi : i ∈ Set.range (F.verts e)
  · have hS : localShapeMatrix F rel₁ e = localShapeMatrix F rel₂ e := by
      ext r k; simp only [localShapeMatrix_apply]
      have hm (m : Fin (d + 1)) : rel₁ (F.verts e m) = rel₂ (F.verts e m) := hrel _ (by
        by_cases hmi : F.verts e m = i; · exact Or.inl hmi
        · exact Or.inr (F.commGraph_adj_iff.mpr ⟨Ne.symm hmi, e, hi, ⟨m, rfl⟩⟩))
      rw [hm, hm]
    rw [localDeformationGrad_def, localDeformationGrad_def, hS]
  · have hzero (P : Mat(d)) : (elemForce F q e P).ofLp i = 0 := by
      ext r; simp [elemForce_apply, show F.verts e 0 ≠ i from fun h ↦ hi ⟨0, h⟩,
        show ∀ k : Fin d, F.verts e k.succ ≠ i from fun k h ↦ hi ⟨k.succ, h⟩]
    rw [hzero, hzero]

theorem localShapeMatrix_eq (F : SimplicialFormation V E d) (Q : V → Mat(d)) (p : V → Euc(d))
    (i : V) (e : E) : localShapeMatrix F (localRelPos Q p i) e = Q i * shapeMatrix F p e := by
  ext r k; simp only [localShapeMatrix_apply, localRelPos_apply, toEuclideanLin, toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, shapeMatrix_apply, PiLp.sub_apply]
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
theorem localDeformationGrad_eq (F : SimplicialFormation V E d) (q : V → Euc(d)) (Q : V → Mat(d))
    (p : V → Euc(d)) (i : V) (e : E) :
    localDeformationGrad F q (localRelPos Q p i) e = Q i * deformationGrad F q p e := by
  rw [localDeformationGrad_def, localShapeMatrix_eq, mul_assoc, ← deformationGrad_def]
private lemma elemForce_mul_left [DecidableEq V] (F : SimplicialFormation V E d) (q : V → Euc(d))
    (e : E) (A P : Mat(d)) (i : V) :
    (elemForce F q e (A * P)).ofLp i = A.toEuclideanLin ((elemForce F q e P).ofLp i) := by
  ext r; rw [elemForce_apply, mul_assoc A P]; set M := P * (shapeMatrix F q e)⁻¹ᵀ
  simp only [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, elemForce_apply, mul_sub,
    Finset.sum_sub_distrib, Matrix.mul_apply]; congr 1
  · calc ∑ k : Fin d, (if F.verts e k.succ = i then ∑ s : Fin d, A r s * M s k else 0)
        = ∑ s : Fin d, ∑ k : Fin d, (if F.verts e k.succ = i then A r s * M s k else 0) := by
            rw [← Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      _ = ∑ s : Fin d, A r s * ∑ k : Fin d, (if F.verts e k.succ = i then M s k else 0) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  · split_ifs with h0
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦
        (Finset.mul_sum Finset.univ (fun k ↦ M s k) (A r s)).symm
    · simp

/-- Stress covariance under `Q i` yields coordinate-free local control in frame `Q i`. -/
theorem localAgentControl_eq_of_covariant [Fintype E] [DecidableEq V]
    (F : SimplicialFormation V E d) (q : V → Euc(d)) (w : E → ℝ) (P_fn : Mat(d) → Mat(d))
    (Q : V → Mat(d)) (p : Config V d) (i : V)
    (hcov : ∀ e : E, P_fn (Q i * deformationGrad F q p.ofLp e) =
      Q i * P_fn (deformationGrad F q p.ofLp e)) :
    localAgentControl F q w P_fn i (localRelPos Q p.ofLp i) =
      (Q i).toEuclideanLin ((controlField F q w P_fn p).ofLp i) := by
  rw [localAgentControl_def, controlField_def]
  have hval :
      (-(∑ e : E, w e • elemForce F q e (P_fn (deformationGrad F q p.ofLp e)))).ofLp i =
        -∑ e : E, w e • (elemForce F q e (P_fn (deformationGrad F q p.ofLp e))).ofLp i := by
    ext r; simp [Finset.sum_apply]
  rw [hval, map_neg, map_sum]; congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [localDeformationGrad_eq, hcov e, elemForce_mul_left, map_smul]
/-- Coordinate-free implementation of `stressTR` across local body frames `Q j ∈ SO(d)`. -/
theorem localAgentControl_stressTR_eq [Fintype E] [DecidableEq V] (F : SimplicialFormation V E d)
    (q : V → Euc(d)) (w : E → ℝ) {Q : V → Mat(d)} (hQ : ∀ j : V, Q j ∈ SO(d)) {p : Config V d}
    (hdet : ∀ e : E, 0 < (deformationGrad F q p.ofLp e).det) (i : V) :
    localAgentControl F q w stressTR i (localRelPos Q p.ofLp i) =
      (Q i).toEuclideanLin ((controlField F q w stressTR p).ofLp i) :=
  localAgentControl_eq_of_covariant F q w stressTR Q p i fun e ↦
    stressTR_mul_left_of_det_pos (hQ i) (hdet e)
/-- Coordinate-free implementation of `stressTRS` across local body frames `Q j ∈ SO(d)`. -/
theorem localAgentControl_stressTRS_eq [Fintype E] [DecidableEq V] (F : SimplicialFormation V E d)
    (q : V → Euc(d)) (w : E → ℝ) {Q : V → Mat(d)} (hQ : ∀ j : V, Q j ∈ SO(d)) {p : Config V d}
    (hdet : ∀ e : E, 0 < (deformationGrad F q p.ofLp e).det) (i : V) :
    localAgentControl F q w stressTRS i (localRelPos Q p.ofLp i) =
      (Q i).toEuclideanLin ((controlField F q w stressTRS p).ofLp i) :=
  localAgentControl_eq_of_covariant F q w stressTRS Q p i fun e ↦
    stressTRS_mul_left_of_det_pos (hQ i) (hdet e)
end CoordinateFree
end Papers.arxiv_2604_04027
end
