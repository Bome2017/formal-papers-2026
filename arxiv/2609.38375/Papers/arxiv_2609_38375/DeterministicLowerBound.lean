module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Sinha, "Lower Bounds for
   Linear-Oracle Online Learning", arXiv:2609.38375 (v1), https://arxiv.org/abs/2609.38375.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38375.Model
public import Papers.arxiv_2609_38375.PathConstruction

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Arbitrary-Query Deterministic Lower Bound via Isometric Rotation and Replay

This module formalizes Theorem `\ref{thm-main}` (`\eqref{eq-main-lower}`) and Appendix
`\ref{app-rotation}` from `arXiv:2609.38375v1` (`main.tex` and
`appendix_chain.tex`).

Starting from the abstract `M`-dimensional path construction of `PathConstruction.lean` with
`M = b * (T - 1) + 1`, we embed `ℝ^M` into ambient dimension `d = 2 * b * (T - 1) + 1 = M + n_call`
(`n_call = b * (T - 1)`) and run a chronological resisting-isometry simulation over the
`n_call` sequential oracle calls. At each non-`none` query `q`, the component of `q` orthogonal
to the already-exposed image subspace `S` and stored normal subspace `N` is absorbed into `N`, and
the linear isometry is updated on the orthogonal complement of the exposed abstract subspace `V` so
as to remain orthogonal to the enlarged normal space while fixing `V` pointwise. Freezing the final
isometry `U_*` yields a fixed domain, initial point `0`, least-index vertex-valued exact LMO, and
gradient sequence whose deterministic replay reproduces the entire simulated transcript and attains
regret `L * D * T * (2 * M)^(-1/4) ≥ 2^(-1/4) * L * D * b^(-1/4) * T^(3/4)`.

## Main declarations

- `Papers.«arxiv-2609.38375».deterministic_oracle_lower_bound`

## Source correspondence

- `appendix_chain.tex`, Appendix `\ref{app-rotation}`: isometric extension, chronological
  resisting-rotation simulation, and deterministic replay invariance.
- `main.tex`, Section `\ref{sec-chain}`, Subsection "Arbitrary deterministic queries", Theorem
  `\ref{thm-main}` and `\eqref{eq-main-lower}`: `deterministic_oracle_lower_bound`.

-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_38375

section IsometricExtension

private def embedInitial (M d : ℕ) (hMd : M ≤ d) :
    EuclideanSpace ℝ (Fin M) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearMap :=
    { toFun x := ∑ i : Fin M, x i • EuclideanSpace.single (Fin.castLE hMd i) (1 : ℝ)
      map_add' x y := by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' c x := by
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum] }
  norm_map' x := by
    have he : Orthonormal ℝ (fun i : Fin M ↦ EuclideanSpace.single (Fin.castLE hMd i) (1 : ℝ)) :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).comp
        (Fin.castLE hMd) (Fin.castLE_injective hMd)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq]
    change ⟪∑ i : Fin M, x i • EuclideanSpace.single (Fin.castLE hMd i) (1 : ℝ),
        ∑ i : Fin M, x i • EuclideanSpace.single (Fin.castLE hMd i) (1 : ℝ)⟫ = ‖x‖ ^ 2
    rw [he.inner_sum x x Finset.univ, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]

private lemma isometric_extension_step {M d : ℕ}
    (U : EuclideanSpace ℝ (Fin M) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin M)))
    (N : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hUN : ∀ x : EuclideanSpace ℝ (Fin M), ∀ y ∈ N, ⟪U x, y⟫ = 0)
    (q : EuclideanSpace ℝ (Fin d))
    (hdim : M + Module.finrank ℝ N + 1 ≤ d) :
    ∃ (U' : EuclideanSpace ℝ (Fin M) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      (N' : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (qV : EuclideanSpace ℝ (Fin M)),
      N ≤ N' ∧
      Module.finrank ℝ N' ≤ Module.finrank ℝ N + 1 ∧
      (∀ v ∈ V, U' v = U v) ∧
      (∀ x : EuclideanSpace ℝ (Fin M), ∀ y ∈ N', ⟪U' x, y⟫ = 0) ∧
      qV ∈ V ∧
      q - U qV ∈ N' := by
  let E_M := EuclideanSpace ℝ (Fin M)
  let E_d := EuclideanSpace ℝ (Fin d)
  let S : Submodule ℝ E_d := V.map U.toLinearMap
  have _instCS_S : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  have _instCS_N : CompleteSpace N := FiniteDimensional.completeSpace ℝ N
  have _instCS_V : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have _instCS_Vp : CompleteSpace Vᗮ := FiniteDimensional.completeSpace ℝ Vᗮ
  let qS : E_d := S.starProjection q
  let qN : E_d := N.starProjection q
  let r : E_d := q - qS - qN
  have hqS_mem : qS ∈ S := S.starProjection_apply_mem q
  have hqN_mem : qN ∈ N := N.starProjection_apply_mem q
  obtain ⟨qV, hqV_mem, hqV_eq⟩ := Submodule.mem_map.mp hqS_mem
  have hSN : ∀ s ∈ S, ∀ y ∈ N, ⟪s, y⟫ = 0 := by
    intro s hs y hy
    obtain ⟨v, _, rfl⟩ := Submodule.mem_map.mp hs
    exact hUN v y hy
  have hrS : ∀ s ∈ S, ⟪r, s⟫ = 0 := fun s hs ↦ by
    have h2 : ⟪qN, s⟫ = 0 := by rw [real_inner_comm]; exact hSN s hs qN hqN_mem
    dsimp [r]
    rw [inner_sub_left, S.starProjection_inner_eq_zero q s hs, h2, sub_zero]
  let N' : Submodule ℝ E_d := N ⊔ Submodule.span ℝ {r}
  have hq_sub_mem : q - U qV ∈ N' := by
    have hqV_eq' : U qV = qS := hqV_eq
    have hdecomp : q - U qV = qN + r := by rw [hqV_eq']; dsimp [r]; abel
    rw [hdecomp]
    exact Submodule.add_mem_sup hqN_mem (Submodule.subset_span (Set.mem_singleton r))
  have hdim_N' : Module.finrank ℝ N' ≤ Module.finrank ℝ N + 1 := by
    have hspan : Module.finrank ℝ (Submodule.span ℝ ({r} : Set E_d)) ≤ 1 := by
      by_cases hr0 : r = 0
      · rw [hr0, Submodule.span_singleton_eq_bot.mpr rfl]; simp
      · exact (finrank_span_singleton hr0).le
    exact (Submodule.finrank_add_le_finrank_add_finrank N _).trans (Nat.add_le_add_left hspan _)
  have hSN' : ∀ s ∈ S, ∀ y ∈ N', ⟪s, y⟫ = 0 := by
    intro s hs y hy
    rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy₂ with ⟨c, rfl⟩
    have hsr : ⟪s, r⟫ = 0 := by rw [real_inner_comm]; exact hrS s hs
    rw [inner_add_right, real_inner_smul_right, hSN s hs y₁ hy₁, hsr, mul_zero, add_zero]
  have hdim_S : Module.finrank ℝ S = Module.finrank ℝ V :=
    ((V.equivMapOfInjective U.toLinearMap U.injective).finrank_eq).symm
  have hdim_SN' : Module.finrank ℝ ↥(S ⊔ N') ≤ Module.finrank ℝ V + Module.finrank ℝ N' :=
    (Submodule.finrank_add_le_finrank_add_finrank S N').trans_eq (by rw [hdim_S])
  have hdim_V : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = M := by
    rw [V.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
  have hdim_SN'_orth : Module.finrank ℝ ↥(S ⊔ N') + Module.finrank ℝ (S ⊔ N')ᗮ = d := by
    rw [Submodule.finrank_add_finrank_orthogonal (S ⊔ N'), finrank_euclideanSpace_fin]
  have hle_perp : Module.finrank ℝ Vᗮ ≤ Module.finrank ℝ (S ⊔ N')ᗮ := by omega
  let k₁ := Module.finrank ℝ Vᗮ
  let k₂ := Module.finrank ℝ (S ⊔ N')ᗮ
  let b₁ : OrthonormalBasis (Fin k₁) ℝ Vᗮ := stdOrthonormalBasis ℝ Vᗮ
  let b₂ : OrthonormalBasis (Fin k₂) ℝ (S ⊔ N')ᗮ := stdOrthonormalBasis ℝ (S ⊔ N')ᗮ
  let v : Fin k₁ → E_d := fun i ↦ (b₂ (Fin.castLE hle_perp i) : E_d)
  have hv_mem : ∀ i : Fin k₁, v i ∈ (S ⊔ N')ᗮ := fun i ↦ (b₂ (Fin.castLE hle_perp i)).2
  have hv_ortho : Orthonormal ℝ v :=
    (b₂.orthonormal.comp_linearIsometry (S ⊔ N')ᗮ.subtypeₗᵢ).comp
      (Fin.castLE hle_perp) (Fin.castLE_injective hle_perp)
  let L_perp_lin : Vᗮ →ₗ[ℝ] E_d :=
    { toFun y := ∑ i : Fin k₁, b₁.repr y i • v i
      map_add' y₁ y₂ := by simp only [map_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' c y := by
        simp only [map_smul, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, smul_smul,
          Finset.smul_sum] }
  have hL_perp_norm : ∀ y : Vᗮ, ‖L_perp_lin y‖ = ‖y‖ := fun y ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq]
    change ⟪∑ i : Fin k₁, b₁.repr y i • v i, ∑ i : Fin k₁, b₁.repr y i • v i⟫ = ‖y‖ ^ 2
    rw [hv_ortho.inner_sum (b₁.repr y) (b₁.repr y) Finset.univ]
    have hsq : ‖y‖ ^ 2 = ∑ i : Fin k₁, b₁.repr y i * b₁.repr y i := by
      rw [← b₁.repr.norm_map y, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    simpa using hsq.symm
  let L_perp : Vᗮ →ₗᵢ[ℝ] E_d := ⟨L_perp_lin, hL_perp_norm⟩
  have hL_perp_mem : ∀ y : Vᗮ, L_perp y ∈ (S ⊔ N')ᗮ := fun y ↦
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hv_mem i)
  let p₁ : E_M →ₗ[ℝ] V := V.orthogonalProjectionOnto.toLinearMap
  let p₂ : E_M →ₗ[ℝ] Vᗮ := Vᗮ.orthogonalProjectionOnto.toLinearMap
  let M_lin : E_M →ₗ[ℝ] E_d := (U.toLinearMap.comp V.subtype).comp p₁ + L_perp.toLinearMap.comp p₂
  have hM_orth : ∀ x : E_M, ⟪U (p₁ x), L_perp (p₂ x)⟫ = 0 := fun x ↦
    hL_perp_mem (p₂ x) _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem (p₁ x).2))
  have hM_norm : ∀ x : E_M, ‖M_lin x‖ = ‖x‖ := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hdecomp : M_lin x = U (p₁ x) + L_perp (p₂ x) := by
      simp [M_lin, LinearMap.add_apply, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap]
    rw [sq, hdecomp, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hM_orth x)]
    have h1 : ‖U (p₁ x)‖ = ‖V.orthogonalProjectionOnto x‖ := by simp [p₁]
    have h2 : ‖L_perp (p₂ x)‖ = ‖Vᗮ.orthogonalProjectionOnto x‖ := by simp [p₂]
    rw [h1, h2, ← sq, ← sq, ← Submodule.norm_sq_eq_add_norm_sq_projection x V, sq]
  refine ⟨⟨M_lin, hM_norm⟩, N', qV, le_sup_left, hdim_N', ?_, ?_, hqV_mem, hq_sub_mem⟩
  · intro w hw
    have hp1 : p₁ w = ⟨w, hw⟩ := V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hw⟩
    have hp2 : p₂ w = 0 := V.orthogonalProjectionOnto_orthogonal_apply_eq_zero hw
    change M_lin w = U w
    simp [M_lin, hp1, hp2]
  · intro x y hy
    change ⟪U (p₁ x) + L_perp (p₂ x), y⟫ = 0
    have h1 : ⟪U (p₁ x), y⟫ = 0 := hSN' (U (p₁ x)) (Submodule.mem_map_of_mem (p₁ x).2) y hy
    have h2 : ⟪L_perp (p₂ x), y⟫ = 0 := by
      rw [real_inner_comm]
      exact hL_perp_mem (p₂ x) y (Submodule.mem_sup_right hy)
    rw [inner_add_left, h1, h2, add_zero]

end IsometricExtension

section VertexLMO

private def leastMinIdx {N d : ℕ} (w : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) : Fin (N + 1) :=
  let s : Finset (Fin (N + 1)) := Finset.univ
  have hs : s.Nonempty := ⟨0, Finset.mem_univ _⟩
  let m : ℝ := s.inf' hs fun j ↦ inner ℝ q (w j)
  let hit : Finset (Fin (N + 1)) := s.filter fun j ↦ inner ℝ q (w j) = m
  have hhit : hit.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hs fun j ↦ inner ℝ q (w j)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  hit.min' hhit

private def leastIndexLMO {N d : ℕ} (w : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  w (leastMinIdx w q)

private lemma leastIndexLMO_eq {N d : ℕ} (w : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) : leastIndexLMO w q = w (leastMinIdx w q) := rfl

private lemma leastMinIdx_spec {N d : ℕ} (w : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) :
    (∀ j : Fin (N + 1), inner ℝ q (w (leastMinIdx w q)) ≤ inner ℝ q (w j)) ∧
    (∀ j : Fin (N + 1), inner ℝ q (w j) ≤ inner ℝ q (w (leastMinIdx w q)) →
      leastMinIdx w q ≤ j) := by
  dsimp [leastMinIdx]
  set s : Finset (Fin (N + 1)) := Finset.univ
  have hs : s.Nonempty := ⟨0, Finset.mem_univ _⟩
  set m : ℝ := s.inf' hs fun k ↦ inner ℝ q (w k)
  set hit : Finset (Fin (N + 1)) := s.filter fun k ↦ inner ℝ q (w k) = m
  have hhit : hit.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hs fun k ↦ inner ℝ q (w k)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩
  have hmem := (Finset.mem_filter.mp (hit.min'_mem hhit)).2
  have hmin : ∀ j : Fin (N + 1), inner ℝ q (w (hit.min' hhit)) ≤ inner ℝ q (w j) := fun j ↦ by
    rw [hmem]
    exact Finset.inf'_le (f := fun k ↦ inner ℝ q (w k)) (Finset.mem_univ j)
  refine ⟨hmin, fun j hj ↦ ?_⟩
  have heq : inner ℝ q (w j) = inner ℝ q (w (hit.min' hhit)) := le_antisymm hj (hmin j)
  exact hit.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.trans hmem⟩)

private lemma isExactLMO_leastIndexLMO {N d : ℕ} (w : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    IsExactLMO (convexHull ℝ (Set.range w)) (leastIndexLMO w) := by
  intro q
  refine ⟨subset_convexHull ℝ _ ⟨leastMinIdx w q, rfl⟩, fun v hv ↦ ?_⟩
  rw [leastIndexLMO_eq]
  let p := w (leastMinIdx w q)
  have hsub : Set.range w ⊆ {x | inner ℝ q p ≤ inner ℝ q x} := by
    rintro _ ⟨j, rfl⟩
    exact (leastMinIdx_spec w q).1 j
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | inner ℝ q p ≤ inner ℝ q x} := by
    intro x hx y hy a b ha hb hab
    change inner ℝ q p ≤ inner ℝ q x at hx
    change inner ℝ q p ≤ inner ℝ q y at hy
    change inner ℝ q p ≤ inner ℝ q (a • x + b • y)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc inner ℝ q p = (a + b) * inner ℝ q p := by rw [hab, one_mul]
      _ = a * inner ℝ q p + b * inner ℝ q p := by ring
      _ ≤ a * inner ℝ q x + b * inner ℝ q y :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  exact convexHull_min hsub hconv hv

private lemma leastMinIdx_eq_leastMinVertexIdx {M d : ℕ} (D : ℝ)
    (w : Fin (M + 1) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) (qV : EuclideanSpace ℝ (Fin M))
    (hinner : ∀ j : Fin (M + 1), inner ℝ q (w j) = inner ℝ qV (pathVertex M D j)) :
    leastMinIdx w q = leastMinVertexIdx M D qV := by
  refine le_antisymm ?_ ?_
  · refine (leastMinIdx_spec w q).2 _ ?_
    rw [hinner, hinner]
    exact leastMinVertexIdx_le M D qV (leastMinIdx w q)
  · refine leastMinVertexIdx_le_of_inner_le M D qV ?_
    rw [← hinner, ← hinner]
    exact (leastMinIdx_spec w q).1 (leastMinVertexIdx M D qV)

end VertexLMO

section ChronologicalSimulation

private def exposedSubspace (T b : ℕ) (L D : ℝ) (c : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (b * (T - 1) + 1))) :=
  Submodule.span ℝ
    ({x | ∃ s : Fin T, s.1 ≤ c / b ∧ x = pathGradient T b L D s} ∪
      {x | ∃ idx : Fin (b * (T - 1) + 2), idx.1 ≤ c ∧
        x = pathVertex (b * (T - 1) + 1) D idx})

private lemma exposedSubspace_mono (T b : ℕ) (L D : ℝ) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    exposedSubspace T b L D c₁ ≤ exposedSubspace T b L D c₂ := by
  refine Submodule.span_mono ?_
  rintro x (⟨s, hs, rfl⟩ | ⟨idx, hidx, rfl⟩)
  · exact Or.inl ⟨s, hs.trans (Nat.div_le_div_right hc), rfl⟩
  · exact Or.inr ⟨idx, hidx.trans hc, rfl⟩

private lemma pathGradient_mem_exposedSubspace (T b : ℕ) (L D : ℝ) (c : ℕ) (s : Fin T)
    (hs : s.1 ≤ c / b) : pathGradient T b L D s ∈ exposedSubspace T b L D c :=
  Submodule.subset_span (Or.inl ⟨s, hs, rfl⟩)

private lemma pathVertex_mem_exposedSubspace (T b : ℕ) (L D : ℝ) (c : ℕ)
    (idx : Fin (b * (T - 1) + 2)) (hidx : idx.1 ≤ c) :
    pathVertex (b * (T - 1) + 1) D idx ∈ exposedSubspace T b L D c :=
  Submodule.subset_span (Or.inr ⟨idx, hidx, rfl⟩)

private lemma leastMinVertexIdx_le_of_mem_exposedSubspace {T b : ℕ} {L D : ℝ} (hD : 0 < D)
    {c : ℕ} (hc : c < b * (T - 1))
    {qV : EuclideanSpace ℝ (Fin (b * (T - 1) + 1))}
    (hqV : qV ∈ exposedSubspace T b L D c) :
    (leastMinVertexIdx (b * (T - 1) + 1) D qV).1 ≤ c + 1 := by
  let M := b * (T - 1) + 1
  refine leastMinVertexIdx_le_of_const_tail M D qV c (by dsimp [M]; omega) fun r hr ↦ ?_
  let target := pathVertex M D ⟨c + 1, by dsimp [M]; omega⟩
  let eqSub : Submodule ℝ (EuclideanSpace ℝ (Fin M)) :=
    { carrier := {w | inner ℝ w (pathVertex M D r) = inner ℝ w target}
      add_mem' {w₁ w₂} hw₁ hw₂ := by
        change inner ℝ (w₁ + w₂) (pathVertex M D r) = inner ℝ (w₁ + w₂) target
        rw [inner_add_left, inner_add_left, hw₁, hw₂]
      zero_mem' := by simp
      smul_mem' a {w} hw := by
        change inner ℝ (a • w) (pathVertex M D r) = inner ℝ (a • w) target
        rw [real_inner_smul_left, real_inner_smul_left, hw] }
  have hsub : ({x | ∃ s : Fin T, s.1 ≤ c / b ∧ x = pathGradient T b L D s} ∪
      {x | ∃ idx : Fin (b * (T - 1) + 2), idx.1 ≤ c ∧ x = pathVertex M D idx}) ⊆ eqSub := by
    rintro x (⟨s, hs, rfl⟩ | ⟨idx, hidx, rfl⟩)
    · change inner ℝ (pathGradient T b L D s) (pathVertex M D r) =
        inner ℝ (pathGradient T b L D s) target
      dsimp [target, M]
      rw [inner_pathGradient_pathVertex hD, inner_pathGradient_pathVertex hD]
      have hbs : b * s.1 ≤ c := (Nat.mul_le_mul_left b hs).trans (Nat.mul_div_le c b)
      have h1 : b * s.1 < r.1 := by omega
      have h2 : b * s.1 < (⟨c + 1, by omega⟩ : Fin (b * (T - 1) + 2)).1 := by
        change b * s.1 < c + 1; omega
      simp [h1, h2]
    · change inner ℝ (pathVertex M D idx) (pathVertex M D r) =
        inner ℝ (pathVertex M D idx) target
      rcases eq_or_lt_of_le (Nat.zero_le idx.1) with h0 | hpos
      · have hidx0 : idx = 0 := Fin.ext h0.symm
        rw [hidx0]
        simp
      · have hir : idx.1 < r.1 := by omega
        have hit : idx.1 < (⟨c + 1, by dsimp [M]; omega⟩ : Fin (M + 1)).1 := by
          change idx.1 < c + 1; omega
        rw [inner_pathVertex_of_lt D hpos hir, inner_pathVertex_of_lt D hpos hit]
  exact (Submodule.span_le.mpr hsub) hqV

private structure SimState (T b : ℕ) (L D : ℝ)
    (L_learn : DeterministicLearner T b (2 * b * (T - 1) + 1)) (c : ℕ) where
  U : EuclideanSpace ℝ (Fin (b * (T - 1) + 1)) →ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1))
  N : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1)))
  replies : Fin (T - 1) → Fin b → Option (EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1)))
  dim_N : Module.finrank ℝ N ≤ c
  ortho_N : ∀ x : EuclideanSpace ℝ (Fin (b * (T - 1) + 1)), ∀ y ∈ N, ⟪U x, y⟫ = 0
  replies_zero : ∀ (s : Fin (T - 1)) (k : Fin b), c ≤ s.1 * b + k.1 → replies s k = none
  replies_bound : ∀ (s : Fin (T - 1)) (k : Fin b)
    (v : EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1))),
    replies s k = some v →
    ∃ idx : Fin (b * (T - 1) + 2), idx.1 ≤ s.1 * b + k.1 + 1 ∧
      v = U (pathVertex (b * (T - 1) + 1) D idx)
  replay : ∀ (U_star : EuclideanSpace ℝ (Fin (b * (T - 1) + 1)) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1))),
    (∀ v ∈ exposedSubspace T b L D c, U_star v = U v) →
    (∀ x : EuclideanSpace ℝ (Fin (b * (T - 1) + 1)), ∀ y ∈ N, ⟪U_star x, y⟫ = 0) →
    ∀ (s : Fin (T - 1)) (k : Fin b), s.1 * b + k.1 < c →
      (L_learn.query s k 0
        (DeterministicLearner.roundPrefixGrad (fun t ↦ U_star (pathGradient T b L D t)) s)
        replies).map (leastIndexLMO (fun j ↦ U_star (pathVertex (b * (T - 1) + 1) D j))) =
      replies s k

private lemma step_idx_eq {T b c : ℕ} {t s : Fin (T - 1)} {j k : Fin b}
    (htj : t.1 * b + j.1 = c) (hsk : s.1 * b + k.1 = c) : s = t ∧ k = j := by
  have hk : k.1 < b := k.2
  have hj : j.1 < b := j.2
  have hst : s = t := Fin.ext (by nlinarith)
  have hkj : k = j := Fin.ext (by
    have h1 : s.1 * b + k.1 = t.1 * b + j.1 := hsk.trans htj.symm
    have hseq : s.1 = t.1 := congrArg Fin.val hst
    rw [hseq] at h1
    omega)
  exact ⟨hst, hkj⟩

private lemma causal_idx_lt {T b : ℕ} {s s₀ : Fin (T - 1)} {k k₀ : Fin b}
    (hsk₀ : s₀.1 < s.1 ∨ (s₀ = s ∧ k₀.1 < k.1)) :
    s₀.1 * b + k₀.1 < s.1 * b + k.1 := by
  rcases hsk₀ with hs₀ | ⟨rfl, hk₀⟩
  · have hk₀' : k₀.1 < b := k₀.2
    calc s₀.1 * b + k₀.1 < s₀.1 * b + b := by omega
      _ = (s₀.1 + 1) * b := by ring
      _ ≤ s.1 * b := Nat.mul_le_mul_right b hs₀
      _ ≤ s.1 * b + k.1 := by omega
  · omega

private lemma roundPrefixGrad_eq_of_agree {T b : ℕ} {L D : ℝ}
    {U₁ U₂ : EuclideanSpace ℝ (Fin (b * (T - 1) + 1)) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1))}
    {c : ℕ} (t : Fin (T - 1)) (ht : t.1 ≤ c / b)
    (hU : ∀ v ∈ exposedSubspace T b L D c, U₁ v = U₂ v) :
    DeterministicLearner.roundPrefixGrad (fun r ↦ U₁ (pathGradient T b L D r)) t =
    DeterministicLearner.roundPrefixGrad (fun r ↦ U₂ (pathGradient T b L D r)) t := by
  funext r
  simp only [DeterministicLearner.roundPrefixGrad_apply]
  have hr : r.1 ≤ t.1 := Nat.lt_succ_iff.mp r.2
  have htT : t.1 < T - 1 := t.2
  exact hU _ (pathGradient_mem_exposedSubspace T b L D c ⟨r.1, by omega⟩ (hr.trans ht))

private def initSimState (T b : ℕ) (L D : ℝ)
    (L_learn : DeterministicLearner T b (2 * b * (T - 1) + 1)) :
    SimState T b L D L_learn 0 where
  U := embedInitial (b * (T - 1) + 1) (2 * b * (T - 1) + 1) (by
    have : b * (T - 1) ≤ 2 * b * (T - 1) := by
      rw [mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega)
  N := ⊥
  replies _ _ := none
  dim_N := by simp
  ortho_N x y hy := by
    have hy0 : y = 0 := by simpa using hy
    rw [hy0, inner_zero_right]
  replies_zero _ _ _ := rfl
  replies_bound _ _ _ h := by simp at h
  replay _ _ _ _ _ h := by omega

private def stepSimState {T b : ℕ} (hb : 1 ≤ b) {L D : ℝ} (hD : 0 < D)
    {L_learn : DeterministicLearner T b (2 * b * (T - 1) + 1)}
    {c : ℕ} (hc : c < b * (T - 1)) (st : SimState T b L D L_learn c) :
    SimState T b L D L_learn (c + 1) := by
  classical
  let t : Fin (T - 1) := ⟨c / b, Nat.div_lt_of_lt_mul hc⟩
  let j : Fin b := ⟨c % b, Nat.mod_lt c (by omega)⟩
  have htj_eq : t.1 * b + j.1 = c := by
    dsimp [t, j]; rw [mul_comm]; exact Nat.div_add_mod c b
  let qOpt := L_learn.query t j 0
    (DeterministicLearner.roundPrefixGrad (fun r ↦ st.U (pathGradient T b L D r)) t)
    st.replies
  cases hq_opt : qOpt with
  | none =>
      refine
        { U := st.U
          N := st.N
          replies := st.replies
          dim_N := st.dim_N.trans (Nat.le_succ c)
          ortho_N := st.ortho_N
          replies_zero s k hsk := st.replies_zero s k (by omega)
          replies_bound := st.replies_bound
          replay U_star hU hN s k hsk := ?_ }
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hsk) with hlt | heq
      · exact st.replay U_star
          (fun v hv ↦ hU v (exposedSubspace_mono T b L D (Nat.le_succ c) hv)) hN s k hlt
      · rcases step_idx_eq htj_eq heq with ⟨rfl, rfl⟩
        have hgrad_eq := roundPrefixGrad_eq_of_agree (U₁ := U_star) (U₂ := st.U)
          (c := c + 1) t (Nat.div_le_div_right (Nat.le_succ c)) hU
        have hq_eq : L_learn.query t j 0
            (DeterministicLearner.roundPrefixGrad (fun r ↦ U_star (pathGradient T b L D r)) t)
            st.replies = none := by rw [hgrad_eq]; exact hq_opt
        rw [hq_eq, Option.map_none, st.replies_zero t j (by omega)]
  | some q =>
      have hdim : (b * (T - 1) + 1) + Module.finrank ℝ st.N + 1 ≤ 2 * b * (T - 1) + 1 := by
        have hNle := st.dim_N
        have h2 : 2 * b * (T - 1) = b * (T - 1) + b * (T - 1) := by ring
        omega
      have hex := isometric_extension_step st.U (exposedSubspace T b L D c) st.N st.ortho_N q hdim
      let U' := Classical.choose hex
      let N' := Classical.choose (Classical.choose_spec hex)
      let qV := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      have hU'_agree : ∀ v ∈ exposedSubspace T b L D c, U' v = st.U v := hspec.2.2.1
      let idx := leastMinVertexIdx (b * (T - 1) + 1) D qV
      have hidx_le : idx.1 ≤ c + 1 :=
        leastMinVertexIdx_le_of_mem_exposedSubspace hD hc hspec.2.2.2.2.1
      let replies' : Fin (T - 1) → Fin b → Option (EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1))) :=
        fun s k ↦ if s = t ∧ k = j then some (U' (pathVertex (b * (T - 1) + 1) D idx)) else
          st.replies s k
      refine
        { U := U'
          N := N'
          replies := replies'
          dim_N := hspec.2.1.trans (Nat.add_le_add_right st.dim_N 1)
          ortho_N := hspec.2.2.2.1
          replies_zero s k hsk := ?_
          replies_bound s k v hrep := ?_
          replay U_star hU hN s k hsk := ?_ }
      · have hne : ¬ (s = t ∧ k = j) := by rintro ⟨rfl, rfl⟩; omega
        simp only [replies', hne, ↓reduceIte]
        exact st.replies_zero s k (by omega)
      · by_cases hcur : s = t ∧ k = j
        · rcases hcur with ⟨rfl, rfl⟩
          simp only [replies', true_and, ↓reduceIte, Option.some.injEq] at hrep
          exact ⟨idx, by omega, hrep.symm⟩
        · simp only [replies', hcur, ↓reduceIte] at hrep
          obtain ⟨idx', hidx', hv⟩ := st.replies_bound s k v hrep
          have hlt_c : s.1 * b + k.1 < c := by
            by_contra hge
            rw [st.replies_zero s k (by omega)] at hrep
            simp at hrep
          refine ⟨idx', hidx', ?_⟩
          rw [hv, hU'_agree _ (pathVertex_mem_exposedSubspace T b L D c idx' (by omega))]
      · have hU_c : ∀ v ∈ exposedSubspace T b L D c, U_star v = st.U v := fun v hv ↦ by
          rw [hU v (exposedSubspace_mono T b L D (Nat.le_succ c) hv), hU'_agree v hv]
        have hN_c : ∀ x, ∀ y ∈ st.N, ⟪U_star x, y⟫ = 0 := fun x y hy ↦ hN x y (hspec.1 hy)
        have hcausal : ∀ (s₀ : Fin (T - 1)) (k₀ : Fin b),
            s₀.1 * b + k₀.1 < c → replies' s₀ k₀ = st.replies s₀ k₀ := fun s₀ k₀ hs₀ ↦ by
          have hne : ¬ (s₀ = t ∧ k₀ = j) := by rintro ⟨rfl, rfl⟩; omega
          simp [replies', hne]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hsk) with hlt | heq
        · have hne : ¬ (s = t ∧ k = j) := by rintro ⟨rfl, rfl⟩; omega
          have hq_causal :
              L_learn.query s k 0
                (DeterministicLearner.roundPrefixGrad
                  (fun r ↦ U_star (pathGradient T b L D r)) s) replies' =
              L_learn.query s k 0
                (DeterministicLearner.roundPrefixGrad
                  (fun r ↦ U_star (pathGradient T b L D r)) s) st.replies :=
            L_learn.query_causal s k 0 _ replies' st.replies fun _ _ hsk₀ ↦
              hcausal _ _ ((causal_idx_lt hsk₀).trans hlt)
          rw [hq_causal, st.replay U_star hU_c hN_c s k hlt]
          simp [replies', hne]
        · rcases step_idx_eq htj_eq heq with ⟨rfl, rfl⟩
          have hgrad_eq := roundPrefixGrad_eq_of_agree (U₁ := U_star) (U₂ := st.U)
            (c := c) t le_rfl hU_c
          have hq_causal :
              L_learn.query t j 0
                (DeterministicLearner.roundPrefixGrad
                  (fun r ↦ U_star (pathGradient T b L D r)) t) replies' =
              L_learn.query t j 0
                (DeterministicLearner.roundPrefixGrad (fun r ↦ st.U (pathGradient T b L D r)) t)
                st.replies := by
            rw [hgrad_eq]
            exact L_learn.query_causal t j 0 _ replies' st.replies fun _ _ hsk₀ ↦
              hcausal _ _ (by rw [← htj_eq]; exact causal_idx_lt hsk₀)
          rw [hq_causal]
          change qOpt.map (leastIndexLMO (fun m ↦ U_star (pathVertex (b * (T - 1) + 1) D m))) =
            replies' t j
          rw [hq_opt, Option.map_some]
          have hinner : ∀ m : Fin (b * (T - 1) + 2),
              inner ℝ q (U_star (pathVertex (b * (T - 1) + 1) D m)) =
              inner ℝ qV (pathVertex (b * (T - 1) + 1) D m) := fun m ↦ by
            have hq_eq : q = U_star qV + (q - st.U qV) := by
              rw [hU_c qV hspec.2.2.2.2.1]; abel
            have hperp :
                inner ℝ (q - st.U qV) (U_star (pathVertex (b * (T - 1) + 1) D m)) = 0 := by
              rw [real_inner_comm]
              exact hN _ _ hspec.2.2.2.2.2
            rw [hq_eq, inner_add_left, U_star.inner_map_map, hperp, add_zero]
          rw [leastIndexLMO_eq, leastMinIdx_eq_leastMinVertexIdx D _ q qV hinner,
            hU _ (pathVertex_mem_exposedSubspace T b L D (c + 1) idx hidx_le)]
          simp [replies']

private def runSimulation {T b : ℕ} (hb : 1 ≤ b) (L : ℝ) {D : ℝ} (hD : 0 < D)
    (L_learn : DeterministicLearner T b (2 * b * (T - 1) + 1)) :
    (c : ℕ) → c ≤ b * (T - 1) → SimState T b L D L_learn c
  | 0, _ => initSimState T b L D L_learn
  | c + 1, hc => stepSimState hb hD hc (runSimulation hb L hD L_learn c (Nat.le_of_succ_le hc))

private lemma runReplies_eq_simReplies {T b : ℕ} {L D : ℝ}
    (L_learn : DeterministicLearner T b (2 * b * (T - 1) + 1))
    (st : SimState T b L D L_learn (b * (T - 1))) :
    let g := fun t : Fin T ↦ st.U (pathGradient T b L D t)
    let oracle := leastIndexLMO fun j ↦ st.U (pathVertex (b * (T - 1) + 1) D j)
    L_learn.runReplies 0 g oracle = st.replies := by
  intro g oracle
  have hprefix : ∀ m : ℕ, m ≤ b * (T - 1) →
      ∀ (s : Fin (T - 1)) (k : Fin b), s.1 * b + k.1 < m →
        L_learn.runReplies 0 g oracle s k = st.replies s k := by
    intro m
    induction m with
    | zero => intro _ s k h; omega
    | succ m ih =>
        intro hm s k hsk
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hsk) with hlt | heq
        · exact ih (Nat.le_of_succ_le hm) s k hlt
        · rw [L_learn.runReplies_apply, L_learn.issuedQuery_eq_query_runReplies]
          have hq_eq :
              L_learn.query s k 0 (DeterministicLearner.roundPrefixGrad g s)
                (L_learn.runReplies 0 g oracle) =
              L_learn.query s k 0 (DeterministicLearner.roundPrefixGrad g s) st.replies :=
            L_learn.query_causal s k 0 (DeterministicLearner.roundPrefixGrad g s) _ _
              fun _ _ hsk₀ ↦ ih (Nat.le_of_succ_le hm) _ _ (by
                rw [← heq]; exact causal_idx_lt hsk₀)
          rw [hq_eq]
          exact st.replay st.U (fun _ _ ↦ rfl) st.ortho_N s k (lt_of_lt_of_le hsk hm)
  funext s k
  refine hprefix (b * (T - 1)) le_rfl s k ?_
  have hs : s.1 + 1 ≤ T - 1 := s.2
  have hk : k.1 < b := k.2
  calc s.1 * b + k.1 < s.1 * b + b := by omega
    _ = (s.1 + 1) * b := by ring
    _ ≤ (T - 1) * b := Nat.mul_le_mul_right b hs
    _ = b * (T - 1) := mul_comm _ _

end ChronologicalSimulation

/-- **Theorem 3 (Deterministic oracle lower bound, `thm-main`, `\eqref{eq-main-lower}`)**:
For every `T, b ≥ 1`, `L, D > 0`, and every uniformly feasible deterministic learner in ambient
dimension `d = 2 b (T - 1) + 1`, there exist a domain `C` of diameter `D` (convex hull of `M + 1`
vertices `w` where `M = b (T - 1) + 1`), an initial point `x₁ ∈ C`, a least-index vertex-valued
exact LMO `oracle` on `C`, and an `L`-bounded gradient sequence `g`, all chosen before play, such
that
`R_T ≥ L D T (2 M)^{-1/4} ≥ 2^{-1/4} L D b^{-1/4} T^{3/4}`. -/
theorem deterministic_oracle_lower_bound
    {T b : ℕ} (hT : 1 ≤ T) (hb : 1 ≤ b) {L D : ℝ} (hL : 0 < L) (hD : 0 < D)
    (L_learn : DeterministicLearner T b (2 * b * (T - 1) + 1))
    (hfeas : L_learn.IsUniformlyFeasible L D) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1))))
      (x₁ : EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1)))
      (oracle : EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1)) →
        EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1)))
      (g : Fin T → EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1)))
      (w : Fin (b * (T - 1) + 2) → EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1))),
      IsAdmissibleDomain D C ∧
      Metric.diam C = D ∧
      C = convexHull ℝ (Set.range w) ∧
      x₁ ∈ C ∧
      IsExactLMO C oracle ∧
      (∀ q, ∃ j, oracle q = w j ∧
        (∀ k, inner ℝ q (w j) ≤ inner ℝ q (w k)) ∧
        (∀ k, inner ℝ q (w k) ≤ inner ℝ q (w j) → j ≤ k)) ∧
      IsAdmissibleGradientSeq L g ∧
      L * D * (T : ℝ) * (2 * ((b * (T - 1) + 1 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) ≤
        regret g (L_learn.runDecisions x₁ g oracle) C ∧
      (2 : ℝ) ^ (-(1 / 4 : ℝ)) * L * D * (b : ℝ) ^ (-(1 / 4 : ℝ)) * (T : ℝ) ^ ((3 : ℝ) / 4) ≤
        L * D * (T : ℝ) * (2 * ((b * (T - 1) + 1 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) := by
  let M : ℕ := b * (T - 1) + 1
  have hM : 1 ≤ M := by dsimp [M]; omega
  let st := runSimulation hb L hD L_learn (b * (T - 1)) le_rfl
  let U := st.U
  let w : Fin (b * (T - 1) + 2) → EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1)) :=
    fun j ↦ U (pathVertex M D j)
  let C : Set (EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1))) := convexHull ℝ (Set.range w)
  let oracle := leastIndexLMO w
  let g : Fin T → EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1)) :=
    fun t ↦ U (pathGradient T b L D t)
  have hdiam : Metric.diam C = D := by
    have hrange : Set.range w = U '' Set.range (pathVertex M D) := by
      ext y
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨pathVertex M D j, ⟨j, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
    rw [show C = convexHull ℝ (Set.range w) from rfl, convexHull_diam, hrange, U.diam_image,
      ← convexHull_diam, ← pathDomain_def, diam_pathDomain hM hD.le]
  have hC_adm : IsAdmissibleDomain D C :=
    ⟨⟨0, subset_convexHull ℝ _ ⟨0, by simp [w]⟩⟩,
      (Set.finite_range w).isCompact_convexHull ℝ, convex_convexHull ℝ _, hdiam.le⟩
  have hor : IsExactLMO C oracle := isExactLMO_leastIndexLMO w
  have hx₁ : (0 : EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1))) ∈ C :=
    subset_convexHull ℝ _ ⟨0, by simp [w]⟩
  have hg : IsAdmissibleGradientSeq L g := fun t ↦ by
    change ‖U (pathGradient T b L D t)‖ ≤ L
    rw [U.norm_map]
    exact isAdmissibleGradientSeq_pathGradient T b hL.le hD t
  have hrep_eq := runReplies_eq_simReplies L_learn st
  let x := L_learn.runDecisions 0 g oracle
  have hx_loss : ∀ t : Fin T, inner ℝ (g t) (x t) = 0 := fun t ↦ by
    have hobs_zero : L_learn.observedPoints 0 g oracle t ⊆ {v | inner ℝ (g t) v = 0} := by
      rintro v (rfl | ⟨s, j, hst, hsj⟩)
      · simp
      · rw [hrep_eq] at hsj
        obtain ⟨idx, hidx_le, rfl⟩ := st.replies_bound s j v hsj
        have hidx_le_bt : idx.1 ≤ b * t.1 := by
          have hj_le : j.1 + 1 ≤ b := j.2
          calc idx.1 ≤ s.1 * b + j.1 + 1 := hidx_le
            _ ≤ s.1 * b + b := by omega
            _ = b * (s.1 + 1) := by ring
            _ ≤ b * t.1 := Nat.mul_le_mul_left b hst
        change inner ℝ (U (pathGradient T b L D t)) (U (pathVertex M D idx)) = 0
        rw [U.inner_map_map]
        dsimp [M]
        rw [inner_pathGradient_pathVertex hD]
        simp [show ¬ b * t.1 < idx.1 by omega]
    have hconv : Convex ℝ {v : EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1)) |
        inner ℝ (g t) v = 0} := by
      have hker : {v : EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1)) | inner ℝ (g t) v = 0} =
          LinearMap.ker (innerSL ℝ (g t)).toLinearMap := by ext v; simp
      rw [hker]
      exact (LinearMap.ker (innerSL ℝ (g t)).toLinearMap).convex
    exact convexHull_min hobs_zero hconv
      (L_learn.played_mem_observedHull hfeas hC_adm hor hx₁ hg t)
  let wLast := w ⟨M, Nat.lt_succ_self M⟩
  have hwLast_mem : wLast ∈ C := subset_convexHull ℝ _ ⟨⟨M, Nat.lt_succ_self M⟩, rfl⟩
  have hwLast_score : ∀ t : Fin T, inner ℝ (g t) wLast = -pathGap M L D := fun t ↦ by
    change inner ℝ (U (pathGradient T b L D t)) (U (pathVertex M D ⟨M, Nat.lt_succ_self M⟩)) =
      -pathGap M L D
    rw [U.inner_map_map]
    dsimp [M]
    rw [inner_pathGradient_pathVertex hD]
    have hlt : b * t.1 < b * (T - 1) + 1 := by
      have : t.1 ≤ T - 1 := by omega
      nlinarith
    simp [hlt]
  have hwLast_min : ∀ v ∈ C, ∑ t : Fin T, inner ℝ (g t) wLast ≤ ∑ t : Fin T, inner ℝ (g t) v := by
    have hsub : Set.range w ⊆
        {v : EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1)) |
          ∑ t : Fin T, inner ℝ (g t) wLast ≤ ∑ t : Fin T, inner ℝ (g t) v} := by
      rintro _ ⟨k, rfl⟩
      change ∑ t : Fin T, inner ℝ (g t) wLast ≤ ∑ t : Fin T, inner ℝ (g t) (w k)
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [hwLast_score t]
      change -pathGap M L D ≤ inner ℝ (U (pathGradient T b L D t)) (U (pathVertex M D k))
      rw [U.inner_map_map]
      dsimp [M]
      rw [inner_pathGradient_pathVertex hD]
      split_ifs
      · exact le_rfl
      · have hgap : 0 ≤ pathGap (b * (T - 1) + 1) L D := by rw [pathGap_def]; positivity
        linarith
    have hconv : Convex ℝ {v : EuclideanSpace ℝ (Fin (2 * b * (T - 1) + 1)) |
        ∑ t : Fin T, inner ℝ (g t) wLast ≤ ∑ t : Fin T, inner ℝ (g t) v} := by
      intro u hu v hv a c ha hc hac
      change ∑ t : Fin T, inner ℝ (g t) wLast ≤ ∑ t : Fin T, inner ℝ (g t) u at hu
      change ∑ t : Fin T, inner ℝ (g t) wLast ≤ ∑ t : Fin T, inner ℝ (g t) v at hv
      change ∑ t : Fin T, inner ℝ (g t) wLast ≤ ∑ t : Fin T, inner ℝ (g t) (a • u + c • v)
      simp_rw [inner_add_right, real_inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
      calc ∑ t : Fin T, inner ℝ (g t) wLast
          = (a + c) * ∑ t : Fin T, inner ℝ (g t) wLast := by rw [hac, one_mul]
        _ = a * (∑ t : Fin T, inner ℝ (g t) wLast) +
              c * (∑ t : Fin T, inner ℝ (g t) wLast) := by ring
        _ ≤ a * (∑ t : Fin T, inner ℝ (g t) u) + c * (∑ t : Fin T, inner ℝ (g t) v) :=
            add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hc)
    exact convexHull_min hsub hconv
  have hreg_eq : regret g x C =
      L * D * (T : ℝ) * (2 * ((b * (T - 1) + 1 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) := by
    rw [regret_eq_of_isMinOn g x hC_adm.1 hC_adm.2.1 hwLast_mem hwLast_min,
      regretAgainst_eq_sum_sub]
    have hsum_x : (∑ t : Fin T, inner ℝ (g t) (x t)) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ hx_loss t
    have hsum_w : (∑ t : Fin T, inner ℝ (g t) wLast) = -(pathGap M L D * (T : ℝ)) := by
      simp_rw [hwLast_score]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hsum_x, hsum_w, zero_sub, neg_neg, pathGap_def]
    dsimp [M]
    ring
  have hM_le_bT : ((b * (T - 1) + 1 : ℕ) : ℝ) ≤ (b : ℝ) * (T : ℝ) := by
    have hnat : b * (T - 1) + 1 ≤ b * T := by
      have hT_eq : T - 1 + 1 = T := Nat.sub_add_cancel hT
      calc b * (T - 1) + 1 ≤ b * (T - 1) + b := by omega
        _ = b * (T - 1 + 1) := by ring
        _ = b * T := by rw [hT_eq]
    exact_mod_cast hnat
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hMpos : (0 : ℝ) < ((b * (T - 1) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hM
  have hrpow_le : (2 * ((b : ℝ) * (T : ℝ))) ^ (-(1 / 4 : ℝ)) ≤
      (2 * ((b * (T - 1) + 1 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hsecond : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * L * D * (b : ℝ) ^ (-(1 / 4 : ℝ)) *
      (T : ℝ) ^ ((3 : ℝ) / 4) ≤
      L * D * (T : ℝ) * (2 * ((b * (T - 1) + 1 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) := by
    have hTpow : (T : ℝ) * (T : ℝ) ^ (-(1 / 4 : ℝ)) = (T : ℝ) ^ ((3 : ℝ) / 4) := by
      nth_rw 1 [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hTpos]
      congr 1
      norm_num
    have hsplit : (2 * ((b : ℝ) * (T : ℝ))) ^ (-(1 / 4 : ℝ)) =
        (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (b : ℝ) ^ (-(1 / 4 : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      ring
    calc (2 : ℝ) ^ (-(1 / 4 : ℝ)) * L * D * (b : ℝ) ^ (-(1 / 4 : ℝ)) * (T : ℝ) ^ ((3 : ℝ) / 4)
        = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * L * D * (b : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((T : ℝ) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by rw [hTpow]
      _ = L * D * (T : ℝ) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (b : ℝ) ^ (-(1 / 4 : ℝ)) *
            (T : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
      _ = L * D * (T : ℝ) * (2 * ((b : ℝ) * (T : ℝ))) ^ (-(1 / 4 : ℝ)) := by rw [← hsplit]
      _ ≤ L * D * (T : ℝ) * (2 * ((b * (T - 1) + 1 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  exact ⟨C, 0, oracle, g, w, hC_adm, hdiam, rfl, hx₁, hor,
    fun q ↦ ⟨leastMinIdx w q, leastIndexLMO_eq w q,
      (leastMinIdx_spec w q).1, (leastMinIdx_spec w q).2⟩,
    hg, hreg_eq.ge, hsecond⟩

end Papers.arxiv_2609_38375
