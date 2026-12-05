module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Cohen, Itay Cohen, "Wide Replacement
   Products Meet Gray Codes: Toward Optimal Small-Bias Sets", lipics-ccc-2026-21, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.21. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2026_21.Defs
import Papers.lipics_ccc_2026_21.Operators

/-!
# Complementary Pair Projections and `Q`-Contraction Along Words

This module defines the complementary orthogonal projection `Q_{σ, σ'} = id - P_{-{σ, σ'}}^⫫`
and proves commutation with `H̃`, `Π`, `Ġ_τ`, and `Û` (`σ, σ' ∉ u`), as well as the `Q`-contraction
bound `‖Û Q_{σ, σ'}‖ ≤ λ(H)^{|u|}` used in the inductive proof of Theorem 19.

## Main definitions

* `Papers.lipics_ccc_2026_21.projWithPair`: complementary orthogonal projection `Q_{σ, σ'}`.

## Main results

* `Papers.lipics_ccc_2026_21.norm_opH_comp_projWithPair_le`: `‖H̃ Q_{σ, σ'}‖ ≤ λ(H)`.
* `Papers.lipics_ccc_2026_21.norm_wordOp_comp_projWithPair_le`: `‖Û Q_{σ, σ'}‖ ≤ λ(H)^{|u|}`.
-/

public section

namespace Papers.lipics_ccc_2026_21

open Finset
open scoped BigOperators RealInnerProductSpace

section PrivateHelpers

private lemma inner_starProjection_left {V Λ : Type*} {s : ℕ} [Fintype V] [Fintype Λ]
    (K : Submodule ℝ (WideSpace V Λ s)) (f h : WideSpace V Λ s) :
    ⟪K.starProjection f, h⟫ = ⟪f, K.starProjection h⟫ := by
  have h1 := (Submodule.sub_starProjection_mem_orthogonal h) _ (K.starProjection_apply_mem f)
  have h2 := (Submodule.sub_starProjection_mem_orthogonal f) _ (K.starProjection_apply_mem h)
  rw [inner_sub_right] at h1; rw [real_inner_comm, inner_sub_left] at h2; linarith

private lemma starProjection_comp_self {V Λ : Type*} {s : ℕ} [Fintype V] [Fintype Λ]
    (K : Submodule ℝ (WideSpace V Λ s)) :
    K.starProjection.comp K.starProjection = K.starProjection := by
  ext1 f; exact (Submodule.starProjection_eq_self_iff (K := K)).mpr (K.starProjection_apply_mem f)

private lemma norm_starProjection_le_one {V Λ : Type*} {s : ℕ} [Fintype V] [Fintype Λ]
    (K : Submodule ℝ (WideSpace V Λ s)) : ‖K.starProjection‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]; exact Submodule.norm_starProjection_apply_le K f

private lemma norm_sum_sq_of_pairwise_orthogonal {V Λ ι : Type*} {s : ℕ}
    [Fintype V] [Fintype Λ] (I : Finset ι) (v : ι → WideSpace V Λ s)
    (horth : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪v i, v j⟫ = 0) :
    ‖∑ i ∈ I, v i‖ ^ 2 = ∑ i ∈ I, ‖v i‖ ^ 2 := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real]
    have hinner : ⟪v a, ∑ i ∈ I, v i⟫ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a I) i
        (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [hinner, mul_zero, add_zero, ih]
    exact fun i hi j hj hij ↦
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij

end PrivateHelpers

section PairProjectionAndContraction

/-- Complementary orthogonal projection `Q_{σ, σ'} = id - P_{-{σ, σ'}}^⫫` onto the span of
subspaces `V_S^⫫` with `σ ∈ S ∨ σ' ∈ S`. -/
noncomputable def projWithPair (V Λ : Type*) (s : ℕ) [Fintype V] [Fintype Λ]
    (σ σ' : Fin s) : WideSpace V Λ s →L[ℝ] WideSpace V Λ s :=
  ContinuousLinearMap.id ℝ (WideSpace V Λ s) - projWithoutPair V Λ s σ σ'

variable {V Λ ι : Type*} {s : ℕ} [Fintype V] [Fintype Λ]

theorem projWithPair_eq (σ σ' : Fin s) :
    projWithPair V Λ s σ σ' =
      ContinuousLinearMap.id ℝ (WideSpace V Λ s) - projWithoutPair V Λ s σ σ' := by
  rfl

theorem projWithPair_eq_orthogonal_starProjection (σ σ' : Fin s) :
    projWithPair V Λ s σ σ' = (subspaceWithoutPair V Λ s σ σ')ᗮ.starProjection := by
  rw [projWithPair_eq, projWithoutPair_eq, Submodule.starProjection_orthogonal]

theorem projWithoutPair_add_projWithPair (σ σ' : Fin s) :
    projWithoutPair V Λ s σ σ' + projWithPair V Λ s σ σ' =
      ContinuousLinearMap.id ℝ (WideSpace V Λ s) := by
  rw [projWithPair_eq, add_sub_cancel]

theorem projWithoutPair_comp_self (σ σ' : Fin s) :
    (projWithoutPair V Λ s σ σ').comp (projWithoutPair V Λ s σ σ') =
      projWithoutPair V Λ s σ σ' := by
  rw [projWithoutPair_eq]; exact starProjection_comp_self _

theorem projWithPair_comp_self (σ σ' : Fin s) :
    (projWithPair V Λ s σ σ').comp (projWithPair V Λ s σ σ') = projWithPair V Λ s σ σ' := by
  rw [projWithPair_eq_orthogonal_starProjection]; exact starProjection_comp_self _

theorem projWithoutPair_comp_projWithPair (σ σ' : Fin s) :
    (projWithoutPair V Λ s σ σ').comp (projWithPair V Λ s σ σ') = 0 := by
  rw [projWithPair_eq, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    projWithoutPair_comp_self, sub_self]

theorem projWithPair_comp_projWithoutPair (σ σ' : Fin s) :
    (projWithPair V Λ s σ σ').comp (projWithoutPair V Λ s σ σ') = 0 := by
  rw [projWithPair_eq, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
    projWithoutPair_comp_self, sub_self]

theorem inner_projWithoutPair_left (σ σ' : Fin s) (f h : WideSpace V Λ s) :
    ⟪projWithoutPair V Λ s σ σ' f, h⟫ = ⟪f, projWithoutPair V Λ s σ σ' h⟫ := by
  rw [projWithoutPair_eq]; exact inner_starProjection_left _ f h

theorem inner_projWithPair_left (σ σ' : Fin s) (f h : WideSpace V Λ s) :
    ⟪projWithPair V Λ s σ σ' f, h⟫ = ⟪f, projWithPair V Λ s σ σ' h⟫ := by
  rw [projWithPair_eq_orthogonal_starProjection]; exact inner_starProjection_left _ f h

theorem norm_projWithoutPair_le_one (σ σ' : Fin s) : ‖projWithoutPair V Λ s σ σ'‖ ≤ 1 := by
  rw [projWithoutPair_eq]; exact norm_starProjection_le_one _

theorem norm_projWithPair_le_one (σ σ' : Fin s) : ‖projWithPair V Λ s σ σ'‖ ≤ 1 := by
  rw [projWithPair_eq_orthogonal_starProjection]; exact norm_starProjection_le_one _

/-- `Q_{σ, σ'} = ∑_{S : σ ∈ S ∨ σ' ∈ S} P_S^⫫`. -/
theorem projWithPair_eq_sum (σ σ' : Fin s) :
    projWithPair V Λ s σ σ' =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin s) ↦ σ ∈ S ∨ σ' ∈ S),
        projPerpS V Λ s S := by
  have hfilt : Finset.univ.filter (fun S : Finset (Fin s) ↦ σ ∈ S ∨ σ' ∈ S) =
      Finset.univ.filter (fun S : Finset (Fin s) ↦ ¬(σ ∉ S ∧ σ' ∉ S)) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [projWithPair_eq, projWithoutPair_eq_sum, hfilt, ← sum_projPerpS_eq_id (V := V) (Λ := Λ),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun S : Finset (Fin s) ↦ σ ∉ S ∧ σ' ∉ S), add_sub_cancel_left]

private lemma comm_projWithoutPair_of_comm_avgCoord {T : WideSpace V Λ s →L[ℝ] WideSpace V Λ s}
    {σ σ' : Fin s} (hσ : T.comp (avgCoord V Λ s σ) = (avgCoord V Λ s σ).comp T)
    (hσ' : T.comp (avgCoord V Λ s σ') = (avgCoord V Λ s σ').comp T) :
    T.comp (projWithoutPair V Λ s σ σ') = (projWithoutPair V Λ s σ σ').comp T := by
  rw [projWithoutPair_eq_avgCoord_comp, ← ContinuousLinearMap.comp_assoc, hσ,
    ContinuousLinearMap.comp_assoc, hσ', ← ContinuousLinearMap.comp_assoc]

private lemma comm_projWithPair_of_comm_projWithoutPair
    {T : WideSpace V Λ s →L[ℝ] WideSpace V Λ s} {σ σ' : Fin s}
    (h : T.comp (projWithoutPair V Λ s σ σ') = (projWithoutPair V Λ s σ σ').comp T) :
    T.comp (projWithPair V Λ s σ σ') = (projWithPair V Λ s σ σ').comp T := by
  rw [projWithPair_eq, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, h]

theorem opH_comm_projWithoutPair [AddGroup Λ] [Fintype ι] (gen : ι → Fin s → Λ) (σ σ' : Fin s) :
    (opH (V := V) gen).comp (projWithoutPair V Λ s σ σ') =
      (projWithoutPair V Λ s σ σ').comp (opH (V := V) gen) :=
  comm_projWithoutPair_of_comm_avgCoord (opH_comm_avgCoord gen σ) (opH_comm_avgCoord gen σ')

theorem opH_comm_projWithPair [AddGroup Λ] [Fintype ι] (gen : ι → Fin s → Λ) (σ σ' : Fin s) :
    (opH (V := V) gen).comp (projWithPair V Λ s σ σ') =
      (projWithPair V Λ s σ σ').comp (opH (V := V) gen) :=
  comm_projWithPair_of_comm_projWithoutPair (opH_comm_projWithoutPair gen σ σ')

theorem opPi_comm_projWithoutPair (π : V → ℝ) (σ σ' : Fin s) :
    (opPi (Λ := Λ) (s := s) π).comp (projWithoutPair V Λ s σ σ') =
      (projWithoutPair V Λ s σ σ').comp (opPi (Λ := Λ) (s := s) π) :=
  comm_projWithoutPair_of_comm_avgCoord (opPi_comm_avgCoord π σ) (opPi_comm_avgCoord π σ')

theorem opPi_comm_projWithPair (π : V → ℝ) (σ σ' : Fin s) :
    (opPi (Λ := Λ) (s := s) π).comp (projWithPair V Λ s σ σ') =
      (projWithPair V Λ s σ σ').comp (opPi (Λ := Λ) (s := s) π) :=
  comm_projWithPair_of_comm_projWithoutPair (opPi_comm_projWithoutPair π σ σ')

theorem opG_comm_projWithoutPair (G : Cslib.RotationMap V Λ) {τ σ σ' : Fin s}
    (hτ : τ ≠ σ) (hτ' : τ ≠ σ') :
    (opG G τ).comp (projWithoutPair V Λ s σ σ') =
      (projWithoutPair V Λ s σ σ').comp (opG G τ) :=
  comm_projWithoutPair_of_comm_avgCoord (opG_comm_avgCoord G hτ) (opG_comm_avgCoord G hτ')

theorem opG_comm_projWithPair (G : Cslib.RotationMap V Λ) {τ σ σ' : Fin s}
    (hτ : τ ≠ σ) (hτ' : τ ≠ σ') :
    (opG G τ).comp (projWithPair V Λ s σ σ') =
      (projWithPair V Λ s σ σ').comp (opG G τ) :=
  comm_projWithPair_of_comm_projWithoutPair (opG_comm_projWithoutPair G hτ hτ')

theorem letterOp_comm_projWithoutPair [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (π : V → ℝ)
    {τ σ σ' : Fin s} (hτ : τ ≠ σ) (hτ' : τ ≠ σ') :
    (letterOp G gen π τ).comp (projWithoutPair V Λ s σ σ') =
      (projWithoutPair V Λ s σ σ').comp (letterOp G gen π τ) := by
  let P := projWithoutPair V Λ s σ σ'
  calc (letterOp G gen π τ).comp P
      = (opPi π).comp ((opG G τ).comp ((opH gen).comp P)) := by
        rw [letterOp_eq, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
    _ = (opPi π).comp ((P.comp (opG G τ)).comp (opH gen)) := by
        rw [opH_comm_projWithoutPair, ← ContinuousLinearMap.comp_assoc (opG G τ),
          opG_comm_projWithoutPair G hτ hτ']
    _ = ((opPi π).comp P).comp ((opG G τ).comp (opH gen)) := by
        rw [ContinuousLinearMap.comp_assoc P, ← ContinuousLinearMap.comp_assoc (opPi π)]
    _ = P.comp (letterOp G gen π τ) := by
        rw [opPi_comm_projWithoutPair, ContinuousLinearMap.comp_assoc, letterOp_eq]

theorem letterOp_comm_projWithPair [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (π : V → ℝ)
    {τ σ σ' : Fin s} (hτ : τ ≠ σ) (hτ' : τ ≠ σ') :
    (letterOp G gen π τ).comp (projWithPair V Λ s σ σ') =
      (projWithPair V Λ s σ σ').comp (letterOp G gen π τ) :=
  comm_projWithPair_of_comm_projWithoutPair (letterOp_comm_projWithoutPair G gen π hτ hτ')

theorem wordOp_comm_projWithoutPair [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (π : V → ℝ)
    {σ σ' : Fin s} {u : List (Fin s)} (hσ : σ ∉ u) (hσ' : σ' ∉ u) :
    (wordOp G gen π u).comp (projWithoutPair V Λ s σ σ') =
      (projWithoutPair V Λ s σ σ').comp (wordOp G gen π u) := by
  induction u with
  | nil => simp
  | cons τ v ih =>
    rw [wordOp_cons, ContinuousLinearMap.comp_assoc,
      ih (fun h ↦ hσ (List.mem_cons_of_mem τ h)) (fun h ↦ hσ' (List.mem_cons_of_mem τ h)),
      ← ContinuousLinearMap.comp_assoc,
      letterOp_comm_projWithoutPair G gen π (fun h ↦ hσ (by simp [h])) (fun h ↦ hσ' (by simp [h])),
      ContinuousLinearMap.comp_assoc]

theorem wordOp_comm_projWithPair [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (π : V → ℝ)
    {σ σ' : Fin s} {u : List (Fin s)} (hσ : σ ∉ u) (hσ' : σ' ∉ u) :
    (wordOp G gen π u).comp (projWithPair V Λ s σ σ') =
      (projWithPair V Λ s σ σ').comp (wordOp G gen π u) :=
  comm_projWithPair_of_comm_projWithoutPair (wordOp_comm_projWithoutPair G gen π hσ hσ')

/-- Key `Q`-contraction: `‖H̃ Q_{σ, σ'}‖ ≤ λ(H)`. -/
theorem norm_opH_comp_projWithPair_le [AddGroup Λ] [Fintype ι]
    (gen : ι → Fin s → Λ) (inv : ι → ι) (hinv : Function.Involutive inv)
    (hneg : ∀ j, gen (inv j) = -gen j) (σ σ' : Fin s) :
    ‖(opH (V := V) gen).comp (projWithPair V Λ s σ σ')‖ ≤
      (cayleyRotationMap gen inv hinv hneg).spectralExpansion := by
  let H := cayleyRotationMap gen inv hinv hneg
  let F : Finset (Finset (Fin s)) := Finset.univ.filter (fun S : Finset (Fin s) ↦ σ ∈ S ∨ σ' ∈ S)
  refine ContinuousLinearMap.opNorm_le_bound _ H.spectralExpansion_nonneg fun f ↦ ?_
  have hmemS : ∀ S, projPerpS V Λ s S f ∈ subspacePerpS V Λ s S := fun S ↦ by
    rw [projPerpS_eq]; exact Submodule.starProjection_apply_mem _ _
  have hQf : projWithPair V Λ s σ σ' f = ∑ S ∈ F, projPerpS V Λ s S f := by
    rw [projWithPair_eq_sum, sum_apply]
  have horth1 : ‖opH (V := V) gen (projWithPair V Λ s σ σ' f)‖ ^ 2 =
      ∑ S ∈ F, ‖opH (V := V) gen (projPerpS V Λ s S f)‖ ^ 2 := by
    rw [hQf, map_sum]
    exact norm_sum_sq_of_pairwise_orthogonal F _ fun S _ T _ hST ↦
      inner_eq_zero_of_mem_subspacePerpS hST (lemma_6_mapsTo_subspacePerpS gen S (hmemS S))
        (lemma_6_mapsTo_subspacePerpS gen T (hmemS T))
  have horth2 : ‖projWithPair V Λ s σ σ' f‖ ^ 2 = ∑ S ∈ F, ‖projPerpS V Λ s S f‖ ^ 2 := by
    rw [hQf]
    exact norm_sum_sq_of_pairwise_orthogonal F _ fun S _ T _ hST ↦
      inner_eq_zero_of_mem_subspacePerpS hST (hmemS S) (hmemS T)
  have hQle : ‖projWithPair V Λ s σ σ' f‖ ≤ ‖f‖ := by
    rw [projWithPair_eq_orthogonal_starProjection]; exact Submodule.norm_starProjection_apply_le _ f
  have hsq : ‖(opH (V := V) gen).comp (projWithPair V Λ s σ σ') f‖ ^ 2 ≤
      (H.spectralExpansion * ‖f‖) ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, horth1]
    calc ∑ S ∈ F, ‖opH (V := V) gen (projPerpS V Λ s S f)‖ ^ 2
        ≤ ∑ S ∈ F, (H.spectralExpansion * ‖projPerpS V Λ s S f‖) ^ 2 :=
          Finset.sum_le_sum fun S hS ↦ pow_le_pow_left₀ (norm_nonneg _)
            (lemma_6_norm_le_of_ne_empty gen inv hinv hneg
              ((Finset.mem_filter.mp hS).2.elim Finset.ne_empty_of_mem Finset.ne_empty_of_mem)
              (hmemS S)) 2
      _ = H.spectralExpansion ^ 2 * ‖projWithPair V Λ s σ σ' f‖ ^ 2 := by
          simp only [mul_pow, ← Finset.mul_sum, horth2]
      _ ≤ (H.spectralExpansion * ‖f‖) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQle 2) (sq_nonneg _)
  nlinarith [norm_nonneg ((opH (V := V) gen).comp (projWithPair V Λ s σ σ') f),
    mul_nonneg H.spectralExpansion_nonneg (norm_nonneg f)]

private lemma norm_letterOp_comp_projWithPair_le [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (inv : ι → ι)
    (hinv : Function.Involutive inv) (hneg : ∀ j, gen (inv j) = -gen j)
    {π : V → ℝ} (hπ : ∀ g, |π g| ≤ 1) (τ σ σ' : Fin s) :
    ‖(letterOp G gen π τ).comp (projWithPair V Λ s σ σ')‖ ≤
      (cayleyRotationMap gen inv hinv hneg).spectralExpansion := by
  let H := cayleyRotationMap gen inv hinv hneg
  rw [letterOp_eq, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
  calc ‖(opPi π).comp ((opG G τ).comp ((opH gen).comp (projWithPair V Λ s σ σ')))‖
      ≤ ‖opPi (Λ := Λ) (s := s) π‖ * (‖opG G τ‖ * ‖(opH (V :=
        V) gen).comp (projWithPair V Λ s σ σ')‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (1 * H.spectralExpansion) := mul_le_mul (norm_opPi_le_one hπ)
        (mul_le_mul (norm_opG_le_one G τ) (norm_opH_comp_projWithPair_le gen inv hinv hneg σ σ')
          (norm_nonneg _) zero_le_one) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = H.spectralExpansion := by ring

/-- Word `Q`-contraction (right): if `σ, σ' ∉ u` and `|π| ≤ 1`, then
`‖Û Q_{σ, σ'}‖ ≤ λ(H)^{|u|}`. -/
theorem norm_wordOp_comp_projWithPair_le [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (inv : ι → ι)
    (hinv : Function.Involutive inv) (hneg : ∀ j, gen (inv j) = -gen j)
    {π : V → ℝ} (hπ : ∀ g, |π g| ≤ 1)
    {σ σ' : Fin s} {u : List (Fin s)} (hσ : σ ∉ u) (hσ' : σ' ∉ u) :
    ‖(wordOp G gen π u).comp (projWithPair V Λ s σ σ')‖ ≤
      (cayleyRotationMap gen inv hinv hneg).spectralExpansion ^ u.length := by
  let H := cayleyRotationMap gen inv hinv hneg
  let Q := projWithPair V Λ s σ σ'
  induction u with
  | nil =>
    rw [wordOp_nil, ContinuousLinearMap.id_comp, List.length_nil, pow_zero]
    exact norm_projWithPair_le_one σ σ'
  | cons τ v ih =>
    have hv : σ ∉ v := fun h ↦ hσ (List.mem_cons_of_mem τ h)
    have hv' : σ' ∉ v := fun h ↦ hσ' (List.mem_cons_of_mem τ h)
    have hdecomp : (wordOp G gen π (τ :: v)).comp Q =
        ((letterOp G gen π τ).comp Q).comp ((wordOp G gen π v).comp Q) := by
      rw [wordOp_cons, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc Q, ← wordOp_comm_projWithPair G gen π hv hv',
        ContinuousLinearMap.comp_assoc (wordOp G gen π v), projWithPair_comp_self]
    rw [hdecomp, List.length_cons, pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (norm_letterOp_comp_projWithPair_le G gen inv hinv hneg hπ τ σ σ') (ih hv hv')
      (norm_nonneg _) H.spectralExpansion_nonneg)

/-- Word `Q`-contraction (left): if `σ, σ' ∉ u` and `|π| ≤ 1`, then
`‖Q_{σ, σ'} Û‖ ≤ λ(H)^{|u|}`. -/
theorem norm_projWithPair_comp_wordOp_le [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (inv : ι → ι)
    (hinv : Function.Involutive inv) (hneg : ∀ j, gen (inv j) = -gen j)
    {π : V → ℝ} (hπ : ∀ g, |π g| ≤ 1)
    {σ σ' : Fin s} {u : List (Fin s)} (hσ : σ ∉ u) (hσ' : σ' ∉ u) :
    ‖(projWithPair V Λ s σ σ').comp (wordOp G gen π u)‖ ≤
      (cayleyRotationMap gen inv hinv hneg).spectralExpansion ^ u.length := by
  rw [← wordOp_comm_projWithPair G gen π hσ hσ']
  exact norm_wordOp_comp_projWithPair_le G gen inv hinv hneg hπ hσ hσ'

end PairProjectionAndContraction

end Papers.lipics_ccc_2026_21
