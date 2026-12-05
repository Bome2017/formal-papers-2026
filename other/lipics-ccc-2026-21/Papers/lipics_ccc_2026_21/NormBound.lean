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
public import Papers.lipics_ccc_2026_21.ConflictFree
import Papers.lipics_ccc_2026_21.Operators
import Papers.lipics_ccc_2026_21.PairProjection
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.ZMod.Basic

/-!
# Spectral Norm Bound for Double-Conflict-Free Words

This module formalizes Section 6 of Cohen and Cohen (LIPIcs CCC 2026), *Wide Replacement Products
Meet Gray Codes: Toward Optimal Small-Bias Sets*, proving all results under standard Lean axioms.

## Main results

* `Papers.lipics_ccc_2026_21.lemma_18_two_step_norm_le`: sharp two-step operator norm bound
  `‖P_{-{σ, σ'}}^⫫ Ġ_σ H̃ Π Ġ_{σ'} P_{-{σ, σ'}}^⫫‖ ≤ 2 λ(G) + ε` for distinct `σ ≠ σ'`.
* `Papers.lipics_ccc_2026_21.lemma_18_counterexample_eq`: explicit Paley-graph (`P₁₃`)
  counterexample showing the bound fails when `σ = σ'`, even with `|π| ≤ 1` and `ε = 0`.
* `Papers.lipics_ccc_2026_21.theorem_19_norm_bound`: spectral norm decay
  `‖Ŵ‖ ≤ 10 (2 λ(H))^{|W| - 2}` for words `W` that are double conflict-free on intervals.
* `Papers.lipics_ccc_2026_21.theorem_19_norm_bound_zpow`: integer-exponent version of Theorem 19
  covering all word lengths when `0 < λ(H)`.
* `Papers.lipics_ccc_2026_21.theorem_19_nonvacuity`: unconditional witness showing the hypotheses
  of Theorem 19 are jointly inhabited on nontrivial finite structures.
-/

public section

namespace Papers.lipics_ccc_2026_21

open Finset
open scoped BigOperators RealInnerProductSpace

section PrivateHelpers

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

private lemma projPar_comm_projPerpS {V Λ : Type*} {s : ℕ}
    [Fintype V] [Fintype Λ] (S : Finset (Fin s)) :
    (projPar V Λ s).comp (projPerpS V Λ s S) =
      (projPerpS V Λ s S).comp (projPar V Λ s) := by
  have hpar : projPar V Λ s = ContinuousLinearMap.id ℝ (WideSpace V Λ s) - projPerp V Λ s := by
    rw [projPar_eq_avgG, projPerp_eq_id_sub_avgG, sub_sub_cancel]
  rw [hpar, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, projPerp_comm_projPerpS]

private lemma projWithoutPair_apply_eq_zero_of_mem_subspacePerpS {V Λ : Type*} {s : ℕ}
    [Fintype V] [Fintype Λ] {σ σ' : Fin s} {T : Finset (Fin s)}
    (hT : σ ∈ T ∨ σ' ∈ T) {u : WideSpace V Λ s} (hu : u ∈ subspacePerpS V Λ s T) :
    projWithoutPair V Λ s σ σ' u = 0 := by
  rw [projWithoutPair_eq_sum, sum_apply]
  refine Finset.sum_eq_zero fun R hR ↦ ?_
  have hRT : R ≠ T := by
    rintro rfl
    have hnot := (Finset.mem_filter.mp hR).2
    rcases hT with hσ | hσ'
    · exact hnot.1 hσ
    · exact hnot.2 hσ'
  rw [projPerpS_eq]
  exact (Submodule.starProjection_apply_eq_zero_iff (subspacePerpS V Λ s R)).mpr
    (subspacePerpS_le_orthogonal hRT hu)

private lemma sub_projPerpSG_opG_mem_insert {V Λ : Type*} {s : ℕ}
    [Fintype V] [Fintype Λ]
    {G : Cslib.RotationMap V Λ} (hG : IsLocallyInvertible G)
    {i : Fin s} {S : Finset (Fin s)} (hi : i ∉ S)
    {u : WideSpace V Λ s} (hu : u ∈ subspacePerpSG V Λ s S) :
    opG G i u - projPerpSG V Λ s S (opG G i u) ∈ subspacePerpSG V Λ s (insert i S) := by
  have hupm : u ∈ subspacePMPerpG V Λ s S i := by
    rw [subspacePMPerpG_eq, Finset.erase_eq_of_notMem hi]
    exact Submodule.mem_sup_left hu
  have hymem := lemma_9_mapsTo_subspacePMPerpG hG i S hupm
  rw [subspacePMPerpG_eq, Finset.erase_eq_of_notMem hi] at hymem
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hymem
  have hne : S ≠ insert i S := fun heq ↦ hi (heq ▸ Finset.mem_insert_self i S)
  have hb_orth : b ∈ (subspacePerpSG V Λ s S)ᗮ := fun w hw ↦
    inner_eq_zero_of_mem_subspacePerpS hne (mem_subspacePerpSG_iff.mp hw).1
      (mem_subspacePerpSG_iff.mp hb).1
  have hproj : projPerpSG V Λ s S (opG G i u) = a := by
    rw [← hab, map_add, projPerpSG_eq,
      (Submodule.starProjection_eq_self_iff (K := subspacePerpSG V Λ s S)).mpr ha,
      (Submodule.starProjection_apply_eq_zero_iff (subspacePerpSG V Λ s S)).mpr hb_orth,
      add_zero]
  rw [hproj, ← hab, add_sub_cancel_left]
  exact hb

private lemma norm_sum_projPerpSG_opG_le {V Λ : Type*} {s : ℕ}
    [Fintype V] [Fintype Λ]
    {G : Cslib.RotationMap V Λ} (hG : IsLocallyInvertible G)
    {i : Fin s} {F : Finset (Finset (Fin s))} (hF : ∀ S ∈ F, i ∉ S)
    (v : Finset (Fin s) → WideSpace V Λ s)
    (hv : ∀ S ∈ F, v S ∈ subspacePerpSG V Λ s S) :
    ‖∑ S ∈ F, projPerpSG V Λ s S (opG G i (v S))‖ ≤
      G.spectralExpansion * ‖∑ S ∈ F, v S‖ := by
  have hmem_a : ∀ S, projPerpSG V Λ s S (opG G i (v S)) ∈ subspacePerpS V Λ s S := fun S ↦ by
    rw [projPerpSG_eq]
    exact (mem_subspacePerpSG_iff.mp (Submodule.starProjection_apply_mem _ _)).1
  have horth_a : ‖∑ S ∈ F, projPerpSG V Λ s S (opG G i (v S))‖ ^ 2 =
      ∑ S ∈ F, ‖projPerpSG V Λ s S (opG G i (v S))‖ ^ 2 :=
    norm_sum_sq_of_pairwise_orthogonal F _ fun S _ T _ hST ↦
      inner_eq_zero_of_mem_subspacePerpS hST (hmem_a S) (hmem_a T)
  have horth_v : ‖∑ S ∈ F, v S‖ ^ 2 = ∑ S ∈ F, ‖v S‖ ^ 2 :=
    norm_sum_sq_of_pairwise_orthogonal F v fun S hS T hT hST ↦
      inner_eq_zero_of_mem_subspacePerpS hST (mem_subspacePerpSG_iff.mp (hv S hS)).1
        (mem_subspacePerpSG_iff.mp (hv T hT)).1
  have hsq : ‖∑ S ∈ F, projPerpSG V Λ s S (opG G i (v S))‖ ^ 2 ≤
      (G.spectralExpansion * ‖∑ S ∈ F, v S‖) ^ 2 := by
    rw [horth_a, mul_pow, horth_v, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (lemma_9_norm_projPerpSG_opG_le hG i (hF S hS) (hv S hS)) 2
  nlinarith [norm_nonneg (∑ S ∈ F, projPerpSG V Λ s S (opG G i (v S))),
    mul_nonneg G.spectralExpansion_nonneg (norm_nonneg (∑ S ∈ F, v S))]

private lemma spectralExpansion_le_one {α β : Type*} [Fintype α] [Fintype β]
    (R : Cslib.RotationMap α β) : R.spectralExpansion ≤ 1 := by
  refine R.spectralExpansion_le zero_le_one fun f _ ↦ ?_
  rw [one_pow, one_mul]
  by_cases hα : Nonempty α
  · by_cases hβ : Nonempty β
    · have hsq_exp : ∀ a : α, (R.walk f a) ^ 2 ≤ 𝔼 b : β, (f (R.neighbor a b)) ^ 2 := fun a ↦ by
        rw [Cslib.RotationMap.walk_apply]
        set m := 𝔼 b : β, f (R.neighbor a b)
        have h0 : 0 ≤ 𝔼 b : β, (f (R.neighbor a b) - m) ^ 2 :=
          Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
        have hexp : (𝔼 b : β, (f (R.neighbor a b) - m) ^ 2) =
            (𝔼 b : β, (f (R.neighbor a b)) ^ 2) - m ^ 2 := by
          have hsub : (fun b : β ↦ (f (R.neighbor a b) - m) ^ 2) =
              fun b ↦ (f (R.neighbor a b)) ^ 2 - 2 * m * f (R.neighbor a b) + m ^ 2 := by
            ext b; ring
          rw [hsub, Finset.expect_add_distrib, Finset.expect_sub_distrib,
            Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
          change (𝔼 b : β, (f (R.neighbor a b)) ^ 2) - 2 * m * m + m ^ 2 = _
          ring
        linarith
      calc 𝔼 a : α, (R.walk f a) ^ 2
          ≤ 𝔼 a : α, 𝔼 b : β, (f (R.neighbor a b)) ^ 2 :=
            Finset.expect_le_expect fun a _ ↦ hsq_exp a
        _ = (∑ p : α × β, (f (R.rot p).1) ^ 2) / ((Fintype.card α : ℝ) * Fintype.card β) := by
            simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, ← Finset.sum_div,
              div_div, mul_comm (Fintype.card β : ℝ)]
            rw [Fintype.sum_prod_type]
            rfl
        _ = (∑ p : α × β, (f p.1) ^ 2) / ((Fintype.card α : ℝ) * Fintype.card β) := by
            congr 1
            exact Fintype.sum_equiv R.rot_involutive.toPerm _ _ fun _ ↦ rfl
        _ = 𝔼 a : α, (f a) ^ 2 := by
            rw [Fintype.sum_prod_type]
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              Finset.expect_eq_sum_div_card]
            have hβne : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            rw [← Finset.mul_sum, mul_comm (Fintype.card β : ℝ), mul_div_mul_right _ _ hβne]
    · have : IsEmpty β := not_nonempty_iff.mp hβ
      have h0 : ∀ a : α, R.walk f a = 0 := fun a ↦ by simp [Cslib.RotationMap.walk_apply]
      simp only [h0, zero_pow two_ne_zero, Finset.expect_const_zero]
      exact Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  · have : IsEmpty α := not_nonempty_iff.mp hα
    simp

end PrivateHelpers

section Lemma18

/-- **Lemma 18** (`paper.md:738`, repaired for `σ ≠ σ'`): if `G` is locally invertible, `|π| ≤ 1`,
and `σ ≠ σ'`, then
`‖P_{-{σ, σ'}}^⫫ Ġ_σ H̃ Π Ġ_{σ'} P_{-{σ, σ'}}^⫫‖ ≤ 2 λ(G) + ε`. -/
theorem lemma_18_two_step_norm_le {V Λ ι : Type*} {s : ℕ}
    [AddGroup Λ] [Fintype V] [Fintype Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (hG : IsLocallyInvertible G)
    (gen : ι → Fin s → Λ) (π : V → ℝ) (hπ : ∀ g, |π g| ≤ 1)
    {σ σ' : Fin s} (hσ : σ ≠ σ') :
    ‖(projWithoutPair V Λ s σ σ').comp
      ((opG G σ).comp ((opH gen).comp ((opPi π).comp
        ((opG G σ').comp (projWithoutPair V Λ s σ σ')))))‖ ≤
      2 * G.spectralExpansion + biasOf π := by
  let P := projWithoutPair V Λ s σ σ'
  let F : Finset (Finset (Fin s)) :=
    Finset.univ.filter (fun S : Finset (Fin s) ↦ σ ∉ S ∧ σ' ∉ S)
  let L₁ := P.comp ((opG G σ).comp ((opH (V := V) gen).comp (opPi π)))
  let L₂ := P.comp ((opG G σ).comp (opH (V := V) gen))
  have hL₂_le : ‖L₂‖ ≤ 1 := by
    have h1 := ContinuousLinearMap.opNorm_comp_le P ((opG G σ).comp (opH (V := V) gen))
    have h2 := ContinuousLinearMap.opNorm_comp_le (opG G σ) (opH (V := V) gen)
    have h3 := mul_le_mul (norm_opG_le_one G σ) (norm_opH_le_one (V := V) gen)
      (norm_nonneg _) zero_le_one
    have h4 := mul_le_mul (norm_projWithoutPair_le_one (V := V) (Λ := Λ) σ σ') (h2.trans h3)
      (norm_nonneg _) zero_le_one
    linarith
  have hL₁_le : ‖L₁‖ ≤ 1 := by
    have hEq : L₁ = L₂.comp (opPi π) := by
      simp only [L₁, L₂, ContinuousLinearMap.comp_assoc]
    rw [hEq]
    have h1 := ContinuousLinearMap.opNorm_comp_le L₂ (opPi (Λ := Λ) (s := s) π)
    have h2 := mul_le_mul hL₂_le (norm_opPi_le_one (Λ := Λ) (s := s) hπ)
      (norm_nonneg _) zero_le_one
    linarith
  have hbound_nonneg : 0 ≤ 2 * G.spectralExpansion + biasOf π := by
    linarith [G.spectralExpansion_nonneg, biasOf_nonneg π]
  refine ContinuousLinearMap.opNorm_le_bound _ hbound_nonneg fun f ↦ ?_
  set v := P f
  have hv_le : ‖v‖ ≤ ‖f‖ := by
    rw [show v = (subspaceWithoutPair V Λ s σ σ').starProjection f by rw [← projWithoutPair_eq]]
    exact Submodule.norm_starProjection_apply_le _ f
  have hv_sum : v = ∑ S ∈ F, projPerpS V Λ s S v := by
    have hPv : P v = v := by
      change (P.comp P) f = P f
      rw [projWithoutPair_comp_self]
    conv_lhs => rw [← hPv]
    simp only [P, F, projWithoutPair_eq_sum, sum_apply]
  set vPar := projPar V Λ s v
  set vPerp := projPerp V Λ s v
  have hv_split : v = vPar + vPerp := by
    simp only [vPar, vPerp, projPar_eq_avgG, projPerp_eq_id_sub_avgG,
      sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
  have hvPar_le : ‖vPar‖ ≤ ‖f‖ := by
    have h1 : ‖vPar‖ ≤ ‖v‖ := by
      rw [show vPar = (subspacePar V Λ s).starProjection v by rw [← projPar_eq]]
      exact Submodule.norm_starProjection_apply_le _ v
    exact h1.trans hv_le
  have hvPerp_le : ‖vPerp‖ ≤ ‖f‖ := by
    have h1 : ‖vPerp‖ ≤ ‖v‖ := by
      rw [show vPerp = (subspacePerp V Λ s).starProjection v by rw [← projPerp_eq]]
      exact Submodule.norm_starProjection_apply_le _ v
    exact h1.trans hv_le
  -- Branch 1: perpendicular component `vPerp`.
  have hbranch1 : ‖L₁ (opG G σ' vPerp)‖ ≤ G.spectralExpansion * ‖f‖ := by
    have hvPerp_sum : vPerp = ∑ S ∈ F, projPerpSG V Λ s S v := by
      calc vPerp = projPerp V Λ s (∑ S ∈ F, projPerpS V Λ s S v) := by rw [← hv_sum]
        _ = ∑ S ∈ F, projPerp V Λ s (projPerpS V Λ s S v) := map_sum _ _ _
        _ = ∑ S ∈ F, projPerpSG V Λ s S v := Finset.sum_congr rfl fun S _ ↦ by
            rw [← ContinuousLinearMap.comp_apply, projPerp_comp_projPerpS]
    let vS : Finset (Fin s) → WideSpace V Λ s := fun S ↦ projPerpSG V Λ s S v
    let u₁ : Finset (Fin s) → WideSpace V Λ s := fun S ↦ projPerpSG V Λ s S (opG G σ' (vS S))
    let u₂ : Finset (Fin s) → WideSpace V Λ s := fun S ↦ opG G σ' (vS S) - u₁ S
    have hvS_mem : ∀ S ∈ F, vS S ∈ subspacePerpSG V Λ s S := fun S _ ↦ by
      simp only [vS, projPerpSG_eq]; exact Submodule.starProjection_apply_mem _ _
    have hu₂_kill : ∀ S ∈ F, L₁ (u₂ S) = 0 := fun S hS ↦ by
      have hS' : σ' ∉ S := (Finset.mem_filter.mp hS).2.2
      have hSσ : σ ∉ insert σ' S := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hσ, (Finset.mem_filter.mp hS).2.1⟩
      have hu₂_mem : u₂ S ∈ subspacePerpS V Λ s (insert σ' S) :=
        (mem_subspacePerpSG_iff.mp (sub_projPerpSG_opG_mem_insert hG hS' (hvS_mem S hS))).1
      have h1 := lemma_8_mapsTo_subspacePerpS π (insert σ' S) hu₂_mem
      have h2 := lemma_6_mapsTo_subspacePerpS gen (insert σ' S) h1
      have h2pm : opH (V := V) gen (opPi π (u₂ S)) ∈ subspacePMPerp V Λ s (insert σ' S) σ := by
        rw [subspacePMPerp_eq, Finset.erase_eq_of_notMem hSσ]
        exact Submodule.mem_sup_left h2
      have h3 := opG_mapsTo_subspacePMPerp hG σ (insert σ' S) h2pm
      rw [subspacePMPerp_eq, Finset.erase_eq_of_notMem hSσ] at h3
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h3
      change P (opG G σ (opH (V := V) gen (opPi π (u₂ S)))) = 0
      rw [← hab, map_add,
        projWithoutPair_apply_eq_zero_of_mem_subspacePerpS
          (Or.inr (Finset.mem_insert_self σ' S)) ha,
        projWithoutPair_apply_eq_zero_of_mem_subspacePerpS
          (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self σ' S))) hb,
        add_zero]
    have hL₁_eq : L₁ (opG G σ' vPerp) = L₁ (∑ S ∈ F, u₁ S) := by
      have hdecomp : opG G σ' vPerp = (∑ S ∈ F, u₁ S) + ∑ S ∈ F, u₂ S := by
        rw [hvPerp_sum, map_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S _ ↦ (add_sub_cancel _ _).symm
      have hkill : L₁ (∑ S ∈ F, u₂ S) = 0 := by rw [map_sum]; exact Finset.sum_eq_zero hu₂_kill
      rw [hdecomp, map_add, hkill, add_zero]
    rw [hL₁_eq]
    have hU₁_le : ‖∑ S ∈ F, u₁ S‖ ≤ G.spectralExpansion * ‖vPerp‖ := by
      rw [hvPerp_sum]
      exact norm_sum_projPerpSG_opG_le hG (fun S hS ↦ (Finset.mem_filter.mp hS).2.2) vS hvS_mem
    calc ‖L₁ (∑ S ∈ F, u₁ S)‖
        ≤ ‖L₁‖ * ‖∑ S ∈ F, u₁ S‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖∑ S ∈ F, u₁ S‖ := mul_le_mul_of_nonneg_right hL₁_le (norm_nonneg _)
      _ = ‖∑ S ∈ F, u₁ S‖ := one_mul _
      _ ≤ G.spectralExpansion * ‖vPerp‖ := hU₁_le
      _ ≤ G.spectralExpansion * ‖f‖ :=
          mul_le_mul_of_nonneg_left hvPerp_le G.spectralExpansion_nonneg
  -- Branch 2: parallel component `vPar`.
  have hbranch2 : ‖L₁ (opG G σ' vPar)‖ ≤ (biasOf π + G.spectralExpansion) * ‖f‖ := by
    let vParS : Finset (Fin s) → WideSpace V Λ s := fun S ↦ projPar V Λ s (projPerpS V Λ s S v)
    have hvPar_sum : vPar = ∑ S ∈ F, vParS S := by
      calc vPar = projPar V Λ s (∑ S ∈ F, projPerpS V Λ s S v) := by rw [← hv_sum]
        _ = ∑ S ∈ F, vParS S := map_sum _ _ _
    have hvParS_mem : ∀ S, vParS S ∈ subspaceParS V Λ s S := fun S ↦ by
      rw [mem_subspaceParS_iff]
      refine ⟨?_, ?_⟩
      · change (projPar V Λ s).comp (projPerpS V Λ s S) v ∈ subspacePerpS V Λ s S
        rw [projPar_comm_projPerpS, ContinuousLinearMap.comp_apply, projPerpS_eq]
        exact Submodule.starProjection_apply_mem _ _
      · simp only [vParS, projPar_eq]; exact Submodule.starProjection_apply_mem _ _
    set w := opG G σ' vPar
    have hw_le : ‖w‖ ≤ ‖f‖ := by rw [norm_opG_apply]; exact hvPar_le
    have hw_sum : w = ∑ S ∈ F, opG G σ' (vParS S) := by rw [show w = opG G σ' vPar from rfl,
      hvPar_sum, map_sum]
    have hwS_mem : ∀ S, opG G σ' (vParS S) ∈ subspaceParS V Λ s S := fun S ↦
      lemma_9_mapsTo_subspaceParS hG σ' S (hvParS_mem S)
    have hw_par : w ∈ subspacePar V Λ s := by
      rw [hw_sum]
      exact Submodule.sum_mem _ fun S _ ↦ (mem_subspaceParS_iff.mp (hwS_mem S)).2
    set wPar := projPar V Λ s (opPi π w)
    set wPerp := projPerp V Λ s (opPi π w)
    have hPiw_split : opPi π w = wPar + wPerp := by
      simp only [wPar, wPerp, projPar_eq_avgG, projPerp_eq_id_sub_avgG,
        sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
    have h2a : ‖L₂ wPar‖ ≤ biasOf π * ‖f‖ := by
      calc ‖L₂ wPar‖ ≤ ‖L₂‖ * ‖wPar‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖wPar‖ := mul_le_mul_of_nonneg_right hL₂_le (norm_nonneg _)
        _ = ‖wPar‖ := one_mul _
        _ ≤ biasOf π * ‖w‖ := lemma_8_norm_projPar_opPi_le π hw_par
        _ ≤ biasOf π * ‖f‖ := mul_le_mul_of_nonneg_left hw_le (biasOf_nonneg π)
    have h2b : ‖L₂ wPerp‖ ≤ G.spectralExpansion * ‖f‖ := by
      let zS : Finset (Fin s) → WideSpace V Λ s := fun S ↦
        opH (V := V) gen (projPerp V Λ s (opPi π (opG G σ' (vParS S))))
      have hzS_mem : ∀ S, zS S ∈ subspacePerpSG V Λ s S := fun S ↦ by
        refine corollary_7_mapsTo_subspacePerpSG gen S ?_
        have hPiS : opPi π (opG G σ' (vParS S)) ∈ subspacePerpS V Λ s S :=
          lemma_8_mapsTo_subspacePerpS π S (mem_subspaceParS_iff.mp (hwS_mem S)).1
        have hfix : projPerpS V Λ s S (opPi π (opG G σ' (vParS S))) =
            opPi π (opG G σ' (vParS S)) := by
          rw [projPerpS_eq]
          exact (Submodule.starProjection_eq_self_iff (K := subspacePerpS V Λ s S)).mpr hPiS
        have heq : projPerp V Λ s (opPi π (opG G σ' (vParS S))) =
            projPerpSG V Λ s S (opPi π (opG G σ' (vParS S))) := by
          conv_lhs => rw [← hfix]
          rw [← ContinuousLinearMap.comp_apply, projPerp_comp_projPerpS]
        rw [heq, projPerpSG_eq]
        exact Submodule.starProjection_apply_mem _ _
      have hz_sum : opH (V := V) gen wPerp = ∑ S ∈ F, zS S := by
        simp only [wPerp, hw_sum, map_sum, zS]
      have hz_le : ‖opH (V := V) gen wPerp‖ ≤ ‖f‖ := by
        have h1 : ‖opH (V := V) gen wPerp‖ ≤ ‖wPerp‖ := by
          calc ‖opH (V := V) gen wPerp‖
              ≤ ‖opH (V := V) gen‖ * ‖wPerp‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ 1 * ‖wPerp‖ := mul_le_mul_of_nonneg_right (norm_opH_le_one gen) (norm_nonneg _)
            _ = ‖wPerp‖ := one_mul _
        have h2 : ‖wPerp‖ ≤ ‖opPi π w‖ := by
          rw [show wPerp = (subspacePerp V Λ s).starProjection (opPi π w) by rw [← projPerp_eq]]
          exact Submodule.norm_starProjection_apply_le _ _
        have h3 : ‖opPi π w‖ ≤ ‖w‖ := by
          calc ‖opPi π w‖ ≤ ‖opPi (Λ := Λ) (s := s) π‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (norm_opPi_le_one hπ) (norm_nonneg _)
            _ = ‖w‖ := one_mul _
        exact ((h1.trans h2).trans h3).trans hw_le
      let aS : Finset (Fin s) → WideSpace V Λ s := fun S ↦ projPerpSG V Λ s S (opG G σ (zS S))
      let bS : Finset (Fin s) → WideSpace V Λ s := fun S ↦ opG G σ (zS S) - aS S
      have hb_kill : ∀ S ∈ F, P (bS S) = 0 := fun S hS ↦
        projWithoutPair_apply_eq_zero_of_mem_subspacePerpS (Or.inl (Finset.mem_insert_self σ S))
          (mem_subspacePerpSG_iff.mp
            (sub_projPerpSG_opG_mem_insert hG (Finset.mem_filter.mp hS).2.1 (hzS_mem S))).1
      have hL₂_eq : L₂ wPerp = P (∑ S ∈ F, aS S) := by
        change P (opG G σ (opH (V := V) gen wPerp)) = P (∑ S ∈ F, aS S)
        have hdecomp : opG G σ (opH (V := V) gen wPerp) = (∑ S ∈ F, aS S) + ∑ S ∈ F, bS S := by
          rw [hz_sum, map_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun S _ ↦ (add_sub_cancel _ _).symm
        have hkill : P (∑ S ∈ F, bS S) = 0 := by rw [map_sum]; exact Finset.sum_eq_zero hb_kill
        rw [hdecomp, map_add, hkill, add_zero]
      rw [hL₂_eq]
      have ha_le : ‖∑ S ∈ F, aS S‖ ≤ G.spectralExpansion * ‖opH (V := V) gen wPerp‖ := by
        rw [hz_sum]
        exact norm_sum_projPerpSG_opG_le hG (fun S hS ↦ (Finset.mem_filter.mp hS).2.1) zS
          (fun S _ ↦ hzS_mem S)
      calc ‖P (∑ S ∈ F, aS S)‖
          ≤ ‖P‖ * ‖∑ S ∈ F, aS S‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖∑ S ∈ F, aS S‖ :=
            mul_le_mul_of_nonneg_right (norm_projWithoutPair_le_one σ σ') (norm_nonneg _)
        _ = ‖∑ S ∈ F, aS S‖ := one_mul _
        _ ≤ G.spectralExpansion * ‖opH (V := V) gen wPerp‖ := ha_le
        _ ≤ G.spectralExpansion * ‖f‖ :=
            mul_le_mul_of_nonneg_left hz_le G.spectralExpansion_nonneg
    have hL₁_split : L₁ (opG G σ' vPar) = L₂ wPar + L₂ wPerp := by
      change L₂ (opPi π w) = L₂ wPar + L₂ wPerp
      rw [hPiw_split, map_add]
    rw [hL₁_split]
    calc ‖L₂ wPar + L₂ wPerp‖ ≤ ‖L₂ wPar‖ + ‖L₂ wPerp‖ := norm_add_le _ _
      _ ≤ biasOf π * ‖f‖ + G.spectralExpansion * ‖f‖ := add_le_add h2a h2b
      _ = (biasOf π + G.spectralExpansion) * ‖f‖ := by ring
  -- Combine both branches.
  change ‖L₁ (opG G σ' v)‖ ≤ (2 * G.spectralExpansion + biasOf π) * ‖f‖
  rw [hv_split, map_add, map_add]
  calc ‖L₁ (opG G σ' vPar) + L₁ (opG G σ' vPerp)‖
      ≤ ‖L₁ (opG G σ' vPar)‖ + ‖L₁ (opG G σ' vPerp)‖ := norm_add_le _ _
    _ ≤ (biasOf π + G.spectralExpansion) * ‖f‖ + G.spectralExpansion * ‖f‖ :=
        add_le_add hbranch2 hbranch1
    _ = (2 * G.spectralExpansion + biasOf π) * ‖f‖ := by ring

end Lemma18

section Lemma18Counterexample

private def paleyStep : ZMod 6 → ZMod 13
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | 3 => 9
  | 4 => 10
  | 5 => 12

private lemma paleyStep_add_rev (x : ZMod 6) : paleyStep x + paleyStep (5 - x) = 0 := by
  revert x; decide

private lemma paley_rev_involutive : Function.Involutive (fun x : ZMod 6 ↦ (5 : ZMod 6) - x) := by
  intro x; revert x; decide

private def paley13 : Cslib.RotationMap (ZMod 13) (ZMod 6) where
  rot p := (p.1 + paleyStep p.2, 5 - p.2)
  rot_involutive p := by
    ext1
    · change p.1 + paleyStep p.2 + paleyStep (5 - p.2) = p.1
      rw [add_assoc, paleyStep_add_rev, add_zero]
    · exact paley_rev_involutive p.2

private lemma paley13_locallyInvertible : IsLocallyInvertible paley13 :=
  (isLocallyInvertible_iff paley13).mpr ⟨fun x ↦ 5 - x, fun _ _ ↦ rfl⟩

private lemma paley13_srg_count (d : ZMod 13) :
    ((Finset.univ : Finset (ZMod 6 × ZMod 6)).filter
      (fun p ↦ paleyStep p.1 + paleyStep p.2 = d)).card +
    ((Finset.univ : Finset (ZMod 6)).filter (fun x ↦ paleyStep x = d)).card =
      3 + if d = 0 then 3 else 0 := by
  revert d; decide

private lemma paley13_adj_sq_add_adj (f : ZMod 13 → ℝ) (v : ZMod 13) :
    (∑ x : ZMod 6, ∑ y : ZMod 6, f (v + paleyStep x + paleyStep y)) +
      (∑ x : ZMod 6, f (v + paleyStep x)) =
      3 * (∑ u : ZMod 13, f u) + 3 * f v := by
  have h2 : ∑ x : ZMod 6, ∑ y : ZMod 6, f (v + paleyStep x + paleyStep y) =
      ∑ d : ZMod 13,
        (((Finset.univ : Finset (ZMod 6 × ZMod 6)).filter
          (fun p ↦ paleyStep p.1 + paleyStep p.2 = d)).card : ℝ) * f (v + d) := by
    trans ∑ p : ZMod 6 × ZMod 6, f (v + (paleyStep p.1 + paleyStep p.2))
    · rw [Fintype.sum_prod_type]
      simp_rw [add_assoc]
    · have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset (ZMod 6 × ZMod 6)))
        (g := fun p : ZMod 6 × ZMod 6 ↦ paleyStep p.1 + paleyStep p.2)
        (f := fun p : ZMod 6 × ZMod 6 ↦ f (v + (paleyStep p.1 + paleyStep p.2)))
      rw [← hfib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hcongr : ∑ p ∈ Finset.univ.filter (fun p : ZMod 6 × ZMod 6 ↦
            paleyStep p.1 + paleyStep p.2 = d),
            f (v + (paleyStep p.1 + paleyStep p.2)) =
          ∑ _p ∈ Finset.univ.filter (fun p : ZMod 6 × ZMod 6 ↦
            paleyStep p.1 + paleyStep p.2 = d), f (v + d) :=
        Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have h1 : ∑ x : ZMod 6, f (v + paleyStep x) =
      ∑ d : ZMod 13,
        (((Finset.univ : Finset (ZMod 6)).filter (fun x ↦ paleyStep x = d)).card : ℝ) *
          f (v + d) := by
    have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset (ZMod 6)))
      (g := paleyStep) (f := fun x : ZMod 6 ↦ f (v + paleyStep x))
    rw [← hfib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hcongr : ∑ x ∈ Finset.univ.filter (fun x : ZMod 6 ↦ paleyStep x = d),
          f (v + paleyStep x) =
        ∑ _x ∈ Finset.univ.filter (fun x : ZMod 6 ↦ paleyStep x = d), f (v + d) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [h2, h1, ← Finset.sum_add_distrib]
  have hsum : ∑ d : ZMod 13,
      ((((Finset.univ : Finset (ZMod 6 × ZMod 6)).filter
        (fun p ↦ paleyStep p.1 + paleyStep p.2 = d)).card : ℝ) * f (v + d) +
      (((Finset.univ : Finset (ZMod 6)).filter (fun x ↦ paleyStep x = d)).card : ℝ) *
        f (v + d)) =
      ∑ d : ZMod 13, ((3 : ℝ) * f (v + d) + (if d = 0 then (3 : ℝ) * f (v + d) else 0)) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hc : (((Finset.univ : Finset (ZMod 6 × ZMod 6)).filter
          (fun p ↦ paleyStep p.1 + paleyStep p.2 = d)).card : ℝ) +
        (((Finset.univ : Finset (ZMod 6)).filter (fun x ↦ paleyStep x = d)).card : ℝ) =
        3 + if d = 0 then (3 : ℝ) else 0 := by
      have hnat := congrArg (Nat.cast (R := ℝ)) (paley13_srg_count d)
      push_cast at hnat
      split_ifs at hnat ⊢ <;> simpa using hnat
    rw [← add_mul, hc]
    split_ifs <;> ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift : ∑ d : ZMod 13, f (v + d) = ∑ u : ZMod 13, f u :=
    Fintype.sum_equiv (Equiv.addLeft v) _ _ fun _ ↦ rfl
  rw [hshift, Finset.sum_ite_eq' Finset.univ (0 : ZMod 13)]
  simp

private lemma paley13_spectralExpansion_le : paley13.spectralExpansion ≤ 2 / 5 := by
  refine paley13.spectralExpansion_le (by norm_num) fun f hf ↦ ?_
  have hsum0 : ∑ u : ZMod 13, f u = 0 := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at hf
    exact (div_eq_zero_iff.mp hf).resolve_right (by norm_num)
  let Af : ZMod 13 → ℝ := fun v ↦ ∑ x : ZMod 6, f (v + paleyStep x)
  have hwalk : ∀ v : ZMod 13, paley13.walk f v = Af v / 6 := fun v ↦ by
    rw [Cslib.RotationMap.walk_apply, Finset.expect_eq_sum_div_card, Finset.card_univ]
    rfl
  have hselfadj : ∑ v : ZMod 13, (Af v) ^ 2 =
      ∑ v : ZMod 13, (∑ x : ZMod 6, Af (v + paleyStep x)) * f v := by
    have hL : ∑ v : ZMod 13, (Af v) ^ 2 =
        ∑ p : ZMod 13 × ZMod 6, f (p.1 + paleyStep p.2) * Af p.1 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [sq]
      change (∑ y : ZMod 6, f (v + paleyStep y)) * Af v =
        ∑ y : ZMod 6, f (v + paleyStep y) * Af v
      rw [Finset.sum_mul]
    have hR : ∑ v : ZMod 13, (∑ x : ZMod 6, Af (v + paleyStep x)) * f v =
        ∑ p : ZMod 13 × ZMod 6, f p.1 * Af (p.1 + paleyStep p.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hL, hR]
    exact Fintype.sum_equiv paley13.rot_involutive.toPerm _ _ fun p ↦ by
      simp only [Function.Involutive.coe_toPerm]
      change f (p.1 + paleyStep p.2) * Af p.1 =
        f (p.1 + paleyStep p.2) * Af (p.1 + paleyStep p.2 + paleyStep (5 - p.2))
      rw [add_assoc, paleyStep_add_rev, add_zero]
  have hA2 : ∀ v : ZMod 13, ∑ x : ZMod 6, Af (v + paleyStep x) = 3 * f v - Af v := fun v ↦ by
    have h := paley13_adj_sq_add_adj f v
    rw [hsum0, mul_zero, zero_add] at h
    change (∑ x : ZMod 6, ∑ y : ZMod 6, f (v + paleyStep x + paleyStep y)) + Af v = 3 * f v at h
    linarith
  have hS_eq : ∑ v : ZMod 13, (Af v) ^ 2 =
      3 * (∑ v : ZMod 13, (f v) ^ 2) - ∑ v : ZMod 13, Af v * f v := by
    rw [hselfadj]
    have hcongr : ∑ v : ZMod 13, (∑ x : ZMod 6, Af (v + paleyStep x)) * f v =
        ∑ v : ZMod 13, (3 * (f v) ^ 2 - Af v * f v) :=
      Finset.sum_congr rfl fun v _ ↦ by rw [hA2 v]; ring
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcs : -∑ v : ZMod 13, Af v * f v ≤
      (1 / 4 : ℝ) * (∑ v : ZMod 13, (Af v) ^ 2) + ∑ v : ZMod 13, (f v) ^ 2 := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    nlinarith [sq_nonneg (Af v + 2 * f v)]
  have : ∑ v : ZMod 13, (Af v) ^ 2 ≤ (16 / 3 : ℝ) * ∑ v : ZMod 13, (f v) ^ 2 := by
    linarith
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, hwalk]
  have hsum_walk : ∑ v : ZMod 13, (Af v / 6) ^ 2 = (∑ v : ZMod 13, (Af v) ^ 2) / 36 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsum_walk]
  have hF_nonneg : 0 ≤ ∑ v : ZMod 13, (f v) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcard : (Fintype.card (ZMod 13) : ℝ) = 13 := by norm_num
  rw [hcard]
  nlinarith

private def paleyPiInt : ZMod 13 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => 1
  | 4 => 1
  | 5 => -1
  | 6 => -1
  | 7 => -1
  | 8 => -1
  | 9 => 1
  | 10 => 1
  | 11 => -1
  | 12 => 1

private def paleyPi (g : ZMod 13) : ℝ := (paleyPiInt g : ℝ)

private lemma paleyPi_abs_le_one (g : ZMod 13) : |paleyPi g| ≤ 1 := by
  have h : |paleyPiInt g| ≤ 1 := by revert g; decide
  simpa [paleyPi] using (Int.cast_le (R := ℝ)).mpr h

private lemma paleyPi_sum_zero : ∑ g : ZMod 13, paleyPi g = 0 := by
  have h : ∑ g : ZMod 13, paleyPiInt g = 0 := by decide
  have hcast := congrArg (Int.cast (R := ℝ)) h
  simpa [paleyPi] using hcast

private lemma paleyPi_paleyStep (x : ZMod 6) : paleyPi (paleyStep x) = 1 := by
  have h : paleyPiInt (paleyStep x) = 1 := by revert x; decide
  simpa [paleyPi] using congrArg (Int.cast (R := ℝ)) h

/-- **Sharpness counterexample for Lemma 18 when `σ = σ'`**: on the Paley graph `P₁₃` with
balanced `π : ZMod 13 → {-1, 0, 1}` (`|π| ≤ 1`, `ε = 0`) and trivial symmetric Cayley graph,
the two-step operator with `σ = σ'` has an eigenvector of eigenvalue `1`, while
`2 λ(G) + ε ≤ 4 / 5 < 1`. -/
theorem lemma_18_counterexample_eq :
    ∃ (V Λ ι : Type) (_ : AddGroup Λ) (_ : Fintype V) (_ : Nonempty V)
      (_ : Fintype Λ) (_ : Nonempty Λ) (_ : DecidableEq Λ)
      (_ : Fintype ι) (_ : Nonempty ι)
      (s : ℕ) (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ)
      (inv : ι → ι) (π : V → ℝ) (σ : Fin s),
      IsLocallyInvertible G ∧
      Function.Involutive inv ∧
      (∀ j, gen (inv j) = -gen j) ∧
      (∀ g, |π g| ≤ 1) ∧
      2 * G.spectralExpansion + biasOf π <
        ‖(projWithoutPair V Λ s σ σ).comp
          ((opG G σ).comp ((opH gen).comp ((opPi π).comp
            ((opG G σ).comp (projWithoutPair V Λ s σ σ)))))‖ := by
  let gen : Unit → Fin 1 → ZMod 6 := fun _ _ ↦ 0
  let inv : Unit → Unit := id
  refine ⟨ZMod 13, ZMod 6, Unit, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    1, paley13, gen, inv, paleyPi, (0 : Fin 1),
    paley13_locallyInvertible, fun _ ↦ rfl, fun _ ↦ by ext i; simp [gen],
    paleyPi_abs_le_one, ?_⟩
  have hbias : biasOf paleyPi = 0 := by
    rw [biasOf_eq, Finset.expect_eq_sum_div_card, paleyPi_sum_zero, zero_div, abs_zero]
  let T := (projWithoutPair (ZMod 13) (ZMod 6) 1 0 0).comp
    ((opG paley13 0).comp ((opH (V := ZMod 13) gen).comp ((opPi paleyPi).comp
      ((opG paley13 0).comp (projWithoutPair (ZMod 13) (ZMod 6) 1 0 0)))))
  let f : WideSpace (ZMod 13) (ZMod 6) 1 :=
    WithLp.toLp 2 fun p ↦ if p.1 = 0 then (1 : ℝ) else 0
  have hPf : projWithoutPair (ZMod 13) (ZMod 6) 1 0 0 f = f := by
    rw [projWithoutPair_eq_avgCoord_comp, avgCoord_comp_self]
    ext ⟨g, x⟩
    simp only [avgCoord_apply, f]
    exact Finset.expect_const Finset.univ_nonempty _
  have hH_id : ∀ h : WideSpace (ZMod 13) (ZMod 6) 1, opH (V := ZMod 13) gen h = h := fun h ↦ by
    ext ⟨g, x⟩
    rw [opH_apply]
    have h0 : ∀ j : Unit, h (g, x + gen j) = h (g, x) := fun j ↦ by
      have hx0 : x + gen j = x := by ext i; simp [gen]
      rw [hx0]
    simp only [h0, Finset.expect_const Finset.univ_nonempty]
  have hmid : opG paley13 0 (opPi paleyPi (opG paley13 0 f)) = f := by
    ext ⟨g, x⟩
    rw [opG_apply, opPi_apply, opG_apply]
    have hrot : paley13.rot (paley13.rot (g, x 0)) = (g, x 0) := paley13.rot_rot (g, x 0)
    have hfst : (paley13.rot ((paley13.rot (g, x 0)).1,
        Function.update x 0 (paley13.rot (g, x 0)).2 0)).1 = g := by
      simp only [Function.update_self, Prod.mk.eta, hrot]
    have hfval : f ((paley13.rot ((paley13.rot (g, x 0)).1,
        Function.update x 0 (paley13.rot (g, x 0)).2 0)).1,
        Function.update (Function.update x 0 (paley13.rot (g, x 0)).2) 0
          (paley13.rot ((paley13.rot (g, x 0)).1,
            Function.update x 0 (paley13.rot (g, x 0)).2 0)).2) =
        f (g, x) := by
      simp only [f, hfst]
    rw [hfval]
    by_cases hg : g = 0
    · subst hg
      have hstep : paleyPi (paley13.rot (0, x 0)).1 = 1 := by
        change paleyPi (0 + paleyStep (x 0)) = 1
        rw [zero_add]
        exact paleyPi_paleyStep (x 0)
      rw [hstep, one_mul]
    · have hf0 : f (g, x) = 0 := by simp [f, hg]
      rw [hf0, mul_zero]
  have hTf : T f = f := by
    simp only [T, ContinuousLinearMap.comp_apply, hPf, hH_id, hmid]
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 : f (0, fun _ ↦ 0) = (0 : WideSpace (ZMod 13) (ZMod 6) 1) (0, fun _ ↦ 0) :=
      congrArg (fun u : WideSpace (ZMod 13) (ZMod 6) 1 ↦ u (0, fun _ ↦ 0)) h0
    simp [f] at h1
  have hnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  have hT_ge : 1 ≤ ‖T‖ := by
    have hle := ContinuousLinearMap.le_opNorm T f
    rw [hTf] at hle
    nlinarith
  have hexp := paley13_spectralExpansion_le
  change 2 * paley13.spectralExpansion + biasOf paleyPi < ‖T‖
  linarith

end Lemma18Counterexample

section Theorem19

private lemma term1_bound {ω : ℝ} (hω0 : 0 ≤ 2 * ω) (hω1 : 2 * ω < 1)
    {a b : ℕ} {x y : ℝ}
    (hx : if a = 0 then x ≤ 1 else x ≤ 10 * (2 * ω) ^ (a - 1))
    (hy : if b ≤ 1 then y ≤ 1 else y ≤ 10 * (2 * ω) ^ (b - 2)) (hy0 : 0 ≤ y) :
    x * ((1 / 20 : ℝ) * (2 * ω) ^ 5) * y ≤
      (if 1 ≤ a ∧ 2 ≤ b then (5 : ℝ) else 1 / 2) * (2 * ω) ^ (a + b + 1) := by
  have hpow : ∀ {m n : ℕ}, m ≤ n → (2 * ω) ^ n ≤ (2 * ω) ^ m := fun h ↦
    pow_le_pow_of_le_one hω0 hω1.le h
  by_cases ha : a = 0 <;> by_cases hb : b ≤ 1
  · simp only [ha, hb, ↓reduceIte] at hx hy
    have hcond : ¬(1 ≤ a ∧ 2 ≤ b) := by omega
    simp only [hcond, ↓reduceIte]
    have hmul : x * ((1 / 20 : ℝ) * (2 * ω) ^ 5) * y ≤ 1 * ((1 / 20 : ℝ) * (2 * ω) ^ 5) * 1 :=
      mul_le_mul (mul_le_mul hx le_rfl (by positivity) zero_le_one) hy hy0 (by positivity)
    have hp : (2 * ω) ^ 5 ≤ (2 * ω) ^ (a + b + 1) := hpow (by omega)
    nlinarith [pow_nonneg hω0 5, pow_nonneg hω0 (a + b + 1)]
  · simp only [ha, hb, ↓reduceIte] at hx hy
    have hcond : ¬(1 ≤ a ∧ 2 ≤ b) := by omega
    simp only [hcond, ↓reduceIte]
    have hmul : x * ((1 / 20 : ℝ) * (2 * ω) ^ 5) * y ≤
        1 * ((1 / 20 : ℝ) * (2 * ω) ^ 5) * (10 * (2 * ω) ^ (b - 2)) :=
      mul_le_mul (mul_le_mul hx le_rfl (by positivity) zero_le_one) hy hy0 (by positivity)
    have heq : 1 * ((1 / 20 : ℝ) * (2 * ω) ^ 5) * (10 * (2 * ω) ^ (b - 2)) =
        (1 / 2 : ℝ) * (2 * ω) ^ (5 + (b - 2)) := by
      rw [pow_add]; ring
    have hp : (2 * ω) ^ (5 + (b - 2)) ≤ (2 * ω) ^ (a + b + 1) := hpow (by omega)
    linarith [mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · simp only [ha, hb, ↓reduceIte] at hx hy
    have hcond : ¬(1 ≤ a ∧ 2 ≤ b) := by omega
    simp only [hcond, ↓reduceIte]
    have hmul : x * ((1 / 20 : ℝ) * (2 * ω) ^ 5) * y ≤
        (10 * (2 * ω) ^ (a - 1)) * ((1 / 20 : ℝ) * (2 * ω) ^ 5) * 1 :=
      mul_le_mul (mul_le_mul hx le_rfl (by positivity) (by positivity)) hy hy0 (by positivity)
    have heq : (10 * (2 * ω) ^ (a - 1)) * ((1 / 20 : ℝ) * (2 * ω) ^ 5) * 1 =
        (1 / 2 : ℝ) * (2 * ω) ^ (a - 1 + 5) := by
      rw [pow_add]; ring
    have hp : (2 * ω) ^ (a - 1 + 5) ≤ (2 * ω) ^ (a + b + 1) := hpow (by omega)
    linarith [mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · simp only [ha, hb, ↓reduceIte] at hx hy
    have hcond : 1 ≤ a ∧ 2 ≤ b := by omega
    simp only [hcond, and_self, ↓reduceIte]
    have hmul : x * ((1 / 20 : ℝ) * (2 * ω) ^ 5) * y ≤
        (10 * (2 * ω) ^ (a - 1)) * ((1 / 20 : ℝ) * (2 * ω) ^ 5) * (10 * (2 * ω) ^ (b - 2)) :=
      mul_le_mul (mul_le_mul hx le_rfl (by positivity) (by positivity)) hy hy0 (by positivity)
    have heq : (10 * (2 * ω) ^ (a - 1)) * ((1 / 20 : ℝ) * (2 * ω) ^ 5) *
        (10 * (2 * ω) ^ (b - 2)) = 5 * (2 * ω) ^ (a - 1 + 5 + (b - 2)) := by
      rw [pow_add, pow_add]; ring
    have hp : (2 * ω) ^ (a - 1 + 5 + (b - 2)) ≤ (2 * ω) ^ (a + b + 1) := hpow (by omega)
    linarith [mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 5)]

private lemma pow_omega_mul_two_omega {ω : ℝ} (k m : ℕ) :
    ω ^ (k + 1) * (2 * ω) ^ m = (1 / (2 : ℝ) ^ (k + 1)) * (2 * ω) ^ (k + m + 1) := by
  have h1 : (2 * ω) ^ (k + m + 1) = (2 : ℝ) ^ (k + 1) * (ω ^ (k + 1) * (2 * ω) ^ m) := by
    have hexp : k + m + 1 = (k + 1) + m := by omega
    rw [hexp, pow_add, mul_pow]; ring
  rw [h1]
  have hne : (2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp [hne]

/-- Generalized **Theorem 19** (`paper.md:746`) for any spectral expansion upper bound
`ω ≥ λ(H)`. -/
theorem theorem_19_norm_bound_of_le {V Λ ι : Type*} {s : ℕ}
    [AddGroup Λ] [Fintype V] [Fintype Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (hG : IsLocallyInvertible G)
    (gen : ι → Fin s → Λ) (inv : ι → ι) (hinv : Function.Involutive inv)
    (hneg : ∀ j, gen (inv j) = -gen j)
    (π : V → ℝ) (hπ : ∀ g, |π g| ≤ 1)
    {ω : ℝ} (hω : (cayleyRotationMap gen inv hinv hneg).spectralExpansion ≤ ω)
    (hcond : 2 * G.spectralExpansion + biasOf π ≤ (32 / 20 : ℝ) * ω ^ 5)
    {w : List (Fin s)} (hw : IsDoubleConflictFreeOnIntervals w) (hwlen : 2 ≤ w.length) :
    ‖wordOp G gen π w‖ ≤ 10 * (2 * ω) ^ (w.length - 2) := by
  classical
  have hω_nonneg : 0 ≤ ω :=
    (cayleyRotationMap gen inv hinv hneg).spectralExpansion_nonneg.trans hω
  by_cases hbig : 1 ≤ 2 * ω
  · have hpow : 1 ≤ (2 * ω) ^ (w.length - 2) := one_le_pow₀ hbig
    have h1 := norm_wordOp_le_one G gen hπ w
    linarith
  push Not at hbig
  have h2ω_nonneg : 0 ≤ 2 * ω := by linarith
  have hcond' : 2 * G.spectralExpansion + biasOf π ≤ (1 / 20 : ℝ) * (2 * ω) ^ 5 := by
    calc 2 * G.spectralExpansion + biasOf π ≤ (32 / 20 : ℝ) * ω ^ 5 := hcond
      _ = (1 / 20 : ℝ) * (2 * ω) ^ 5 := by ring
  suffices hmain : ∀ n : ℕ, ∀ w : List (Fin s),
      w.length = n → IsDoubleConflictFreeOnIntervals w → 2 ≤ w.length →
      ‖wordOp G gen π w‖ ≤ 10 * (2 * ω) ^ (w.length - 2) by
    exact hmain w.length w rfl hw hwlen
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hn hw hwlen
    by_cases hlen2 : w.length = 2
    · rw [hlen2, Nat.sub_self, pow_zero, mul_one]
      exact (norm_wordOp_le_one G gen hπ w).trans (by norm_num)
    have hlen3 : 3 ≤ w.length := by omega
    match w with
    | [] => simp at hlen3
    | a :: w' =>
      have hw'_len : 2 ≤ w'.length := by simp at hlen3; omega
      have hw'_inf : w' <:+: a :: w' := ⟨[a], [], by simp⟩
      have hw'_dcf : IsDoubleConflictFree w' := (hw.of_infix hw'_inf).isDoubleConflictFree
      obtain ⟨u, v, σ, σ', hw'_eq, hσσ', hσu, hσv, hσ'u, hσ'v⟩ := hw'_dcf.exists_split hw'_len
      have hlen_eq : (a :: w').length - 2 = u.length + v.length + 1 := by
        rw [List.length_cons, hw'_eq]; simp; omega
      let P := projWithoutPair V Λ s σ σ'
      let Q := projWithPair V Λ s σ σ'
      let A₀ := (wordOp G gen π (a :: u)).comp (opPi π)
      let M := (opG G σ).comp ((opH (V := V) gen).comp ((opPi π).comp (opG G σ')))
      let B₀ := (opH (V := V) gen).comp (wordOp G gen π v)
      have hW_eq : wordOp G gen π (a :: w') = A₀.comp (M.comp B₀) := by
        have hlist : a :: w' = (a :: u) ++ [σ, σ'] ++ v := by
          rw [hw'_eq]; simp [List.append_assoc]
        rw [hlist, wordOp_append, wordOp_append]
        simp only [A₀, M, B₀, wordOp_cons, wordOp_nil, ContinuousLinearMap.comp_id,
          letterOp_eq, ContinuousLinearMap.comp_assoc]
      have hM_split : M = P.comp (M.comp P) + Q.comp (M.comp P) + M.comp Q := by
        have hPQ : P + Q = ContinuousLinearMap.id ℝ (WideSpace V Λ s) :=
          projWithoutPair_add_projWithPair σ σ'
        calc M = M.comp (P + Q) := by rw [hPQ, ContinuousLinearMap.comp_id]
          _ = M.comp P + M.comp Q := by rw [ContinuousLinearMap.comp_add]
          _ = (P + Q).comp (M.comp P) + M.comp Q := by rw [hPQ, ContinuousLinearMap.id_comp]
          _ = P.comp (M.comp P) + Q.comp (M.comp P) + M.comp Q := by
              rw [ContinuousLinearMap.add_comp]
      have hW_split : wordOp G gen π (a :: w') =
          A₀.comp ((P.comp (M.comp P)).comp B₀) +
          A₀.comp ((Q.comp (M.comp P)).comp B₀) +
          A₀.comp ((M.comp Q).comp B₀) := by
        rw [hW_eq]
        conv_lhs => rw [hM_split]
        simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      -- Bound Term 1
      have hT1 : ‖A₀.comp ((P.comp (M.comp P)).comp B₀)‖ ≤
          (if 1 ≤ u.length ∧ 2 ≤ v.length then (5 : ℝ) else 1 / 2) *
            (2 * ω) ^ (u.length + v.length + 1) := by
        have hT1_norm : ‖A₀.comp ((P.comp (M.comp P)).comp B₀)‖ ≤
            ‖wordOp G gen π (a :: u)‖ * ((1 / 20 : ℝ) * (2 * ω) ^ 5) *
              ‖wordOp G gen π v‖ := by
          have hPMP : ‖P.comp (M.comp P)‖ ≤ (1 / 20 : ℝ) * (2 * ω) ^ 5 :=
            (lemma_18_two_step_norm_le G hG gen π hπ hσσ').trans hcond'
          have hA₀ : ‖A₀‖ ≤ ‖wordOp G gen π (a :: u)‖ := by
            calc ‖A₀‖ ≤ ‖wordOp G gen π (a :: u)‖ * ‖opPi (Λ := Λ) (s := s) π‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ ‖wordOp G gen π (a :: u)‖ * 1 :=
                  mul_le_mul_of_nonneg_left (norm_opPi_le_one hπ) (norm_nonneg _)
              _ = ‖wordOp G gen π (a :: u)‖ := mul_one _
          have hB₀ : ‖B₀‖ ≤ ‖wordOp G gen π v‖ := by
            calc ‖B₀‖ ≤ ‖opH (V := V) gen‖ * ‖wordOp G gen π v‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ 1 * ‖wordOp G gen π v‖ :=
                  mul_le_mul_of_nonneg_right (norm_opH_le_one gen) (norm_nonneg _)
              _ = ‖wordOp G gen π v‖ := one_mul _
          have h1 := ContinuousLinearMap.opNorm_comp_le A₀ ((P.comp (M.comp P)).comp B₀)
          have h2 := ContinuousLinearMap.opNorm_comp_le (P.comp (M.comp P)) B₀
          have h3 := mul_le_mul hPMP hB₀ (norm_nonneg _) (by positivity)
          have h4 := mul_le_mul hA₀ (h2.trans h3) (norm_nonneg _) (norm_nonneg _)
          calc ‖A₀.comp ((P.comp (M.comp P)).comp B₀)‖
              ≤ ‖wordOp G gen π (a :: u)‖ * ((1 / 20 : ℝ) * (2 * ω) ^ 5 * ‖wordOp G gen π v‖) :=
                h1.trans h4
            _ = ‖wordOp G gen π (a :: u)‖ * ((1 / 20 : ℝ) * (2 * ω) ^ 5) * ‖wordOp G gen π v‖ :=
                by ring
        have hau_bound : if u.length = 0 then ‖wordOp G gen π (a :: u)‖ ≤ 1
            else ‖wordOp G gen π (a :: u)‖ ≤ 10 * (2 * ω) ^ (u.length - 1) := by
          split_ifs with hu0
          · exact norm_wordOp_le_one G gen hπ (a :: u)
          · have hinf : a :: u <:+: a :: w' :=
              ⟨[], [σ, σ'] ++ v, by rw [hw'_eq]; simp [List.append_assoc]⟩
            have hlt : (a :: u).length < n := by rw [← hn, List.length_cons, hw'_eq]; simp
            have hge2 : 2 ≤ (a :: u).length := by simp; omega
            have hrec := ih (a :: u).length hlt (a :: u) rfl (hw.of_infix hinf) hge2
            simpa [List.length_cons] using hrec
        have hv_bound : if v.length ≤ 1 then ‖wordOp G gen π v‖ ≤ 1
            else ‖wordOp G gen π v‖ ≤ 10 * (2 * ω) ^ (v.length - 2) := by
          split_ifs with hv1
          · exact norm_wordOp_le_one G gen hπ v
          · have hinf : v <:+: a :: w' :=
              ⟨a :: u ++ [σ, σ'], [], by rw [hw'_eq]; simp [List.append_assoc]⟩
            have hlt : v.length < n := by rw [← hn, List.length_cons, hw'_eq]; simp; omega
            have hge2 : 2 ≤ v.length := by omega
            exact ih v.length hlt v rfl (hw.of_infix hinf) hge2
        exact hT1_norm.trans (term1_bound h2ω_nonneg hbig hau_bound hv_bound (norm_nonneg _))
      -- Bound Term 2
      have hT2_base : ‖A₀.comp ((Q.comp (M.comp P)).comp B₀)‖ ≤
          ω ^ (u.length + 1) * ‖wordOp G gen π (σ :: σ' :: v)‖ := by
        have hT2_eq : A₀.comp ((Q.comp (M.comp P)).comp B₀) =
            ((opPi π).comp ((opG G a).comp (((opH (V := V) gen).comp Q).comp
              ((wordOp G gen π u).comp Q)))).comp
              ((wordOp G gen π (σ :: σ' :: v)).comp P) := by
          have hPB : P.comp B₀ = B₀.comp P := by
            calc P.comp ((opH (V := V) gen).comp (wordOp G gen π v))
                = (P.comp (opH (V := V) gen)).comp (wordOp G gen π v) := by
                  rw [ContinuousLinearMap.comp_assoc]
              _ = ((opH (V := V) gen).comp P).comp (wordOp G gen π v) := by
                  rw [opH_comm_projWithoutPair gen σ σ']
              _ = (opH (V := V) gen).comp (P.comp (wordOp G gen π v)) := by
                  rw [ContinuousLinearMap.comp_assoc]
              _ = (opH (V := V) gen).comp ((wordOp G gen π v).comp P) := by
                  rw [← wordOp_comm_projWithoutPair G gen π hσv hσ'v]
              _ = B₀.comp P := by rw [← ContinuousLinearMap.comp_assoc]
          have hpiMB : (opPi π).comp (M.comp B₀) = wordOp G gen π (σ :: σ' :: v) := by
            simp only [wordOp_cons, letterOp_eq, M, B₀, ContinuousLinearMap.comp_assoc]
          have hleft : A₀.comp Q =
              ((opPi π).comp ((opG G a).comp (((opH (V := V) gen).comp Q).comp
                ((wordOp G gen π u).comp Q)))).comp (opPi π) := by
            simp only [A₀, wordOp_cons, letterOp_eq]
            have h1 : (opPi π).comp Q = Q.comp (opPi π) := opPi_comm_projWithPair π σ σ'
            have h2 : (wordOp G gen π u).comp Q = Q.comp ((wordOp G gen π u).comp Q) := by
              rw [← ContinuousLinearMap.comp_assoc, ← wordOp_comm_projWithPair G gen π hσu hσ'u,
                ContinuousLinearMap.comp_assoc, projWithPair_comp_self]
            calc (((opPi π).comp ((opG G a).comp (opH (V := V) gen))).comp
                    (wordOp G gen π u)).comp ((opPi π).comp Q)
                = ((opPi π).comp ((opG G a).comp (opH (V := V) gen))).comp
                    (((wordOp G gen π u).comp Q).comp (opPi π)) := by
                  rw [h1]; simp only [ContinuousLinearMap.comp_assoc]
              _ = ((opPi π).comp ((opG G a).comp ((opH (V := V) gen).comp Q))).comp
                    (((wordOp G gen π u).comp Q).comp (opPi π)) := by
                  conv_lhs => rw [h2]
                  simp only [ContinuousLinearMap.comp_assoc]
              _ = ((opPi π).comp ((opG G a).comp (((opH (V := V) gen).comp Q).comp
                    ((wordOp G gen π u).comp Q)))).comp (opPi π) := by
                  simp only [ContinuousLinearMap.comp_assoc]
          calc A₀.comp ((Q.comp (M.comp P)).comp B₀)
              = (A₀.comp Q).comp (M.comp (P.comp B₀)) := by
                simp only [ContinuousLinearMap.comp_assoc]
            _ = (A₀.comp Q).comp ((M.comp B₀).comp P) := by
                rw [hPB]; simp only [ContinuousLinearMap.comp_assoc]
            _ = ((opPi π).comp ((opG G a).comp (((opH (V := V) gen).comp Q).comp
                  ((wordOp G gen π u).comp Q)))).comp
                  (((opPi π).comp (M.comp B₀)).comp P) := by
                rw [hleft]; simp only [ContinuousLinearMap.comp_assoc]
            _ = ((opPi π).comp ((opG G a).comp (((opH (V := V) gen).comp Q).comp
                  ((wordOp G gen π u).comp Q)))).comp
                  ((wordOp G gen π (σ :: σ' :: v)).comp P) := by
                rw [hpiMB]
        rw [hT2_eq]
        have hHQ : ‖(opH (V := V) gen).comp Q‖ ≤ ω :=
          (norm_opH_comp_projWithPair_le gen inv hinv hneg σ σ').trans hω
        have hUQ : ‖(wordOp G gen π u).comp Q‖ ≤ ω ^ u.length :=
          (norm_wordOp_comp_projWithPair_le G gen inv hinv hneg hπ hσu hσ'u).trans
            (pow_le_pow_left₀ (cayleyRotationMap gen inv hinv hneg).spectralExpansion_nonneg hω _)
        have hL_le : ‖(opPi π).comp ((opG G a).comp (((opH (V := V) gen).comp Q).comp
            ((wordOp G gen π u).comp Q)))‖ ≤ ω ^ (u.length + 1) := by
          have h1 := ContinuousLinearMap.opNorm_comp_le (opPi (Λ := Λ) (s := s) π)
            ((opG G a).comp (((opH (V := V) gen).comp Q).comp ((wordOp G gen π u).comp Q)))
          have h2 := ContinuousLinearMap.opNorm_comp_le (opG G a)
            (((opH (V := V) gen).comp Q).comp ((wordOp G gen π u).comp Q))
          have h3 := ContinuousLinearMap.opNorm_comp_le ((opH (V := V) gen).comp Q)
            ((wordOp G gen π u).comp Q)
          have h4 := mul_le_mul hHQ hUQ (norm_nonneg _) hω_nonneg
          have h5 := mul_le_mul (norm_opG_le_one G a) (h3.trans h4) (norm_nonneg _) zero_le_one
          have h6 := mul_le_mul (norm_opPi_le_one (Λ := Λ) (s := s) hπ) (h2.trans h5)
            (norm_nonneg _) zero_le_one
          calc _ ≤ 1 * (1 * (ω * ω ^ u.length)) := h1.trans h6
            _ = ω ^ (u.length + 1) := by rw [pow_succ']; ring
        have hR_le : ‖(wordOp G gen π (σ :: σ' :: v)).comp P‖ ≤
            ‖wordOp G gen π (σ :: σ' :: v)‖ := by
          calc ‖(wordOp G gen π (σ :: σ' :: v)).comp P‖
              ≤ ‖wordOp G gen π (σ :: σ' :: v)‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖wordOp G gen π (σ :: σ' :: v)‖ * 1 :=
                mul_le_mul_of_nonneg_left (norm_projWithoutPair_le_one σ σ') (norm_nonneg _)
            _ = ‖wordOp G gen π (σ :: σ' :: v)‖ := mul_one _
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hL_le hR_le (norm_nonneg _) (pow_nonneg hω_nonneg _))
      have hT2 : ‖A₀.comp ((Q.comp (M.comp P)).comp B₀)‖ ≤
          (if v.length = 0 then (1 / 2 : ℝ)
            else if u.length = 0 then 5 else 5 / 2) * (2 * ω) ^ (u.length + v.length + 1) := by
        by_cases hv0 : v.length = 0
        · simp only [hv0, ↓reduceIte, add_zero]
          have h1 := hT2_base.trans (mul_le_mul_of_nonneg_left
            (norm_wordOp_le_one G gen hπ (σ :: σ' :: v)) (pow_nonneg hω_nonneg _))
          rw [mul_one] at h1
          have hEq : ω ^ (u.length + 1) =
            (1 / (2 : ℝ) ^ (u.length + 1)) * (2 * ω) ^ (u.length + 1) := by
            simpa using pow_omega_mul_two_omega (ω := ω) u.length 0
          rw [hEq] at h1
          have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (u.length + 1) := by
            have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (u.length + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            simpa using this
          have hcoeff : 1 / (2 : ℝ) ^ (u.length + 1) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) h2pow
          exact h1.trans (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg h2ω_nonneg _))
        · simp only [hv0, ↓reduceIte]
          have hinf : σ :: σ' :: v <:+: a :: w' :=
            ⟨a :: u, [], by rw [hw'_eq]; simp [List.append_assoc]⟩
          have hlt : (σ :: σ' :: v).length < n := by
            rw [← hn, List.length_cons, hw'_eq]; simp
          have hge2 : 2 ≤ (σ :: σ' :: v).length := by simp
          have hrec := ih (σ :: σ' :: v).length hlt (σ :: σ' :: v) rfl (hw.of_infix hinf) hge2
          have hlen_sv : (σ :: σ' :: v).length - 2 = v.length := by simp
          rw [hlen_sv] at hrec
          have h1 : ‖A₀.comp ((Q.comp (M.comp P)).comp B₀)‖ ≤
              (10 / (2 : ℝ) ^ (u.length + 1)) * (2 * ω) ^ (u.length + v.length + 1) := by
            calc _ ≤ ω ^ (u.length + 1) * (10 * (2 * ω) ^ v.length) :=
                  hT2_base.trans (mul_le_mul_of_nonneg_left hrec (pow_nonneg hω_nonneg _))
              _ = 10 * (ω ^ (u.length + 1) * (2 * ω) ^ v.length) := by ring
              _ = (10 / (2 : ℝ) ^ (u.length + 1)) * (2 * ω) ^ (u.length + v.length + 1) := by
                  rw [pow_omega_mul_two_omega]; ring
          refine h1.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h2ω_nonneg _))
          split_ifs with hu0
          · rw [hu0]; norm_num
          · have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (u.length + 1) := by
              have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (u.length + 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              linarith
            have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) h2pow
            have hdiv : (10 : ℝ) / (2 : ℝ) ^ (u.length + 1) =
                10 * (1 / (2 : ℝ) ^ (u.length + 1)) := by ring
            linarith [mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 10)]
      -- Bound Term 3
      have hT3_base : ‖A₀.comp ((M.comp Q).comp B₀)‖ ≤
          ‖wordOp G gen π (a :: u ++ [σ])‖ * ω ^ (v.length + 1) := by
        have hT3_eq : A₀.comp ((M.comp Q).comp B₀) =
            (wordOp G gen π (a :: u ++ [σ])).comp
              ((opPi π).comp ((opG G σ').comp
                (((opH (V := V) gen).comp Q).comp ((wordOp G gen π v).comp Q)))) := by
          have hleft : wordOp G gen π (a :: u ++ [σ]) =
              A₀.comp ((opG G σ).comp (opH (V := V) gen)) := by
            rw [wordOp_append]
            simp only [A₀, wordOp_cons, wordOp_nil, ContinuousLinearMap.comp_id,
              letterOp_eq, ContinuousLinearMap.comp_assoc]
          have hQB : Q.comp B₀ = ((opH (V := V) gen).comp Q).comp ((wordOp G gen π v).comp Q) := by
            calc Q.comp ((opH (V := V) gen).comp (wordOp G gen π v))
                = (Q.comp (opH (V := V) gen)).comp (wordOp G gen π v) := by
                  rw [ContinuousLinearMap.comp_assoc]
              _ = ((opH (V := V) gen).comp Q).comp (wordOp G gen π v) := by
                  rw [opH_comm_projWithPair gen σ σ']
              _ = ((opH (V := V) gen).comp (Q.comp Q)).comp (wordOp G gen π v) := by
                  rw [projWithPair_comp_self]
              _ = ((opH (V := V) gen).comp Q).comp (Q.comp (wordOp G gen π v)) := by
                  simp only [ContinuousLinearMap.comp_assoc]
              _ = ((opH (V := V) gen).comp Q).comp ((wordOp G gen π v).comp Q) := by
                  rw [← wordOp_comm_projWithPair G gen π hσv hσ'v]
          calc A₀.comp ((M.comp Q).comp B₀)
              = (A₀.comp ((opG G σ).comp (opH (V := V) gen))).comp
                  ((opPi π).comp ((opG G σ').comp (Q.comp B₀))) := by
                simp only [M, ContinuousLinearMap.comp_assoc]
            _ = (wordOp G gen π (a :: u ++ [σ])).comp
                  ((opPi π).comp ((opG G σ').comp
                    (((opH (V := V) gen).comp Q).comp ((wordOp G gen π v).comp Q)))) := by
                rw [← hleft, hQB]
        rw [hT3_eq]
        have hHQ : ‖(opH (V := V) gen).comp Q‖ ≤ ω :=
          (norm_opH_comp_projWithPair_le gen inv hinv hneg σ σ').trans hω
        have hVQ : ‖(wordOp G gen π v).comp Q‖ ≤ ω ^ v.length :=
          (norm_wordOp_comp_projWithPair_le G gen inv hinv hneg hπ hσv hσ'v).trans
            (pow_le_pow_left₀ (cayleyRotationMap gen inv hinv hneg).spectralExpansion_nonneg hω _)
        have hR_le : ‖(opPi π).comp ((opG G σ').comp
            (((opH (V := V) gen).comp Q).comp ((wordOp G gen π v).comp Q)))‖ ≤
            ω ^ (v.length + 1) := by
          have h1 := ContinuousLinearMap.opNorm_comp_le (opPi (Λ := Λ) (s := s) π)
            ((opG G σ').comp (((opH (V := V) gen).comp Q).comp ((wordOp G gen π v).comp Q)))
          have h2 := ContinuousLinearMap.opNorm_comp_le (opG G σ')
            (((opH (V := V) gen).comp Q).comp ((wordOp G gen π v).comp Q))
          have h3 := ContinuousLinearMap.opNorm_comp_le ((opH (V := V) gen).comp Q)
            ((wordOp G gen π v).comp Q)
          have h4 := mul_le_mul hHQ hVQ (norm_nonneg _) hω_nonneg
          have h5 := mul_le_mul (norm_opG_le_one G σ') (h3.trans h4) (norm_nonneg _) zero_le_one
          have h6 := mul_le_mul (norm_opPi_le_one (Λ := Λ) (s := s) hπ) (h2.trans h5)
            (norm_nonneg _) zero_le_one
          calc _ ≤ 1 * (1 * (ω * ω ^ v.length)) := h1.trans h6
            _ = ω ^ (v.length + 1) := by rw [pow_succ']; ring
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left hR_le (norm_nonneg _))
      have hT3 : ‖A₀.comp ((M.comp Q).comp B₀)‖ ≤
          (if u.length = 0 then (1 / 2 : ℝ)
            else if v.length = 0 then 5
            else if v.length = 1 then 5 / 2
            else 5 / 4) * (2 * ω) ^ (u.length + v.length + 1) := by
        by_cases hu0 : u.length = 0
        · simp only [hu0, ↓reduceIte, zero_add]
          have h1 := hT3_base.trans (mul_le_mul_of_nonneg_right
            (norm_wordOp_le_one G gen hπ (a :: u ++ [σ])) (pow_nonneg hω_nonneg _))
          rw [one_mul] at h1
          have hEq : ω ^ (v.length + 1) =
            (1 / (2 : ℝ) ^ (v.length + 1)) * (2 * ω) ^ (v.length + 1) := by
            simpa using pow_omega_mul_two_omega (ω := ω) v.length 0
          rw [hEq] at h1
          have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (v.length + 1) := by
            have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (v.length + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            simpa using this
          have hcoeff : 1 / (2 : ℝ) ^ (v.length + 1) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) h2pow
          exact h1.trans (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg h2ω_nonneg _))
        · simp only [hu0, ↓reduceIte]
          have hinf : a :: u ++ [σ] <:+: a :: w' :=
            ⟨[], σ' :: v, by rw [hw'_eq]; simp [List.append_assoc]⟩
          have hlt : (a :: u ++ [σ]).length < n := by
            rw [← hn, List.length_cons, hw'_eq]; simp
          have hge2 : 2 ≤ (a :: u ++ [σ]).length := by simp
          have hrec := ih (a :: u ++ [σ]).length hlt (a :: u ++ [σ]) rfl (hw.of_infix hinf) hge2
          have hlen_au : (a :: u ++ [σ]).length - 2 = u.length := by simp
          rw [hlen_au] at hrec
          have h1 : ‖A₀.comp ((M.comp Q).comp B₀)‖ ≤
              (10 / (2 : ℝ) ^ (v.length + 1)) * (2 * ω) ^ (u.length + v.length + 1) := by
            calc _ ≤ (10 * (2 * ω) ^ u.length) * ω ^ (v.length + 1) :=
                  hT3_base.trans (mul_le_mul_of_nonneg_right hrec (pow_nonneg hω_nonneg _))
              _ = 10 * (ω ^ (v.length + 1) * (2 * ω) ^ u.length) := by ring
              _ = (10 / (2 : ℝ) ^ (v.length + 1)) * (2 * ω) ^ (v.length + u.length + 1) := by
                  rw [pow_omega_mul_two_omega]; ring
              _ = (10 / (2 : ℝ) ^ (v.length + 1)) * (2 * ω) ^ (u.length + v.length + 1) := by
                  rw [add_comm v.length u.length]
          refine h1.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h2ω_nonneg _))
          split_ifs with hv0 hv1
          · rw [hv0]; norm_num
          · rw [hv1]; norm_num
          · have h2pow : (8 : ℝ) ≤ (2 : ℝ) ^ (v.length + 1) := by
              have : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (v.length + 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              linarith
            have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) h2pow
            have hdiv : (10 : ℝ) / (2 : ℝ) ^ (v.length + 1) =
                10 * (1 / (2 : ℝ) ^ (v.length + 1)) := by ring
            linarith [mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 10)]
      -- Combine the three bounds.
      rw [hW_split, hlen_eq]
      have htri : ‖A₀.comp ((P.comp (M.comp P)).comp B₀) +
          A₀.comp ((Q.comp (M.comp P)).comp B₀) + A₀.comp ((M.comp Q).comp B₀)‖ ≤
          ‖A₀.comp ((P.comp (M.comp P)).comp B₀)‖ +
          ‖A₀.comp ((Q.comp (M.comp P)).comp B₀)‖ + ‖A₀.comp ((M.comp Q).comp B₀)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hcoeff :
          (if 1 ≤ u.length ∧ 2 ≤ v.length then (5 : ℝ) else 1 / 2) +
          (if v.length = 0 then (1 / 2 : ℝ) else if u.length = 0 then 5 else 5 / 2) +
          (if u.length = 0 then (1 / 2 : ℝ)
            else if v.length = 0 then 5 else if v.length = 1 then 5 / 2 else 5 / 4) ≤ 10 := by
        split_ifs <;> norm_num <;> omega
      have hsum_le := add_le_add (add_le_add hT1 hT2) hT3
      have hfac :
          (if 1 ≤ u.length ∧ 2 ≤ v.length then (5 : ℝ) else 1 / 2) *
            (2 * ω) ^ (u.length + v.length + 1) +
          (if v.length = 0 then (1 / 2 : ℝ) else if u.length = 0 then 5 else 5 / 2) *
            (2 * ω) ^ (u.length + v.length + 1) +
          (if u.length = 0 then (1 / 2 : ℝ)
            else if v.length = 0 then 5 else if v.length = 1 then 5 / 2 else 5 / 4) *
            (2 * ω) ^ (u.length + v.length + 1) ≤
          10 * (2 * ω) ^ (u.length + v.length + 1) := by
        rw [← add_mul, ← add_mul]
        exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg h2ω_nonneg _)
      exact (htri.trans hsum_le).trans hfac

/-- **Theorem 19** (`paper.md:746`): if `G` is locally invertible, `H` is a symmetric Cayley
multigraph on `Λ^s`, `|π| ≤ 1`, `2 λ(G) + ε ≤ (32 / 20) λ(H)^5`, and `w` is double conflict-free
on intervals with `2 ≤ w.length`, then `‖Ŵ‖ ≤ 10 (2 λ(H))^{|w| - 2}`. -/
theorem theorem_19_norm_bound {V Λ ι : Type*} {s : ℕ}
    [AddGroup Λ] [Fintype V] [Fintype Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (hG : IsLocallyInvertible G)
    (gen : ι → Fin s → Λ) (inv : ι → ι) (hinv : Function.Involutive inv)
    (hneg : ∀ j, gen (inv j) = -gen j)
    (π : V → ℝ) (hπ : ∀ g, |π g| ≤ 1)
    (hcond : 2 * G.spectralExpansion + biasOf π ≤
      (32 / 20 : ℝ) * (cayleyRotationMap gen inv hinv hneg).spectralExpansion ^ 5)
    {w : List (Fin s)} (hw : IsDoubleConflictFreeOnIntervals w) (hwlen : 2 ≤ w.length) :
    ‖wordOp G gen π w‖ ≤
      10 * (2 * (cayleyRotationMap gen inv hinv hneg).spectralExpansion) ^ (w.length - 2) :=
  theorem_19_norm_bound_of_le G hG gen inv hinv hneg π hπ le_rfl hcond hw hwlen

/-- Integer-exponent version of **Theorem 19** (`paper.md:746`), valid for all words `w`
(including lengths `0` and `1`) whenever `0 < λ(H)`. -/
theorem theorem_19_norm_bound_zpow {V Λ ι : Type*} {s : ℕ}
    [AddGroup Λ] [Fintype V] [Fintype Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (hG : IsLocallyInvertible G)
    (gen : ι → Fin s → Λ) (inv : ι → ι) (hinv : Function.Involutive inv)
    (hneg : ∀ j, gen (inv j) = -gen j)
    (π : V → ℝ) (hπ : ∀ g, |π g| ≤ 1)
    (hpos : 0 < (cayleyRotationMap gen inv hinv hneg).spectralExpansion)
    (hcond : 2 * G.spectralExpansion + biasOf π ≤
      (32 / 20 : ℝ) * (cayleyRotationMap gen inv hinv hneg).spectralExpansion ^ 5)
    {w : List (Fin s)} (hw : IsDoubleConflictFreeOnIntervals w) :
    ‖wordOp G gen π w‖ ≤
      10 * (2 * (cayleyRotationMap gen inv hinv hneg).spectralExpansion) ^
        ((w.length : ℤ) - 2) := by
  set ω := (cayleyRotationMap gen inv hinv hneg).spectralExpansion
  have hω_le : ω ≤ 1 := spectralExpansion_le_one _
  have h2ω_pos : 0 < 2 * ω := by linarith
  have h2ω_le : 2 * ω ≤ 2 := by linarith
  by_cases hlen : 2 ≤ w.length
  · have hz : ((w.length : ℤ) - 2) = ((w.length - 2 : ℕ) : ℤ) := by omega
    rw [hz, zpow_natCast]
    exact theorem_19_norm_bound G hG gen inv hinv hneg π hπ hcond hw hlen
  · have hnorm : ‖wordOp G gen π w‖ ≤ 1 := norm_wordOp_le_one G gen hπ w
    have hcases : w.length = 0 ∨ w.length = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0]
      have hexp : ((0 : ℕ) : ℤ) - 2 = -2 := by norm_num
      rw [hexp, zpow_neg, zpow_two]
      have hsq : (2 * ω) * (2 * ω) ≤ 4 := by nlinarith
      have hinv_ge : (1 / 4 : ℝ) ≤ ((2 * ω) * (2 * ω))⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (mul_pos h2ω_pos h2ω_pos) hsq
      linarith
    · rw [h1]
      have hexp : ((1 : ℕ) : ℤ) - 2 = -1 := by norm_num
      rw [hexp, zpow_neg_one]
      have hinv_ge : (1 / 2 : ℝ) ≤ (2 * ω)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ h2ω_pos h2ω_le
      linarith

/-- Unconditional non-vacuity witness showing the hypotheses of `theorem_19_norm_bound` and
`theorem_19_norm_bound_zpow` are jointly inhabited on nontrivial finite structures. -/
theorem theorem_19_nonvacuity :
    ∃ (V Λ ι : Type) (_ : AddGroup Λ) (_ : Fintype V) (_ : Nontrivial V)
      (_ : Fintype Λ) (_ : Nontrivial Λ) (_ : DecidableEq Λ)
      (_ : Fintype ι) (_ : Nontrivial ι)
      (s : ℕ) (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ)
      (inv : ι → ι) (hinv : Function.Involutive inv) (hneg : ∀ j, gen (inv j) = -gen j)
      (π : V → ℝ) (w : List (Fin s)),
      IsLocallyInvertible G ∧
      (∀ g, |π g| ≤ 1) ∧
      0 < (cayleyRotationMap gen inv hinv hneg).spectralExpansion ∧
      2 * G.spectralExpansion + biasOf π ≤
        (32 / 20 : ℝ) * (cayleyRotationMap gen inv hinv hneg).spectralExpansion ^ 5 ∧
      IsDoubleConflictFreeOnIntervals w ∧
      2 ≤ w.length := by
  let G : Cslib.RotationMap (ZMod 2) (ZMod 2) :=
    { rot p := (p.1 + p.2, p.2)
      rot_involutive p := by
        ext1
        · change p.1 + p.2 + p.2 = p.1
          have h2 : p.2 + p.2 = 0 := by revert p; decide
          rw [add_assoc, h2, add_zero]
        · rfl }
  let gen : ZMod 2 → Fin 3 → ZMod 2 := fun j _ ↦ j
  let inv : ZMod 2 → ZMod 2 := id
  have hinv : Function.Involutive inv := fun _ ↦ rfl
  have hneg : ∀ j : ZMod 2, gen (inv j) = -gen j := fun j ↦ by
    ext i
    change j = -j
    revert j; decide
  let π : ZMod 2 → ℝ := fun g ↦ if g = 0 then 1 else -1
  let w : List (Fin 3) := doubleConflictFreeWord 2 (by omega)
  have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hG_exp : G.spectralExpansion = 0 := by
    refine le_antisymm ?_ G.spectralExpansion_nonneg
    refine G.spectralExpansion_le le_rfl fun f hf ↦ ?_
    have hsum0 : f 0 + f 1 = 0 := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at hf
      have h0 : ∑ v : ZMod 2, f v = 0 := (div_eq_zero_iff.mp hf).resolve_right (by norm_num)
      rw [huniv2, Finset.sum_pair h01] at h0
      exact h0
    have hwalk0 : ∀ v : ZMod 2, G.walk f v = 0 := fun v ↦ by
      rw [Cslib.RotationMap.walk_apply, Finset.expect_eq_sum_div_card, Finset.card_univ,
        huniv2, Finset.sum_pair h01]
      change (f (v + 0) + f (v + 1)) / (2 : ℝ) = 0
      have hv : v = 0 ∨ v = 1 := by revert v; decide
      rcases hv with rfl | rfl
      · simp [hsum0]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [add_zero, h11, add_comm, hsum0, zero_div]
    simp [hwalk0]
  have hbias : biasOf π = 0 := by
    rw [biasOf_eq, Finset.expect_eq_sum_div_card, Finset.card_univ, huniv2, Finset.sum_pair h01]
    simp [π]
  have hH_pos : 0 < (cayleyRotationMap gen inv hinv hneg).spectralExpansion := by
    let H := cayleyRotationMap gen inv hinv hneg
    let f : (Fin 3 → ZMod 2) → ℝ := fun x ↦ if x 0 = x 1 then 1 else -1
    have hsum_int : ∑ x : Fin 3 → ZMod 2, (if x 0 = x 1 then (1 : ℤ) else -1) = 0 := by decide
    have hf0 : (Finset.univ.expect fun x : Fin 3 → ZMod 2 ↦ f x) = 0 := by
      rw [Finset.expect_eq_sum_div_card]
      have hsum : ∑ x : Fin 3 → ZMod 2, f x = 0 := by
        simpa [f] using congrArg (Int.cast (R := ℝ)) hsum_int
      rw [hsum, zero_div]
    have hwalk_f : ∀ x : Fin 3 → ZMod 2, H.walk f x = f x := fun x ↦ by
      rw [Cslib.RotationMap.walk_apply]
      have hcongr : ∀ j : ZMod 2, f (H.neighbor x j) = f x := fun j ↦ by
        simp only [H, cayleyRotationMap_neighbor, f, Pi.add_apply, gen]
        have hiff : x 0 + j = x 1 + j ↔ x 0 = x 1 := add_left_inj j
        simp [hiff]
      simp only [hcongr, Finset.expect_const Finset.univ_nonempty]
    have hsq1 : ∀ x : Fin 3 → ZMod 2, (f x) ^ 2 = 1 := fun x ↦ by
      simp only [f]; split_ifs <;> norm_num
    have hexp := H.expect_walk_sq_le_spectralExpansion_sq_mul hf0
    simp only [hwalk_f, hsq1, Finset.expect_const Finset.univ_nonempty, mul_one] at hexp
    nlinarith [H.spectralExpansion_nonneg]
  refine ⟨ZMod 2, ZMod 2, ZMod 2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    3, G, gen, inv, hinv, hneg, π, w,
    (isLocallyInvertible_iff G).mpr ⟨id, fun _ _ ↦ rfl⟩,
    fun g ↦ by simp only [π]; split_ifs <;> norm_num,
    hH_pos,
    ?_,
    lemma_16_doubleConflictFreeWord 2 (by omega),
    by rw [length_doubleConflictFreeWord 2 (by omega)]; norm_num⟩
  rw [hG_exp, hbias]
  have hpow_pos : 0 ≤ (cayleyRotationMap gen inv hinv hneg).spectralExpansion ^ 5 :=
    pow_nonneg hH_pos.le 5
  linarith

end Theorem19

end Papers.lipics_ccc_2026_21
