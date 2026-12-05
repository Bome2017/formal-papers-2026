module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vangapally, Wenhan Wu, Chen Chen,
   Zhishuai Guo, "Communication-Efficient Federated AUC Maximization with Cyclic Client
   Participation", arXiv:2601.01649, https://arxiv.org/abs/2601.01649. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01649.MinimaxTheorem
public import Papers.arxiv_2601_01649.PairwiseTheorem
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2601_01649.Counterexamples
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Joint Satisfiability Witnesses for `arXiv:2601.01649`

This module constructs concrete non-degenerate `d = 2` witnesses (`K = 2`, `G₀ = M = 2`,
strictly positive stochastic noise `σ > 0`, non-constant objectives) proving joint non-vacuity of
all main convergence theorems under standard Lean axioms:
* `minimax_joint_witness`: jointly inhabits `MinimaxAssumptions`, uniform trajectory
  `OsfmStageGradBound` across all stages via a forward-invariant ball, `osfm_one_stage_fullGroup`,
  and `cycpMinimax_convergence` (`thm:coda_plus`).
* `pairwise_joint_witness`: jointly inhabits `PairwiseAssumptions` (with strictly positive `σ > 0`
  and nonzero heterogeneity `D > 0`), `SatisfiesPLOn` on a forward-invariant ball containing all
  iterates of `cycpPairwisePMF`, `osfp_convergence_fullGroup` (`thm:fed_pairwise`), and
  `cycpPairwise_pl_convergence` (`thm:pairwise_PL`).
-/

public section

namespace Papers.arxiv_2601_01649

open scoped BigOperators RealInnerProductSpace
open Cslib.Probability.PMF

/-- Convex-combination norm bound for an average over `s : Finset ι`. -/
private theorem norm_avg_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {M : ℕ} (hcard : s.card = M) (hM : 1 ≤ M) {R : ℝ}
    {f : ι → E} (hf : ∀ i ∈ s, ‖f i‖ ≤ R) :
    ‖((M : ℝ)⁻¹) • ∑ i ∈ s, f i‖ ≤ R := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le)]
  calc (M : ℝ)⁻¹ * ‖∑ i ∈ s, f i‖
      ≤ (M : ℝ)⁻¹ * ∑ i ∈ s, ‖f i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hMpos.le)
    _ ≤ (M : ℝ)⁻¹ * ∑ _i ∈ s, R :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hf) (inv_nonneg.mpr hMpos.le)
    _ = R := by
        simp only [Finset.sum_const, hcard, nsmul_eq_mul]
        field_simp [hMpos.ne']


section JointWitnesses

/-- Concrete non-degenerate `d = 2` minimax objective (`K = 2, G₀ = M = 2, σ = 1 > 0`) used to
inhabit `MinimaxAssumptions` and `cycpMinimax_convergence`. -/
private noncomputable def minimaxWitnessObj :
    FederatedMinimaxObj (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
  { K := 2, G₀ := 2, M := 2
    localDist := fun _ _ => uniformOfFintype (Fin 2)
    sampleObj := fun k _ v α z =>
      (1 / 4 : ℝ) * ‖v‖ ^ 2 + (1 / 4 : ℝ) * (v 0) * α - (1 / 2 : ℝ) * α ^ 2 +
      (if z.1 = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) * (v 0) +
      (if k.1 = 0 then (1 / 4 : ℝ) else (-1 / 4 : ℝ)) * (v 1) }

/-- Standing assumptions and closed-form primal envelope and sample gradients for
`minimaxWitnessObj`. -/
private theorem minimaxWitnessObj_assumptions :
    MinimaxAssumptions minimaxWitnessObj 2 1 1 (1 / 2) 1 ∧
    (∀ v : EuclideanSpace ℝ (Fin 2),
      minimaxWitnessObj.phi v = (1 / 4 : ℝ) * ‖v‖ ^ 2 + (1 / 32 : ℝ) * (v 0) ^ 2) ∧
    (∀ k m v α z, minimaxWitnessObj.sampleGradV k m v α z =
      (1 / 2 : ℝ) • v + ((1 / 4 : ℝ) * α + if z.1 = 0 then (1 / 2 : ℝ) else -1 / 2) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (if k.1 = 0 then (1 / 4 : ℝ) else -1 / 4) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∧
    (∀ k m v α z, minimaxWitnessObj.sampleGradAlpha k m v α z = (1 / 4 : ℝ) * (v 0) - α) := by
  let P := minimaxWitnessObj
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp only [e0, PiLp.norm_single, norm_one]
  have he1_norm : ‖e1‖ = 1 := by simp only [e1, PiLp.norm_single, norm_one]
  have he0_inner : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪e0, v⟫ = v 0 := fun v => by
    simp only [e0, EuclideanSpace.inner_single_left, one_mul, starRingEnd_apply, star_trivial]
  have he1_inner : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪e1, v⟫ = v 1 := fun v => by
    simp only [e1, EuclideanSpace.inner_single_left, one_mul, starRingEnd_apply, star_trivial]
  have hnorm_sq_2 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  have hv0_le : ∀ v : EuclideanSpace ℝ (Fin 2), |v 0| ≤ ‖v‖ := fun v => by
    have h := hnorm_sq_2 v
    nlinarith [sq_nonneg (v 1), sq_abs (v 0), norm_nonneg v]
  have hgrad_coord : ∀ (c : ℝ) (e : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)),
      HasGradientAt (fun u => c * ⟪e, u⟫) (c • e) v := fun c e v => by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun u => ⟪e, u⟫) (InnerProductSpace.toDual ℝ _ e) v :=
      (InnerProductSpace.toDual ℝ _ e).hasFDerivAt
    simpa only [map_smul] using h1.const_mul c
  have hgradV_at : ∀ k m v α z,
      HasGradientAt (fun u => P.sampleObj k m u α z)
        ((1 / 2 : ℝ) • v + ((1 / 4 : ℝ) * α + if z.1 = 0 then (1 / 2 : ℝ) else -1 / 2) • e0 +
          (if k.1 = 0 then (1 / 4 : ℝ) else -1 / 4) • e1) v := fun k m v α z => by
    have h1 : HasGradientAt (fun u : EuclideanSpace ℝ (Fin 2) => (1 / 4 : ℝ) * ‖u‖ ^ 2)
        ((1 / 2 : ℝ) • v) v := by
      have h := hasGradientAt_half_mul_norm_sub_sq (1 / 2 : ℝ) (0 : EuclideanSpace ℝ (Fin 2)) v
      convert h using 1
      · ext u; simp only [sub_zero]; ring
      · simp only [sub_zero]
    have h2 : HasGradientAt (fun u => ((1 / 4 : ℝ) * α) * ⟪e0, u⟫) (((1 / 4 : ℝ) * α) • e0) v :=
      hgrad_coord _ e0 v
    have h3 : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin 2) => -(1 / 2 : ℝ) * α ^ 2) 0 v := by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const _ _
    have h4 : HasGradientAt (fun u => (if z.1 = 0 then (1 / 2 : ℝ) else -1 / 2) * ⟪e0, u⟫)
        ((if z.1 = 0 then (1 / 2 : ℝ) else -1 / 2) • e0) v := hgrad_coord _ e0 v
    have h5 : HasGradientAt (fun u => (if k.1 = 0 then (1 / 4 : ℝ) else -1 / 4) * ⟪e1, u⟫)
        ((if k.1 = 0 then (1 / 4 : ℝ) else -1 / 4) • e1) v := hgrad_coord _ e1 v
    have hsum := hasGradientAt_add (hasGradientAt_add (hasGradientAt_add (hasGradientAt_add h1 h2)
      h3) h4) h5
    convert hsum using 1
    · ext u; dsimp only [P, minimaxWitnessObj]; rw [he0_inner, he1_inner]; ring
    · rw [add_zero, add_smul]; abel
  have hsgV : ∀ k m v α z, P.sampleGradV k m v α z =
      (1 / 2 : ℝ) • v + ((1 / 4 : ℝ) * α + if z.1 = 0 then (1 / 2 : ℝ) else -1 / 2) • e0 +
        (if k.1 = 0 then (1 / 4 : ℝ) else -1 / 4) • e1 := fun k m v α z => by
    rw [P.sampleGradV_eq]; exact (hgradV_at k m v α z).gradient
  have hgradA_at : ∀ k m v α z,
      HasGradientAt (fun a => P.sampleObj k m v a z) ((1 / 4 : ℝ) * (v 0) - α) α := by
    intro k m v α z
    have hlin : HasDerivAt (fun a : ℝ => (1 / 4 : ℝ) * (v 0) * a) ((1 / 4 : ℝ) * (v 0)) α := by
      simpa only [mul_one] using (hasDerivAt_id' α).const_mul ((1 / 4 : ℝ) * (v 0))
    have hsq : HasDerivAt (fun a : ℝ => (1 / 2 : ℝ) * a ^ 2) α α := by
      convert (hasDerivAt_pow 2 α).const_mul (1 / 2 : ℝ) using 1; ring
    have hd := ((((hasDerivAt_const α ((1 / 4 : ℝ) * ‖v‖ ^ 2)).add hlin).sub hsq).add_const
      ((if z.1 = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) * (v 0))).add_const
      ((if k.1 = 0 then (1 / 4 : ℝ) else (-1 / 4 : ℝ)) * (v 1))
    have hd' : HasDerivAt (fun a => P.sampleObj k m v a z) ((1 / 4 : ℝ) * (v 0) - α) α := by
      convert hd using 1
      · ext a; dsimp only [P, minimaxWitnessObj]; simp only [Pi.sub_apply, Pi.add_apply]
      · ring
    exact hd'.hasGradientAt
  have hsgA : ∀ k m v α z, P.sampleGradAlpha k m v α z = (1 / 4 : ℝ) * (v 0) - α :=
    fun k m v α z => by rw [P.sampleGradAlpha_eq]; exact (hgradA_at k m v α z).gradient
  have hunif_exp : ∀ f : Fin 2 → ℝ, pmfExp (uniformOfFintype (Fin 2)) f =
      (f 0 + f 1) / 2 := fun f => by
    rw [pmfExp_eq_sum, Fin.sum_univ_two]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      Nat.cast_ofNat, ENNReal.toReal_ofNat]
    ring
  have hclient : ∀ k m v α, P.clientObj k m v α =
      (1 / 4 : ℝ) * ‖v‖ ^ 2 + (1 / 4 : ℝ) * (v 0) * α - (1 / 2 : ℝ) * α ^ 2 +
      (if k.1 = 0 then (1 / 4 : ℝ) else (-1 / 4 : ℝ)) * (v 1) := fun k m v α => by
    rw [P.clientObj_eq]
    change pmfExp (uniformOfFintype (Fin 2)) _ = _
    rw [hunif_exp]
    simp only [P, minimaxWitnessObj, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]; ring
  have hglob : ∀ v α, P.globalObj v α =
      (1 / 4 : ℝ) * ‖v‖ ^ 2 + (1 / 4 : ℝ) * (v 0) * α - (1 / 2 : ℝ) * α ^ 2 := fun v α => by
    rw [P.globalObj_eq]
    simp_rw [P.groupObj_eq, hclient]
    change ((2 : ℝ)⁻¹) * ∑ k : Fin 2, ((2 : ℝ)⁻¹) * ∑ _m : Fin 2, _ = _
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    ring
  have hbest_a : ∀ v, IsMaxOn (P.globalObj v) Set.univ ((1 / 4 : ℝ) * (v 0)) := fun v a _ => by
    change P.globalObj v a ≤ P.globalObj v ((1 / 4 : ℝ) * (v 0))
    rw [hglob, hglob]
    nlinarith [sq_nonneg (a - (1 / 4 : ℝ) * (v 0))]
  have hphi : ∀ v, P.phi v = (1 / 4 : ℝ) * ‖v‖ ^ 2 + (1 / 32 : ℝ) * (v 0) ^ 2 := fun v => by
    rw [P.phi_eq]
    have hsup : ⨆ α : ℝ, P.globalObj v α = P.globalObj v ((1 / 4 : ℝ) * (v 0)) := by
      refine le_antisymm (ciSup_le fun a => hbest_a v (Set.mem_univ a)) ?_
      exact le_ciSup ⟨P.globalObj v ((1 / 4 : ℝ) * (v 0)),
        fun _ ⟨a, ha⟩ => ha ▸ hbest_a v (Set.mem_univ a)⟩ _
    rw [hsup, hglob]; ring
  have hphi_grad : ∀ v, HasGradientAt P.phi ((1 / 2 : ℝ) • v + ((1 / 16 : ℝ) * (v 0)) • e0) v := by
    intro v
    have h1 : HasGradientAt (fun u : EuclideanSpace ℝ (Fin 2) => (1 / 4 : ℝ) * ‖u‖ ^ 2)
        ((1 / 2 : ℝ) • v) v := by
      convert hasGradientAt_half_mul_norm_sub_sq (1 / 2 : ℝ) 0 v using 1
      · ext u; simp only [sub_zero]; ring
      · simp only [sub_zero]
    have h2 : HasGradientAt (fun u : EuclideanSpace ℝ (Fin 2) => (1 / 32 : ℝ) * (u 0) ^ 2)
        (((1 / 16 : ℝ) * (v 0)) • e0) v := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hcoord : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => u 0)
          (InnerProductSpace.toDual ℝ _ e0) v := by
        have h := (InnerProductSpace.toDual ℝ _ e0).hasFDerivAt (x := v)
        convert h using 1; ext u; exact (he0_inner u).symm
      have hmul := (hcoord.mul hcoord).const_mul (1 / 32 : ℝ)
      convert hmul using 1
      · ext u; simp only [Pi.mul_apply]; ring
      · rw [map_smul]; module
    have hsum := hasGradientAt_add h1 h2
    convert hsum using 1; ext u; exact hphi u
  have hA : MinimaxAssumptions P 2 1 1 (1 / 2) 1 := by
    refine
      { hK := by decide, hM1 := by decide, hMG := le_rfl
        hℓ_pos := by norm_num, hL_pos := by norm_num, hμ2_pos := by norm_num
        hμ2_le := by norm_num, hμ_pos := by norm_num, hσ_nonneg := by norm_num
        sample_diff_v := fun k m α z v => (hgradV_at k m v α z).differentiableAt
        sample_diff_alpha := fun k m v z α => (hgradA_at k m v α z).differentiableAt
        sample_gradV_lip := fun k m z v₁ v₂ α₁ α₂ => by
          rw [hsgV, hsgV]
          have hsub : ((1 / 2 : ℝ) • v₁ + ((1 / 4 : ℝ) * α₁ +
                if z.1 = 0 then (1 / 2 : ℝ) else -1 / 2) • e0 +
                (if k.1 = 0 then (1 / 4 : ℝ) else -1 / 4) • e1) -
              ((1 / 2 : ℝ) • v₂ + ((1 / 4 : ℝ) * α₂ +
                if z.1 = 0 then (1 / 2 : ℝ) else -1 / 2) • e0 +
                (if k.1 = 0 then (1 / 4 : ℝ) else -1 / 4) • e1) =
              (1 / 2 : ℝ) • (v₁ - v₂) + ((1 / 4 : ℝ) * (α₁ - α₂)) • e0 := by
            module
          rw [hsub]
          have htri : ‖(1 / 2 : ℝ) • (v₁ - v₂) + ((1 / 4 : ℝ) * (α₁ - α₂)) • e0‖ ≤
              (1 / 2 : ℝ) * ‖v₁ - v₂‖ + (1 / 4 : ℝ) * |α₁ - α₂| := by
            calc ‖(1 / 2 : ℝ) • (v₁ - v₂) + ((1 / 4 : ℝ) * (α₁ - α₂)) • e0‖
                ≤ ‖(1 / 2 : ℝ) • (v₁ - v₂)‖ + ‖((1 / 4 : ℝ) * (α₁ - α₂)) • e0‖ :=
                  norm_add_le _ _
              _ = (1 / 2 : ℝ) * ‖v₁ - v₂‖ + (1 / 4 : ℝ) * |α₁ - α₂| := by
                  rw [norm_smul, norm_smul, he0_norm, mul_one,
                    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.norm_eq_abs,
                    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          simp only [NNReal.coe_ofNat]
          nlinarith [norm_nonneg ((1 / 2 : ℝ) • (v₁ - v₂) + ((1 / 4 : ℝ) * (α₁ - α₂)) • e0),
            sq_abs (α₁ - α₂), sq_nonneg (‖v₁ - v₂‖ - |α₁ - α₂|)]
        sample_gradAlpha_lip := fun k m z v₁ v₂ α₁ α₂ => by
          rw [hsgA, hsgA]
          have hv : |v₁ 0 - v₂ 0| ≤ ‖v₁ - v₂‖ := by
            simpa only [PiLp.sub_apply] using hv0_le (v₁ - v₂)
          have hv2 : (v₁ 0 - v₂ 0) ^ 2 ≤ ‖v₁ - v₂‖ ^ 2 := by
            nlinarith [sq_abs (v₁ 0 - v₂ 0), abs_nonneg (v₁ 0 - v₂ 0), norm_nonneg (v₁ - v₂)]
          simp only [NNReal.coe_ofNat]
          nlinarith [hv2, sq_nonneg ((v₁ 0 - v₂ 0) + 4 * (α₁ - α₂))]
        strongConcave_alpha := fun v => by
          rw [strongConvexOn_iff_convex]
          have hfun : (fun α : ℝ => -P.globalObj v α - 1 / 2 * ‖α‖ ^ 2) =
              fun α => -(1 / 4 : ℝ) * ‖v‖ ^ 2 + (-(1 / 4 : ℝ) * (v 0)) * α := by
            ext α; rw [hglob, Real.norm_eq_abs, sq_abs]; ring
          rw [hfun]
          refine convexOn_of_forall_add_inner_le convex_univ
            (g := fun _ => -(1 / 4 : ℝ) * (v 0)) fun x _ y _ => ?_
          simp only [RCLike.inner_apply, conj_trivial]; linarith
        phi_smooth := by
          refine isSmooth_mk (fun v => (hphi_grad v).differentiableAt)
            (LipschitzWith.of_dist_le_mul fun v₁ v₂ => ?_)
          rw [dist_eq_norm, dist_eq_norm, (hphi_grad v₁).gradient, (hphi_grad v₂).gradient]
          have hsub : ((1 / 2 : ℝ) • v₁ + ((1 / 16 : ℝ) * (v₁ 0)) • e0) -
              ((1 / 2 : ℝ) • v₂ + ((1 / 16 : ℝ) * (v₂ 0)) • e0) =
              (1 / 2 : ℝ) • (v₁ - v₂) + ((1 / 16 : ℝ) * (v₁ 0 - v₂ 0)) • e0 := by
            rw [smul_sub, mul_sub, sub_smul]; abel
          rw [hsub]
          have htri := norm_add_le ((1 / 2 : ℝ) • (v₁ - v₂)) (((1 / 16 : ℝ) * (v₁ 0 - v₂ 0)) • e0)
          rw [norm_smul, norm_smul, he0_norm, mul_one, Real.norm_of_nonneg (by norm_num),
            Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)] at htri
          have hv : |v₁ 0 - v₂ 0| ≤ ‖v₁ - v₂‖ := by
            simpa only [PiLp.sub_apply] using hv0_le (v₁ - v₂)
          simp only [NNReal.coe_one, one_mul]
          linarith [norm_nonneg (v₁ - v₂)]
        phi_min_exists := ⟨0, fun v _ => by
          change P.phi 0 ≤ P.phi v; rw [hphi, hphi]
          simp only [norm_zero, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, mul_zero, add_zero]
          positivity⟩
        phi_pl := fun vStar hvStar => satisfiesPL_iff.mpr fun v => by
          have hmin0 : P.phi vStar = 0 := by
            refine le_antisymm ?_ (by rw [hphi]; positivity)
            have h0 : P.phi vStar ≤ P.phi 0 := hvStar (Set.mem_univ 0)
            simpa only [hphi, norm_zero, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, mul_zero, add_zero] using h0
          rw [hmin0, sub_zero, (hphi_grad v).gradient, hphi, hnorm_sq_2, hnorm_sq_2]
          have hc0 : ((1 / 2 : ℝ) • v + ((1 / 16 : ℝ) * (v 0)) • e0) 0 = (9 / 16 : ℝ) * (v 0) := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0,
              PiLp.single_apply, ↓reduceIte, mul_one]; ring
          have hc1 : ((1 / 2 : ℝ) • v + ((1 / 16 : ℝ) * (v 0)) • e0) 1 = (1 / 2 : ℝ) * (v 1) := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0,
              PiLp.single_apply, one_ne_zero, ↓reduceIte, mul_zero, add_zero]
          rw [hc0, hc1]
          nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        best_alpha_exists := fun v => ⟨(1 / 4 : ℝ) * (v 0), hbest_a v⟩
        best_v_stage_exists := fun center α => by
          refine ⟨(8 / 9 : ℝ) • center - ((1 / 18 : ℝ) * α) • e0, fun v _ => ?_⟩
          change P.stageGlobalObj center _ _ α ≤ P.stageGlobalObj center _ v α
          rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq, hglob, hglob]
          have hsq : ∀ u : EuclideanSpace ℝ (Fin 2),
              (1 / 4 : ℝ) * ‖u‖ ^ 2 + (1 / 4 : ℝ) * (u 0) * α +
                (2 * ((2 : NNReal) : ℝ) / 2) * ‖u - center‖ ^ 2 =
              (9 / 4 : ℝ) * ‖u - ((8 / 9 : ℝ) • center - ((1 / 18 : ℝ) * α) • e0)‖ ^ 2 +
              2 * ‖center‖ ^ 2 -
              (9 / 4 : ℝ) * ‖(8 / 9 : ℝ) • center - ((1 / 18 : ℝ) * α) • e0‖ ^ 2 := fun u => by
            simp only [NNReal.coe_ofNat]
            rw [norm_sub_sq_real u center,
              norm_sub_sq_real u ((8 / 9 : ℝ) • center - ((1 / 18 : ℝ) * α) • e0),
              inner_sub_right, real_inner_smul_right, real_inner_smul_right,
              real_inner_comm e0 u, he0_inner]
            ring
          have h1 := hsq ((8 / 9 : ℝ) • center - ((1 / 18 : ℝ) * α) • e0)
          have h2 := hsq v
          rw [sub_self, norm_zero] at h1
          nlinarith [sq_nonneg ‖v - ((8 / 9 : ℝ) • center - ((1 / 18 : ℝ) * α) • e0)‖]
        stage_saddle_exists := fun center => by
          let αS : ℝ := (16 / 73 : ℝ) * (center 0)
          let vS : EuclideanSpace ℝ (Fin 2) := (8 / 9 : ℝ) • center - ((1 / 18 : ℝ) * αS) • e0
          have hvS0 : vS 0 = 4 * αS := by
            simp only [vS, αS, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e0,
              PiLp.single_apply, ↓reduceIte, mul_one]; ring
          refine ⟨vS, αS, fun α => ?_, fun v => ?_⟩
          · rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq, hglob, hglob, hvS0]
            nlinarith [sq_nonneg (α - αS)]
          · rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq, hglob, hglob]
            have hsq : ∀ u : EuclideanSpace ℝ (Fin 2),
                (1 / 4 : ℝ) * ‖u‖ ^ 2 + (1 / 4 : ℝ) * (u 0) * αS +
                  (2 * ((2 : NNReal) : ℝ) / 2) * ‖u - center‖ ^ 2 =
                (9 / 4 : ℝ) * ‖u - vS‖ ^ 2 + 2 * ‖center‖ ^ 2 - (9 / 4 : ℝ) * ‖vS‖ ^ 2 :=
              fun u => by
              simp only [NNReal.coe_ofNat]
              rw [norm_sub_sq_real u center, norm_sub_sq_real u vS]
              have hin : ⟪u, vS⟫ = (8 / 9 : ℝ) * ⟪u, center⟫ - (1 / 18 : ℝ) * αS * (u 0) := by
                dsimp only [vS]
                rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
                  real_inner_comm e0 u, he0_inner]
              rw [hin]
              ring
            have h1 := hsq vS
            have h2 := hsq v
            rw [sub_self, norm_zero] at h1
            nlinarith [sq_nonneg ‖v - vS‖]
        var_v := fun k m v α => by
          have hcV : P.clientGradV k m v α = (1 / 2 : ℝ) • v + ((1 / 4 : ℝ) * α) • e0 +
              (if k.1 = 0 then (1 / 4 : ℝ) else -1 / 4) • e1 := by
            rw [P.clientGradV_eq_pmfExpVec k m v α
              (fun z u => (hgradV_at k m u α z).differentiableAt)]
            change pmfExpVec (uniformOfFintype (Fin 2)) _ = _
            rw [pmfExpVec_eq_sum, Fin.sum_univ_two]
            simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
              ENNReal.toReal_inv, Nat.cast_ofNat, ENNReal.toReal_ofNat, hsgV, Fin.val_zero,
              Fin.val_one, ↓reduceIte, one_ne_zero]
            module
          have hsub : ∀ z : Fin 2, P.sampleGradV k m v α z - P.clientGradV k m v α =
              (if z.1 = 0 then (1 / 2 : ℝ) else -1 / 2) • e0 := fun z => by
            rw [hsgV, hcV, add_smul]; abel
          simp_rw [hsub]
          have hnorm : ∀ z : Fin 2, ‖(if z.1 = 0 then (1 / 2 : ℝ) else -1 / 2) • e0‖ ^ 2 =
              1 / 4 := fun z => by
            rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs]; split_ifs <;> norm_num
          simp_rw [hnorm, pmfExp_const]; norm_num
        var_alpha := fun k m v α => by
          rw [P.clientGradAlpha_eq_pmfExp k m v α
            (fun z a => (hgradA_at k m v a z).differentiableAt)]
          simp_rw [hsgA, pmfExp_const, sub_self]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          norm_num }
  exact ⟨hA, hphi, hsgV, hsgA⟩

/-- Forward invariance of the ball `‖v‖ ≤ 4, |α| ≤ 4` and uniform `OsfmStageGradBound` (`G = 36`)
for `minimaxWitnessObj`. -/
private theorem minimaxWitnessObj_ball_invariance :
    (∀ (center : EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      ‖center‖ ≤ 4 → 0 < η → η ≤ 2 / 9 →
      ∀ {E I : ℕ} (ω : Fin E → OsfmEpochSample minimaxWitnessObj.K minimaxWitnessObj.G₀
        minimaxWitnessObj.M I (Fin 2))
        (v : EuclideanSpace ℝ (Fin 2)) (α : ℝ),
        ‖v‖ ≤ 4 → |α| ≤ 4 → ∀ e ≤ E,
          ‖(minimaxWitnessObj.osfmEpochIter center (2 * ((2 : NNReal) : ℝ)) η ω v α e).1‖ ≤ 4 ∧
          |(minimaxWitnessObj.osfmEpochIter center (2 * ((2 : NNReal) : ℝ)) η ω v α e).2| ≤ 4) ∧
    (∀ (center : EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      ‖center‖ ≤ 4 → 0 < η → η ≤ 2 / 9 →
      ∀ (E I : ℕ) (v : EuclideanSpace ℝ (Fin 2)) (α : ℝ),
        ‖v‖ ≤ 4 → |α| ≤ 4 →
        OsfmStageGradBound minimaxWitnessObj center (2 * ((2 : NNReal) : ℝ)) η E I 36 v α) := by
  let P := minimaxWitnessObj
  obtain ⟨hA, _, hsgV, hsgA⟩ := minimaxWitnessObj_assumptions
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp only [e0, PiLp.norm_single, norm_one]
  have he1_norm : ‖e1‖ = 1 := by simp only [e1, PiLp.norm_single, norm_one]
  have hv0_le : ∀ v : EuclideanSpace ℝ (Fin 2), |v 0| ≤ ‖v‖ := fun v => by
    have h : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v 1), sq_abs (v 0), norm_nonneg v]
  -- Forward invariance of the ball `‖v‖ ≤ 4 ∧ |α| ≤ 4` for all `0 < η ≤ 2 / 9`:
  have hstV : ∀ center k m v α z, P.stageSampleGradV center (2 * ((2 : NNReal) : ℝ)) k m v α z =
      (9 / 2 : ℝ) • v - (4 : ℝ) • center +
        ((1 / 4 : ℝ) * α + if z.1 = 0 then (1 / 2 : ℝ) else -1 / 2) • e0 +
        (if k.1 = 0 then (1 / 4 : ℝ) else -1 / 4) • e1 := fun center k m v α z => by
    rw [P.stageSampleGradV_eq center _ k m v α z (hA.sample_diff_v k m α z), hsgV]
    simp only [NNReal.coe_ofNat]; module
  have hstA : ∀ center k m v α z, P.stageSampleGradAlpha center (2 * ((2 : NNReal) : ℝ)) k m v α z =
      (1 / 4 : ℝ) * (v 0) - α := fun center k m v α z => by
    rw [P.stageSampleGradAlpha_eq center _ k m v α z (hA.sample_diff_alpha k m v z), hsgA]
  have hball_local : ∀ (center : EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      ‖center‖ ≤ 4 → 0 < η → η ≤ 2 / 9 →
      ∀ {I : ℕ} (k : Fin P.K) (m : Fin P.G₀) (z : Fin I → Fin 2)
        (v : EuclideanSpace ℝ (Fin 2)) (α : ℝ),
        ‖v‖ ≤ 4 → |α| ≤ 4 → ∀ t ≤ I,
          ‖(P.osfmLocalIter center (2 * ((2 : NNReal) : ℝ)) η k m z v α t).1‖ ≤ 4 ∧
          |(P.osfmLocalIter center (2 * ((2 : NNReal) : ℝ)) η k m z v α t).2| ≤ 4 := by
    intro center η hc hη0 hη9 I k m z v α hv hα t
    induction t with
    | zero =>
      intro _; rw [osfmLocalIter_zero_fst, osfmLocalIter_zero_snd]; exact ⟨hv, hα⟩
    | succ r ih =>
      intro hr
      have hrI : r < I := Nat.lt_of_succ_le hr
      obtain ⟨hvr, hαr⟩ := ih hrI.le
      set vr := (P.osfmLocalIter center (2 * ((2 : NNReal) : ℝ)) η k m z v α r).1
      set αr := (P.osfmLocalIter center (2 * ((2 : NNReal) : ℝ)) η k m z v α r).2
      constructor
      · rw [osfmLocalIter_succ_fst P center _ η k m z v α hrI, hstV]
        have hrew : vr - η • ((9 / 2 : ℝ) • vr - (4 : ℝ) • center +
              ((1 / 4 : ℝ) * αr + if (z ⟨r, hrI⟩).1 = 0 then (1 / 2 : ℝ) else -1 / 2) • e0 +
              (if k.1 = 0 then (1 / 4 : ℝ) else -1 / 4) • e1) =
            (1 - (9 / 2 : ℝ) * η) • vr + (4 * η) • center +
              (-(η * ((1 / 4 : ℝ) * αr +
                if (z ⟨r, hrI⟩).1 = 0 then (1 / 2 : ℝ) else -1 / 2))) • e0 +
              (-(η * (if k.1 = 0 then (1 / 4 : ℝ) else -1 / 4))) • e1 := by module
        rw [hrew]
        have h1 := norm_add_le ((1 - (9 / 2 : ℝ) * η) • vr + (4 * η) • center +
          (-(η * ((1 / 4 : ℝ) * αr + if (z ⟨r, hrI⟩).1 = 0 then (1 / 2 : ℝ) else -1 / 2))) • e0)
          ((-(η * (if k.1 = 0 then (1 / 4 : ℝ) else -1 / 4))) • e1)
        have h2 := norm_add_le ((1 - (9 / 2 : ℝ) * η) • vr + (4 * η) • center)
          ((-(η * ((1 / 4 : ℝ) * αr + if (z ⟨r, hrI⟩).1 = 0 then (1 / 2 : ℝ) else -1 / 2))) • e0)
        have h3 := norm_add_le ((1 - (9 / 2 : ℝ) * η) • vr) ((4 * η) • center)
        simp only [norm_smul, he0_norm, he1_norm, mul_one,
          Real.norm_of_nonneg (by linarith : 0 ≤ 1 - (9 / 2 : ℝ) * η),
          Real.norm_of_nonneg (by linarith : 0 ≤ 4 * η), Real.norm_eq_abs,
          abs_neg, abs_mul, abs_of_pos hη0] at h1 h2 h3
        have hb0 : |(1 / 4 : ℝ) * αr + if (z ⟨r, hrI⟩).1 = 0 then (1 / 2 : ℝ) else -1 / 2| ≤
            3 / 2 := by
          have ha := abs_le.mp hαr; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
        have hb1 : |if k.1 = 0 then (1 / 4 : ℝ) else (-1 / 4 : ℝ)| = 1 / 4 := by
          split_ifs <;> norm_num
        nlinarith
      · rw [osfmLocalIter_succ_snd P center _ η k m z v α hrI, hstA]
        have hid : αr + η * ((1 / 4 : ℝ) * (vr 0) - αr) =
            (1 - η) * αr + (η / 4) * (vr 0) := by ring
        rw [hid]
        have htri := abs_add_le ((1 - η) * αr) ((η / 4) * (vr 0))
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - η),
          abs_of_pos (by linarith : 0 < η / 4)] at htri
        have hv0 := hv0_le vr
        nlinarith
  have hball_prefix : ∀ (center : EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      ‖center‖ ≤ 4 → 0 < η → η ≤ 2 / 9 →
      ∀ {I : ℕ} (ωe : OsfmEpochSample P.K P.G₀ P.M I (Fin 2))
        (v : EuclideanSpace ℝ (Fin 2)) (α : ℝ),
        ‖v‖ ≤ 4 → |α| ≤ 4 → ∀ r ≤ P.K,
          ‖(P.osfmGroupPrefix center (2 * ((2 : NNReal) : ℝ)) η ωe v α r).1‖ ≤ 4 ∧
          |(P.osfmGroupPrefix center (2 * ((2 : NNReal) : ℝ)) η ωe v α r).2| ≤ 4 := by
    intro center η hc hη0 hη9 I ωe v α hv hα r
    induction r with
    | zero => intro _; rw [P.osfmGroupPrefix_zero]; exact ⟨hv, hα⟩
    | succ q ih =>
      intro hq
      have hqK : q < P.K := Nat.lt_of_succ_le hq
      obtain ⟨hvq, hαq⟩ := ih hqK.le
      rw [P.osfmGroupPrefix_succ_of_lt center _ η ωe v α hqK]
      dsimp only
      refine ⟨norm_avg_le _ ((ωe.1 ⟨q, hqK⟩).2) hA.hM1 fun m _ =>
        (hball_local center η hc hη0 hη9 ⟨q, hqK⟩ m _ _ _ hvq hαq I le_rfl).1, ?_⟩
      simpa only [Real.norm_eq_abs, smul_eq_mul] using
        norm_avg_le (E := ℝ) _ ((ωe.1 ⟨q, hqK⟩).2) hA.hM1 fun m _ => by
          simpa only [Real.norm_eq_abs] using
            (hball_local center η hc hη0 hη9 ⟨q, hqK⟩ m _ _ _ hvq hαq I le_rfl).2
  have hball_epoch : ∀ (center : EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      ‖center‖ ≤ 4 → 0 < η → η ≤ 2 / 9 →
      ∀ {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I (Fin 2))
        (v : EuclideanSpace ℝ (Fin 2)) (α : ℝ),
        ‖v‖ ≤ 4 → |α| ≤ 4 → ∀ e ≤ E,
          ‖(P.osfmEpochIter center (2 * ((2 : NNReal) : ℝ)) η ω v α e).1‖ ≤ 4 ∧
          |(P.osfmEpochIter center (2 * ((2 : NNReal) : ℝ)) η ω v α e).2| ≤ 4 := by
    intro center η hc hη0 hη9 E I ω v α hv hα e
    induction e with
    | zero => intro _; rw [P.osfmEpochIter_zero]; exact ⟨hv, hα⟩
    | succ r ih =>
      intro hr
      have hrE : r < E := Nat.lt_of_succ_le hr
      obtain ⟨hvr, hαr⟩ := ih hrE.le
      rw [P.osfmEpochIter_succ_of_lt center _ η ω v α hrE]
      dsimp only
      rw [P.osfmEpochStep_eq]
      exact hball_prefix center η hc hη0 hη9 (ω ⟨r, hrE⟩) _ _ hvr hαr P.K le_rfl
  have hball_grad : ∀ (center : EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      ‖center‖ ≤ 4 → 0 < η → η ≤ 2 / 9 →
      ∀ (E I : ℕ) (v : EuclideanSpace ℝ (Fin 2)) (α : ℝ),
        ‖v‖ ≤ 4 → |α| ≤ 4 →
        OsfmStageGradBound P center (2 * ((2 : NNReal) : ℝ)) η E I 36 v α := by
    intro center η hc hη0 hη9 E I v α hv hα
    refine ⟨by norm_num, fun ω e k m _ t => ?_, fun ω e k m _ t => ?_⟩
    · dsimp only
      rw [P.osfmClientIterate_eq]
      dsimp only
      have hep := hball_epoch center η hc hη0 hη9 ω v α hv hα e.1 e.2.le
      have hgrp := hball_prefix center η hc hη0 hη9 (ω e) _ _ hep.1 hep.2 k.1 k.2.le
      have hloc := hball_local center η hc hη0 hη9 k m ((ω e).2 k m) _ _ hgrp.1 hgrp.2 t.1 t.2.le
      set vst := (P.osfmLocalIter center (2 * ((2 : NNReal) : ℝ)) η k m ((ω e).2 k m)
        (P.osfmGroupPrefix center (2 * ((2 : NNReal) : ℝ)) η (ω e)
          (P.osfmEpochIter center (2 * ((2 : NNReal) : ℝ)) η ω v α e.1).1
          (P.osfmEpochIter center (2 * ((2 : NNReal) : ℝ)) η ω v α e.1).2 k.1).1
        (P.osfmGroupPrefix center (2 * ((2 : NNReal) : ℝ)) η (ω e)
          (P.osfmEpochIter center (2 * ((2 : NNReal) : ℝ)) η ω v α e.1).1
          (P.osfmEpochIter center (2 * ((2 : NNReal) : ℝ)) η ω v α e.1).2 k.1).2 t.1).1
      set αst := (P.osfmLocalIter center (2 * ((2 : NNReal) : ℝ)) η k m ((ω e).2 k m)
        (P.osfmGroupPrefix center (2 * ((2 : NNReal) : ℝ)) η (ω e)
          (P.osfmEpochIter center (2 * ((2 : NNReal) : ℝ)) η ω v α e.1).1
          (P.osfmEpochIter center (2 * ((2 : NNReal) : ℝ)) η ω v α e.1).2 k.1).1
        (P.osfmGroupPrefix center (2 * ((2 : NNReal) : ℝ)) η (ω e)
          (P.osfmEpochIter center (2 * ((2 : NNReal) : ℝ)) η ω v α e.1).1
          (P.osfmEpochIter center (2 * ((2 : NNReal) : ℝ)) η ω v α e.1).2 k.1).2 t.1).2
      rw [hstV]
      have htri1 := norm_add_le ((9 / 2 : ℝ) • vst - (4 : ℝ) • center +
        ((1 / 4 : ℝ) * αst + if ((ω e).2 k m t).1 = 0 then (1 / 2 : ℝ) else -1 / 2) • e0)
        ((if k.1 = 0 then (1 / 4 : ℝ) else -1 / 4) • e1)
      have htri2 := norm_add_le ((9 / 2 : ℝ) • vst - (4 : ℝ) • center)
        (((1 / 4 : ℝ) * αst + if ((ω e).2 k m t).1 = 0 then (1 / 2 : ℝ) else -1 / 2) • e0)
      have htri3 := norm_sub_le ((9 / 2 : ℝ) • vst) ((4 : ℝ) • center)
      simp only [norm_smul, he0_norm, he1_norm, mul_one,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 2),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        Real.norm_eq_abs] at htri1 htri2 htri3
      have hb0 : |(1 / 4 : ℝ) * αst + if ((ω e).2 k m t).1 = 0 then (1 / 2 : ℝ) else -1 / 2| ≤
          3 / 2 := by
        have ha := abs_le.mp hloc.2; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      have hb1 : |if k.1 = 0 then (1 / 4 : ℝ) else (-1 / 4 : ℝ)| = 1 / 4 := by
        split_ifs <;> norm_num
      have hle36 : ‖(9 / 2 : ℝ) • vst - (4 : ℝ) • center +
            ((1 / 4 : ℝ) * αst + if ((ω e).2 k m t).1 = 0 then (1 / 2 : ℝ) else -1 / 2) • e0 +
            (if k.1 = 0 then (1 / 4 : ℝ) else -1 / 4) • e1‖ ≤ 36 := by linarith [hloc.1]
      nlinarith [norm_nonneg ((9 / 2 : ℝ) • vst - (4 : ℝ) • center +
        ((1 / 4 : ℝ) * αst + if ((ω e).2 k m t).1 = 0 then (1 / 2 : ℝ) else -1 / 2) • e0 +
        (if k.1 = 0 then (1 / 4 : ℝ) else -1 / 4) • e1)]
    · dsimp only
      rw [P.osfmClientIterate_eq]
      dsimp only
      have hep := hball_epoch center η hc hη0 hη9 ω v α hv hα e.1 e.2.le
      have hgrp := hball_prefix center η hc hη0 hη9 (ω e) _ _ hep.1 hep.2 k.1 k.2.le
      have hloc := hball_local center η hc hη0 hη9 k m ((ω e).2 k m) _ _ hgrp.1 hgrp.2 t.1 t.2.le
      rw [hstA]
      have hv0 := abs_le.mp (le_trans (hv0_le _) hloc.1)
      have ha := abs_le.mp hloc.2
      nlinarith
  exact ⟨hball_epoch, hball_grad⟩

/-- **Non-degenerate `d = 2` joint witness for Minimax (Algorithms 1–2, Lemma 3/5, Theorem 1)**:
On `V = EuclideanSpace ℝ (Fin 2)` with `K = 2, G₀ = M = 2`, uniform 50/50 stochastic noise
(`σ = 1 > 0`), and non-constant primal envelope `φ(v) = (9/32) v₀² + (1/4) v₁²` (`φ(e₀) > φ(0)`):
1. `MinimaxAssumptions P 2 1 1 (1/2) 1` holds;
2. The ball `‖v‖ ≤ 4, |α| ≤ 4` is forward-invariant under OSFM for all `0 < η ≤ 2/9`, yielding a
   uniform `OsfmStageGradBound` (`G = 36`) across every stage of `cycpMinimaxPMF`;
3. Both `osfm_one_stage_fullGroup` and `cycpMinimax_convergence` (`thm:coda_plus`) are jointly
   inhabited at `ε = 1 / 10` starting from `v₀ = e₀` (`φ(v₀) > φ(0)`). -/
theorem minimax_joint_witness :
    ∃ (P : FederatedMinimaxObj (EuclideanSpace ℝ (Fin 2)) (Fin 2))
      (hA : MinimaxAssumptions P 2 1 1 (1 / 2) 1)
      (vStar v₀ : EuclideanSpace ℝ (Fin 2)) (α₀ : ℝ)
      (η₀ : ℝ) (Es Is : ℕ → ℕ) (S : ℕ),
      P.K = 2 ∧ P.G₀ = 2 ∧ P.M = 2 ∧ P.M = P.G₀ ∧
      IsMinOn P.phi Set.univ vStar ∧ P.phi vStar < P.phi v₀ ∧
      0 < η₀ ∧
      (∀ s < S, 1 ≤ Es s) ∧ (∀ s < S, 1 ≤ Is s) ∧
      let r := 2 * (1 / 2 : ℝ) / (cycpMinimaxCConst 2 1 + 2 * (1 / 2 : ℝ))
      let ηs := fun j : ℕ => η₀ * Real.exp (-(j : ℝ) * r)
      (∀ s < S, ηs s * (P.K : ℝ) * (Is s : ℝ) *
        (9 * ((2 : NNReal) : ℝ) + 9 * ((2 : NNReal) : ℝ) ^ 2 / 1) ≤ 1) ∧
      (∀ s < S, 212 ≤ ηs s * ((Es s : ℝ) * (P.K : ℝ) * (Is s : ℝ)) * 1) ∧
      (∀ s < S, (3 * ((2 : NNReal) : ℝ) ^ 2 / (2 * 1) + 3 * ((2 : NNReal) : ℝ) / 2) *
        36 * (ηs s) ^ 2 * (Is s : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * (36 : ℝ) ^ 2 ≤
        ηs s * (1 : ℝ) ^ 2 / (P.M : ℝ)) ∧
      (∀ s < S, ∀ st ∈ (P.cycpMinimaxPMF (2 * ((2 : NNReal) : ℝ)) ηs Es Is hA.hMG v₀ α₀ s).support,
        OsfmStageGradBound P st.1 (2 * ((2 : NNReal) : ℝ)) (ηs s) (Es s) (Is s) 36 st.1 st.2) ∧
      pmfExpInf (P.cycpMinimaxPMF (2 * ((2 : NNReal) : ℝ)) ηs Es Is hA.hMG v₀ α₀ S)
        (fun st => P.phi st.1 - P.phi vStar) ≤ 1 / 10 := by
  let P := minimaxWitnessObj
  obtain ⟨hA, hphi, _, _⟩ := minimaxWitnessObj_assumptions
  obtain ⟨hball_epoch, hball_grad⟩ := minimaxWitnessObj_ball_invariance
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp only [e0, PiLp.norm_single, norm_one]
  -- Construct concrete schedules `(η₀, Es, Is, S)` for `cycpMinimax_convergence` at `ε = 1 / 10`:
  let r : ℝ := 2 * (1 / 2 : ℝ) / (cycpMinimaxCConst 2 1 + 2 * (1 / 2 : ℝ))
  let η₀ : ℝ := 1 / 4000000
  let ηs : ℕ → ℝ := fun j => η₀ * Real.exp (-(j : ℝ) * r)
  let Is : ℕ → ℕ := fun _ => 1
  let Es : ℕ → ℕ := fun s => Nat.ceil (212 / (ηs s * 2)) + 1
  have hr_pos : 0 < r := by
    dsimp only [r]; rw [cycpMinimaxCConst_eq, cycpMinimaxLHat_eq]; norm_num
  have hηs_pos : ∀ s, 0 < ηs s := fun s => mul_pos (by positivity) (Real.exp_pos _)
  have hηs_le : ∀ s, ηs s ≤ η₀ := fun s => by
    have hexp : Real.exp (-(s : ℝ) * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) s])
    dsimp only [ηs, η₀]; linarith
  have hE1 : ∀ s, 1 ≤ Es s := fun s => by dsimp only [Es]; omega
  -- Support of `cycpMinimaxPMF` stays inside `‖v‖ ≤ 4 ∧ |α| ≤ 4` for all stages `s`:
  have hsupp_ball : ∀ s, ∀ st ∈ (P.cycpMinimaxPMF (2 * ((2 : NNReal) : ℝ)) ηs Es Is hA.hMG
      e0 0 s).support, ‖st.1‖ ≤ 4 ∧ |st.2| ≤ 4 := by
    intro s
    induction s with
    | zero =>
      intro st hst
      rw [P.cycpMinimaxPMF_zero, PMF.mem_support_pure_iff] at hst
      subst hst; simp only [he0_norm, abs_zero]; constructor <;> norm_num
    | succ k ih =>
      intro st hst
      rw [P.cycpMinimaxPMF_succ, PMF.mem_support_bind_iff] at hst
      obtain ⟨prev, hprev, hout⟩ := hst
      obtain ⟨hpv, hpα⟩ := ih prev hprev
      have hη9 : ηs k ≤ 2 / 9 := le_trans (hηs_le k) (by dsimp only [η₀]; norm_num)
      rw [P.osfmOutputPMF_eq, PMF.mem_support_map_iff] at hout
      obtain ⟨ω, _, rfl⟩ := hout
      rw [P.osfmAvgOutput_fst, P.osfmAvgOutput_snd]
      refine ⟨norm_avg_le _ (by simp only [Finset.card_univ, Fintype.card_fin]) (hE1 k)
        fun e _ => (hball_epoch prev.1 (ηs k) hpv (hηs_pos k) hη9 ω prev.1 prev.2 hpv hpα
          (e.1 + 1) e.2).1, ?_⟩
      simpa only [Real.norm_eq_abs, smul_eq_mul] using
        norm_avg_le (E := ℝ) _ (by simp only [Finset.card_univ, Fintype.card_fin]) (hE1 k)
          fun e _ => by
            simpa only [Real.norm_eq_abs] using
              (hball_epoch prev.1 (ηs k) hpv (hηs_pos k) hη9 ω prev.1 prev.2 hpv hpα
                (e.1 + 1) e.2).2
  -- Choose `S` via `cycpMinimax_stage_count_suffices`:
  let Δ₀ : ℝ := cycpMinimaxPotential P 2 1 0 e0 0
  let B : ℝ := (32 * η₀ * cycpMinimaxLHat 2 1 * (1 : ℝ) ^ 2 /
    ((cycpMinimaxCConst 2 1 + 2 * (1 / 2 : ℝ)) * (P.M : ℝ))) * Real.exp r
  let S : ℕ := max (Nat.ceil ((1 / r) * Real.log (2 * (Δ₀ + 1) / (1 / 10 : ℝ))))
    (Nat.ceil ((2 / r) * Real.log (4 * (B + 1) / (r * (1 / 10 : ℝ)))))
  have hvStar_min : IsMinOn P.phi Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := fun v _ => by
    change P.phi 0 ≤ P.phi v; rw [hphi, hphi]
    simp only [norm_zero, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero]
    positivity
  have hΔ₀_nn : 0 ≤ Δ₀ := cycpMinimaxPotential_nonneg hA hvStar_min e0 0
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; rw [cycpMinimaxLHat_eq, cycpMinimaxCConst_eq, cycpMinimaxLHat_eq]; positivity
  have hS_suff := cycpMinimax_stage_count_suffices hr_pos hΔ₀_nn hB_nn
    (by norm_num : (0 : ℝ) < 1 / 10)
    (S := S)
    (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_left _ _)))
    (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _)))
  have hstep_c : ∀ s < S, ηs s * (P.K : ℝ) * (Is s : ℝ) *
      (9 * ((2 : NNReal) : ℝ) + 9 * ((2 : NNReal) : ℝ) ^ 2 / 1) ≤ 1 := fun s _ => by
    have hle := hηs_le s
    simp only [P, minimaxWitnessObj, Is, Nat.cast_one, Nat.cast_ofNat, NNReal.coe_ofNat]
    dsimp only [η₀] at hle; linarith
  have hT_c : ∀ s < S, 212 ≤ ηs s * ((Es s : ℝ) * (P.K : ℝ) * (Is s : ℝ)) * 1 := fun s _ => by
    have h1 : 212 / (ηs s * 2) ≤ (Es s : ℝ) := by
      have hceil : 212 / (ηs s * 2) ≤ (Nat.ceil (212 / (ηs s * 2)) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (212 / (ηs s * 2)) : ℝ) ≤ (Es s : ℝ) := by
        dsimp only [Es]; push_cast; linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (by have := hηs_pos s; positivity : 0 ≤ ηs s * 2)
    rw [mul_div_cancel₀ _ (by have := hηs_pos s; positivity)] at hmul
    simp only [P, minimaxWitnessObj, Is, Nat.cast_one, Nat.cast_ofNat]; linarith
  have hdrift_c : ∀ s < S, (3 * ((2 : NNReal) : ℝ) ^ 2 / (2 * 1) + 3 * ((2 : NNReal) : ℝ) / 2) *
      36 * (ηs s) ^ 2 * (Is s : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * (36 : ℝ) ^ 2 ≤
      ηs s * (1 : ℝ) ^ 2 / (P.M : ℝ) := fun s _ => by
    have hle := hηs_le s
    have hpos := hηs_pos s
    simp only [P, minimaxWitnessObj, Is, Nat.cast_one, Nat.cast_ofNat, NNReal.coe_ofNat]
    dsimp only [η₀] at hle
    nlinarith
  have hG_c : ∀ s < S, ∀ st ∈ (P.cycpMinimaxPMF (2 * ((2 : NNReal) : ℝ)) ηs Es Is hA.hMG
      e0 0 s).support,
      OsfmStageGradBound P st.1 (2 * ((2 : NNReal) : ℝ)) (ηs s) (Es s) (Is s) 36 st.1 st.2 :=
    fun s _ st hst =>
      hball_grad st.1 (ηs s) (hsupp_ball s st hst).1 (hηs_pos s)
        (le_trans (hηs_le s) (by dsimp only [η₀]; norm_num)) (Es s) (Is s) st.1 st.2
        (hsupp_ball s st hst).1 (hsupp_ball s st hst).2
  have hconv := cycpMinimax_convergence hA rfl (by norm_num : (0 : ℝ) < 1 / 10) hvStar_min
    η₀ 36 (by positivity) Es Is e0 0 S (fun s _ => hE1 s) (fun _ _ => le_rfl)
    hstep_c hT_c hdrift_c hG_c hS_suff.1 hS_suff.2
  have hlt : P.phi 0 < P.phi e0 := by
    rw [hphi, hphi, norm_zero, he0_norm]
    simp only [PiLp.zero_apply, e0, PiLp.single_apply, ↓reduceIte]
    norm_num
  exact ⟨P, hA, 0, e0, 0, η₀, Es, Is, S, rfl, rfl, rfl, rfl, hvStar_min, hlt, by positivity,
    fun s _ => hE1 s, fun _ _ => le_rfl, hstep_c, hT_c, hdrift_c, hG_c, hconv⟩

/-- **Non-degenerate `d = 2` joint witness for Pairwise AUC (Algorithms 3–4, Theorems 2 & 3)**:
On `W = EuclideanSpace ℝ (Fin 2)` with `K = 2, G₀ = M = 2`, `ψ(a, b) = a + b`,
`h(w; z) = (1/4) √(1 + ‖w‖²) ± (1/16) w₀`, and heterogeneous non-degenerate client distributions
(`(3/4, 1/4)` on group 0 and `(1/4, 3/4)` on group 1):
1. `PairwiseAssumptions P 0 1 1 1 1 1` holds with non-constant `F(w) = (1/2) √(1 + ‖w‖²)`,
   strictly positive stochastic variance, and strictly nonzero client heterogeneity;
2. `SatisfiesPLOn {w | ‖w‖ ≤ 2} (1/10) P.globalObj (1/2)` holds on the ball `S = {w | ‖w‖ ≤ 2}`;
3. `S` is forward-invariant under OSFP for all `0 < η ≤ 1/2`, so every iterate of
   `cycpPairwisePMF` stays inside `S`;
4. Both `osfp_convergence_fullGroup` (`thm:fed_pairwise`) and `cycpPairwise_pl_convergence`
   (`thm:pairwise_PL`) are jointly inhabited starting from `w₀ = e₀` (`F(w₀) > 1/2`). -/
theorem pairwise_joint_witness :
    ∃ (P : FederatedPairwiseObj (EuclideanSpace ℝ (Fin 2)) (Fin 2))
      (hA : PairwiseAssumptions P 0 1 1 1 1 1)
      (S : Set (EuclideanSpace ℝ (Fin 2)))
      (ηs : ℕ → ℝ) (Es Is : ℕ → ℕ) (hE : ∀ s, 1 ≤ Es s)
      (w₀ : EuclideanSpace ℝ (Fin 2)),
      P.K = 2 ∧ P.G₀ = 2 ∧ P.M = 2 ∧ P.M = P.G₀ ∧
      (∀ w, (1 / 2 : ℝ) ≤ P.globalObj w) ∧ (1 / 2 : ℝ) < P.globalObj w₀ ∧
      SatisfiesPLOn S (1 / 10) P.globalObj (1 / 2) ∧
      (∀ s < 2, ∀ w ∈ (P.cycpPairwisePMF ηs Es Is hE hA.hMG w₀ s).support,
        ∀ ω : Fin (Es s + 1) → OsfpEpochSample P.K P.G₀ P.M (Is s) (Fin 2),
        ∀ e : Fin (Es s), P.osfpEpochIter (ηs s) ω w e.1 ∈ S) ∧
      pmfExpInf (P.cycpPairwisePMF ηs Es Is hE hA.hMG w₀ 2)
        (fun w => P.globalObj w - 1 / 2) ≤ (1 : ℝ) / 2 ^ 2 ∧
      pmfExpInf (P.cycpPairwisePMF ηs Es Is hE hA.hMG w₀ 2)
        (fun w => ‖gradient P.globalObj w‖ ^ 2) ≤
        2 * pairwiseSmoothConst 0 1 1 1 * ((1 : ℝ) / 2 ^ 2) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp only [e0, PiLp.norm_single, norm_one]
  have he0_inner : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪e0, w⟫ = w 0 := fun w => by
    simp only [e0, EuclideanSpace.inner_single_left, one_mul, starRingEnd_apply, star_trivial]
  let p0 : PMF (Fin 2) := ⟨fun z => if z.1 = 0 then (3 / 4 : ENNReal) else 1 / 4, by
    convert hasSum_fintype (fun z : Fin 2 => if z.1 = 0 then (3 / 4 : ENNReal) else 1 / 4) using 1
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    rw [← ENNReal.add_div]; norm_num
    exact (ENNReal.div_self (by norm_num) (by norm_num)).symm⟩
  let p1 : PMF (Fin 2) := ⟨fun z => if z.1 = 0 then (1 / 4 : ENNReal) else 3 / 4, by
    convert hasSum_fintype (fun z : Fin 2 => if z.1 = 0 then (1 / 4 : ENNReal) else 3 / 4) using 1
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    rw [← ENNReal.add_div]; norm_num
    exact (ENNReal.div_self (by norm_num) (by norm_num)).symm⟩
  have hp0_exp : ∀ f : Fin 2 → ℝ, pmfExp p0 f = (3 / 4 : ℝ) * f 0 + (1 / 4 : ℝ) * f 1 := fun f => by
    rw [pmfExp_eq_sum, Fin.sum_univ_two]
    change (3 / 4 : ENNReal).toReal * f 0 + (1 / 4 : ENNReal).toReal * f 1 = _
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  have hp1_exp : ∀ f : Fin 2 → ℝ, pmfExp p1 f = (1 / 4 : ℝ) * f 0 + (3 / 4 : ℝ) * f 1 := fun f => by
    rw [pmfExp_eq_sum, Fin.sum_univ_two]
    change (1 / 4 : ENNReal).toReal * f 0 + (3 / 4 : ENNReal).toReal * f 1 = _
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  have hp0_vec : ∀ f : Fin 2 → EuclideanSpace ℝ (Fin 2),
      pmfExpVec p0 f = (3 / 4 : ℝ) • f 0 + (1 / 4 : ℝ) • f 1 := fun f => by
    rw [pmfExpVec_eq_sum, Fin.sum_univ_two]
    change (3 / 4 : ENNReal).toReal • f 0 + (1 / 4 : ENNReal).toReal • f 1 = _
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  have hp1_vec : ∀ f : Fin 2 → EuclideanSpace ℝ (Fin 2),
      pmfExpVec p1 f = (1 / 4 : ℝ) • f 0 + (3 / 4 : ℝ) • f 1 := fun f => by
    rw [pmfExpVec_eq_sum, Fin.sum_univ_two]
    change (1 / 4 : ENNReal).toReal • f 0 + (3 / 4 : ENNReal).toReal • f 1 = _
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  let P : FederatedPairwiseObj (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
    { K := 2, G₀ := 2, M := 2
      posDist := fun k _ => if k.1 = 0 then p0 else p1
      negDist := fun k _ => if k.1 = 0 then p0 else p1
      ψ := fun a b => a + b
      h := fun w z =>
        (1 / 4 : ℝ) * Real.sqrt (1 + ‖w‖ ^ 2) +
          (if z.1 = 0 then (1 / 16 : ℝ) else (-1 / 16 : ℝ)) * (w 0) }
  have hψ1 : ∀ a b, P.ψGrad1 a b = 1 := fun a b => by
    rw [P.ψGrad1_eq]; exact ((hasDerivAt_id' a).add_const b).deriv
  have hψ2 : ∀ a b, P.ψGrad2 a b = 1 := fun a b => by
    rw [P.ψGrad2_eq]; exact ((hasDerivAt_id' b).const_add a).deriv
  have hh_grad : ∀ z w, HasGradientAt (fun u => P.h u z)
      (((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w +
        (if z.1 = 0 then (1 / 16 : ℝ) else (-1 / 16 : ℝ)) • e0) w := fun z w => by
    have h1 := hasGradientAt_const_mul (1 / 4 : ℝ) (hasGradientAt_sqrt_one_add_norm_sq w)
    have h2 : HasGradientAt (fun u => (if z.1 = 0 then (1 / 16 : ℝ) else -1 / 16) * ⟪e0, u⟫)
        ((if z.1 = 0 then (1 / 16 : ℝ) else -1 / 16) • e0) w := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hlin : HasFDerivAt (fun u => ⟪e0, u⟫) (InnerProductSpace.toDual ℝ _ e0) w :=
        (InnerProductSpace.toDual ℝ _ e0).hasFDerivAt
      simpa only [map_smul] using hlin.const_mul (if z.1 = 0 then (1 / 16 : ℝ) else -1 / 16)
    have hsum := hasGradientAt_add h1 h2
    convert hsum using 1
    · ext u; rw [he0_inner]
    · rw [smul_smul]
  have hhGrad : ∀ w z, P.hGrad w z =
      (((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w +
        (if z.1 = 0 then (1 / 16 : ℝ) else (-1 / 16 : ℝ)) • e0) := fun w z => by
    rw [P.hGrad_eq]; exact (hh_grad z w).gradient
  have hG1_eq : ∀ w₁ z₁ w₂ z₂, P.G1 w₁ z₁ w₂ z₂ = P.hGrad w₁ z₁ := fun w₁ z₁ w₂ z₂ => by
    rw [P.G1_eq, P.G1Score_eq, hψ1, one_smul]
  have hG2_eq : ∀ w₁ z₁ w₂ z₂, P.G2 w₁ z₁ w₂ z₂ = P.hGrad w₂ z₂ := fun w₁ z₁ w₂ z₂ => by
    rw [P.G2_eq, P.G2Score_eq, hψ2, one_smul]
  have hG1S_eq : ∀ w z₁ s₂, P.G1Score w z₁ s₂ = P.hGrad w z₁ := fun w z₁ s₂ => by
    rw [P.G1Score_eq, hψ1, one_smul]
  have hG2S_eq : ∀ s₁ w z₂, P.G2Score s₁ w z₂ = P.hGrad w z₂ := fun s₁ w z₂ => by
    rw [P.G2Score_eq, hψ2, one_smul]
  have havg_h : ∀ w, (((2 : ℝ) * 2)⁻¹) * ∑ k : Fin 2, ∑ m : Fin 2,
      pmfExp (P.posDist k m) (fun z => P.h w z) = (1 / 4 : ℝ) * Real.sqrt (1 + ‖w‖ ^ 2) :=
    fun w => by
    simp only [Fin.sum_univ_two, P, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, hp0_exp,
      hp1_exp]
    ring
  have hglob : ∀ w, P.globalObj w = (1 / 2 : ℝ) * Real.sqrt (1 + ‖w‖ ^ 2) := fun w => by
    rw [P.globalObj_eq]
    have hinner : ∀ z₁ : Fin 2,
        (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
          pmfExp (P.negDist k₂ m₂) (fun z₂ => P.ψ (P.h w z₁) (P.h w z₂)) =
        P.h w z₁ + (1 / 4 : ℝ) * Real.sqrt (1 + ‖w‖ ^ 2) := fun z₁ => by
      have hsplit : ∀ k₂ m₂, pmfExp (P.negDist k₂ m₂) (fun z₂ => P.h w z₁ + P.h w z₂) =
          P.h w z₁ + pmfExp (P.negDist k₂ m₂) (fun z₂ => P.h w z₂) := fun k₂ m₂ => by
        rw [pmfExp_add, pmfExp_const]
      change (((2 : ℝ) * 2)⁻¹) * ∑ k₂ : Fin 2, ∑ m₂ : Fin 2,
        pmfExp (P.negDist k₂ m₂) (fun z₂ => P.h w z₁ + P.h w z₂) = _
      simp_rw [hsplit]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add]
      have hneg : (((2 : ℝ) * 2)⁻¹) * ∑ k₂ : Fin 2, ∑ m₂ : Fin 2,
          pmfExp (P.negDist k₂ m₂) (fun z₂ => P.h w z₂) =
          (1 / 4 : ℝ) * Real.sqrt (1 + ‖w‖ ^ 2) := havg_h w
      rw [hneg]; ring
    simp_rw [hinner, pmfExp_add, pmfExp_const]
    have hK2 : (P.K : ℝ) = 2 := by simp only [P, Nat.cast_ofNat]
    rw [hK2]
    change (((2 : ℝ) * 2)⁻¹) * ∑ k₁ : Fin 2, ∑ m₁ : Fin 2,
      (pmfExp (P.posDist k₁ m₁) (fun z₁ => P.h w z₁) + (1 / 4 : ℝ) * Real.sqrt (1 + ‖w‖ ^ 2)) = _
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add]
    rw [havg_h w]; ring
  have hglob_grad : ∀ w, gradient P.globalObj w =
      ((1 / 2 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w := fun w => by
    have hfun : P.globalObj = fun u => (1 / 2 : ℝ) * Real.sqrt (1 + ‖u‖ ^ 2) := funext hglob
    rw [hfun]
    have hg := hasGradientAt_const_mul (1 / 2 : ℝ) (hasGradientAt_sqrt_one_add_norm_sq w)
    rw [smul_smul] at hg
    exact hg.gradient
  have hd1 : ∀ k m w, P.delta1 k m w =
      ((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w +
        (if k.1 = 0 then (1 / 32 : ℝ) else (-1 / 32 : ℝ)) • e0 := fun k m w => by
    rw [P.delta1_eq]
    simp_rw [hG1_eq, pmfExpVec_const]
    have havg1 : ∀ z₁, (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ _k₂ : Fin P.K, ∑ _m₂ : Fin P.G₀,
        P.hGrad w z₁ = P.hGrad w z₁ := fun z₁ => by
      simp only [P, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
    simp_rw [havg1]
    change pmfExpVec (if k.1 = 0 then p0 else p1) (fun z₁ => P.hGrad w z₁) = _
    split_ifs <;> simp only [hp0_vec, hp1_vec, hhGrad, Fin.val_zero, Fin.val_one, ↓reduceIte,
      one_ne_zero] <;> module
  have hd2 : ∀ k m w, P.delta2 k m w = P.delta1 k m w := fun k m w => by
    rw [P.delta2_eq, hd1]
    simp_rw [hG2_eq, pmfExpVec_const]
    have havg1 : ∀ z₂, (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ _k₁ : Fin P.K, ∑ _m₁ : Fin P.G₀,
        P.hGrad w z₂ = P.hGrad w z₂ := fun z₂ => by
      simp only [P, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
    simp_rw [havg1]
    change pmfExpVec (if k.1 = 0 then p0 else p1) (fun z₂ => P.hGrad w z₂) = _
    split_ifs <;> simp only [hp0_vec, hp1_vec, hhGrad, Fin.val_zero, Fin.val_one, ↓reduceIte,
      one_ne_zero] <;> module
  have hA : PairwiseAssumptions P 0 1 1 1 1 1 := by
    refine
      { hK := by decide, hM1 := by decide, hMG := le_rfl
        hCψ_nonneg := by norm_num, hCh_nonneg := by norm_num
        hσ_nonneg := by norm_num, hD_nonneg := by norm_num
        ψ_diff := differentiable_fst.add differentiable_snd
        ψGrad1_lip := fun _ _ _ _ => by rw [hψ1, hψ1, sub_self, abs_zero]; simp
        ψGrad2_lip := fun _ _ _ _ => by rw [hψ2, hψ2, sub_self, abs_zero]; simp
        ψGrad1_bdd := fun _ _ => by rw [hψ1]; norm_num
        ψGrad2_bdd := fun _ _ => by rw [hψ2]; norm_num
        h_diff := fun z w => (hh_grad z w).differentiableAt
        hGrad_lip := fun z w₁ w₂ => by
          rw [hhGrad, hhGrad]
          have hsub : (((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w₁‖ ^ 2))⁻¹) • w₁ +
                (if z.1 = 0 then (1 / 16 : ℝ) else -1 / 16) • e0) -
              (((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w₂‖ ^ 2))⁻¹) • w₂ +
                (if z.1 = 0 then (1 / 16 : ℝ) else -1 / 16) • e0) =
              (1 / 4 : ℝ) • ((Real.sqrt (1 + ‖w₁‖ ^ 2))⁻¹ • w₁ -
                (Real.sqrt (1 + ‖w₂‖ ^ 2))⁻¹ • w₂) := by
            rw [smul_sub, smul_smul, smul_smul]; abel
          rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
          simp only [NNReal.coe_one, one_mul]
          linarith [norm_inv_sqrt_smul_sub_le w₁ w₂, norm_nonneg (w₁ - w₂)]
        hGrad_bdd := fun z w => by
          rw [hhGrad]
          have htri := norm_add_le (((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w)
            ((if z.1 = 0 then (1 / 16 : ℝ) else -1 / 16) • e0)
          rw [norm_smul, norm_smul, he0_norm, mul_one,
            Real.norm_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹),
            Real.norm_eq_abs] at htri
          have hw_le : (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ * ‖w‖ ≤ 1 := by
            rw [inv_mul_eq_div, div_le_one (by positivity)]
            calc ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
              _ ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
          have hs : |if z.1 = 0 then (1 / 16 : ℝ) else -1 / 16| = 1 / 16 := by
            split_ifs <;> norm_num
          linarith
        var_G1 := fun k m w => by
          simp_rw [hG1_eq, hd1]
          have hpt : ∀ z₁ : Fin 2, ‖P.hGrad w z₁ -
              (((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w +
                (if k.1 = 0 then (1 / 32 : ℝ) else -1 / 32) • e0)‖ ^ 2 ≤ 1 := fun z₁ => by
            rw [hhGrad]
            have hsub : (((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w +
                  (if z₁.1 = 0 then (1 / 16 : ℝ) else -1 / 16) • e0) -
                (((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w +
                  (if k.1 = 0 then (1 / 32 : ℝ) else -1 / 32) • e0) =
                ((if z₁.1 = 0 then (1 / 16 : ℝ) else -1 / 16) -
                  (if k.1 = 0 then (1 / 32 : ℝ) else -1 / 32)) • e0 := by
              rw [sub_smul]; abel
            rw [hsub, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs]
            split_ifs <;> norm_num
          have h1 : pmfExp (P.posDist k m) (fun z₁ => (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) *
              ∑ _k₂ : Fin P.K, ∑ _m₂ : Fin P.G₀,
                pmfExp (P.negDist _k₂ _m₂) (fun _z₂ => ‖P.hGrad w z₁ -
                  (((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w +
                    (if k.1 = 0 then (1 / 32 : ℝ) else -1 / 32) • e0)‖ ^ 2)) ≤ 1 := by
            refine le_trans (pmfExp_mono _ fun z₁ => ?_) (by rw [pmfExp_const])
            have hK2 : (P.K : ℝ) = 2 := by simp only [P, Nat.cast_ofNat]
            rw [hK2]
            change (((2 : ℝ) * 2)⁻¹) * ∑ _k₂ : Fin 2, ∑ _m₂ : Fin 2,
              pmfExp (P.negDist _k₂ _m₂) _ ≤ 1
            simp only [pmfExp_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            linarith [hpt z₁]
          linarith
        var_G2 := fun k m w => by
          simp_rw [hG2_eq, hd2, hd1]
          have hpt : ∀ z₂ : Fin 2, ‖P.hGrad w z₂ -
              (((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w +
                (if k.1 = 0 then (1 / 32 : ℝ) else -1 / 32) • e0)‖ ^ 2 ≤ 1 := fun z₂ => by
            rw [hhGrad]
            have hsub : (((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w +
                  (if z₂.1 = 0 then (1 / 16 : ℝ) else -1 / 16) • e0) -
                (((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w +
                  (if k.1 = 0 then (1 / 32 : ℝ) else -1 / 32) • e0) =
                ((if z₂.1 = 0 then (1 / 16 : ℝ) else -1 / 16) -
                  (if k.1 = 0 then (1 / 32 : ℝ) else -1 / 32)) • e0 := by
              rw [sub_smul]; abel
            rw [hsub, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs]
            split_ifs <;> norm_num
          have h1 : pmfExp (P.negDist k m) (fun z₂ => (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) *
              ∑ _k₁ : Fin P.K, ∑ _m₁ : Fin P.G₀,
                pmfExp (P.posDist _k₁ _m₁) (fun _z₁ => ‖P.hGrad w z₂ -
                  (((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w +
                    (if k.1 = 0 then (1 / 32 : ℝ) else -1 / 32) • e0)‖ ^ 2)) ≤ 1 := by
            refine le_trans (pmfExp_mono _ fun z₂ => ?_) (by rw [pmfExp_const])
            have hK2 : (P.K : ℝ) = 2 := by simp only [P, Nat.cast_ofNat]
            rw [hK2]
            change (((2 : ℝ) * 2)⁻¹) * ∑ _k₁ : Fin 2, ∑ _m₁ : Fin 2,
              pmfExp (P.posDist _k₁ _m₁) _ ≤ 1
            simp only [pmfExp_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            linarith [hpt z₂]
          linarith
        hetero := fun k m w => by
          rw [P.clientGrad_eq, hd2, hd1, hglob_grad]
          have hsub : (((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w +
                (if k.1 = 0 then (1 / 32 : ℝ) else -1 / 32) • e0) +
              (((1 / 4 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w +
                (if k.1 = 0 then (1 / 32 : ℝ) else -1 / 32) • e0) -
              ((1 / 2 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) • w =
              (if k.1 = 0 then (1 / 16 : ℝ) else -1 / 16) • e0 := by
            split_ifs <;> module
          rw [hsub, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs]
          split_ifs <;> norm_num }
  -- `SatisfiesPLOn` on the ball `S = {w | ‖w‖ ≤ 2}`:
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {w | ‖w‖ ≤ 2}
  have hPL : SatisfiesPLOn S (1 / 10) P.globalObj (1 / 2) := satisfiesPLOn_iff.mpr fun w hw => by
    rw [hglob, hglob_grad, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹),
      mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖w‖ ^ 2)]
    set r : ℝ := Real.sqrt (1 + ‖w‖ ^ 2)
    have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖w‖])
    have hr2 : r ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hr5 : 1 + ‖w‖ ^ 2 ≤ 5 := by
      have hw' : ‖w‖ ≤ 2 := hw
      nlinarith [norm_nonneg w]
    have hdiff : r - 1 ≤ ‖w‖ ^ 2 / 2 := by nlinarith
    have hinv5 : (1 / 5 : ℝ) ≤ (1 + ‖w‖ ^ 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by positivity)]; linarith
    nlinarith [sq_nonneg ‖w‖]
  -- Forward invariance of `S = {w | ‖w‖ ≤ 2}` for all `0 < η ≤ 1 / 2`:
  have hball_local : ∀ (η : ℝ), 0 < η → η ≤ 1 / 2 →
      ∀ {I : ℕ} (k : Fin P.K) (j : Fin P.M) (m : Fin P.G₀) (z₁ z₂ : Fin I → Fin 2)
        (buf₁ buf₂ : OsfpSlot P.K P.M I → ℝ) (π₁ π₂ : Equiv.Perm (OsfpSlot P.K P.M I))
        (w : EuclideanSpace ℝ (Fin 2)), ‖w‖ ≤ 2 → ∀ t ≤ I,
          ‖P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w t‖ ≤ 2 := by
    intro η hη0 hη2 I k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w hw t
    induction t with
    | zero => intro _; rw [osfpLocalIter_zero]; exact hw
    | succ r ih =>
      intro hr
      have hrI : r < I := Nat.lt_of_succ_le hr
      have hwr := ih hrI.le
      rw [osfpLocalIter_succ P η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w hrI]
      dsimp only
      rw [hG1S_eq, hG2S_eq, hhGrad, hhGrad]
      set wr := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w r
      set sq := Real.sqrt (1 + ‖wr‖ ^ 2)
      let c : ℝ := (if (z₁ ⟨r, hrI⟩).1 = 0 then (1 / 16 : ℝ) else -1 / 16) +
        (if (z₂ ⟨r, hrI⟩).1 = 0 then (1 / 16 : ℝ) else -1 / 16)
      have hrew : wr - η • ((((1 / 4 : ℝ) * sq⁻¹) • wr +
            (if (z₁ ⟨r, hrI⟩).1 = 0 then (1 / 16 : ℝ) else -1 / 16) • e0) +
          (((1 / 4 : ℝ) * sq⁻¹) • wr +
            (if (z₂ ⟨r, hrI⟩).1 = 0 then (1 / 16 : ℝ) else -1 / 16) • e0)) =
          (1 - η * (1 / 2 : ℝ) * sq⁻¹) • wr + (-(η * c)) • e0 := by
        dsimp only [c]; module
      rw [hrew]
      have hsq1 : 1 ≤ sq := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖wr‖])
      have hfac_nn : 0 ≤ 1 - η * (1 / 2 : ℝ) * sq⁻¹ := by
        have : sq⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq1
        nlinarith
      have hc_le : |c| ≤ 1 / 8 := by dsimp only [c]; split_ifs <;> norm_num
      have htri := norm_add_le ((1 - η * (1 / 2 : ℝ) * sq⁻¹) • wr) ((-(η * c)) • e0)
      rw [norm_smul, norm_smul, he0_norm, mul_one, Real.norm_of_nonneg hfac_nn,
        Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hη0] at htri
      by_cases hw1 : ‖wr‖ ≤ 1
      · have hle1 : 1 - η * (1 / 2 : ℝ) * sq⁻¹ ≤ 1 := by
          have : 0 ≤ η * (1 / 2 : ℝ) * sq⁻¹ := by positivity
          linarith
        nlinarith [norm_nonneg wr]
      · push Not at hw1
        have hsq3 : sq ≤ 3 := by
          have h9 : (3 : ℝ) ^ 2 = 9 := by norm_num
          have h3 : (3 : ℝ) = Real.sqrt 9 := by rw [← h9, Real.sqrt_sq (by norm_num)]
          rw [h3]
          exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg wr])
        have hinv3 : (1 / 3 : ℝ) ≤ sq⁻¹ := by
          rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith
        nlinarith [norm_nonneg wr]
  have hball_prefix : ∀ (η : ℝ), 0 < η → η ≤ 1 / 2 →
      ∀ {I : ℕ} (ωe : OsfpEpochSample P.K P.G₀ P.M I (Fin 2))
        (buf₁ buf₂ : OsfpSlot P.K P.M I → ℝ) (w : EuclideanSpace ℝ (Fin 2)),
        ‖w‖ ≤ 2 → ∀ r ≤ P.K, ‖P.osfpGroupPrefix η ωe buf₁ buf₂ w r‖ ≤ 2 := by
    intro η hη0 hη2 I ωe buf₁ buf₂ w hw r
    induction r with
    | zero => intro _; rw [osfpGroupPrefix_zero P η hA.hM1]; exact hw
    | succ q ih =>
      intro hq
      have hqK : q < P.K := Nat.lt_of_succ_le hq
      rw [osfpGroupPrefix_succ P η hA.hM1 ωe buf₁ buf₂ w hqK]
      exact norm_avg_le _ (by simp only [Finset.card_univ, Fintype.card_fin]) hA.hM1
        fun j _ => hball_local η hη0 hη2 ⟨q, hqK⟩ j _ _ _ buf₁ buf₂ ωe.π₁ ωe.π₂ _ (ih hqK.le) I
          le_rfl
  have hball_epoch : ∀ (η : ℝ), 0 < η → η ≤ 1 / 2 →
      ∀ {E I : ℕ} (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I (Fin 2))
        (w : EuclideanSpace ℝ (Fin 2)), ‖w‖ ≤ 2 → ∀ e ≤ E,
          ‖P.osfpEpochIter η ω w e‖ ≤ 2 := by
    intro η hη0 hη2 E I ω w hw e
    induction e with
    | zero => intro _; rw [P.osfpEpochIter_eq, P.osfpEpochState_zero]; exact hw
    | succ r ih =>
      intro hr
      have hrE : r < E := Nat.lt_of_succ_le hr
      rw [P.osfpEpochIter_eq, P.osfpEpochState_succ_of_lt η ω w hrE]
      dsimp only
      rw [← P.osfpEpochIter_eq]
      exact hball_prefix η hη0 hη2 (ω ⟨r + 1, Nat.succ_lt_succ hrE⟩)
        (P.osfpEpochState η ω w r).2.1 (P.osfpEpochState η ω w r).2.2
        (P.osfpEpochIter η ω w r) (ih hrE.le) P.K le_rfl
  -- Instantiate Algorithm 4 (`cycpPairwise_pl_convergence`) with `Stages = 2`:
  let ηs : ℕ → ℝ := fun s => (1 / 100000 : ℝ) / 2 ^ s
  let Is : ℕ → ℕ := fun _ => 1
  let Es : ℕ → ℕ := fun s => Nat.ceil (24 / ((1 / 10 : ℝ) * ηs s * 1 * 2)) + 1
  have hE : ∀ s, 1 ≤ Es s := fun s => by dsimp only [Es]; omega
  have hη_pos : ∀ s, 0 < ηs s := fun s => by dsimp only [ηs]; positivity
  have hη_le : ∀ s, ηs s ≤ 1 / 100000 := fun s => by
    dsimp only [ηs]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    exact div_le_self (by norm_num) h2
  have hsupp : ∀ s, ∀ w ∈ (P.cycpPairwisePMF ηs Es Is hE hA.hMG e0 s).support, ‖w‖ ≤ 2 := by
    intro s
    induction s with
    | zero =>
      intro w hw
      rw [P.cycpPairwisePMF_zero, PMF.mem_support_pure_iff] at hw
      subst hw; rw [he0_norm]; norm_num
    | succ k ih =>
      intro w hw
      rw [P.cycpPairwisePMF_succ, PMF.mem_support_bind_iff] at hw
      obtain ⟨prev, hprev, hout⟩ := hw
      have hp2 := ih prev hprev
      rw [P.osfpRandOutputPMF_eq] at hout
      rw [PMF.mem_support_bind_iff] at hout
      obtain ⟨ω, _, hmap⟩ := hout
      rw [PMF.mem_support_map_iff] at hmap
      obtain ⟨e, _, rfl⟩ := hmap
      exact hball_epoch (ηs k) (hη_pos k) (le_trans (hη_le k) (by norm_num)) ω prev hp2 e.1 e.2.le
  have hmin : ∀ w, (1 / 2 : ℝ) ≤ P.globalObj w := fun w => by
    rw [hglob]
    have h1 : 1 ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖w‖])
    linarith
  have hΔ₀ : P.globalObj e0 - 1 / 2 ≤ 1 := by
    rw [hglob]
    have hsq2 : Real.sqrt (1 + ‖e0‖ ^ 2) ≤ 2 := by
      rw [he0_norm]
      have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
      have h2 : (2 : ℝ) = Real.sqrt 4 := by rw [← h4, Real.sqrt_sq (by norm_num)]
      rw [h2]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hlt : (1 / 2 : ℝ) < P.globalObj e0 := by
    rw [hglob]
    have hsq2 : 1 < Real.sqrt (1 + ‖e0‖ ^ 2) := by
      rw [he0_norm]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hS_traj : ∀ s < 2, ∀ w ∈ (P.cycpPairwisePMF ηs Es Is hE hA.hMG e0 s).support,
      ∀ ω : Fin (Es s + 1) → OsfpEpochSample P.K P.G₀ P.M (Is s) (Fin 2),
      ∀ e : Fin (Es s), P.osfpEpochIter (ηs s) ω w e.1 ∈ S := fun s _ w hw ω e =>
    hball_epoch (ηs s) (hη_pos s) (le_trans (hη_le s) (by norm_num)) ω w (hsupp s w hw) e.1 e.2.le
  have hLF : pairwiseSmoothConst 0 1 1 1 = 2 := by rw [pairwiseSmoothConst_eq]; norm_num
  have hconv := cycpPairwise_pl_convergence hA rfl (by norm_num : (0 : ℝ) < 1 / 10) hmin hPL
    ηs Es Is hE (fun _ => le_rfl) hη_pos e0 hΔ₀ 2 hS_traj
    (fun s _ => by rw [hLF]; simp only [P, Is, Nat.cast_one, Nat.cast_ofNat]; linarith [hη_le s])
    (fun s _ => by
      have h1 : 24 / ((1 / 10 : ℝ) * ηs s * 1 * 2) ≤ (Es s : ℝ) := by
        have hceil := Nat.le_ceil (24 / ((1 / 10 : ℝ) * ηs s * 1 * 2))
        have hle : (Nat.ceil (24 / ((1 / 10 : ℝ) * ηs s * 1 * 2)) : ℝ) ≤ (Es s : ℝ) := by
          dsimp only [Es]; push_cast; linarith
        linarith
      have hm := mul_le_mul_of_nonneg_left h1
        (by have := hη_pos s; positivity : 0 ≤ (1 / 10 : ℝ) * ηs s * 1 * 2)
      rw [mul_div_cancel₀ _ (by have := hη_pos s; positivity)] at hm
      simp only [P, Is, Nat.cast_one, Nat.cast_ofNat]; linarith)
    (fun s _ => by
      rw [hLF]
      simp only [P, Is, Nat.cast_one, Nat.cast_ofNat, ηs]
      have h2s : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
      have h2p : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      have h2sq : ((2 : ℝ) ^ s) ^ 2 = (2 : ℝ) ^ s * (2 : ℝ) ^ s := by ring
      rw [div_pow, h2sq]
      have hinv : (1 / (100000 : ℝ)) ^ 2 / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) ≤
          (1 / (100000 : ℝ)) ^ 2 / (2 : ℝ) ^ s :=
        div_le_div_of_nonneg_left (by positivity) h2p (by nlinarith)
      have hmul := mul_le_mul_of_nonneg_left hinv
        (by norm_num : (0 : ℝ) ≤ 256 * 2 ^ 2 * 1 ^ 2 * 2 ^ 2 * (1 ^ 2 + 4 * 1 ^ 2) / (1 / 10))
      have hring : 256 * (2 : ℝ) ^ 2 * ((1 / 100000) ^ 2 / ((2 : ℝ) ^ s * (2 : ℝ) ^ s)) *
            1 ^ 2 * 2 ^ 2 * (1 ^ 2 + 4 * 1 ^ 2) / (1 / 10) =
          (256 * 2 ^ 2 * 1 ^ 2 * 2 ^ 2 * (1 ^ 2 + 4 * 1 ^ 2) / (1 / 10)) *
            ((1 / 100000) ^ 2 / ((2 : ℝ) ^ s * (2 : ℝ) ^ s)) := by ring
      rw [hring]
      have hnum : (256 * (2 : ℝ) ^ 2 * 1 ^ 2 * 2 ^ 2 * (1 ^ 2 + 4 * 1 ^ 2) / (1 / 10)) *
            ((1 / 100000) ^ 2 / (2 : ℝ) ^ s) ≤ (1 / 6) * (1 / 2 ^ s) := by
        have hrew : (256 * (2 : ℝ) ^ 2 * 1 ^ 2 * 2 ^ 2 * (1 ^ 2 + 4 * 1 ^ 2) / (1 / 10)) *
              ((1 / 100000) ^ 2 / (2 : ℝ) ^ s) =
            ((256 * (2 : ℝ) ^ 2 * 1 ^ 2 * 2 ^ 2 * (1 ^ 2 + 4 * 1 ^ 2) / (1 / 10)) *
              (1 / 100000) ^ 2) * (1 / (2 : ℝ) ^ s) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith)
    (fun s _ => by
      rw [hLF]
      simp only [P, Nat.cast_ofNat, ηs]
      have h2p : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      have hring : 512 * (2 : ℝ) * (1 / 100000 / 2 ^ s) * 1 ^ 2 / (1 / 10 * 2) =
          (512 * 2 * (1 / 100000) / (1 / 10 * 2)) * (1 / 2 ^ s) := by ring
      rw [hring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  exact ⟨P, hA, S, ηs, Es, Is, hE, e0, rfl, rfl, rfl, rfl, hmin, hlt, hPL, hS_traj,
    hconv.1, hconv.2⟩

end JointWitnesses

end Papers.arxiv_2601_01649
