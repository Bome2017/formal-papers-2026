module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.FiveRankOne

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp Five-Letter Order-Preserving Models

Proofs of the rank-one five-letter bound in terms of primitive relation mass
(`M-prop:rank-one-mass`, including two-zero-gap faces, three-anchor supports, and middle-free
coprime supports), the sharp universal five-letter bound `H_5(q) = q ^ 2 * (q + 1)` (`M-thmB`,
`M-thm:sharp-five-model`), the relation-free five-letter corollary (`M-cor:five-rank-zero`), and
the `q = 2..8` numerical instances (`S-tab:instances`) from Section 6 (`M-sec:five`) and Technical
Supplement Section 2 of Enkai Zhang, *Sharp order-preserving integer models for short additive
equalities* (`arXiv:2609.08915`).

## Main declarations

- `rank_one_five_mass_bound` (`M-prop:rank-one-mass`).
- `fiveRelFreeTwo`, `fiveRelFreeThree`, `fiveRelFreeFour`, `fiveRankZeroModel`,
  `minRelFreeDiam_five_le`, `five_rank_zero_explicit` (`M-cor:five-rank-zero`).
- `sharp_five_model`, `universalModelDiam_five_eq`, `theorem_B` (`M-thmB`,
  `M-thm:sharp-five-model`).
- `five_instances_table` (`S-tab:instances`).

## Source correspondence

- `M-prop:rank-one-mass` (lines 864–1001): `rank_one_five_mass_bound`.
- `M-thmB`, `M-thm:sharp-five-model` (lines 148–150, 1014–1040): `sharp_five_model`,
  `universalModelDiam_five_eq`, `theorem_B`.
- `M-cor:five-rank-zero` (lines 1042–1067): `fiveRankZeroModel`, `minRelFreeDiam_five_le`,
  `five_rank_zero_explicit`, `hasNoShortRelInt_fiveRelFreeThree`,
  `hasNoShortRelInt_fiveRelFreeFour`.
- `S-tab:instances` (lines 2316–2335): `five_instances_table`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08915

section TwoZeroGapAndExplicitRankOne

private lemma five_rank_one_two_zero_gap_model {q : ℕ} (hq : 2 ≤ q)
    {T : Fin 5 → ℝ} (hT : StrictMono T) (hrank : shortRelRank q T = 1)
    {δ : Fin 5 → ℤ} (hδ : δ ∈ zeroProfile q T) (hgcd : alphabetGcd δ = 1)
    (htwo : HasTwoZeroGapFace δ) :
    ∃ S : Fin 5 → ℤ,
      IsPrimitiveAlphabet S ∧ IsOrderModel q T S ∧
      alphabetDiam S ≤ balancedMass δ * q * (q + 1) := by
  set μ := balancedMass δ
  have hμ_ge : 2 ≤ μ := by
    have hne : δ ≠ 0 := fun hz ↦ by
      have : alphabetGcd (0 : Fin 5 → ℤ) = 0 := by
        rw [alphabetGcd_def]; exact Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
      rw [hz, this] at hgcd; omega
    exact two_le_balancedMass_of_strictMono hT hδ.1 hne hδ.2.2
  obtain ⟨j₀, k₀, hjk, _, _, hfree⟩ := hasTwoZeroGapFace_iff δ |>.mp htwo
  obtain ⟨a, b, hab_lt, haj, hak, hbj, hbk⟩ :
      ∃ a b : Fin 4, a < b ∧ a ≠ j₀ ∧ a ≠ k₀ ∧ b ≠ j₀ ∧ b ≠ k₀ := by
    fin_cases j₀ <;> fin_cases k₀
    · exact absurd rfl hjk
    · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
    · exact absurd rfl hjk
    · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
    · exact absurd rfl hjk
    · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
    · exact absurd rfl hjk
  have hexh : ∀ m : Fin 4, m = j₀ ∨ m = k₀ ∨ m = a ∨ m = b := fun m ↦ by
    let F : Finset (Fin 4) := {j₀, k₀, a, b}
    have hcard : F.card = 4 := by
      dsimp [F]
      rw [Finset.card_insert_of_notMem (by simp [hjk, haj.symm, hbj.symm]),
        Finset.card_insert_of_notMem (by simp [hak.symm, hbk.symm]),
        Finset.card_insert_of_notMem (by simp [hab_lt.ne]), Finset.card_singleton]
    have hF : F = Finset.univ := Finset.eq_univ_of_card F hcard
    have hm : m ∈ F := hF ▸ Finset.mem_univ m
    simpa [F] using hm
  let B_orig : Fin 1 → (Fin 4 → ℤ) := fun _ ↦ deleteZero δ
  have hB_orig_li : LinearIndependent ℚ (fun k j ↦ (B_orig k j : ℚ)) := by
    have hd_ne : deleteZero δ ≠ 0 := fun hz ↦ by
      have h0 : δ = 0 := by
        rw [← hδ.1.restoreZero_deleteZero, hz]
        ext k; exact Fin.cases (by simp) (fun _ ↦ rfl) k
      have : alphabetGcd (0 : Fin 5 → ℤ) = 0 := by
        rw [alphabetGcd_def]; exact Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
      rw [h0, this] at hgcd; omega
    have hdQ : (fun j : Fin 4 ↦ (deleteZero δ j : ℚ)) ≠ 0 :=
      fun hz ↦ hd_ne (funext fun j ↦ Int.cast_eq_zero.mp (congrFun hz j))
    exact Fintype.linearIndependent_iff.mpr fun c hc k ↦ Fin.eq_zero k ▸
      (smul_eq_zero.mp (by simpa [Fin.sum_univ_one, B_orig] using hc)).resolve_right hdQ
  let L := realKernel q T
  have hL_eq : L = realKernelOfRows B_orig := by
    let uQ : Fin 1 → (Fin 4 → ℚ) := fun k j ↦ (B_orig k j : ℚ)
    have hsp : Submodule.span ℚ (Set.range uQ) = shortRelSubspace q T :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ deleteZero_mem_shortRelSubspace hδ)
        (by rw [finrank_span_eq_card hB_orig_li, Fintype.card_fin, ← shortRelRank_def, hrank])
    ext x; rw [mem_realKernel_iff, mem_realKernelOfRows_iff]
    refine ⟨fun hx k ↦ by exact_mod_cast hx (uQ k) (deleteZero_mem_shortRelSubspace hδ),
      fun hx w hw ↦ ?_⟩
    rw [← hsp] at hw; induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨k, rfl⟩ := h; exact_mod_cast hx k
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [add_mul, Finset.sum_add_distrib, h1, h2]
    | smul _ _ _ h => simp [mul_assoc, ← Finset.mul_sum, h]
  have hdimL : Module.finrank ℝ L = 3 := by
    rw [finrank_realKernel, kernelDim_def, hrank]
  let W_face : Submodule ℝ (Fin 4 → ℝ) :=
    LinearMap.ker (rowDotReal (orderBoundaryRow j₀)) ⊓
      LinearMap.ker (rowDotReal (orderBoundaryRow k₀))
  have hx_eq_cum : ∀ x : Fin 4 → ℝ,
      cumGapVec (fun m ↦ rowDotReal (orderBoundaryRow m) x) = x := fun x ↦ by
    have hdiff : ∀ m : Fin 4,
        rowDotReal (orderBoundaryRow m)
          (cumGapVec (fun m ↦ rowDotReal (orderBoundaryRow m) x) - x) = 0 := fun m ↦ by
      rw [map_sub, rowDotReal_orderBoundaryRow_cumGapVec, sub_self]
    have h0 := orderedCone_pointed (L := ⊤)
      (mem_orderedCone_iff.mpr
        ⟨Submodule.mem_top, fun m ↦ by rw [← rowDotReal_apply]; exact (hdiff m).ge⟩)
      (mem_orderedCone_iff.mpr
        ⟨Submodule.mem_top, fun m ↦ by rw [← rowDotReal_apply, map_neg, hdiff m, neg_zero]⟩)
    exact sub_eq_zero.mp h0
  have hW_le_L : W_face ≤ L := fun x ⟨hxj, hxk⟩ ↦ by
    rw [hL_eq, mem_realKernelOfRows_iff]; intro _
    rw [← rowDotReal_apply, ← hx_eq_cum x, rowDotReal_deleteZero_cumGapVec hδ.1]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases hexh m with hm | hm | hm | hm
    · rw [hm]
      change (tailGapRow δ j₀ : ℝ) * rowDotReal (orderBoundaryRow j₀) x = 0
      rw [hxj, mul_zero]
    · rw [hm]
      change (tailGapRow δ k₀ : ℝ) * rowDotReal (orderBoundaryRow k₀) x = 0
      rw [hxk, mul_zero]
    · rw [hm, hfree a haj hak, Int.cast_zero, zero_mul]
    · rw [hm, hfree b hbj hbk, Int.cast_zero, zero_mul]
  let g_z : Fin 4 → ℤ := fun m ↦ if m = a then 1 else if m = b then (q : ℤ) else 0
  let z_int : Fin 4 → ℤ := fun j ↦ ∑ m : Fin 4, if m ≤ j then g_z m else 0
  let zR : Fin 4 → ℝ := fun j ↦ (z_int j : ℝ)
  have hzR_cum : zR = cumGapVec (fun m ↦ (g_z m : ℝ)) := by
    ext j; simp [zR, z_int, cumGapVec_apply]
  have hzW : zR ∈ W_face := by
    refine ⟨?_, ?_⟩
    · change rowDotReal (orderBoundaryRow j₀) zR = 0
      rw [hzR_cum, rowDotReal_orderBoundaryRow_cumGapVec]; simp [g_z, haj.symm, hbj.symm]
    · change rowDotReal (orderBoundaryRow k₀) zR = 0
      rw [hzR_cum, rowDotReal_orderBoundaryRow_cumGapVec]; simp [g_z, hak.symm, hbk.symm]
  have hz_cone : zR ∈ orderedCone W_face := by
    refine mem_orderedCone_iff.mpr ⟨hzW, fun m ↦ ?_⟩
    rw [← rowDotReal_apply, hzR_cum, rowDotReal_orderBoundaryRow_cumGapVec]
    dsimp [g_z]; split_ifs <;> positivity
  have hz_ord_pos : ∀ m : Fin 4, (∃ y ∈ W_face, ∑ j, (orderBoundaryRow m j : ℝ) * y j ≠ 0) →
      0 < ∑ j, (orderBoundaryRow m j : ℝ) * zR j := fun m ⟨y, hyW, hym⟩ ↦ by
    rw [← rowDotReal_apply, hzR_cum, rowDotReal_orderBoundaryRow_cumGapVec]
    rw [← rowDotReal_apply] at hym
    rcases hexh m with rfl | rfl | rfl | rfl
    · exact absurd hyW.1 hym
    · exact absurd hyW.2 hym
    · simp [g_z]
    · simp only [g_z, hab_lt.ne', ↓reduceIte, Int.cast_pos]; positivity
  have hz_hyp_nz : ∀ v ∈ shortHyperplanes 4 q, (∃ y ∈ W_face, ∑ j, (v j : ℝ) * y j ≠ 0) →
      ∑ j, (v j : ℝ) * zR j ≠ 0 := fun v hv ⟨y, hyW, hyv⟩ hvz ↦ by
    let γ := restoreZero v
    have hγ_bal : IsBalanced γ := isBalanced_restoreZero v
    have hγ_mass : balancedMass γ ≤ q := mem_shortHyperplanes_iff.mp hv
    have hv_del : deleteZero γ = v := deleteZero_restoreZero v
    have hdot_z : ∑ m : Fin 4, tailGapRow γ m * g_z m = 0 := by
      have hR : ∑ m : Fin 4, (tailGapRow γ m : ℝ) * (g_z m : ℝ) = 0 := by
        rw [← rowDotReal_deleteZero_cumGapVec hγ_bal, hv_del, ← hzR_cum, rowDotReal_apply]
        exact hvz
      exact_mod_cast hR
    have hsum_ab : tailGapRow γ a + (q : ℤ) * tailGapRow γ b = 0 := by
      have hsplit : ∑ m : Fin 4, tailGapRow γ m * g_z m =
          tailGapRow γ a * 1 + tailGapRow γ b * (q : ℤ) := by
        have huniv : (Finset.univ : Finset (Fin 4)) = {j₀, k₀, a, b} := by
          ext m; rcases hexh m with rfl | rfl | rfl | rfl <;> simp
        rw [huniv, Finset.sum_insert (by simp [hjk, haj.symm, hbj.symm]),
          Finset.sum_insert (by simp [hak.symm, hbk.symm]),
          Finset.sum_insert (by simp [hab_lt.ne]), Finset.sum_singleton]
        simp [g_z, haj.symm, hbj.symm, hak.symm, hbk.symm, hab_lt.ne']
      linarith
    let c1 : ℤ := tailGapRow γ a - tailGapRow γ b
    have hc1_eq : c1 + ((q : ℤ) + 1) * tailGapRow γ b = 0 := by dsimp [c1]; linarith
    have hc1_sum : c1 = ∑ x : Fin 5, if a.succ ≤ x ∧ ¬ b.succ ≤ x then γ x else 0 := by
      dsimp only [c1]
      rw [tailGapRow_apply, tailGapRow_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hle_ab : a.succ ≤ b.succ := Fin.succ_le_succ_iff.mpr hab_lt.le
      by_cases hb_x : b.succ ≤ x
      · simp [hle_ab.trans hb_x, hb_x]
      · by_cases ha_x : a.succ ≤ x <;> simp [ha_x, hb_x]
    have hc1_le : c1 ≤ (q : ℤ) := by
      rw [hc1_sum]
      calc (∑ x : Fin 5, if a.succ ≤ x ∧ ¬ b.succ ≤ x then γ x else 0)
          ≤ ∑ x : Fin 5, ((γ x).toNat : ℤ) := Finset.sum_le_sum fun x _ ↦ by split_ifs <;> omega
        _ = (balancedMass γ : ℤ) := by rw [balancedMass_def]; push_cast; rfl
        _ ≤ (q : ℤ) := by exact_mod_cast hγ_mass
    have hc1_ge : -(q : ℤ) ≤ c1 := by
      have hneg : -c1 ≤ (q : ℤ) := by
        rw [hc1_sum, ← Finset.sum_neg_distrib]
        calc (∑ x : Fin 5, -(if a.succ ≤ x ∧ ¬ b.succ ≤ x then γ x else 0))
            ≤ ∑ x : Fin 5, ((-γ x).toNat : ℤ) :=
              Finset.sum_le_sum fun x _ ↦ by split_ifs <;> omega
          _ = (balancedMass (-γ) : ℤ) := by rw [balancedMass_def]; push_cast; rfl
          _ = (balancedMass γ : ℤ) := by rw [hγ_bal.balancedMass_neg_eq]
          _ ≤ (q : ℤ) := by exact_mod_cast hγ_mass
      linarith
    have hc1_zero : c1 = 0 := by
      by_contra hne
      have hdvd : (q + 1) ∣ c1.natAbs :=
        Int.ofNat_dvd_left.mp ⟨-tailGapRow γ b, by push_cast; linarith⟩
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd
      omega
    have hb_zero : tailGapRow γ b = 0 := by
      rw [hc1_zero, zero_add, mul_eq_zero] at hc1_eq
      exact hc1_eq.resolve_left (by omega)
    have ha_zero : tailGapRow γ a = 0 := by dsimp [c1] at hc1_zero; omega
    have hy_dot : ∑ j, (v j : ℝ) * y j = 0 := by
      rw [← rowDotReal_apply, ← hv_del, ← hx_eq_cum y, rowDotReal_deleteZero_cumGapVec hγ_bal]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rcases hexh m with hm | hm | hm | hm
      · rw [hm]
        change (tailGapRow γ j₀ : ℝ) * rowDotReal (orderBoundaryRow j₀) y = 0
        rw [hyW.1, mul_zero]
      · rw [hm]
        change (tailGapRow γ k₀ : ℝ) * rowDotReal (orderBoundaryRow k₀) y = 0
        rw [hyW.2, mul_zero]
      · rw [hm, ha_zero, Int.cast_zero, zero_mul]
      · rw [hm, hb_zero, Int.cast_zero, zero_mul]
    exact hyv hy_dot
  let σF : (Fin 4 → ℤ) → ℤ := fun v ↦ if 0 < rowDotReal v zR then 1 else -1
  let CF : Set (Fin 4 → ℝ) := {x ∈ orderedCone W_face | ∀ v ∈ shortHyperplanes 4 q,
    (∃ y ∈ W_face, ∑ j, (v j : ℝ) * y j ≠ 0) → 0 ≤ (σF v : ℝ) * ∑ j, (v j : ℝ) * x j}
  have hzCF : zR ∈ CF := by
    refine ⟨hz_cone, fun v hv hnv ↦ ?_⟩
    have hne := hz_hyp_nz v hv hnv
    dsimp [σF]; split_ifs with hp
    · rw [rowDotReal_apply] at hp; simpa using hp.le
    · rw [rowDotReal_apply] at hp
      have hlt : ∑ j, (v j : ℝ) * zR j < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
      simp [hlt.le]
  have hCF : IsFaceChamber W_face q CF :=
    (isFaceChamber_iff W_face q CF).mpr
      ⟨⟨σF, fun v ↦ by dsimp [σF]; split_ifs <;> simp, rfl⟩, zR, hzCF, hz_ord_pos, hz_hyp_nz⟩
  obtain ⟨C, hC, hC_inter⟩ :=
    chamber_extension_of_le hW_le_L (isOrderingFace_self_realKernel q hT).hasOrderedRelint hCF
  have hnot_L_le_W : ¬ L ≤ W_face := fun hle ↦ by
    have hj := (hle (translateZero_mem_realKernel q T)).1
    change rowDotReal (orderBoundaryRow j₀) (translateZero T) = 0 at hj
    rw [rowDotReal_apply] at hj
    rcases Fin.eq_zero_or_eq_succ j₀ with rfl | ⟨j, rfl⟩
    · rw [sum_orderBoundaryRow_zero_mul] at hj; linarith [translateZero_pos hT 0]
    · rw [sum_orderBoundaryRow_succ_mul] at hj
      linarith [translateZero_strictMono hT j.castSucc_lt_succ]
  obtain ⟨v_pt, hv_ptC, hv_pt_out⟩ := hC.exists_not_mem hnot_L_le_W
  obtain ⟨w_ray, hw_rayC, hw_ray_out, _, hw_ray_le⟩ :=
    exists_chamber_extreme_ray_outside (by decide : 1 ≤ 4) (by omega : 1 ≤ q) hB_orig_li
      hL_eq hC hv_ptC hv_pt_out
  have hprod_orig : (∏ k : Fin 1, (balancedMass (restoreZero (B_orig k)) : ℤ)) = (μ : ℤ) := by
    rw [Fin.prod_univ_one]; simp [B_orig, hδ.1.restoreZero_deleteZero, μ]
  have hw_ray_bound : w_ray 3 ≤ (μ : ℤ) * (q : ℤ) ^ 2 := hw_ray_le.trans_eq (by
    rw [hdimL, show 3 - 1 = 2 from rfl, hprod_orig])
  have hzC : zR ∈ C := by
    have : zR ∈ C ∩ (W_face : Set (Fin 4 → ℝ)) := by rw [hC_inter]; exact hzCF
    exact this.1
  have hdimW_face : Module.finrank ℝ W_face = 2 := by
    let e_a := cumGapVec (Pi.single a (1 : ℝ))
    let e_b := cumGapVec (Pi.single b (1 : ℝ))
    have hea : e_a ∈ W_face :=
      ⟨by change rowDotReal _ _ = 0; rw [rowDotReal_orderBoundaryRow_cumGapVec]; simp [haj.symm],
       by change rowDotReal _ _ = 0; rw [rowDotReal_orderBoundaryRow_cumGapVec]; simp [hak.symm]⟩
    have heb : e_b ∈ W_face :=
      ⟨by change rowDotReal _ _ = 0; rw [rowDotReal_orderBoundaryRow_cumGapVec]; simp [hbj.symm],
       by change rowDotReal _ _ = 0; rw [rowDotReal_orderBoundaryRow_cumGapVec]; simp [hbk.symm]⟩
    have hli_ab : LinearIndependent ℝ ![e_a, e_b] := by
      rw [Fintype.linearIndependent_iff]; intro c hc k
      have h_at : ∀ m : Fin 4,
          c 0 * (Pi.single a (1 : ℝ) : Fin 4 → ℝ) m +
            c 1 * (Pi.single b (1 : ℝ) : Fin 4 → ℝ) m = 0 := fun m ↦ by
        have hm := congrArg (rowDotReal (orderBoundaryRow m)) hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
          map_smul, smul_eq_mul, map_zero, e_a, e_b, rowDotReal_orderBoundaryRow_cumGapVec] at hm
        exact hm
      fin_cases k
      · simpa [hab_lt.ne] using h_at a
      · simpa [hab_lt.ne'] using h_at b
    have hge2 : 2 ≤ Module.finrank ℝ W_face := by
      calc 2 = Module.finrank ℝ (Submodule.span ℝ (Set.range ![e_a, e_b])) := by
            rw [finrank_span_eq_card hli_ab, Fintype.card_fin]
        _ ≤ Module.finrank ℝ W_face := Submodule.finrank_mono (Submodule.span_le.mpr (by
            rintro _ ⟨k, rfl⟩; fin_cases k <;> assumption))
    have hlt3 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hW_le_L
      fun heq ↦ hnot_L_le_W (heq ▸ le_rfl))
    omega
  have hsup_eq_L : W_face ⊔ (ℝ ∙ fun j ↦ (w_ray j : ℝ)) = L := by
    have hwL : (fun j ↦ (w_ray j : ℝ)) ∈ L :=
      (mem_orderedCone_iff.mp (hC.subset_orderedCone hw_rayC)).1
    have hsup_le : W_face ⊔ (ℝ ∙ fun j ↦ (w_ray j : ℝ)) ≤ L :=
      sup_le hW_le_L (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwL))
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (le_sup_left : W_face ≤ W_face ⊔ (ℝ ∙ fun j ↦ (w_ray j : ℝ)))
      fun heq ↦ hw_ray_out (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    have hle := Submodule.finrank_mono hsup_le
    exact Submodule.eq_of_le_of_finrank_eq hsup_le (by linarith [hdimW_face, hdimL])
  let w_tot : Fin 4 → ℤ := z_int + w_ray
  let w_totR : Fin 4 → ℝ := fun j ↦ (w_tot j : ℝ)
  have hw_totC : w_totR ∈ C := by
    have heq : w_totR = zR + fun j ↦ (w_ray j : ℝ) := by ext j; simp [w_totR, w_tot, zR]
    rw [heq]; exact hC.add_mem hzC hw_rayC
  have hw_tot_ord : ∀ m : Fin 4, 0 < ∑ j, (orderBoundaryRow m j : ℝ) * w_totR j := fun m ↦ by
    have h1 := (mem_orderedCone_iff.mp (hC.subset_orderedCone hzC)).2 m
    have h2 := (mem_orderedCone_iff.mp (hC.subset_orderedCone hw_rayC)).2 m
    have hw_nn := (mem_orderedCone_iff.mp (hC.subset_orderedCone hw_totC)).2 m
    refine lt_of_le_of_ne hw_nn fun heq ↦ ?_
    rw [← rowDotReal_apply] at h1 h2
    have hsum : rowDotReal (orderBoundaryRow m) zR +
        rowDotReal (orderBoundaryRow m) (fun j ↦ (w_ray j : ℝ)) = 0 := by
      rw [← map_add]; simpa [w_totR, w_tot, zR, add_mul, Finset.sum_add_distrib] using heq.symm
    have hz0 : rowDotReal (orderBoundaryRow m) zR = 0 := by linarith
    have hw0 : rowDotReal (orderBoundaryRow m) (fun j ↦ (w_ray j : ℝ)) = 0 := by linarith
    have hW_ker : W_face ≤ LinearMap.ker (rowDotReal (orderBoundaryRow m)) := fun y hyW ↦ by
      by_contra hne
      rw [rowDotReal_apply] at hz0
      exact (hz_ord_pos m ⟨y, hyW, by rw [← rowDotReal_apply]; exact hne⟩).ne' hz0
    have hL_ker : L ≤ LinearMap.ker (rowDotReal (orderBoundaryRow m)) := by
      rw [← hsup_eq_L]
      exact sup_le hW_ker (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw0))
    have htz := hL_ker (translateZero_mem_realKernel q T)
    rw [LinearMap.mem_ker, rowDotReal_apply] at htz
    rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨j, rfl⟩
    · rw [sum_orderBoundaryRow_zero_mul] at htz; linarith [translateZero_pos hT 0]
    · rw [sum_orderBoundaryRow_succ_mul] at htz
      linarith [translateZero_strictMono hT j.castSucc_lt_succ]
  let S₀ : Fin 5 → ℤ := Fin.cons 0 w_tot
  have hS₀_sm : StrictMono S₀ := by
    refine Fin.strictMono_iff_lt_succ.mpr fun m ↦ Fin.cases (by
      have h0 := hw_tot_ord 0; rw [sum_orderBoundaryRow_zero_mul] at h0
      exact Int.cast_pos.mp h0) (fun j ↦ by
      have hj := hw_tot_ord j.succ; rw [sum_orderBoundaryRow_succ_mul] at hj
      rw [Fin.castSucc_succ j]; simp only [S₀, Fin.cons_succ]
      exact (Int.cast_lt (R := ℝ)).mp (by dsimp [w_totR] at hj; linarith)) m
  have hS₀_mod : IsOrderModel q T S₀ := by
    refine isOrderModel_iff_int.mpr ⟨hT, hS₀_sm, fun γ hbal hmass ↦ ?_⟩
    have hwL : w_totR ∈ L := (mem_orderedCone_iff.mp (hC.subset_orderedCone hw_totC)).1
    have hdot_eq : (dotInt S₀ γ : ℝ) = ∑ j : Fin 4, (deleteZero γ j : ℝ) * w_totR j := by
      have h0 : γ 0 = -∑ j : Fin 4, γ j.succ := by
        have hs : γ 0 + ∑ j : Fin 4, γ j.succ = 0 := by
          rw [← Fin.sum_univ_succ]; exact (isBalanced_iff γ).mp hbal
        omega
      rw [dotInt_def, Fin.sum_univ_succ, h0]; simp [S₀, w_totR, deleteZero_apply]
    refine ⟨fun hdotT ↦ ?_, fun hdotS ↦ by_contra fun hdotT ↦ ?_⟩
    · have h0 : ∑ j : Fin 4, (deleteZero γ j : ℝ) * w_totR j = 0 := by
        exact_mod_cast (mem_realKernel_iff.mp hwL) _
          (deleteZero_mem_shortRelSubspace ⟨hbal, hmass, hdotT⟩)
      rw [← hdot_eq, Int.cast_eq_zero] at h0; exact h0
    · obtain ⟨⟨σ, hσ, hC_eq⟩, _⟩ := (isFaceChamber_iff L q C).mp hC
      have hmem : deleteZero γ ∈ shortHyperplanes 4 q := by
        rw [mem_shortHyperplanes_iff, hbal.restoreZero_deleteZero]; exact hmass
      have hact : ∃ y ∈ L, ∑ j, (deleteZero γ j : ℝ) * y j ≠ 0 :=
        ⟨translateZero T, translateZero_mem_realKernel q T,
          by rw [← hbal.dotReal_eq_sum_translateZero T]; exact hdotT⟩
      have h1 : 0 ≤ (σ (deleteZero γ) : ℝ) * rowDotReal (deleteZero γ) zR := by
        rw [hC_eq] at hzC; rw [rowDotReal_apply]; exact hzC.2 _ hmem hact
      have h2 :
          0 ≤ (σ (deleteZero γ) : ℝ) * rowDotReal (deleteZero γ) (fun j ↦ (w_ray j : ℝ)) := by
        rw [hC_eq] at hw_rayC; rw [rowDotReal_apply]; exact hw_rayC.2 _ hmem hact
      have hsum : (σ (deleteZero γ) : ℝ) * rowDotReal (deleteZero γ) zR +
          (σ (deleteZero γ) : ℝ) * rowDotReal (deleteZero γ) (fun j ↦ (w_ray j : ℝ)) = 0 := by
        change dotInt S₀ γ = 0 at hdotS
        rw [← mul_add, ← map_add]
        have heq : zR + (fun j ↦ (w_ray j : ℝ)) = w_totR := by ext j; simp [w_totR, w_tot, zR]
        rw [heq, rowDotReal_apply, ← hdot_eq, hdotS, Int.cast_zero, mul_zero]
      have hσ_ne : (σ (deleteZero γ) : ℝ) ≠ 0 := by
        rcases hσ (deleteZero γ) with hs | hs <;> simp [hs]
      have hz0 : rowDotReal (deleteZero γ) zR = 0 :=
        (mul_eq_zero.mp (by linarith :
          (σ (deleteZero γ) : ℝ) * rowDotReal (deleteZero γ) zR = 0)).resolve_left hσ_ne
      have hw0 : rowDotReal (deleteZero γ) (fun j ↦ (w_ray j : ℝ)) = 0 :=
        (mul_eq_zero.mp (by linarith :
          (σ (deleteZero γ) : ℝ) * rowDotReal (deleteZero γ) (fun j ↦ (w_ray j : ℝ)) = 0))
          |>.resolve_left hσ_ne
      have hW_ker : W_face ≤ LinearMap.ker (rowDotReal (deleteZero γ)) := fun y hyW ↦ by
        by_contra hne
        rw [rowDotReal_apply] at hz0
        exact hz_hyp_nz (deleteZero γ) hmem ⟨y, hyW, by rw [← rowDotReal_apply]; exact hne⟩ hz0
      have hL_ker : L ≤ LinearMap.ker (rowDotReal (deleteZero γ)) := by
        rw [← hsup_eq_L]
        exact sup_le hW_ker (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw0))
      have htz := hL_ker (translateZero_mem_realKernel q T)
      rw [LinearMap.mem_ker, rowDotReal_apply, ← hbal.dotReal_eq_sum_translateZero T] at htz
      exact hdotT htz
  have hz_int3 : z_int 3 = (q : ℤ) + 1 := by
    have huniv : (Finset.univ : Finset (Fin 4)) = {j₀, k₀, a, b} := by
      ext m; rcases hexh m with rfl | rfl | rfl | rfl <;> simp
    have hall_le : ∀ m : Fin 4, m ≤ (3 : Fin 4) := fun m ↦ Fin.le_iff_val_le_val.mpr (by omega)
    have hall_if : ∀ m : Fin 4, (if m ≤ (3 : Fin 4) then g_z m else 0) = g_z m := fun m ↦ by
      have hm := hall_le m
      split_ifs
      rfl
    dsimp [z_int, g_z]
    rw [Finset.sum_congr rfl (fun m _ ↦ hall_if m), huniv,
      Finset.sum_insert (by simp [hjk, haj.symm, hbj.symm]),
      Finset.sum_insert (by simp [hak.symm, hbk.symm]),
      Finset.sum_insert (by simp [hab_lt.ne]), Finset.sum_singleton]
    simp only [haj.symm, hbj.symm, hak.symm, hbk.symm, hab_lt.ne', ↓reduceIte]
    ring
  have hS₀_diam : (alphabetDiam S₀ : ℤ) = w_tot 3 := by
    rw [intCast_alphabetDiam_succ hS₀_sm.monotone]
    exact sub_zero (w_tot 3)
  have hw_tot_le : w_tot 3 ≤ (μ : ℤ) * (q : ℤ) * ((q : ℤ) + 1) := by
    change z_int 3 + w_ray 3 ≤ _
    rw [hz_int3]
    have hμq : (2 : ℤ) ≤ ((μ : ℤ) - 1) * (q : ℤ) := by
      have : (1 : ℤ) ≤ (μ : ℤ) - 1 := by omega
      have : (2 : ℤ) ≤ (q : ℤ) := by omega
      nlinarith
    nlinarith
  exact ⟨gcdReduce S₀, isPrimitiveAlphabet_gcdReduce (by decide : 2 ≤ 5) hS₀_sm (by decide) rfl,
    isOrderModel_gcdReduce (by decide : 2 ≤ 5) hS₀_mod,
    Int.ofNat_le.mp (((Int.ofNat_le.mpr (alphabetDiam_gcdReduce_le hS₀_sm.monotone)).trans_eq
      hS₀_diam).trans hw_tot_le |>.trans_eq (by push_cast; rfl))⟩

private lemma five_rank_one_three_anchor_model {q : ℕ} (hq : 2 ≤ q)
    {T : Fin 5 → ℝ} (hT : StrictMono T) (hrank : shortRelRank q T = 1)
    {δ : Fin 5 → ℤ} (hδ : δ ∈ zeroProfile q T) (hgcd : alphabetGcd δ = 1)
    (hthree : IsThreeAnchorSupport δ (balancedMass δ)) :
    ∃ S : Fin 5 → ℤ,
      IsPrimitiveAlphabet S ∧ IsOrderModel q T S ∧
      alphabetDiam S ≤ balancedMass δ * q * (q + 1) := by
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℕ, balancedMass δ = μ := ⟨balancedMass δ, rfl⟩
  rw [hμ_def] at hthree ⊢
  obtain ⟨s, hs1, hs_lt, hcop, hδ_eq⟩ := isThreeAnchorSupport_iff δ μ |>.mp hthree
  let B : ℤ := (q : ℤ) + 1
  let C : ℤ := (μ : ℤ) * B
  let S_core : Fin 4 → ℤ := ![0, (s : ℤ) * B, (s : ℤ) * B + 1, C]
  have hB_ge : 3 ≤ B := by dsimp [B]; omega
  have hsB_ge : B ≤ (s : ℤ) * B := le_mul_of_one_le_left (by omega) (by omega)
  have hdiffB_ge : B ≤ ((μ : ℤ) - (s : ℤ)) * B := le_mul_of_one_le_left (by omega) (by omega)
  have hdiffB_eq : ((μ : ℤ) - (s : ℤ)) * B = C - (s : ℤ) * B := by dsimp [C]; ring
  have hSc_sm : StrictMono S_core := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i
    · change 0 < (s : ℤ) * B; linarith
    · change (s : ℤ) * B < (s : ℤ) * B + 1; omega
    · change (s : ℤ) * B + 1 < C; linarith
  have hall_last : ∀ γ ∈ zeroProfile q T, γ 4 = 0 := fun γ hγ ↦ by
    obtain ⟨k, rfl⟩ := exists_zsmul_eq_of_shortRelRank_one hrank hδ hgcd hγ
    simp [hδ_eq]
  let δ_core : Fin 4 → ℤ := δ ∘ Fin.castSucc
  have hδc_dot : dotReal (T ∘ Fin.castSucc) δ_core = 0 := by
    have hd4 : δ 4 = 0 := by simp [hδ_eq]
    rw [dotReal_def, Fin.sum_univ_four, ← hδ.2.2, dotReal_def, Fin.sum_univ_five, hd4]
    dsimp [δ_core]; ring
  have hmod_core : IsOrderModel q (T ∘ Fin.castSucc) S_core := by
    refine isOrderModel_iff_int.mpr
      ⟨hT.comp (fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h), hSc_sm,
      fun η hη_bal hη_mass ↦ ⟨fun hdotR ↦ ?_, fun hdotI ↦ ?_⟩⟩
    · let η_ext : Fin 5 → ℤ := ![η 0, η 1, η 2, η 3, 0]
      have hbal_e : IsBalanced η_ext := (isBalanced_iff _).mpr (by
        have hs := (isBalanced_iff η).mp hη_bal
        rw [Fin.sum_univ_four] at hs
        rw [Fin.sum_univ_five]; dsimp [η_ext]; omega)
      have hmass_e : balancedMass η_ext ≤ q := by
        have hm : balancedMass η_ext = balancedMass η := by
          rw [balancedMass_def, balancedMass_def, Fin.sum_univ_five, Fin.sum_univ_four]
          simp [η_ext, add_assoc]
        exact hm.le.trans hη_mass
      have hdot_e : dotReal T η_ext = 0 := by
        rw [dotReal_def, Fin.sum_univ_four] at hdotR
        rw [dotReal_def, Fin.sum_univ_five]
        simpa [η_ext, add_assoc] using hdotR
      obtain ⟨k, hk⟩ := exists_zsmul_eq_of_shortRelRank_one hrank hδ hgcd ⟨hbal_e, hmass_e, hdot_e⟩
      have hη1 : η 1 = k * (μ : ℤ) := by simpa [η_ext, hδ_eq] using congrFun hk 1
      have hη2 : η 2 = 0 := by simpa [η_ext, hδ_eq] using congrFun hk 2
      have hη3 : η 3 = -(k * (s : ℤ)) := by simpa [η_ext, hδ_eq] using congrFun hk 3
      rw [dotInt_def, Fin.sum_univ_four]
      simp only [S_core, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hη1, hη2, hη3]
      dsimp [C]; ring
    · rw [dotInt_def, Fin.sum_univ_four] at hdotI
      simp only [S_core, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdotI
      have hη2_abs : (η 2).natAbs ≤ q := (hη_bal.natAbs_le_balancedMass 2).trans hη_mass
      have hη2_0 : η 2 = 0 := by
        by_contra hne
        have hdvd : (q + 1) ∣ (η 2).natAbs :=
          Int.ofNat_dvd_left.mp ⟨-(η 1 * (s : ℤ) + η 2 * (s : ℤ) + η 3 * (μ : ℤ)),
            by dsimp [B, C] at hdotI; push_cast; linarith⟩
        have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd
        omega
      rw [hη2_0] at hdotI
      have hlin : (s : ℤ) * η 1 + (μ : ℤ) * η 3 = 0 := by
        have hB0 : B * ((s : ℤ) * η 1 + (μ : ℤ) * η 3) = 0 := by dsimp [C] at hdotI; linarith
        exact (mul_eq_zero.mp hB0).resolve_left (by omega)
      have hμ_dvd : μ ∣ (η 1).natAbs := by
        have hdvdZ : (μ : ℤ) ∣ (s : ℤ) * η 1 := ⟨-η 3, by linarith⟩
        have hdvd_prod : μ ∣ s * (η 1).natAbs := by
          rw [← Int.natAbs_natCast s, ← Int.natAbs_mul]
          exact Int.ofNat_dvd_left.mp hdvdZ
        exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left hdvd_prod
      obtain ⟨k, hk⟩ : (μ : ℤ) ∣ η 1 := Int.ofNat_dvd_left.mpr hμ_dvd
      have hη3 : η 3 = -((s : ℤ) * k) := by
        have hμ_ne : (μ : ℤ) ≠ 0 := by omega
        apply mul_left_cancel₀ hμ_ne
        calc (μ : ℤ) * η 3 = -(s : ℤ) * η 1 := by linarith
          _ = (μ : ℤ) * (-((s : ℤ) * k)) := by rw [hk]; ring
      have hη0 : η 0 = -(k * ((μ : ℤ) - (s : ℤ))) := by
        have hs_bal := (isBalanced_iff η).mp hη_bal
        rw [Fin.sum_univ_four, hk, hη2_0, hη3] at hs_bal; linarith
      have hη_eq : η = k • δ_core := by
        ext i; fin_cases i
        · simp [δ_core, hδ_eq, hη0]; ring
        · simp [δ_core, hδ_eq, hk, mul_comm]
        · simp [δ_core, hδ_eq, hη2_0]
        · simp [δ_core, hδ_eq, hη3, mul_comm]
      rw [hη_eq, dotReal_def]
      calc ∑ i : Fin 4, ((k • δ_core) i : ℝ) * (T ∘ Fin.castSucc) i
          = (k : ℝ) * dotReal (T ∘ Fin.castSucc) δ_core := by
            rw [dotReal_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]
        _ = 0 := by rw [hδc_dot, mul_zero]
  let S : Fin 5 → ℤ := ![0, (s : ℤ) * B, (s : ℤ) * B + 1, C, (q : ℤ) * C - 1]
  have hS_snoc :
      (Fin.snoc S_core ((q : ℤ) * S_core ⟨4 - 1, by decide⟩ - 1) : Fin 5 → ℤ) = S := by
    ext i; fin_cases i <;> rfl
  have hS_mod : IsOrderModel q T S :=
    hS_snoc ▸ isOrderModel_snoc_q_mul_sub_one (by decide : 2 ≤ 4) hq hT hall_last hmod_core rfl
      (by change 2 ≤ (s : ℤ) * B; linarith)
      (by change 2 ≤ C - ((s : ℤ) * B + 1); linarith)
  have hS_prim : IsPrimitiveAlphabet S := by
    rw [isPrimitiveAlphabet_iff]
    refine ⟨rfl, Nat.dvd_one.mp ?_⟩
    set g := Finset.univ.gcd fun i : Fin 5 ↦ (S i).natAbs
    have hd2 : (g : ℤ) ∣ (s : ℤ) * B + 1 :=
      Int.ofNat_dvd_left.mpr
        (by simpa [S] using Finset.gcd_dvd (f := fun i : Fin 5 ↦ (S i).natAbs) (Finset.mem_univ 2))
    have hd1 : (g : ℤ) ∣ (s : ℤ) * B :=
      Int.ofNat_dvd_left.mpr
        (by simpa [S] using Finset.gcd_dvd (f := fun i : Fin 5 ↦ (S i).natAbs) (Finset.mem_univ 1))
    have hdiff : ((s : ℤ) * B + 1) - (s : ℤ) * B = 1 := by ring
    exact Int.ofNat_dvd_left.mp (hdiff ▸ dvd_sub hd2 hd1)
  have hS_diam : alphabetDiam S ≤ μ * q * (q + 1) := by
    rw [alphabetDiam_succ, show (Fin.last 4 : Fin 5) = 4 from rfl]
    have hS0 : S 0 = 0 := rfl
    have hS4 : S 4 = (q : ℤ) * C - 1 := rfl
    rw [hS0, hS4, sub_zero]
    exact Int.toNat_le.mpr (by
      have heq : (q : ℤ) * C = ((μ * q * (q + 1) : ℕ) : ℤ) := by dsimp [C, B]; ring
      linarith)
  exact ⟨S, hS_prim, hS_mod, hS_diam⟩

private lemma exists_middle_free_anchors {R u N μ q : ℕ} (hR : 0 < R) (hu : 0 < u) (hN : 0 < N)
    (hμ_eq : μ = R + u + N) (hcop : Nat.Coprime N μ) (hq : 2 ≤ q) :
    ∃ B C : ℕ,
      q < B ∧ B < C ∧ μ * q < C ∧ C ≤ μ * q + (μ - 1) ∧
      (μ : ℤ) * (B : ℤ) - (N : ℤ) * (C : ℤ) = (u : ℤ) ∧
      (2 ≤ N → 2 * q + 1 ≤ B) ∧
      (N = 1 → B = q + 1 ∧ 3 * q + 2 ≤ C) := by
  have hμ_pos : (0 : ℤ) < (μ : ℤ) := by omega
  let raw_c : ℤ := -(u : ℤ) * Nat.gcdA N μ
  let q_mod : ℤ := raw_c / (μ : ℤ)
  let x₀ : ℤ := raw_c - q_mod * (μ : ℤ)
  have hx₀_nn : 0 ≤ x₀ := by dsimp [x₀, q_mod]; linarith [Int.ediv_mul_le raw_c hμ_pos.ne']
  have hx₀_lt : x₀ < (μ : ℤ) := by
    dsimp [x₀, q_mod]; linarith [Int.lt_ediv_add_one_mul_self raw_c hμ_pos]
  let C₀ : ℕ := x₀.toNat
  have hC₀Z : (C₀ : ℤ) = x₀ := Int.toNat_of_nonneg hx₀_nn
  have hC₀_lt : C₀ < μ := by omega
  have hdvd_NC : μ ∣ N * C₀ + u := by
    refine Int.ofNat_dvd.mp ?_
    have hbez := Nat.gcd_eq_gcd_ab N μ
    rw [hcop, Nat.cast_one] at hbez
    refine ⟨(u : ℤ) * Nat.gcdB N μ - (N : ℤ) * q_mod, ?_⟩
    push_cast
    rw [hC₀Z]
    dsimp only [x₀, raw_c]
    calc (N : ℤ) * (-(u : ℤ) * Nat.gcdA N μ - q_mod * (μ : ℤ)) + (u : ℤ)
        = (u : ℤ) * (1 - (N : ℤ) * Nat.gcdA N μ) - (N : ℤ) * q_mod * (μ : ℤ) := by ring
      _ = (u : ℤ) * ((μ : ℤ) * Nat.gcdB N μ) - (N : ℤ) * q_mod * (μ : ℤ) := by
        rw [show 1 - (N : ℤ) * Nat.gcdA N μ = (μ : ℤ) * Nat.gcdB N μ by linarith]
      _ = (μ : ℤ) * ((u : ℤ) * Nat.gcdB N μ - (N : ℤ) * q_mod) := by ring
  have hC₀_pos : 1 ≤ C₀ := by
    by_contra h0
    have hc0 : C₀ = 0 := by omega
    rw [hc0, mul_zero, zero_add] at hdvd_NC
    have := Nat.le_of_dvd hu hdvd_NC; omega
  obtain ⟨B₀, hB₀_mul_r⟩ := hdvd_NC
  have hB₀_mul : μ * B₀ = N * C₀ + u := hB₀_mul_r.symm
  have hB₀_pos : 1 ≤ B₀ := by
    by_contra h0
    have hb0 : B₀ = 0 := by omega
    rw [hb0, mul_zero] at hB₀_mul; omega
  have hB₀_le_N : B₀ ≤ N := by
    have hlt_mul : μ * B₀ < μ * (N + 1) := by
      rw [hB₀_mul]
      calc N * C₀ + u
          ≤ N * (μ - 1) + u := Nat.add_le_add_right (Nat.mul_le_mul_left N (by omega)) u
        _ < μ * (N + 1) := by zify [show 1 ≤ μ by omega]; nlinarith
    exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left (by omega : 0 < μ)).mp hlt_mul)
  have hB₀_lt_C₀ : B₀ < C₀ := by
    have hm : (μ : ℤ) * (B₀ : ℤ) = (N : ℤ) * (C₀ : ℤ) + (u : ℤ) := by exact_mod_cast hB₀_mul
    have hμZ : (μ : ℤ) = (R : ℤ) + (u : ℤ) + (N : ℤ) := by omega
    have hdiff : (0 : ℤ) < (μ : ℤ) * ((C₀ : ℤ) - (B₀ : ℤ)) := by
      calc (0 : ℤ) < (R : ℤ) := by omega
        _ ≤ ((R : ℤ) + (u : ℤ)) * (C₀ : ℤ) - (u : ℤ) := by nlinarith
        _ = ((μ : ℤ) - (N : ℤ)) * (C₀ : ℤ) - ((μ : ℤ) * (B₀ : ℤ) - (N : ℤ) * (C₀ : ℤ)) := by
          rw [hm, hμZ]; ring
        _ = (μ : ℤ) * ((C₀ : ℤ) - (B₀ : ℤ)) := by ring
    have : (0 : ℤ) < (C₀ : ℤ) - (B₀ : ℤ) := by nlinarith
    omega
  refine ⟨N * q + B₀, μ * q + C₀, by nlinarith, by nlinarith, by omega, by omega, ?_, ?_, ?_⟩
  · have hm : (μ : ℤ) * (B₀ : ℤ) = (N : ℤ) * (C₀ : ℤ) + (u : ℤ) := by exact_mod_cast hB₀_mul
    push_cast; linarith
  · intro hN2; nlinarith
  · intro hN1
    have hB₀1 : B₀ = 1 := by omega
    have hC₀_ge2 : 2 ≤ C₀ := by
      have hm := hB₀_mul; rw [hN1, hB₀1, mul_one, one_mul] at hm; omega
    exact ⟨by rw [hN1, hB₀1, one_mul], by nlinarith [show 3 ≤ μ by omega]⟩

private lemma middle_free_anchor_rel {R u N μ q B C : ℕ} (hR : 0 < R) (hu : 0 < u) (hN : 0 < N)
    (hμ_eq : μ = R + u + N) (hcop : Nat.Coprime N μ)
    (hB_gt_q : q < B) (hB_lt_C : B < C) (hC_gt_μq : μ * q < C)
    (hid : (μ : ℤ) * (B : ℤ) - (N : ℤ) * (C : ℤ) = (u : ℤ))
    {η : Fin 4 → ℤ} (hηb : IsBalanced η) (hηm : balancedMass η ≤ q)
    (hη0 : η 1 + η 2 * (B : ℤ) + η 3 * (C : ℤ) = 0) :
    ∃ k : ℤ, η = k • ![(R : ℤ), (u : ℤ), -(μ : ℤ), (N : ℤ)] := by
  have hμ_pos : (0 : ℤ) < (μ : ℤ) := by omega
  let δ_anc : Fin 4 → ℤ := ![(R : ℤ), (u : ℤ), -(μ : ℤ), (N : ℤ)]
  have pos_case : ∀ ν : Fin 4 → ℤ, IsBalanced ν → balancedMass ν ≤ q →
      ν 1 + ν 2 * (B : ℤ) + ν 3 * (C : ℤ) = 0 → 1 ≤ ν 2 → ν 3 ≤ -1 →
      ∃ k : ℤ, ν = k • δ_anc := fun ν hνb hνm hν0 hy1 hz1 ↦ by
    let t : ℤ := -ν 3
    have ht1 : 1 ≤ t := by omega
    let E : ℤ := (N : ℤ) * ν 2 - (μ : ℤ) * t
    have hμx : (μ : ℤ) * ν 1 = -((C : ℤ) * E + (u : ℤ) * ν 2) := by
      have hν1_eq : ν 1 = -(ν 2 * (B : ℤ) - t * (C : ℤ)) := by dsimp [t]; linarith
      have hMB : (μ : ℤ) * (B : ℤ) = (N : ℤ) * (C : ℤ) + (u : ℤ) := by linarith
      calc (μ : ℤ) * ν 1
          = -(((μ : ℤ) * (B : ℤ)) * ν 2 - (μ : ℤ) * t * (C : ℤ)) := by rw [hν1_eq]; ring
        _ = -(((N : ℤ) * (C : ℤ) + (u : ℤ)) * ν 2 - (μ : ℤ) * t * (C : ℤ)) := by rw [hMB]
        _ = -((C : ℤ) * E + (u : ℤ) * ν 2) := by dsimp [E]; ring
    have hC_gt : (μ : ℤ) * (q : ℤ) < (C : ℤ) := by exact_mod_cast hC_gt_μq
    have hE_le0 : E ≤ 0 := by
      by_contra hE_gt
      have hE1 : 1 ≤ E := by omega
      have hx_neg : (μ : ℤ) * (q : ℤ) < (μ : ℤ) * (-ν 1) := by nlinarith
      have hx_gt_q : (q : ℤ) < -ν 1 := by nlinarith
      have habs : (ν 1).natAbs ≤ q := (hνb.natAbs_le_balancedMass 1).trans hνm
      omega
    have hE_ge0 : 0 ≤ E := by
      by_contra hE_lt
      have hE' : 1 ≤ -E := by omega
      have hy_le_q : ν 2 ≤ (q : ℤ) := by
        have habs := (hνb.natAbs_le_balancedMass 2).trans hνm; omega
      have hCE_ge : (C : ℤ) ≤ (C : ℤ) * (-E) :=
        le_mul_of_one_le_right (by omega) hE'
      have hu_le : (u : ℤ) * ν 2 ≤ ((μ : ℤ) - 1) * (q : ℤ) := by
        calc (u : ℤ) * ν 2 ≤ (u : ℤ) * (q : ℤ) := mul_le_mul_of_nonneg_left hy_le_q (by omega)
          _ ≤ ((μ : ℤ) - 1) * (q : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hμx_pos : 0 < (μ : ℤ) * ν 1 := by
        have hq1 : 1 ≤ (q : ℤ) := hy1.trans hy_le_q
        have hexp_u : ((μ : ℤ) - 1) * (q : ℤ) = (μ : ℤ) * (q : ℤ) - (q : ℤ) := by ring
        linarith
      have hx_pos : 0 < ν 1 := pos_of_mul_pos_right hμx_pos hμ_pos.le
      have hxy_le_q : ν 1 + ν 2 ≤ (q : ℤ) := by
        have hm4 : (ν 0).toNat + (ν 1).toNat + (ν 2).toNat + (ν 3).toNat ≤ q := by
          simpa [balancedMass_def, Fin.sum_univ_four, add_assoc] using hνm
        omega
      have hmu_u_pos : 1 ≤ ((μ : ℤ) - (u : ℤ)) * ν 2 :=
        one_le_mul_of_one_le_of_one_le (by omega) hy1
      have hsum_gt : (μ : ℤ) * (q : ℤ) < (μ : ℤ) * (ν 1 + ν 2) := by
        have hexp : (μ : ℤ) * (ν 1 + ν 2) = (C : ℤ) * (-E) + ((μ : ℤ) - (u : ℤ)) * ν 2 := by
          linarith
        linarith
      have hsum_le : (μ : ℤ) * (ν 1 + ν 2) ≤ (μ : ℤ) * (q : ℤ) :=
        mul_le_mul_of_nonneg_left hxy_le_q hμ_pos.le
      linarith
    have hE0 : E = 0 := by omega
    have hNy : (N : ℤ) * ν 2 = (μ : ℤ) * t := by dsimp [E] at hE0; linarith
    have hμ_dvd : μ ∣ (ν 2).natAbs := by
      have hdvdZ : (μ : ℤ) ∣ (N : ℤ) * ν 2 := ⟨t, hNy⟩
      have hdvd_prod : μ ∣ N * (ν 2).natAbs := by
        rw [← Int.natAbs_natCast N, ← Int.natAbs_mul]
        exact Int.ofNat_dvd_left.mp hdvdZ
      exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left hdvd_prod
    obtain ⟨k, hk⟩ : (μ : ℤ) ∣ ν 2 := Int.ofNat_dvd_left.mpr hμ_dvd
    have ht_eq : t = k * (N : ℤ) := by
      apply mul_left_cancel₀ hμ_pos.ne'
      calc (μ : ℤ) * t = (N : ℤ) * ν 2 := hNy.symm
        _ = (μ : ℤ) * (k * (N : ℤ)) := by rw [hk]; ring
    have hx_eq : ν 1 = -(k * (u : ℤ)) := by
      apply mul_left_cancel₀ hμ_pos.ne'
      rw [hE0, mul_zero, zero_add, hk] at hμx
      linarith
    have hz_eq : ν 3 = -(k * (N : ℤ)) := by dsimp [t] at ht_eq; linarith
    have h0_eq : ν 0 = -(k * (R : ℤ)) := by
      have hs := (isBalanced_iff ν).mp hνb
      rw [Fin.sum_univ_four, hx_eq, hk, hz_eq] at hs
      have hμZ : (μ : ℤ) * k = k * (R : ℤ) + k * (u : ℤ) + k * (N : ℤ) := by
        rw [show (μ : ℤ) = (R : ℤ) + (u : ℤ) + (N : ℤ) by omega]; ring
      linarith
    refine ⟨-k, ?_⟩
    ext i; fin_cases i
    · simp [δ_anc, h0_eq]
    · simp [δ_anc, hx_eq]
    · simp [δ_anc, hk, mul_comm]
    · simp [δ_anc, hz_eq]
  by_cases hyz0 : η 2 = 0 ∧ η 3 = 0
  · obtain ⟨hy0, hz0⟩ := hyz0
    have hx0 : η 1 = 0 := by rw [hy0, hz0] at hη0; linarith
    have h00 : η 0 = 0 := by
      have hs := (isBalanced_iff η).mp hηb; rw [Fin.sum_univ_four, hx0, hy0, hz0] at hs; omega
    refine ⟨0, ?_⟩; ext i; fin_cases i <;> simp [h00, hx0, hy0, hz0]
  · by_cases hsame : (0 ≤ η 2 ∧ 0 ≤ η 3) ∨ (η 2 ≤ 0 ∧ η 3 ≤ 0)
    · exfalso
      have hx_abs : (η 1).natAbs ≤ q := (hηb.natAbs_le_balancedMass 1).trans hηm
      rcases hsame with ⟨hy_nn, hz_nn⟩ | ⟨hy_np, hz_np⟩
      · have hyz_ge : (B : ℤ) ≤ η 2 * (B : ℤ) + η 3 * (C : ℤ) := by
          rcases (by omega : 1 ≤ η 2 ∨ 1 ≤ η 3) with h1 | h1 <;> nlinarith
        have : (q : ℤ) < -η 1 := by linarith [show (q : ℤ) < (B : ℤ) by exact_mod_cast hB_gt_q]
        omega
      · have hyz_le : η 2 * (B : ℤ) + η 3 * (C : ℤ) ≤ -(B : ℤ) := by
          rcases (by omega : η 2 ≤ -1 ∨ η 3 ≤ -1) with h1 | h1 <;> nlinarith
        have : (q : ℤ) < η 1 := by linarith [show (q : ℤ) < (B : ℤ) by exact_mod_cast hB_gt_q]
        omega
    · rcases (by omega : (1 ≤ η 2 ∧ η 3 ≤ -1) ∨ (η 2 ≤ -1 ∧ 1 ≤ η 3)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact pos_case η hηb hηm hη0 h1 h2
      · obtain ⟨k, hk⟩ := pos_case (-η) hηb.neg (by rwa [hηb.balancedMass_neg_eq])
          (by simp only [Pi.neg_apply]; linarith) (by simp; omega) (by simp; omega)
        refine ⟨-k, ?_⟩
        ext i; have hi := congrFun hk i
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linarith

private lemma five_rank_one_middle_free_model {q : ℕ} (hq : 2 ≤ q)
    {T : Fin 5 → ℝ} (hT : StrictMono T) (hrank : shortRelRank q T = 1)
    {δ : Fin 5 → ℤ} (hδ : δ ∈ zeroProfile q T) (hgcd : alphabetGcd δ = 1)
    (hmid : IsMiddleFreeCoprime δ (balancedMass δ)) :
    ∃ S : Fin 5 → ℤ,
      IsPrimitiveAlphabet S ∧ IsOrderModel q T S ∧
      alphabetDiam S ≤ balancedMass δ * q * (q + 1) := by
  set μ := balancedMass δ
  obtain ⟨R, u, N, hR, hu, hN, hμ_eq, hcop, hδ_eq⟩ := isMiddleFreeCoprime_iff δ μ |>.mp hmid
  obtain ⟨B, C, hB_gt_q, hB_lt_C, hC_gt_μq, hC_le_top, hid, hN2_B, hN1_BC⟩ :=
    exists_middle_free_anchors hR hu hN hμ_eq hcop hq
  let X : ℕ := if 2 ≤ N then q + 1 else 2 * q + 1
  have hX_gt_q : q < X := by dsimp [X]; split_ifs <;> omega
  have hX_lt_qB : X < q * B := by
    dsimp [X]; split_ifs with hN2
    · have h1 : 2 * q + 1 ≤ B := hN2_B hN2
      have h2 : 1 * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
      omega
    · obtain ⟨hB1, _⟩ := hN1_BC (by omega)
      rw [hB1]
      have h2 : 2 * (q + 1) ≤ q * (q + 1) := Nat.mul_le_mul_right (q + 1) hq
      omega
  have hno_sum_X : ∀ a₁ a₂ a₃ : ℕ, a₁ + a₂ + a₃ ≤ q → a₁ + a₂ * B + a₃ * C ≠ X := by
    intro a₁ a₂ a₃ hsum hsumX
    dsimp [X] at hsumX
    split_ifs at hsumX with hN2
    · have hB2 : 2 * q + 1 ≤ B := hN2_B hN2
      have hC2 : 2 * q + 1 < C := lt_of_le_of_lt hB2 hB_lt_C
      rcases (by omega : a₂ = 0 ∧ a₃ = 0 ∨ 1 ≤ a₂ ∨ 1 ≤ a₃) with ⟨rfl, rfl⟩ | ha2 | ha3
      · omega
      · have := Nat.mul_le_mul_right B ha2; omega
      · have := Nat.mul_le_mul_right C ha3; omega
    · obtain ⟨hB1, hC_ge⟩ := hN1_BC (by omega)
      by_cases ha3 : 1 ≤ a₃
      · have := Nat.mul_le_mul_right C ha3; omega
      · have ha3_0 : a₃ = 0 := by omega
        rw [ha3_0, zero_mul, add_zero, hB1] at hsumX
        rcases (by omega : a₂ = 0 ∨ a₂ = 1 ∨ 2 ≤ a₂) with rfl | rfl | ha2
        · omega
        · omega
        · have := Nat.mul_le_mul_right (q + 1) ha2; omega
  let S : Fin 5 → ℤ := ![0, (q : ℤ), (X : ℤ), (q : ℤ) * (B : ℤ), (q : ℤ) * (C : ℤ)]
  have hS_sm : StrictMono S := by
    have hS0 : S 0 = 0 := rfl
    have hS1 : S 1 = (q : ℤ) := rfl
    have hS2 : S 2 = (X : ℤ) := rfl
    have hS3 : S 3 = (q : ℤ) * (B : ℤ) := rfl
    have hS4 : S 4 = (q : ℤ) * (C : ℤ) := rfl
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i
    · change S 0 < S 1; rw [hS0, hS1]; omega
    · change S 1 < S 2; rw [hS1, hS2]; exact Int.ofNat_lt.mpr hX_gt_q
    · change S 2 < S 3; rw [hS2, hS3, ← Nat.cast_mul]; exact Int.ofNat_lt.mpr hX_lt_qB
    · change S 3 < S 4; rw [hS3, hS4]
      exact mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hB_lt_C) (by omega)
  have hS_prim : IsPrimitiveAlphabet S := by
    rw [isPrimitiveAlphabet_iff]
    refine ⟨rfl, Nat.dvd_one.mp ?_⟩
    set g := Finset.univ.gcd fun i : Fin 5 ↦ (S i).natAbs
    have hdq : (g : ℤ) ∣ (q : ℤ) :=
      Int.ofNat_dvd_left.mpr (by
        simpa [S] using Finset.gcd_dvd (f := fun i : Fin 5 ↦ (S i).natAbs) (Finset.mem_univ 1))
    have hdX : (g : ℤ) ∣ (X : ℤ) :=
      Int.ofNat_dvd_left.mpr (by
        simpa [S] using Finset.gcd_dvd (f := fun i : Fin 5 ↦ (S i).natAbs) (Finset.mem_univ 2))
    have hX_one : ∃ m : ℤ, (X : ℤ) - m * (q : ℤ) = 1 := by
      dsimp [X]; split_ifs
      · exact ⟨1, by push_cast; ring⟩
      · exact ⟨2, by push_cast; ring⟩
    obtain ⟨m, hm⟩ := hX_one
    exact Int.ofNat_dvd_left.mp (hm ▸ dvd_sub hdX (dvd_mul_of_dvd_right hdq m))
  have hS_mod : IsOrderModel q T S := by
    refine isOrderModel_iff_int.mpr ⟨hT, hS_sm, fun γ hγb hγm ↦ ⟨fun hdotR ↦ ?_, fun hdotI ↦ ?_⟩⟩
    · obtain ⟨k, rfl⟩ := exists_zsmul_eq_of_shortRelRank_one hrank hδ hgcd ⟨hγb, hγm, hdotR⟩
      rw [dotInt_def, Fin.sum_univ_five]
      simp only [hδ_eq, S, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      calc k * (R : ℤ) * 0 + k * (u : ℤ) * (q : ℤ) + k * 0 * (X : ℤ) +
            k * -(μ : ℤ) * ((q : ℤ) * (B : ℤ)) + k * (N : ℤ) * ((q : ℤ) * (C : ℤ))
          = k * (q : ℤ) * ((u : ℤ) - ((μ : ℤ) * (B : ℤ) - (N : ℤ) * (C : ℤ))) := by ring
        _ = 0 := by rw [hid, sub_self, mul_zero]
    · have hγ2_zero : γ 2 = 0 := by
        have no_pos : ∀ ν : Fin 5 → ℤ, IsBalanced ν → balancedMass ν ≤ q →
            dotInt S ν = 0 → 0 < ν 2 → False := fun ν hνb hνm hνd hνp ↦ by
          have hm5 : (ν 0).toNat + (ν 1).toNat + (ν 2).toNat + (ν 3).toNat + (ν 4).toNat ≤ q := by
            simpa [balancedMass_def, Fin.sum_univ_five, add_assoc] using hνm
          rw [dotInt_def, Fin.sum_univ_five] at hνd
          simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
            zero_add] at hνd
          have hX_mod : ∃ t : ℤ, (X : ℤ) = t * (q : ℤ) + 1 := by
            dsimp [X]; split_ifs
            · exact ⟨1, by push_cast; ring⟩
            · exact ⟨2, by push_cast; ring⟩
          obtain ⟨t, htX⟩ := hX_mod
          have hdvd_q : (q : ℤ) ∣ ν 2 :=
            ⟨-(ν 2 * t + ν 1 + ν 3 * (B : ℤ) + ν 4 * (C : ℤ)), by rw [htX] at hνd; linarith⟩
          obtain ⟨l, hl⟩ := hdvd_q
          have hl1 : l = 1 := by
            have hν2_le : ν 2 ≤ (q : ℤ) := by omega
            have hl_pos : 0 < l := pos_of_mul_pos_right (hl ▸ hνp) (by omega)
            have hl_le1 : l ≤ 1 := by
              by_contra hgt1
              have hge : (q : ℤ) ≤ (q : ℤ) * (l - 1) :=
                le_mul_of_one_le_right (by omega) (by omega)
              have hexp : (q : ℤ) * (l - 1) = ν 2 - (q : ℤ) := by rw [hl]; ring
              linarith
            omega
          have hν2_q : ν 2 = (q : ℤ) := by rw [hl, hl1, mul_one]
          have hnp : ν 0 ≤ 0 ∧ ν 1 ≤ 0 ∧ ν 3 ≤ 0 ∧ ν 4 ≤ 0 := by rw [hν2_q] at hm5; omega
          let a₁ := (-ν 1).toNat; let a₂ := (-ν 3).toNat; let a₃ := (-ν 4).toNat
          have ha_sum : a₁ + a₂ + a₃ ≤ q := by
            have hs := (isBalanced_iff ν).mp hνb
            rw [Fin.sum_univ_five, hν2_q] at hs
            dsimp [a₁, a₂, a₃]; omega
          have ha_eq : a₁ + a₂ * B + a₃ * C = X := by
            have hZ : ((a₁ + a₂ * B + a₃ * C : ℕ) : ℤ) = (X : ℤ) := by
              have hq_eq :
                  (q : ℤ) * ((X : ℤ) - ((-ν 1) + (-ν 3) * (B : ℤ) + (-ν 4) * (C : ℤ))) = 0 := by
                rw [hν2_q] at hνd; linarith
              have h0 := (mul_eq_zero.mp hq_eq).resolve_left (by omega)
              push_cast; dsimp [a₁, a₂, a₃]
              have h1 : ((-ν 1).toNat : ℤ) = -ν 1 := by omega
              have h3 : ((-ν 3).toNat : ℤ) = -ν 3 := by omega
              have h4 : ((-ν 4).toNat : ℤ) = -ν 4 := by omega
              rw [h1, h3, h4]
              linarith
            exact_mod_cast hZ
          exact hno_sum_X a₁ a₂ a₃ ha_sum ha_eq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact no_pos (-γ) hγb.neg (by rwa [hγb.balancedMass_neg_eq])
            (by rw [dotInt_neg_right, hdotI, neg_zero]) (by simp; omega)
        · exact no_pos γ hγb hγm hdotI hgt
      let η : Fin 4 → ℤ := ![γ 0, γ 1, γ 3, γ 4]
      have hηb : IsBalanced η := (isBalanced_iff _).mpr (by
        have hs := (isBalanced_iff γ).mp hγb
        rw [Fin.sum_univ_five, hγ2_zero] at hs; rw [Fin.sum_univ_four]; dsimp [η]; omega)
      have hηm : balancedMass η ≤ q := by
        have hm : balancedMass η = balancedMass γ := by
          rw [balancedMass_def, balancedMass_def, Fin.sum_univ_four, Fin.sum_univ_five, hγ2_zero]
          simp [η, add_assoc]
        exact hm.le.trans hγm
      have hη_dot : η 1 + η 2 * (B : ℤ) + η 3 * (C : ℤ) = 0 := by
        rw [dotInt_def, Fin.sum_univ_five, hγ2_zero] at hdotI
        simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
          zero_mul, zero_add] at hdotI
        have hq_mul : (q : ℤ) * (γ 1 + γ 3 * (B : ℤ) + γ 4 * (C : ℤ)) = 0 := by linarith
        simpa [η] using (mul_eq_zero.mp hq_mul).resolve_left (by omega)
      obtain ⟨k, hk⟩ := middle_free_anchor_rel hR hu hN hμ_eq hcop hB_gt_q hB_lt_C hC_gt_μq
        hid hηb hηm hη_dot
      have hγ_eq : γ = k • δ := by
        ext i; fin_cases i
        · simpa [η, hδ_eq] using congrFun hk 0
        · simpa [η, hδ_eq] using congrFun hk 1
        · simp [hγ2_zero, hδ_eq]
        · simpa [η, hδ_eq] using congrFun hk 2
        · simpa [η, hδ_eq] using congrFun hk 3
      rw [hγ_eq, dotReal_def]
      calc ∑ i : Fin 5, ((k • δ) i : ℝ) * T i
          = (k : ℝ) * dotReal T δ := by
            rw [dotReal_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]
        _ = 0 := by rw [hδ.2.2, mul_zero]
  have hS_diam : alphabetDiam S ≤ μ * q * (q + 1) := by
    rw [alphabetDiam_succ, show (Fin.last 4 : Fin 5) = 4 from rfl]
    simp only [S, Matrix.cons_val_zero, Matrix.cons_val, sub_zero]
    have hμ_le_q : μ ≤ q := hδ.2.1
    have hC_le : C ≤ μ * (q + 1) := by rw [Nat.mul_add, mul_one]; omega
    have hqC : q * C ≤ μ * q * (q + 1) := by
      calc q * C ≤ q * (μ * (q + 1)) := Nat.mul_le_mul_left q hC_le
        _ = μ * q * (q + 1) := by ring
    exact Int.toNat_le.mpr (by exact_mod_cast hqC)
  exact ⟨S, hS_prim, hS_mod, hS_diam⟩

/-- **`M-prop:rank-one-mass`**: for `2 ≤ q` and any strictly increasing five-letter real alphabet
`T` with `shortRelRank q T = 1` and primitive balanced generator `δ ∈ zeroProfile q T`
(`alphabetGcd δ = 1`) of mass `μ = balancedMass δ`, we have `2 ≤ μ ≤ q` and `T` admits a primitive
order-preserving `q`-model of diameter at most `μ * q * (q + 1)`. -/
theorem rank_one_five_mass_bound {q : ℕ} (hq : 2 ≤ q)
    {T : Fin 5 → ℝ} (hT : StrictMono T) (hrank : shortRelRank q T = 1)
    {δ : Fin 5 → ℤ} (hδ : δ ∈ zeroProfile q T) (hgcd : alphabetGcd δ = 1) :
    2 ≤ balancedMass δ ∧ balancedMass δ ≤ q ∧
      ∃ S : Fin 5 → ℤ,
        IsPrimitiveAlphabet S ∧ IsOrderModel q T S ∧
        alphabetDiam S ≤ balancedMass δ * q * (q + 1) := by
  have hne : δ ≠ 0 := fun hz ↦ by
    have : alphabetGcd (0 : Fin 5 → ℤ) = 0 := by
      rw [alphabetGcd_def]; exact Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
    rw [hz, this] at hgcd; omega
  have hμ_ge : 2 ≤ balancedMass δ := two_le_balancedMass_of_strictMono hT hδ.1 hne hδ.2.2
  refine ⟨hμ_ge, hδ.2.1, ?_⟩
  obtain ⟨bRev, bNeg, hcases⟩ := rank_one_support_reduction hT hδ.1 hgcd hδ.2.2
  obtain ⟨hT', hδ', hgcd', hmass', hrank'⟩ :=
    symRel_shortRelRank_eq hT hrank hδ hgcd bRev bNeg
  suffices ∃ S' : Fin 5 → ℤ,
      IsPrimitiveAlphabet S' ∧
      IsOrderModel q (if bRev then fun i ↦ -T (Fin.rev i) else T) S' ∧
      alphabetDiam S' ≤ balancedMass δ * q * (q + 1) by
    obtain ⟨S', hp', hm', hd'⟩ := this
    exact symModel_lift bRev hp' hm' hd'
  rcases hcases with c1 | c2 | c3 | c4 | c5
  · obtain ⟨S', hp', hm', hd'⟩ := five_rank_one_model_near_end hq hT' hrank' hδ' hgcd' c1
    rw [hmass'] at hd'; exact ⟨S', hp', hm', hd'⟩
  · obtain ⟨i, hη_ne, hpos, hneg, hdrop⟩ := hasMassDropFacet_iff _ _ |>.mp c2
    obtain ⟨S', hp', hm', hd'⟩ :=
      five_rank_one_mass_drop_model hq hT' hrank' hδ' hgcd' hη_ne hpos hneg
    rw [hmass'] at hd'
    have hbudget : balancedMass δ * q ^ 2 +
        balancedMass (gcdReduce (mergeAdjacent (symRel bRev bNeg δ) i)) * (q + 1) ≤
        balancedMass δ * q * (q + 1) := by
      have hle_sub : balancedMass (gcdReduce (mergeAdjacent (symRel bRev bNeg δ) i)) + 1 ≤
          balancedMass δ := hdrop
      have hμ_le_q : balancedMass δ ≤ q := hδ.2.1
      nlinarith
    exact ⟨S', hp', hm', hd'.trans hbudget⟩
  · obtain ⟨S', hp', hm', hd'⟩ := five_rank_one_two_zero_gap_model hq hT' hrank' hδ' hgcd' c3
    rw [hmass'] at hd'; exact ⟨S', hp', hm', hd'⟩
  · rw [← hmass'] at c4
    obtain ⟨S', hp', hm', hd'⟩ := five_rank_one_three_anchor_model hq hT' hrank' hδ' hgcd' c4
    rw [hmass'] at hd'; exact ⟨S', hp', hm', hd'⟩
  · rw [← hmass'] at c5
    obtain ⟨S', hp', hm', hd'⟩ := five_rank_one_middle_free_model hq hT' hrank' hδ' hgcd' c5
    rw [hmass'] at hd'; exact ⟨S', hp', hm', hd'⟩

end TwoZeroGapAndExplicitRankOne

section UniversalFiveLetterBound

/-- Special `q = 2` relation-free five-letter alphabet `![0, 1, 4, 9, 11]`
(`M-thm:sharp-five-model`, `M-cor:five-rank-zero`). -/
def fiveRelFreeTwo : Fin 5 → ℤ := ![0, 1, 4, 9, 11]

/-- Definitional unfolding of `fiveRelFreeTwo`. -/
theorem fiveRelFreeTwo_def : fiveRelFreeTwo = ![0, 1, 4, 9, 11] := by rfl

/-- Exhaustive-search optimal `q = 3` relation-free five-letter alphabet `![0, 1, 15, 18, 23]`
(`lines 1062–1063`, `2309`). -/
def fiveRelFreeThree : Fin 5 → ℤ := ![0, 1, 15, 18, 23]

/-- Definitional unfolding of `fiveRelFreeThree`. -/
theorem fiveRelFreeThree_def : fiveRelFreeThree = ![0, 1, 15, 18, 23] := by rfl

/-- Exhaustive-search optimal `q = 4` relation-free five-letter alphabet `![0, 1, 24, 37, 41]`
(`lines 1063–1064`, `2309`). -/
def fiveRelFreeFour : Fin 5 → ℤ := ![0, 1, 24, 37, 41]

/-- Definitional unfolding of `fiveRelFreeFour`. -/
theorem fiveRelFreeFour_def : fiveRelFreeFour = ![0, 1, 24, 37, 41] := by rfl

/-- Explicit five-letter relation-free integer construction (`M-cor:five-rank-zero`):
`![0, 1, 4, 9, 11]` for `q = 2` and `Fin.snoc (rankZeroFourModel q) (q * L_4(q) + 1)` for
`q ≥ 3`. -/
def fiveRankZeroModel (q : ℕ) : Fin 5 → ℤ :=
  if q = 2 then fiveRelFreeTwo
  else Fin.snoc (rankZeroFourModel q) ((q : ℤ) * rankZeroFourModel q 3 + 1)

/-- Definitional unfolding of `fiveRankZeroModel`. -/
theorem fiveRankZeroModel_def (q : ℕ) :
    fiveRankZeroModel q =
      if q = 2 then fiveRelFreeTwo
      else Fin.snoc (rankZeroFourModel q) ((q : ℤ) * rankZeroFourModel q 3 + 1) := by rfl

private def checkFiveRelFree (q : ℕ) (S : Fin 5 → ℤ) : Bool :=
  let B := 2 * q + 1
  (List.finRange B).all fun c1 ↦
    (List.finRange B).all fun c2 ↦
      (List.finRange B).all fun c3 ↦
        (List.finRange B).all fun c4 ↦
          let d1 : ℤ := (c1.val : ℤ) - (q : ℤ)
          let d2 : ℤ := (c2.val : ℤ) - (q : ℤ)
          let d3 : ℤ := (c3.val : ℤ) - (q : ℤ)
          let d4 : ℤ := (c4.val : ℤ) - (q : ℤ)
          let d0 : ℤ := -(d1 + d2 + d3 + d4)
          let mass : ℕ := d0.toNat + d1.toNat + d2.toNat + d3.toNat + d4.toNat
          let dot : ℤ := d0 * S 0 + d1 * S 1 + d2 * S 2 + d3 * S 3 + d4 * S 4
          !(decide (mass ≤ q) && decide (dot = 0) &&
            !(decide (d1 = 0) && decide (d2 = 0) && decide (d3 = 0) && decide (d4 = 0)))

private lemma hasNoShortRelInt_of_checkFiveRelFree {q : ℕ} {S : Fin 5 → ℤ}
    (hsm : StrictMono S) (hchk : checkFiveRelFree q S = true) : HasNoShortRelInt q S := by
  refine hasNoShortRelInt_iff.mpr ⟨hsm, fun δ hbal hmass hdot ↦ ?_⟩
  have hbd : ∀ i : Fin 5, -(q : ℤ) ≤ δ i ∧ δ i ≤ (q : ℤ) := fun i ↦ by
    have habs := (hbal.natAbs_le_balancedMass i).trans hmass
    omega
  let mkIdx (i : Fin 5) : Fin (2 * q + 1) := ⟨(δ i + (q : ℤ)).toNat, by have := hbd i; omega⟩
  have hval : ∀ i : Fin 5, ((mkIdx i).val : ℤ) - (q : ℤ) = δ i := fun i ↦ by
    dsimp [mkIdx]; have := hbd i; omega
  have h1 := List.all_eq_true.mp hchk (mkIdx 1) (List.mem_finRange _)
  have h2 := List.all_eq_true.mp h1 (mkIdx 2) (List.mem_finRange _)
  have h3 := List.all_eq_true.mp h2 (mkIdx 3) (List.mem_finRange _)
  have h4 := List.all_eq_true.mp h3 (mkIdx 4) (List.mem_finRange _)
  simp only [hval 1, hval 2, hval 3, hval 4] at h4
  have hd0 : -(δ 1 + δ 2 + δ 3 + δ 4) = δ 0 := by
    have hs := (isBalanced_iff δ).mp hbal; rw [Fin.sum_univ_five] at hs; omega
  rw [hd0] at h4
  have hm_eq : (δ 0).toNat + (δ 1).toNat + (δ 2).toNat + (δ 3).toNat + (δ 4).toNat =
      balancedMass δ := by rw [balancedMass_def, Fin.sum_univ_five]
  have hdot_eq : δ 0 * S 0 + δ 1 * S 1 + δ 2 * S 2 + δ 3 * S 3 + δ 4 * S 4 = dotInt S δ := by
    rw [dotInt_def, Fin.sum_univ_five]
  rw [hm_eq, hdot_eq] at h4
  have hnot : (decide (δ 1 = 0) && decide (δ 2 = 0) && decide (δ 3 = 0) && decide (δ 4 = 0)) =
      true := by
    revert h4; simp [hmass, hdot]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnot
  obtain ⟨⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩ := hnot
  have hd0_z : δ 0 = 0 := by rw [← hd0, hd1, hd2, hd3, hd4]; ring
  ext i; fin_cases i <;> assumption

/-- `fiveRelFreeTwo` (`![0, 1, 4, 9, 11]`) is primitive, has diameter `11`, and has no nonzero
`2`-relation. -/
theorem hasNoShortRelInt_fiveRelFreeTwo :
    IsPrimitiveAlphabet fiveRelFreeTwo ∧
      HasNoShortRelInt 2 fiveRelFreeTwo ∧
      alphabetDiam fiveRelFreeTwo = 11 := by
  have hsm : StrictMono fiveRelFreeTwo := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [fiveRelFreeTwo]
  have hprim : IsPrimitiveAlphabet fiveRelFreeTwo := by
    rw [isPrimitiveAlphabet_iff]; refine ⟨by decide, Nat.dvd_one.mp ?_⟩
    simpa [fiveRelFreeTwo] using Finset.gcd_dvd
      (f := fun i : Fin 5 ↦ (fiveRelFreeTwo i).natAbs) (Finset.mem_univ 1)
  exact ⟨hprim, hasNoShortRelInt_of_checkFiveRelFree hsm (by decide), by decide⟩

/-- `fiveRelFreeThree` (`![0, 1, 15, 18, 23]`) is primitive, has diameter `23`, and has no nonzero
`3`-relation (`lines 1062–1063`). -/
theorem hasNoShortRelInt_fiveRelFreeThree :
    IsPrimitiveAlphabet fiveRelFreeThree ∧
      HasNoShortRelInt 3 fiveRelFreeThree ∧
      alphabetDiam fiveRelFreeThree = 23 := by
  have hsm : StrictMono fiveRelFreeThree := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [fiveRelFreeThree]
  have hprim : IsPrimitiveAlphabet fiveRelFreeThree := by
    rw [isPrimitiveAlphabet_iff]; refine ⟨by decide, Nat.dvd_one.mp ?_⟩
    simpa [fiveRelFreeThree] using Finset.gcd_dvd
      (f := fun i : Fin 5 ↦ (fiveRelFreeThree i).natAbs) (Finset.mem_univ 1)
  exact ⟨hprim, hasNoShortRelInt_of_checkFiveRelFree hsm (by decide), by decide⟩

/-- `fiveRelFreeFour` (`![0, 1, 24, 37, 41]`) is primitive, has diameter `41`, and has no nonzero
`4`-relation (`lines 1063–1064`). -/
theorem hasNoShortRelInt_fiveRelFreeFour :
    IsPrimitiveAlphabet fiveRelFreeFour ∧
      HasNoShortRelInt 4 fiveRelFreeFour ∧
      alphabetDiam fiveRelFreeFour = 41 := by
  have hsm : StrictMono fiveRelFreeFour := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [fiveRelFreeFour]
  have hprim : IsPrimitiveAlphabet fiveRelFreeFour := by
    rw [isPrimitiveAlphabet_iff]; refine ⟨by decide, Nat.dvd_one.mp ?_⟩
    simpa [fiveRelFreeFour] using Finset.gcd_dvd
      (f := fun i : Fin 5 ↦ (fiveRelFreeFour i).natAbs) (Finset.mem_univ 1)
  exact ⟨hprim, hasNoShortRelInt_of_checkFiveRelFree hsm (by decide), by decide⟩

/-- **`M-cor:five-rank-zero`**: for every `q ≥ 2`, `fiveRankZeroModel q` is primitive, strictly
increasing, and `q`-relation-free with diameter at most `q ^ 2 * (q + 1)` (at `q = 2` diameter
`11`, and for `q ≥ 3` diameter at most `(q ^ 3 + 3 * q ^ 2 + 4 * q + 2) / 2 < q ^ 2 * (q + 1)`). -/
theorem five_rank_zero_explicit {q : ℕ} (hq : 2 ≤ q) :
    IsPrimitiveAlphabet (fiveRankZeroModel q) ∧
      HasNoShortRelInt q (fiveRankZeroModel q) ∧
      alphabetDiam (fiveRankZeroModel q) ≤ q ^ 2 * (q + 1) ∧
      (3 ≤ q → alphabetDiam (fiveRankZeroModel q) ≤ (q ^ 3 + 3 * q ^ 2 + 4 * q + 2) / 2 ∧
        (q ^ 3 + 3 * q ^ 2 + 4 * q + 2) / 2 < q ^ 2 * (q + 1)) := by
  by_cases hq2 : q = 2
  · subst hq2
    obtain ⟨hp, hno, hd⟩ := hasNoShortRelInt_fiveRelFreeTwo
    rw [fiveRankZeroModel_def]; simp only [↓reduceIte]
    exact ⟨hp, hno, by omega, fun h3 ↦ absurd h3 (by decide)⟩
  · have hq3 : 3 ≤ q := by omega
    rw [fiveRankZeroModel_def]; simp only [hq2, ↓reduceIte]
    have hprim : IsPrimitiveAlphabet
        (Fin.snoc (rankZeroFourModel q) ((q : ℤ) * rankZeroFourModel q 3 + 1)) :=
      isPrimitiveAlphabet_snoc (isPrimitiveAlphabet_rankZeroFourModel q) _
    have hno : HasNoShortRelInt q
        (Fin.snoc (rankZeroFourModel q) ((q : ℤ) * rankZeroFourModel q 3 + 1)) :=
      hasNoShortRelInt_append_qc_plus_one (by decide : 1 ≤ 4) (by omega : 1 ≤ q)
        (hasNoShortRelInt_rankZeroFourModel hq) (by simp)
    have hc_eq : rankZeroFourModel q 3 = ((minRelFreeDiam 4 q : ℕ) : ℤ) := by
      have h1 := alphabetDiam_rankZeroFourModel q
      have h2 := minRelFreeDiam_four_eq hq
      rw [alphabetDiam_succ, show (Fin.last 3 : Fin 4) = 3 from rfl,
        rankZeroFourModel_zero, sub_zero] at h1
      have hc_nn : 0 ≤ rankZeroFourModel q 3 := by
        have := (hasNoShortRelInt_rankZeroFourModel hq).1.monotone (Fin.zero_le 3)
        simpa using this
      omega
    have hdiam_eq : alphabetDiam
        (Fin.snoc (rankZeroFourModel q) ((q : ℤ) * rankZeroFourModel q 3 + 1)) =
        q * minRelFreeDiam 4 q + 1 := by
      rw [alphabetDiam_snoc_of_nonneg (by decide : 1 ≤ 4) (by simp)
        (by rw [hc_eq]; positivity), hc_eq]
      have :
          (q : ℤ) * (minRelFreeDiam 4 q : ℤ) + 1 = ((q * minRelFreeDiam 4 q + 1 : ℕ) : ℤ) := by
        push_cast; rfl
      rw [this, Int.toNat_natCast]
    have hmid_le : q * minRelFreeDiam 4 q + 1 ≤ (q ^ 3 + 3 * q ^ 2 + 4 * q + 2) / 2 := by
      have h2m : 2 * minRelFreeDiam 4 q ≤ q ^ 2 + 3 * q + 4 := by
        rw [minRelFreeDiam_four_eq hq]
        by_cases hp : q % 2 = 1
        · have heven : 2 ∣ (q + 1) * (q + 2) := by
            have : 2 ∣ q + 1 := by omega
            exact dvd_mul_of_dvd_left this _
          obtain ⟨t, ht⟩ := heven
          simp only [hp, ↓reduceIte]
          rw [ht, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
          nlinarith
        · have heven : 2 ∣ (q + 1) * (q + 2) := by
            have : 2 ∣ q + 2 := by omega
            exact dvd_mul_of_dvd_right this _
          obtain ⟨t, ht⟩ := heven
          simp only [hp, ↓reduceIte, add_zero]
          rw [ht, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
          nlinarith
      have hmul : 2 * (q * minRelFreeDiam 4 q + 1) ≤ q ^ 3 + 3 * q ^ 2 + 4 * q + 2 := by
        nlinarith
      omega
    have hstrict : (q ^ 3 + 3 * q ^ 2 + 4 * q + 2) / 2 < q ^ 2 * (q + 1) := by
      have hgap : q ^ 3 + 3 * q ^ 2 + 4 * q + 2 + 2 ≤ 2 * (q ^ 2 * (q + 1)) := by
        have hq_sq : 4 * q + 4 ≤ q ^ 2 * (q - 1) := by
          have h1 : 2 ≤ q - 1 := by omega
          have h2 := Nat.mul_le_mul_left (q ^ 2) h1
          nlinarith
        have hexp : q ^ 2 * (q - 1) + (q ^ 3 + 3 * q ^ 2) = 2 * (q ^ 2 * (q + 1)) := by
          zify [show 1 ≤ q by omega]; ring
        omega
      omega
    exact ⟨hprim, hno, (hdiam_eq ▸ hmid_le).trans hstrict.le,
      fun _ ↦ ⟨hdiam_eq ▸ hmid_le, hstrict⟩⟩

/-- **`M-cor:five-rank-zero` (`L_5(q)` upper bound)**: `minRelFreeDiam 5 q ≤ q ^ 2 * (q + 1)` for
every `q ≥ 2`, with `L_5(3) ≤ 23` and `L_5(4) ≤ 41`. -/
theorem minRelFreeDiam_five_le {q : ℕ} (hq : 2 ≤ q) :
    minRelFreeDiam 5 q ≤ q ^ 2 * (q + 1) ∧
      minRelFreeDiam 5 2 ≤ 11 ∧
      minRelFreeDiam 5 3 ≤ 23 ∧
      minRelFreeDiam 5 4 ≤ 41 := by
  refine ⟨(minRelFreeDiam_le (five_rank_zero_explicit hq).2.1).trans
      (five_rank_zero_explicit hq).2.2.1,
    (minRelFreeDiam_le hasNoShortRelInt_fiveRelFreeTwo.2.1).trans_eq
      hasNoShortRelInt_fiveRelFreeTwo.2.2,
    (minRelFreeDiam_le hasNoShortRelInt_fiveRelFreeThree.2.1).trans_eq
      hasNoShortRelInt_fiveRelFreeThree.2.2,
    (minRelFreeDiam_le hasNoShortRelInt_fiveRelFreeFour.2.1).trans_eq
      hasNoShortRelInt_fiveRelFreeFour.2.2⟩

/-- **`M-thm:sharp-five-model` (model construction)**: every strictly increasing five-letter real
alphabet admits a primitive order-preserving `q`-model of diameter at most `q ^ 2 * (q + 1)` for
every `q ≥ 2`. -/
theorem sharp_five_model {q : ℕ} (hq : 2 ≤ q) {T : Fin 5 → ℝ} (hT : StrictMono T) :
    ∃ S : Fin 5 → ℤ,
      IsPrimitiveAlphabet S ∧ IsOrderModel q T S ∧ alphabetDiam S ≤ q ^ 2 * (q + 1) := by
  have hlt : shortRelRank q T < 4 := shortRelRank_lt (n := 4) (by decide) q hT
  rcases (by omega : shortRelRank q T = 0 ∨ shortRelRank q T = 1 ∨
      shortRelRank q T = 2 ∨ shortRelRank q T = 3) with hr0 | hr1 | hr2 | hr3
  · have hno : HasNoShortRel q T := (hasNoShortRel_iff_shortRelRank_eq_zero hT).mpr hr0
    obtain ⟨hprim, hnoI, hdiam, _⟩ := five_rank_zero_explicit hq
    exact ⟨fiveRankZeroModel q, hprim, hno.isOrderModel_iff.mpr hnoI, hdiam⟩
  · obtain ⟨δ, hδ_mem, hgcd, _, hμ_le, _, _⟩ :=
      exists_primitive_generator_of_shortRelRank_one (n := 4) (by decide) hT hr1
    obtain ⟨_, _, S, hprim, hmod, hdiam⟩ :=
      rank_one_five_mass_bound hq hT hr1 hδ_mem hgcd
    exact ⟨S, hprim, hmod, hdiam.trans (by nlinarith)⟩
  · obtain ⟨S, hprim, hmod, hdiam⟩ :=
      corank_two_primitive_model (n := 4) (by decide) hq hT hr2
    exact ⟨S, hprim, hmod, by simpa using hdiam⟩
  · obtain ⟨S, _, hprim, _, hmod, _, _, hdiam⟩ :=
      max_rank_primitive_model (n := 4) (by decide) hT hr3
    have hpow_le : q ^ (4 - 1) ≤ q ^ 2 * (q + 1) := by change q ^ 3 ≤ q ^ 2 * (q + 1); nlinarith
    exact ⟨S, hprim, hmod, hdiam.trans hpow_le⟩

/-- **`M-thmB` / `M-thm:sharp-five-model` (exact universal five-letter radius)**:
`H_5(q) = q ^ 2 * (q + 1)` for every `q ≥ 2`. -/
theorem universalModelDiam_five_eq {q : ℕ} (hq : 2 ≤ q) :
    universalModelDiam 5 q = q ^ 2 * (q + 1) := by
  refine le_antisymm (universalModelDiam_le fun T hT ↦ ?_) ?_
  · obtain ⟨S, _, hmod, hdiam⟩ := sharp_five_model hq hT
    exact (minModelDiam_le hmod).trans hdiam
  · obtain ⟨T, hT, _, hmin⟩ := corank_two_universal_sharp 2 hq
    have hmin' : q ^ 2 * (q + 1) = minModelDiam q T := by simpa using hmin.symm
    exact hmin'.trans_le (minModelDiam_le_universalModelDiam (q := q) hT)

/-- **Main Theorem B (`M-thmB`, lines 148–150)**: for every `q ≥ 2`, every ordered five-element
real alphabet admits a primitive order-preserving `q`-model of diameter at most `q ^ 2 * (q + 1)`,
and `H_5(q) = q ^ 2 * (q + 1)`. -/
theorem theorem_B {q : ℕ} (hq : 2 ≤ q) :
    (∀ T : Fin 5 → ℝ, StrictMono T →
      ∃ S : Fin 5 → ℤ, IsPrimitiveAlphabet S ∧ IsOrderModel q T S ∧
        alphabetDiam S ≤ q ^ 2 * (q + 1)) ∧
    universalModelDiam 5 q = q ^ 2 * (q + 1) :=
  ⟨fun _ hT ↦ sharp_five_model hq hT, universalModelDiam_five_eq hq⟩

/-- **`S-tab:instances` (`lines 2316–2335`)**: exact numerical verification of the five-letter
relation-free constructions `fiveRankZeroModel q`, their diameters, and the four-letter rank-one
equality models `corankTwoModel 1 q` for `q = 2..8`. -/
theorem five_instances_table :
    (fiveRankZeroModel 2 = ![0, 1, 4, 9, 11] ∧ alphabetDiam (fiveRankZeroModel 2) = 11 ∧
      corankTwoModel 1 2 = ![0, 1, 3, 6]) ∧
    (fiveRankZeroModel 3 = ![0, 1, 7, 11, 34] ∧ alphabetDiam (fiveRankZeroModel 3) = 34 ∧
      corankTwoModel 1 3 = ![0, 1, 4, 12]) ∧
    (fiveRankZeroModel 4 = ![0, 1, 11, 15, 61] ∧ alphabetDiam (fiveRankZeroModel 4) = 61 ∧
      corankTwoModel 1 4 = ![0, 1, 5, 20]) ∧
    (fiveRankZeroModel 5 = ![0, 1, 16, 22, 111] ∧ alphabetDiam (fiveRankZeroModel 5) = 111 ∧
      corankTwoModel 1 5 = ![0, 1, 6, 30]) ∧
    (fiveRankZeroModel 6 = ![0, 1, 22, 28, 169] ∧ alphabetDiam (fiveRankZeroModel 6) = 169 ∧
      corankTwoModel 1 6 = ![0, 1, 7, 42]) ∧
    (fiveRankZeroModel 7 = ![0, 1, 29, 37, 260] ∧ alphabetDiam (fiveRankZeroModel 7) = 260 ∧
      corankTwoModel 1 7 = ![0, 1, 8, 56]) ∧
    (fiveRankZeroModel 8 = ![0, 1, 37, 45, 361] ∧ alphabetDiam (fiveRankZeroModel 8) = 361 ∧
      corankTwoModel 1 8 = ![0, 1, 9, 72]) := by
  have mk5 : ∀ q a b c, rankZeroFourModel q = ![0, 1, a, b] → (q : ℤ) * b + 1 = c → q ≠ 2 →
      fiveRankZeroModel q = ![0, 1, a, b, c] := fun q a b c h4 hc hq2 ↦ by
    rw [fiveRankZeroModel_def, h4]; simp only [hq2, ↓reduceIte]
    ext i; fin_cases i <;> simp [hc]
  have mk4 : ∀ (q : ℕ) (a b : ℤ), (q : ℤ) + 1 = a → (q : ℤ) * ((q : ℤ) + 1) = b →
      corankTwoModel 1 q = ![0, 1, a, b] := fun q a b ha hb ↦ by
    ext i; fin_cases i
    · simp
    · simp
    · exact (corankTwoModel_succ_succ 1 q 0).trans (by simpa using ha)
    · exact (corankTwoModel_succ_succ 1 q 1).trans (by simpa using hb)
  obtain ⟨_, h4_3, h4_4, h4_5, h4_6, h4_7, h4_8⟩ := rankZeroFourModel_table
  have f2 : fiveRankZeroModel 2 = ![0, 1, 4, 9, 11] := by
    rw [fiveRankZeroModel_def]; simp [fiveRelFreeTwo_def]
  have f3 := mk5 3 7 11 34 h4_3 (by decide) (by decide)
  have f4 := mk5 4 11 15 61 h4_4 (by decide) (by decide)
  have f5 := mk5 5 16 22 111 h4_5 (by decide) (by decide)
  have f6 := mk5 6 22 28 169 h4_6 (by decide) (by decide)
  have f7 := mk5 7 29 37 260 h4_7 (by decide) (by decide)
  have f8 := mk5 8 37 45 361 h4_8 (by decide) (by decide)
  refine ⟨⟨f2, by rw [f2]; decide, mk4 2 3 6 rfl rfl⟩,
    ⟨f3, by rw [f3]; decide, mk4 3 4 12 rfl rfl⟩,
    ⟨f4, by rw [f4]; decide, mk4 4 5 20 rfl rfl⟩,
    ⟨f5, by rw [f5]; decide, mk4 5 6 30 rfl rfl⟩,
    ⟨f6, by rw [f6]; decide, mk4 6 7 42 rfl rfl⟩,
    ⟨f7, by rw [f7]; decide, mk4 7 8 56 rfl rfl⟩,
    ⟨f8, by rw [f8]; decide, mk4 8 9 72 rfl rfl⟩⟩

end UniversalFiveLetterBound

end Papers.arxiv_2609_08915
