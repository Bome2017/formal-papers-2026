module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, "Unrestricted Boolean
   Multiplicative Complexity of Four-Term Binary Polynomial Multiplication: Rational Places,
   Hasse Jets, and the Failure of Nonlinear Feedback", arXiv:2608.30238,
   https://arxiv.org/abs/2608.30238. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30238.FirstJetForcing
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# First-Order Feedback Saturation, `MC(Mul_4) = 9`, and the Five-Term Envelope (Sections 8–10)

Formalizes Sections 8, 9, and 10 of the paper:

* **Lemma `lem:JS`** (`jet_separation`): for `U ≤ K_0` with `dim U ≤ 2` and `U ≠ P_0`,
  `T_4 ∩ (S_4 + Λ² K_0 + U ∧ L) = S_4`.
* **Lemma `lem:Szero`** (`zero_wedge_structure_S`): for `Q, C ∈ S_4`, `Q ∧ C = 0` implies either
  `Q, C` are dependent or `Q, C ∈ ⟨E_0, E_1⟩`.
* **Proposition `prop:nolowsecond`** (`no_low_low_second_feedback`) and
  **Proposition `prop:nogsecond`** (`no_seed_using_second_feedback`).
* **Theorem `thm:jetsaturation`** (`no_second_useful_gate`) together with an explicit unconditional
  non-vacuity witness (`jetsaturation_nonvacuous`).
* **Theorem `thm:main`** (`mc_mul_four`): `multiplicativeComplexity (mulBool 4) = 9`, plus the full
  exact frontier `(0, 1, 3, 6, 9)` for `n = 0, 1, 2, 3, 4` (`mc_mul_frontier`).
* **Section 10**: three-defect quadratic capacity `threeDefectQuadraticCapacity` (`ρ_3(5)`),
  **Conjecture `conj:multidefect`** (`ThreeDefectBooleanEnvelopeConjecture : Prop`), and the
  conditional lower bound `ThreeDefectBooleanEnvelopeConjecture → 13 ≤ MC(Mul_5)`.
-/

public section

namespace Papers.arxiv_2608_30238

open Finset BoolANF Cslib.Circuits.Boolean.Zhegalkin
open scoped Matrix

/-! ## Section 8.1: Lemma `lem:JS` (jet separation) -/

section JetSeparation

private theorem mem_K0_coord_iff (v : Fin 8 → ZMod 2) :
    v ∈ K0 ↔ v 2 = 0 ∧ v 3 = 0 ∧ v 6 = 0 ∧ v 7 = 0 := by
  rw [K0_eq_span]
  constructor
  · intro hv
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun d _ _ ha ↦ by simp [ha]) hv
    rintro _ (rfl | rfl | rfl | rfl) <;> decide
  · rintro ⟨h2, h3, h6, h7⟩
    have hv : v = v 0 • aVec 0 + v 1 • aVec 1 + v 4 • bVec 0 + v 5 • bVec 1 := by
      funext k; fin_cases k <;> simp [aVec_apply, bVec_apply, h2, h3, h6, h7]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert _ _)))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))))

private theorem finrank_P0 : Module.finrank (ZMod 2) P0 = 2 := by
  have hli : LinearIndependent (ZMod 2) ![aVec 0, bVec 0] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    have h0 := congr_fun hc 0
    have h4 := congr_fun hc 4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, aVec_apply, bVec_apply] at h0 h4
    fin_cases i
    · simpa using h0
    · simpa using h4
  have hrange : Set.range ![aVec 0, bVec 0] = {aVec 0, bVec 0} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  rw [P0_eq_span, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private theorem E4_zero_mem_wedgeTwoK0 : E4 0 ∈ wedgeTwoSubspace K0 := by
  have heq : E4 0 = wedge (linForm (aVec 0)) (linForm (bVec 0)) := by
    rw [← quadPart_mul_lin (linForm_mem_linSpace (aVec 0)) (linForm_mem_linSpace (bVec 0)),
      linForm_aVec, linForm_bVec, ← r0_eq_mul,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r0_mem_R4)),
      r0_eq_E4_zero]
  rw [heq]
  refine wedge_mem_wedgeTwoSubspace ?_ ?_
  · rw [K0_eq_span]; exact Submodule.subset_span (Set.mem_insert _ _)
  · rw [K0_eq_span]; exact Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

private theorem E4_one_mem_wedgeTwoK0 : E4 1 ∈ wedgeTwoSubspace K0 := by
  have heq : E4 1 = wedge (linForm (aVec 0)) (linForm (bVec 1)) +
      wedge (linForm (aVec 1)) (linForm (bVec 0)) := by
    have h1 : E4 1 = a4 0 * b4 1 + a4 1 * b4 0 := by
      simp [E4_eq_sum, Fin.sum_univ_four, a4_eq_var, b4_eq_var,
        monomial_pair_eq_var_mul_var]
    have hq1 : a4 0 * b4 1 = wedge (linForm (aVec 0)) (linForm (bVec 1)) := by
      rw [← quadPart_mul_lin (linForm_mem_linSpace (aVec 0)) (linForm_mem_linSpace (bVec 1)),
        linForm_aVec, linForm_bVec]
      have hm : a4 0 * b4 1 = monomial ({0, 5} : Finset (Fin 8)) := by
        rw [a4_eq_var, b4_eq_var, ← monomial_pair_eq_var_mul_var]; rfl
      rw [hm]
      exact (homogPart_eq_self_of_mem (mem_homogSpace_iff.mpr fun S hS ↦ by
        rw [monomial_coeff, ite_eq_right (fun h ↦ hS (by rw [h]; decide))])).symm
    have hq2 : a4 1 * b4 0 = wedge (linForm (aVec 1)) (linForm (bVec 0)) := by
      rw [← quadPart_mul_lin (linForm_mem_linSpace (aVec 1)) (linForm_mem_linSpace (bVec 0)),
        linForm_aVec, linForm_bVec]
      have hm : a4 1 * b4 0 = monomial ({1, 4} : Finset (Fin 8)) := by
        rw [a4_eq_var, b4_eq_var, ← monomial_pair_eq_var_mul_var]; rfl
      rw [hm]
      exact (homogPart_eq_self_of_mem (mem_homogSpace_iff.mpr fun S hS ↦ by
        rw [monomial_coeff, ite_eq_right (fun h ↦ hS (by rw [h]; decide))])).symm
    rw [h1, hq1, hq2]
  rw [heq]
  refine Submodule.add_mem _ (wedge_mem_wedgeTwoSubspace ?_ ?_) (wedge_mem_wedgeTwoSubspace ?_ ?_)
  · rw [K0_eq_span]; exact Submodule.subset_span (Set.mem_insert _ _)
  · rw [K0_eq_span]; exact Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  · rw [K0_eq_span]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · rw [K0_eq_span]; exact Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

/-- **Lemma `lem:JS`** (*jet separation*):
if `U ≤ K_0` has `dim U ≤ 2` and `U ≠ P_0`, then
`T_4 ∩ (S_4 + Λ² K_0 + U ∧ L) = S_4`. -/
theorem jet_separation {U : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hUK0 : U ≤ K0) (hUdim : Module.finrank (ZMod 2) U ≤ 2) (hUne : U ≠ P0) :
    T4 ⊓ ((S4 ⊔ wedgeTwoSubspace K0) ⊔ wedgeWithSubspace U) = S4 := by
  apply le_antisymm _ (le_inf S4_le_T4 (le_sup_left.trans le_sup_left))
  rintro q ⟨hqT, hqW⟩
  rcases Submodule.mem_sup.mp hqW with ⟨sw, hsw, u, hu, hq_eq⟩
  rcases Submodule.mem_sup.mp hsw with ⟨s, hs, w, hw, rfl⟩
  -- `t := q + s = w + u ∈ T4 ∩ (Λ² K_0 + U ∧ L)`.
  let t : BoolANF (Fin 8) := q + s
  have htT : t ∈ T4 := Submodule.add_mem _ hqT (S4_le_T4 hs)
  have htWU : t = w + u := by
    dsimp only [t]; rw [← hq_eq]
    calc s + w + u + s = (s + s) + (w + u) := by abel
      _ = w + u := by rw [add_self, zero_add]
  rcases mem_T4_iff.mp htT with ⟨c, hc⟩
  -- Represent `U` (dim ≤ 2) as `span {u₁, u₂}` so `exists_wedgeWithSubspace_eq_two` applies.
  have hU_span2 : ∃ u₁ u₂ : Fin 8 → ZMod 2,
      u₁ ∈ U ∧ u₂ ∈ U ∧ U = Submodule.span (ZMod 2) {u₁, u₂} := by
    have hcard : Module.finrank (ZMod 2) U = 0 ∨ Module.finrank (ZMod 2) U = 1 ∨
        Module.finrank (ZMod 2) U = 2 := by omega
    rcases hcard with h0 | h1 | h2
    · refine ⟨0, 0, Submodule.zero_mem U, Submodule.zero_mem U, ?_⟩
      rw [Submodule.finrank_eq_zero.mp h0]; simp
    · let b := Module.finBasisOfFinrankEq (ZMod 2) U h1
      refine ⟨(b 0 : Fin 8 → ZMod 2), 0, (b 0).2, Submodule.zero_mem U, le_antisymm ?_ ?_⟩
      · intro v hv
        have hsum := b.sum_repr ⟨v, hv⟩; rw [Fin.sum_univ_one] at hsum
        have hveq : v = (b.repr ⟨v, hv⟩ 0) • (b 0 : Fin 8 → ZMod 2) :=
          congr_arg Subtype.val hsum.symm
        rw [hveq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
      · rw [Submodule.span_le]
        rintro _ (rfl | rfl) <;> [exact (b 0).2; exact Submodule.zero_mem U]
    · let b := Module.finBasisOfFinrankEq (ZMod 2) U h2
      refine ⟨(b 0 : Fin 8 → ZMod 2), (b 1 : Fin 8 → ZMod 2), (b 0).2, (b 1).2,
        le_antisymm ?_ ?_⟩
      · intro v hv
        have hsum := b.sum_repr ⟨v, hv⟩; rw [Fin.sum_univ_two] at hsum
        have hveq : v = (b.repr ⟨v, hv⟩ 0) • (b 0 : Fin 8 → ZMod 2) +
            (b.repr ⟨v, hv⟩ 1) • (b 1 : Fin 8 → ZMod 2) := congr_arg Subtype.val hsum.symm
        rw [hveq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      · rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> [exact (b 0).2; exact (b 1).2]
  obtain ⟨u₁, u₂, hu₁U, hu₂U, hU_eq⟩ := hU_span2
  -- Step 1: every `f ∈ Λ² K_0 + U ∧ L` vanishes on pairs `{i, j} ⊆ {2, 3, 6, 7}` (`i ≠ j`).
  have hvanish_tail : ∀ f ∈ wedgeTwoSubspace K0 ⊔ wedgeWithSubspace U,
      ∀ i j : Fin 8, i ≠ j → (i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7) →
        (j = 2 ∨ j = 3 ∨ j = 6 ∨ j = 7) → f.coeff {i, j} = 0 := by
    intro f hf i j hij hi hj
    have hK_van : ∀ v ∈ K0, v i = 0 ∧ v j = 0 := fun v hv ↦ by
      have h := (mem_K0_coord_iff v).mp hv
      constructor
      · rcases hi with rfl | rfl | rfl | rfl <;>
          [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
      · rcases hj with rfl | rfl | rfl | rfl <;>
          [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
    rcases Submodule.mem_sup.mp hf with ⟨w', hw', u', hu', rfl⟩
    rw [add_coeff]
    have hw0 : w'.coeff {i, j} = 0 := by
      have hcol : altMatrix w' *ᵥ Pi.single j (1 : ZMod 2) ∈ K0 :=
        altSupp_le_of_mem_wedgeTwoSubspace hw' (mem_altSupp_iff.mpr ⟨Pi.single j 1, rfl⟩)
      have h0 := (hK_van _ hcol).1
      simpa [Matrix.mulVec_single, hij] using h0
    have hu0 : u'.coeff {i, j} = 0 := by
      obtain ⟨x, y, rfl⟩ := exists_wedgeWithSubspace_eq_two (hU_eq ▸ hu')
      rw [add_coeff, wedge_linForm_coeff u₁ x hij, wedge_linForm_coeff u₂ y hij,
        (hK_van u₁ (hUK0 hu₁U)).1, (hK_van u₁ (hUK0 hu₁U)).2,
        (hK_van u₂ (hUK0 hu₂U)).1, (hK_van u₂ (hUK0 hu₂U)).2]
      simp
    rw [hw0, hu0, add_zero]
  have ht_in_WU : t ∈ wedgeTwoSubspace K0 ⊔ wedgeWithSubspace U :=
    htWU ▸ Submodule.add_mem_sup hw hu
  have hc4 : c 4 = 0 := by
    have := hvanish_tail t ht_in_WU 2 6 (by decide) (by decide) (by decide)
    rw [hc] at this
    simpa using (targetForm_coeff_ab c 2 2).symm.trans this
  have hc5 : c 5 = 0 := by
    have := hvanish_tail t ht_in_WU 2 7 (by decide) (by decide) (by decide)
    rw [hc] at this
    simpa using (targetForm_coeff_ab c 2 3).symm.trans this
  have hc6 : c 6 = 0 := by
    have := hvanish_tail t ht_in_WU 3 7 (by decide) (by decide) (by decide)
    rw [hc] at this
    simpa using (targetForm_coeff_ab c 3 3).symm.trans this
  -- Step 2: absorb `c 0 • E4 0 + c 1 • E4 1 ∈ Λ² K_0`, leaving `t' = c 2 • E4 2 + c 3 • E4 3`.
  let t' : BoolANF (Fin 8) := c 2 • E4 2 + c 3 • E4 3
  have ht'_eq : t' = t + (c 0 • E4 0 + c 1 • E4 1) := by
    rw [hc, targetForm_eq_sum, Fin.sum_univ_seven]
    simp only [hc4, hc5, hc6, zero_smul, add_zero]
    dsimp only [t']
    have hchar : (2 : BoolANF (Fin 8)) = 0 := by rw [← one_add_one_eq_two]; exact add_self 1
    ring_nf; simp [hchar]
  have ht'_in_WU : t' ∈ wedgeTwoSubspace K0 ⊔ wedgeWithSubspace U := by
    rw [ht'_eq]
    exact Submodule.add_mem _ ht_in_WU (Submodule.mem_sup_left (Submodule.add_mem _
      (Submodule.smul_mem _ _ E4_zero_mem_wedgeTwoK0)
      (Submodule.smul_mem _ _ E4_one_mem_wedgeTwoK0)))
  -- Step 3: for every `f ∈ Λ² K_0 + U ∧ L` and `k ∈ {2, 3, 6, 7}`, `altMatrix f *ᵥ e_k ∈ U`.
  have hcol_U : ∀ f ∈ wedgeTwoSubspace K0 ⊔ wedgeWithSubspace U,
      ∀ k : Fin 8, (k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7) →
        altMatrix f *ᵥ Pi.single k (1 : ZMod 2) ∈ U := by
    intro f hf k hk
    have hK_van : ∀ v ∈ K0, v k = 0 := fun v hv ↦ by
      have h := (mem_K0_coord_iff v).mp hv
      rcases hk with rfl | rfl | rfl | rfl <;>
        [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
    rcases Submodule.mem_sup.mp hf with ⟨w', hw', u', hu', rfl⟩
    rw [altMatrix_add, Matrix.add_mulVec]
    refine Submodule.add_mem _ ?_ ?_
    · have hw0 : altMatrix w' *ᵥ Pi.single k (1 : ZMod 2) = 0 := by
        funext i
        have hcol : altMatrix w' *ᵥ Pi.single i (1 : ZMod 2) ∈ K0 :=
          altSupp_le_of_mem_wedgeTwoSubspace hw' (mem_altSupp_iff.mpr ⟨Pi.single i 1, rfl⟩)
        have h0 := hK_van _ hcol
        have hsym := congr_fun (congr_fun (altMatrix_symm w') k) i
        simp only [Matrix.transpose_apply] at hsym
        simp only [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_smul, one_smul,
          Matrix.col_apply] at h0 ⊢
        rw [hsym]; exact h0
      rw [hw0]; exact Submodule.zero_mem U
    · obtain ⟨x, y, rfl⟩ := exists_wedgeWithSubspace_eq_two (hU_eq ▸ hu')
      rw [altMatrix_add, Matrix.add_mulVec, altMatrix_wedge_linForm_mulVec,
        altMatrix_wedge_linForm_mulVec, dotProduct_single, dotProduct_single,
        dotProduct_single, dotProduct_single, mul_one, mul_one, mul_one, mul_one,
        hK_van u₁ (hUK0 hu₁U), hK_van u₂ (hUK0 hu₂U), zero_smul, zero_smul, add_zero, add_zero]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu₁U) (Submodule.smul_mem _ _ hu₂U)
  -- Compute `altMatrix t' *ᵥ Pi.single k 1` for `k = 3, 7, 2, 6`.
  have ht'_tf : t' = targetForm ![0, 0, c 2, c 3, 0, 0, 0] := by
    rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp [t']
  have hcol_a3 : altMatrix t' *ᵥ Pi.single (3 : Fin 8) (1 : ZMod 2) = c 3 • bVec 0 := by
    rw [ht'_tf]; apply splitABEquiv.injective
    have ha3 : Pi.single (3 : Fin 8) (1 : ZMod 2) = aVec 3 := rfl
    rw [ha3, splitABEquiv_altMatrix_mulVec]
    ext i <;> fin_cases i <;> simp [splitABEquiv_apply, aVec_apply, bVec_apply, hankelMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hcol_b3 : altMatrix t' *ᵥ Pi.single (7 : Fin 8) (1 : ZMod 2) = c 3 • aVec 0 := by
    rw [ht'_tf]; apply splitABEquiv.injective
    have hb3 : Pi.single (7 : Fin 8) (1 : ZMod 2) = bVec 3 := rfl
    rw [hb3, splitABEquiv_altMatrix_mulVec]
    ext i <;> fin_cases i <;> simp [splitABEquiv_apply, aVec_apply, bVec_apply, hankelMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hcol_a2 : altMatrix t' *ᵥ Pi.single (2 : Fin 8) (1 : ZMod 2) =
      c 2 • bVec 0 + c 3 • bVec 1 := by
    rw [ht'_tf]; apply splitABEquiv.injective
    have ha2 : Pi.single (2 : Fin 8) (1 : ZMod 2) = aVec 2 := rfl
    rw [ha2, splitABEquiv_altMatrix_mulVec]
    ext i <;> fin_cases i <;> simp [splitABEquiv_apply, aVec_apply, bVec_apply, hankelMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hcol_b2 : altMatrix t' *ᵥ Pi.single (6 : Fin 8) (1 : ZMod 2) =
      c 2 • aVec 0 + c 3 • aVec 1 := by
    rw [ht'_tf]; apply splitABEquiv.injective
    have hb2 : Pi.single (6 : Fin 8) (1 : ZMod 2) = bVec 2 := rfl
    rw [hb2, splitABEquiv_altMatrix_mulVec]
    ext i <;> fin_cases i <;> simp [splitABEquiv_apply, aVec_apply, bVec_apply, hankelMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hP0_not_le : ¬ (P0 ≤ U) := fun hle ↦
    hUne (Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_P0]; exact hUdim)).symm
  have hc3 : c 3 = 0 := by
    rcases zmod2_eq_zero_or_one (c 3) with h0 | h1
    · exact h0
    · exfalso; apply hP0_not_le
      rw [P0_eq_span, Submodule.span_le]
      rintro _ (rfl | rfl)
      · have := hcol_U t' ht'_in_WU 7 (by decide)
        rwa [hcol_b3, h1, one_smul] at this
      · have := hcol_U t' ht'_in_WU 3 (by decide)
        rwa [hcol_a3, h1, one_smul] at this
  have hc2 : c 2 = 0 := by
    rcases zmod2_eq_zero_or_one (c 2) with h0 | h1
    · exact h0
    · exfalso; apply hP0_not_le
      rw [P0_eq_span, Submodule.span_le]
      rintro _ (rfl | rfl)
      · have := hcol_U t' ht'_in_WU 6 (by decide)
        rwa [hcol_b2, hc3, zero_smul, add_zero, h1, one_smul] at this
      · have := hcol_U t' ht'_in_WU 2 (by decide)
        rwa [hcol_a2, hc3, zero_smul, add_zero, h1, one_smul] at this
  -- Conclude `t = c 0 • E4 0 + c 1 • E4 1 ∈ S4`, hence `q = t + s ∈ S4`.
  have htS : t ∈ S4 := by
    rw [hc, targetForm_eq_sum, Fin.sum_univ_seven]
    simp only [hc2, hc3, hc4, hc5, hc6, zero_smul, add_zero]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (R4_le_S4 (r0_eq_E4_zero ▸ r0_mem_R4)))
      (Submodule.smul_mem _ _ E4_1_mem_S4)
  have hqeq : q = t + s := by dsimp only [t]; rw [add_assoc, add_self, add_zero]
  rw [hqeq]
  exact Submodule.add_mem _ htS hs

end JetSeparation

/-! ## Section 8.2: Lemma `lem:Szero` and Proposition `prop:nolowsecond` -/

section LowLowSecondFeedback

private theorem mem_S4_iff {f : BoolANF (Fin 8)} :
    f ∈ S4 ↔ ∃ q0 q1 q6 qr : ZMod 2, f = q0 • E4 0 + q1 • E4 1 + q6 • E4 6 + qr • r1 := by
  rw [S4_eq_span]
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ⟨0, 0, 0, 0, by simp⟩ ?_ ?_ hf
    · rintro _ (rfl | rfl | rfl | rfl)
      · exact ⟨1, 0, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, 0, by simp⟩
      · exact ⟨0, 0, 1, 0, by simp⟩
      · exact ⟨0, 0, 0, 1, by simp⟩
    · rintro _ _ _ _ ⟨a0, a1, a6, ar, rfl⟩ ⟨b0, b1, b6, br, rfl⟩
      refine ⟨a0 + b0, a1 + b1, a6 + b6, ar + br, ?_⟩
      simp only [add_smul]; abel
    · rintro d _ _ ⟨a0, a1, a6, ar, rfl⟩
      refine ⟨d * a0, d * a1, d * a6, d * ar, ?_⟩
      simp only [smul_add, smul_smul]
  · rintro ⟨q0, q1, q6, qr, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert _ _)))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))))

/-- **Lemma `lem:Szero`** (*zero-wedge structure in `S_4`*):
for `Q, C ∈ S_4`, `wedge Q C = 0` implies either `Q, C` are linearly dependent (`Q = 0 ∨ C = 0 ∨
Q = C`) or `Q, C ∈ span {E_0, E_1}`. -/
theorem zero_wedge_structure_S {Q C : BoolANF (Fin 8)} (hQ : Q ∈ S4) (hC : C ∈ S4)
    (hw : wedge Q C = 0) :
    Q = 0 ∨ C = 0 ∨ Q = C ∨
      (Q ∈ Submodule.span (ZMod 2) {E4 0, E4 1} ∧ C ∈ Submodule.span (ZMod 2) {E4 0, E4 1}) := by
  have hdec : ∀ (xq xc : Fin 16),
      let vq := decodeBool4 xq; let vc := decodeBool4 xc
      let q0 := vq 0; let q1 := vq 1; let q6 := vq 2; let qr := vq 3
      let c0 := vc 0; let c1 := vc 1; let c6 := vc 2; let cr := vc 3
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l →
        wedge4Bool ![xor q0 qr, xor q1 qr, qr, qr, qr, qr, xor q6 qr]
          ![xor c0 cr, xor c1 cr, cr, cr, cr, cr, xor c6 cr] i j k l = false) →
      (q0 = false ∧ q1 = false ∧ q6 = false ∧ qr = false) ∨
      (c0 = false ∧ c1 = false ∧ c6 = false ∧ cr = false) ∨
      (q0 = c0 ∧ q1 = c1 ∧ q6 = c6 ∧ qr = cr) ∨
      (q6 = false ∧ qr = false ∧ c6 = false ∧ cr = false) := by
    decide
  rcases mem_S4_iff.mp hQ with ⟨q0, q1, q6, qr, hQ_eq⟩
  rcases mem_S4_iff.mp hC with ⟨c0, c1, c6, cr, hC_eq⟩
  obtain ⟨q0b, hq0b⟩ := exists_b2z q0; obtain ⟨q1b, hq1b⟩ := exists_b2z q1
  obtain ⟨q6b, hq6b⟩ := exists_b2z q6; obtain ⟨qrb, hqrb⟩ := exists_b2z qr
  obtain ⟨c0b, hc0b⟩ := exists_b2z c0; obtain ⟨c1b, hc1b⟩ := exists_b2z c1
  obtain ⟨c6b, hc6b⟩ := exists_b2z c6; obtain ⟨crb, hcrb⟩ := exists_b2z cr
  subst hq0b hq1b hq6b hqrb hc0b hc1b hc6b hcrb
  have hS_tf : ∀ (a0 a1 a6 ar : Bool),
      b2z a0 • E4 0 + b2z a1 • E4 1 + b2z a6 • E4 6 + b2z ar • r1 =
      targetForm (fun i ↦ b2z ((![xor a0 ar, xor a1 ar, ar, ar, ar, ar, xor a6 ar] :
        Fin 7 → Bool) i)) := fun a0 a1 a6 ar ↦ by
    rw [← r0_eq_E4_zero, ← rInf_eq_E4_six, r0_eq_targetForm, rInf_eq_targetForm, r1_eq_targetForm]
    have hE1 : E4 1 = targetForm ![0, 1, 0, 0, 0, 0, 0] := by
      rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp
    rw [hE1]; simp only [← targetForm_smul, ← targetForm_add]
    congr 1; funext s; fin_cases s <;> cases a0 <;> cases a1 <;> cases a6 <;> cases ar <;> decide
  have hw4 : ∀ i j k l : Fin 4, i ≠ j → k ≠ l →
      wedge4Bool ![xor q0b qrb, xor q1b qrb, qrb, qrb, qrb, qrb, xor q6b qrb]
        ![xor c0b crb, xor c1b crb, crb, crb, crb, crb, xor c6b crb] i j k l = false :=
    fun _ _ _ _ hij hkl ↦
      wedge4Bool_eq_false_of_wedge_eq_zero (by rwa [← hS_tf, ← hS_tf, ← hQ_eq, ← hC_eq]) hij hkl
  obtain ⟨xq, hxq⟩ := exists_decodeBool4 ![q0b, q1b, q6b, qrb]
  obtain ⟨xc, hxc⟩ := exists_decodeBool4 ![c0b, c1b, c6b, crb]
  have hres := hdec xq xc
  rw [hxq, hxc] at hres
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
  rcases hres hw4 with
      ⟨h0, h1, h6, hr⟩ | ⟨h0, h1, h6, hr⟩ | ⟨h0, h1, h6, hr⟩ | ⟨hq6, hqr, hc6, hcr⟩
  · left; rw [hQ_eq, h0, h1, h6, hr]; simp
  · right; left; rw [hC_eq, h0, h1, h6, hr]; simp
  · right; right; left; rw [hQ_eq, hC_eq, h0, h1, h6, hr]
  · right; right; right
    rw [hQ_eq, hC_eq, hq6, hqr, hc6, hcr]
    simp only [b2z_false, zero_smul, add_zero, Submodule.mem_span_pair]
    exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩

private theorem quadPart_mem_S4_of_mem_aff_S4 {f : BoolANF (Fin 8)}
    (hf : f ∈ affSpace (Fin 8) ⊔ S4) : quadPart f ∈ S4 := by
  rcases Submodule.mem_sup.mp hf with ⟨a, ha, s, hs, rfl⟩
  rw [map_add, quadPart_eq_zero_of_mem_affSpace ha, zero_add,
    homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (S4_le_T4 hs))]
  exact hs

private theorem mem_degLe_two_of_mem_aff_S4 {f : BoolANF (Fin 8)}
    (hf : f ∈ affSpace (Fin 8) ⊔ S4) : f ∈ degLe (Fin 8) 2 :=
  mem_degLe_two_of_mem_aff_T4 ((sup_le_sup_left S4_le_T4 _) hf)

private theorem quadPart_mem_wedgeTwoK0_of_supp {f : BoolANF (Fin 8)}
    (hsupp : ∀ S : Finset (Fin 8), S.card = 2 → (∃ k ∈ S, k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7) →
      f.coeff S = 0) :
    quadPart f ∈ wedgeTwoSubspace K0 := by
  have hdecomp : quadPart f = ∑ S ∈ (Finset.univ : Finset (Finset (Fin 8))).filter
      (fun S ↦ S.card = 2 ∧ ∀ k ∈ S, k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5),
      f.coeff S • monomial S := by
    ext T
    rw [sum_coeff, homogPart_coeff]
    by_cases h2 : T.card = 2
    · rw [ite_eq_left h2]
      by_cases hK : ∀ k ∈ T, k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5
      · rw [Finset.sum_eq_single T]
        · simp [monomial_coeff]
        · intro S _ hST; simp [monomial_coeff, Ne.symm hST]
        · intro hnot; exfalso; apply hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ T, h2, hK⟩
      · push Not at hK
        obtain ⟨k, hkT, hknot⟩ := hK
        have hk_out : k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7 := by fin_cases k <;> simp_all
        rw [hsupp T h2 ⟨k, hkT, hk_out⟩]
        symm; apply Finset.sum_eq_zero; intro S hS
        have hST : T ≠ S := by
          intro heq; subst heq
          rcases (Finset.mem_filter.mp hS).2.2 k hkT with rfl | rfl | rfl | rfl <;>
            simp at hknot
        simp [monomial_coeff, hST]
    · rw [ite_eq_right h2]
      symm; apply Finset.sum_eq_zero; intro S hS
      have hST : T ≠ S := fun heq ↦ h2 (heq ▸ (Finset.mem_filter.mp hS).2.1)
      simp [monomial_coeff, hST]
  rw [hdecomp]
  refine Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _ ?_
  have h2 := (Finset.mem_filter.mp hS).2.1
  have hK := (Finset.mem_filter.mp hS).2.2
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
  have hi : Pi.single i (1 : ZMod 2) ∈ K0 := by
    rw [mem_K0_coord_iff]
    have h := hK i (Finset.mem_insert_self _ _)
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have hj : Pi.single j (1 : ZMod 2) ∈ K0 := by
    rw [mem_K0_coord_iff]
    have h := hK j (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have hm : monomial ({i, j} : Finset (Fin 8)) =
      wedge (linForm (Pi.single i 1)) (linForm (Pi.single j 1)) := by
    ext T
    by_cases hT : T = {i, j}
    · subst hT; rw [monomial_coeff, ite_eq_left rfl, wedge_linForm_coeff _ _ hij]
      simp [hij, hij.symm]
    · rw [monomial_coeff, ite_eq_right hT]
      by_cases hT2 : T.card = 2
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT2
        rw [wedge_linForm_coeff _ _ hab]
        by_cases h1 : a = i ∧ b = j
        · rcases h1 with ⟨rfl, rfl⟩; exact absurd rfl hT
        · by_cases h2' : a = j ∧ b = i
          · rcases h2' with ⟨rfl, rfl⟩; exact absurd (Finset.pair_comm a b) hT
          · simp only [Pi.single_apply]
            by_cases hai : a = i <;> by_cases hbj : b = j <;>
              by_cases haj : a = j <;> by_cases hbi : b = i <;> simp_all
      · exact (mem_homogSpace_iff.mp (wedge_mem_homogSpace (linForm_mem_linSpace _)
          (linForm_mem_linSpace _)) T hT2).symm
  rw [hm]
  exact wedge_mem_wedgeTwoSubspace hi hj

private theorem linForm_mul_r0_quad_mem_R4 (w : Fin 8 → ZMod 2) :
    quadPart (linForm w * r0) ∈ R4 := by
  have heq : quadPart (linForm w * r0) = (w 0 + w 4) • r0 := by
    have hlin : linForm w = w 0 • a4 0 + w 4 • b4 0 +
        linForm (fun k ↦ if k = 0 ∨ k = 4 then 0 else w k) := by
      rw [linForm_eq_sum_var, linForm_eq_sum_var]
      have h0 : a4 0 = var (0 : Fin 8) := aVar_eq 4 0
      have h4v : b4 0 = var (4 : Fin 8) := bVar_eq 4 0
      rw [h0, h4v, Fin.sum_univ_eight, Fin.sum_univ_eight]
      have h1 : ¬ ((1 : Fin 8) = 0 ∨ (1 : Fin 8) = 4) := by decide
      have h2 : ¬ ((2 : Fin 8) = 0 ∨ (2 : Fin 8) = 4) := by decide
      have h3 : ¬ ((3 : Fin 8) = 0 ∨ (3 : Fin 8) = 4) := by decide
      have h5 : ¬ ((5 : Fin 8) = 0 ∨ (5 : Fin 8) = 4) := by decide
      have h6 : ¬ ((6 : Fin 8) = 0 ∨ (6 : Fin 8) = 4) := by decide
      have h7 : ¬ ((7 : Fin 8) = 0 ∨ (7 : Fin 8) = 4) := by decide
      simp only [Fin.isValue, true_or, or_true, h1, h2, h3, h5, h6, h7, ↓reduceIte,
        zero_smul, add_zero, zero_add]
      abel
    rw [hlin, add_mul, map_add]
    have hp0 : (w 0 • a4 0 + w 4 • b4 0) * r0 = (w 0 + w 4) • r0 := by
      rw [r0_eq_mul, add_mul, smul_mul_assoc, smul_mul_assoc, ← mul_assoc, mul_self,
        mul_left_comm (b4 0), mul_self, add_smul]
    have hrest : quadPart (linForm (fun k ↦ if k = 0 ∨ k = 4 then 0 else w k) * r0) = 0 := by
      rw [linForm_eq_sum_var, Finset.sum_mul, map_sum]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk : k = 0 ∨ k = 4
      · simp [hk]
      · simp only [hk, ↓reduceIte, smul_mul_assoc, map_smul]
        have h3m : var k * r0 = monomial ({k, 0, 4} : Finset (Fin 8)) := by
          rw [r0_eq_mul, a4_eq_var, b4_eq_var, ← monomial_pair_eq_var_mul_var,
            var_eq_monomial, monomial_mul_monomial]
          exact congr_arg monomial (Finset.singleton_union k {0, 4})
        rw [h3m]
        have hcard3 : ({k, 0, 4} : Finset (Fin 8)).card = 3 := by
          have hk0 : k ≠ 0 := fun h ↦ hk (Or.inl h)
          have hk4 : k ≠ 4 := fun h ↦ hk (Or.inr h)
          simp [Finset.card_insert_of_notMem, hk0, hk4]
        suffices hq0 : quadPart (monomial ({k, 0, 4} : Finset (Fin 8))) = 0 by rw [hq0, smul_zero]
        ext S; simp only [homogPart_coeff, zero_coeff, monomial_coeff, ite_eq_right_iff]
        intro h2s; simp [show S ≠ {k, 0, 4} from fun h ↦ by rw [h, hcard3] at h2s; omega]
    rw [hp0, hrest, add_zero,
      homogPart_eq_self_of_mem (Submodule.smul_mem _ _
        (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r0_mem_R4)))]
  rw [heq]; exact Submodule.smul_mem _ _ r0_mem_R4

private theorem mul_coeff_eq_zero_of_supp_K0 {f g : BoolANF (Fin 8)}
    (hf : ∀ S : Finset (Fin 8), (∃ k ∈ S, k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7) → f.coeff S = 0)
    (hg : ∀ S : Finset (Fin 8), (∃ k ∈ S, k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7) → g.coeff S = 0)
    (S : Finset (Fin 8)) (hS : ∃ k ∈ S, k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7) :
    (f * g).coeff S = 0 := by
  rw [mul_coeff]
  obtain ⟨k, hkS, hk⟩ := hS
  apply Finset.sum_eq_zero; intro T hTpow
  have hTsub : T ⊆ S := Finset.mem_powerset.mp hTpow
  by_cases hkT : k ∈ T
  · rw [hf T ⟨k, hkT, hk⟩, zero_mul]
  · suffices hsum : ∑ W ∈ T.powerset, g.coeff ((S \ T) ∪ W) = 0 by rw [hsum, mul_zero]
    apply Finset.sum_eq_zero; intro W _
    exact hg _ ⟨k, Finset.mem_union_left W (Finset.mem_sdiff.mpr ⟨hkS, hkT⟩), hk⟩

private theorem supp_K0_of_mem_span_E0_E1 {G : BoolANF (Fin 8)}
    (hG : G ∈ Submodule.span (ZMod 2) {E4 0, E4 1})
    (S : Finset (Fin 8)) (hS : ∃ k ∈ S, k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7) : G.coeff S = 0 := by
  rcases Submodule.mem_span_pair.mp hG with ⟨a, b, rfl⟩
  have hE0 : E4 0 = monomial ({0, 4} : Finset (Fin 8)) := by
    simp [E4_eq_sum, Fin.sum_univ_four]
  have hE1 : E4 1 = monomial ({0, 5} : Finset (Fin 8)) + monomial ({1, 4} : Finset (Fin 8)) := by
    simp [E4_eq_sum, Fin.sum_univ_four]
  obtain ⟨k, hkS, hk⟩ := hS
  have hne04 : S ≠ {0, 4} := fun h ↦ by
    subst h; rcases hk with rfl | rfl | rfl | rfl <;> simp at hkS
  have hne05 : S ≠ {0, 5} := fun h ↦ by
    subst h; rcases hk with rfl | rfl | rfl | rfl <;> simp at hkS
  have hne14 : S ≠ {1, 4} := fun h ↦ by
    subst h; rcases hk with rfl | rfl | rfl | rfl <;> simp at hkS
  rw [hE0, hE1, add_coeff, smul_coeff, smul_coeff, add_coeff, monomial_coeff, monomial_coeff,
    monomial_coeff, ite_eq_right hne04, ite_eq_right hne05, ite_eq_right hne14]
  simp

private theorem supp_K0_of_linForm {v : Fin 8 → ZMod 2} (hv : v ∈ K0)
    (S : Finset (Fin 8)) (hS : ∃ k ∈ S, k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7) :
    (linForm v).coeff S = 0 := by
  by_cases h1 : S.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    rw [linForm_coeff_singleton]
    obtain ⟨k, hk, hkout⟩ := hS
    rw [Finset.mem_singleton] at hk; subst hk
    have h := (mem_K0_coord_iff v).mp hv
    rcases hkout with rfl | rfl | rfl | rfl <;>
      [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
  · exact linForm_coeff_of_card_ne_one v h1

/-- **Proposition `prop:nolowsecond`** (*no low--low second feedback*):
in the normalized gate-five state `V_5 = (Aff + S_4) ⊔ ⟨g⟩` with anchored tangent seed
`g = linForm M * (linForm z + r_0) + b` (`M ∈ K_0 \ P_0`, `b ∈ Aff + R_4`), no product of two
low wires `p, q ∈ Aff + S_4` is useful over `V_5`. -/
theorem no_low_low_second_feedback {g : BoolANF (Fin 8)} {M z : Fin 8 → ZMod 2}
    {b : BoolANF (Fin 8)} (hMK0 : M ∈ K0) (hMP0 : M ∉ P0)
    (hb : b ∈ affSpace (Fin 8) ⊔ R4)
    (hg : g = linForm M * (linForm z + r0) + b)
    (hghigh : highPart 3 g = wedge (linForm M) r0)
    {p q : BoolANF (Fin 8)} (hp : p ∈ affSpace (Fin 8) ⊔ S4) (hq : q ∈ affSpace (Fin 8) ⊔ S4) :
    ¬ IsUsefulExt T4 ((affSpace (Fin 8) ⊔ S4) ⊔ Submodule.span (ZMod 2) {g}) (p * q) := by
  set V5 := (affSpace (Fin 8) ⊔ S4) ⊔ Submodule.span (ZMod 2) {g}
  have hAffV5 : affSpace (Fin 8) ≤ V5 := le_sup_left.trans le_sup_left
  intro huse
  rcases (isUsefulExt_iff_exists_target hAffV5 (p * q)).mp huse with
    ⟨t, htT, htnot, w, hwV, hEq⟩
  rcases Submodule.mem_sup.mp hwV with ⟨d, hd, wg, hwg, rfl⟩
  rw [Submodule.mem_span_singleton] at hwg
  obtain ⟨γ, rfl⟩ := hwg
  have htnotS : t ∉ S4 := fun h ↦ htnot (Submodule.mem_sup_left (Submodule.mem_sup_right h))
  have hg_deg3 : g ∈ degLe (Fin 8) 3 := by
    rw [hg]
    exact Submodule.add_mem _ (mul_mem_degLe (linForm_mem_affSpace M)
      (Submodule.add_mem _ (degLe_mono (by omega) (linForm_mem_affSpace z))
        (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r0_mem_R4)))))
      (degLe_mono (by omega) (mem_degLe_two_of_mem_aff_R4 hb))
  have hpq_eq : p * q = γ • g + d + t := by
    calc p * q = (p * q + (d + γ • g)) + (d + γ • g) := by rw [add_assoc, add_self, add_zero]
      _ = γ • g + d + t := by rw [hEq]; abel
  have hpq_deg3 : p * q ∈ degLe (Fin 8) 3 := by
    rw [hpq_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hg_deg3)
      (degLe_mono (by omega) (mem_degLe_two_of_mem_aff_S4 hd)))
      (degLe_mono (by omega) (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 htT)))
  have h4pq : homogPart 4 (p * q) = 0 := by
    ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
    intro h4s; exact (mem_degLe_iff.mp hpq_deg3) S (by omega)
  have h3pq : homogPart 3 (p * q) = γ • wedge (linForm M) r0 := by
    rw [hpq_eq, map_add, map_add, map_smul, ← highPart_three_eq_homogPart_three hg_deg3, hghigh]
    have hd3 : homogPart 3 d = 0 := by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h3s; exact (mem_degLe_iff.mp (mem_degLe_two_of_mem_aff_S4 hd)) S (by omega)
    have ht3 : homogPart 3 t = 0 := by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h3s; exact (mem_degLe_iff.mp (homogSpace_le_degLe 2
        (mulTargetSpace_le_homogSpace 4 htT))) S (by omega)
    rw [hd3, ht3, add_zero, add_zero]
  have hq_eq : quadPart (p * q) + γ • quadPart g + quadPart d = t := by
    rw [hpq_eq, map_add, map_add, map_smul,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htT)]
    have hchar : (2 : BoolANF (Fin 8)) = 0 := by rw [← one_add_one_eq_two]; exact add_self 1
    ring_nf; simp [hchar]
  have hquad_g : quadPart g = wedge (linForm M) (linForm z) + quadPart (linForm M * r0) +
      quadPart b := by
    rw [hg, mul_add, map_add, map_add,
      quadPart_mul_lin (linForm_mem_linSpace M) (linForm_mem_linSpace z)]
  rcases Submodule.mem_sup.mp hp with ⟨ap, hap, Q, hQ, rfl⟩
  rcases Submodule.mem_sup.mp hq with ⟨aq, haq, C, hC, rfl⟩
  have hQp : quadPart (ap + Q) = Q := by
    rw [map_add, quadPart_eq_zero_of_mem_affSpace hap, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (S4_le_T4 hQ))]
  have hCq : quadPart (aq + C) = C := by
    rw [map_add, quadPart_eq_zero_of_mem_affSpace haq, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (S4_le_T4 hC))]
  have hwQC : wedge Q C = 0 := by
    have ht := homogPart_mul_top (p := 2) (q := 2)
      (mem_degLe_two_of_mem_aff_S4 (Submodule.add_mem_sup hap hQ))
      (mem_degLe_two_of_mem_aff_S4 (Submodule.add_mem_sup haq hC))
    rw [hQp, hCq] at ht
    exact ht.symm.trans h4pq
  let α : ZMod 2 := ap.coeff ∅
  let β : ZMod 2 := aq.coeff ∅
  let ℓ : Fin 8 → ZMod 2 := ap.linVec
  let m : Fin 8 → ZMod 2 := aq.linVec
  have hap_eq : ap = α • (1 : BoolANF (Fin 8)) + linForm ℓ :=
    eq_const_add_linForm_of_mem_affSpace hap
  have haq_eq : aq = β • (1 : BoolANF (Fin 8)) + linForm m :=
    eq_const_add_linForm_of_mem_affSpace haq
  have hchar : (2 : BoolANF (Fin 8)) = 0 := by rw [← one_add_one_eq_two]; exact add_self 1
  -- Helper: handle dependent `(Q, C)` reduced to `p * q + linForm N * (linForm w + G) ∈ Aff + S4`.
  have hdep_case : ∀ (G : BoolANF (Fin 8)) (hG : G ∈ S4) (N w : Fin 8 → ZMod 2),
      (ap + Q) * (aq + C) + linForm N * (linForm w + G) ∈ affSpace (Fin 8) ⊔ S4 → False := by
    intro G hG N w hdiff
    have h3NG : wedge (linForm N) G = γ • wedge (linForm M) r0 := by
      have h3d : homogPart 3 ((ap + Q) * (aq + C) + linForm N * (linForm w + G)) = 0 := by
        ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
        intro h3s; exact (mem_degLe_iff.mp (mem_degLe_two_of_mem_aff_S4 hdiff)) S (by omega)
      have h3m : homogPart 3 (linForm N * (linForm w + G)) = wedge (linForm N) G := by
        rw [mul_add, map_add]
        have hw0 : homogPart 3 (linForm N * linForm w) = 0 := by
          ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
          intro h3s; exact (mem_degLe_iff.mp (mul_mem_degLe (linForm_mem_affSpace N)
            (linForm_mem_affSpace w))) S (by omega)
        rw [hw0, zero_add]
        have htop := homogPart_mul_top (p := 1) (q := 2) (linForm_mem_affSpace N)
          (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (S4_le_T4 hG)))
        rwa [homogPart_eq_self_of_mem (linForm_mem_linSpace N),
          homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (S4_le_T4 hG))] at htop
      rw [map_add, h3pq, h3m] at h3d
      calc wedge (linForm N) G
          = (γ • wedge (linForm M) r0 + γ • wedge (linForm M) r0) + wedge (linForm N) G := by
              rw [add_self, zero_add]
        _ = (γ • wedge (linForm M) r0 + wedge (linForm N) G) + γ • wedge (linForm M) r0 := by abel
        _ = γ • wedge (linForm M) r0 := by rw [h3d, zero_add]
    have hq_diff : quadPart ((ap + Q) * (aq + C)) + wedge (linForm N) (linForm w) +
        quadPart (linForm N * G) ∈ S4 := by
      have hq' := quadPart_mem_S4_of_mem_aff_S4 hdiff
      rw [map_add, mul_add (linForm N), map_add,
        quadPart_mul_lin (linForm_mem_linSpace N) (linForm_mem_linSpace w)] at hq'
      simpa [add_assoc] using hq'
    rcases zmod2_eq_zero_or_one γ with rfl | rfl
    · -- `γ = 0`: `wedge (linForm N) G = 0`.
      rw [zero_smul] at h3NG
      have hNG_S4 : quadPart (linForm N * G) ∈ S4 := by
        by_cases hG0 : G = 0
        · subst hG0; simp
        · by_cases h4rk : 4 ≤ altRank G
          · have hN0 : N = 0 := eq_zero_of_wedge_linForm_eq_zero_of_four_le_altRank
              (mulTargetSpace_le_homogSpace 4 (S4_le_T4 hG)) h4rk h3NG
            subst hN0; simp
          · rcases mem_T4_iff.mp (S4_le_T4 hG) with ⟨cG, hcG⟩
            have hrk1 : (hankelMatrix cG).rank ≤ 1 := by
              have := altRank_targetForm cG; rw [← hcG] at this; omega
            rcases hankel_rank_le_one_of_rank hrk1 with rfl | rfl | rfl | rfl
            · exact absurd (hcG.trans targetForm_zero) hG0
            · have hGr0 : G = r0 := hcG.trans r0_eq_targetForm.symm
              subst hGr0
              have hNP0 : N ∈ P0 :=
                (cubic_rationalPlace_direct_sum (v₀ := N) (v₁ := 0) (vInf := 0)
                  (by simpa using h3NG)).1
              have hmul := linForm_mul_r0_of_mem_P0 hNP0
              rw [homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hmul))]
              exact R4_le_S4 hmul
            · have hGrI : G = rInf := hcG.trans rInf_eq_targetForm.symm
              subst hGrI
              have hNPI : N ∈ PInf :=
                (cubic_rationalPlace_direct_sum (v₀ := 0) (v₁ := 0) (vInf := N)
                  (by simpa using h3NG)).2.2
              have hmul := linForm_mul_rInf_of_mem_PInf hNPI
              rw [homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hmul))]
              exact R4_le_S4 hmul
            · have hGr1 : G = r1 := hcG.trans r1_eq_targetForm.symm
              subst hGr1
              have hNP1 : N ∈ P1 :=
                (cubic_rationalPlace_direct_sum (v₀ := 0) (v₁ := N) (vInf := 0)
                  (by simpa using h3NG)).2.1
              have hmul := linForm_mul_r1_of_mem_P1 hNP1
              rw [homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hmul))]
              exact R4_le_S4 hmul
      -- Hence `t + s = wedge (linForm N) (linForm w)` for some `s ∈ S4`, so `t + s ∈ R4 ≤ S4`!
      have ht_sum_S4 : t + wedge (linForm N) (linForm w) ∈ S4 := by
        have hsum := Submodule.add_mem _ (Submodule.add_mem _ hq_diff hNG_S4)
          (quadPart_mem_S4_of_mem_aff_S4 hd)
        have heq : quadPart ((ap + Q) * (aq + C)) + wedge (linForm N) (linForm w) +
            quadPart (linForm N * G) + quadPart (linForm N * G) + quadPart d =
            t + wedge (linForm N) (linForm w) := by
          rw [zero_smul, add_zero] at hq_eq
          rw [← hq_eq]; ring_nf; simp [hchar]
        rwa [heq] at hsum
      have hdec_T : wedge (linForm N) (linForm w) ∈ T4 := by
        have hsum := Submodule.add_mem _ (S4_le_T4 ht_sum_S4) htT
        have : (t + wedge (linForm N) (linForm w)) + t = wedge (linForm N) (linForm w) := by
          calc _ = (t + t) + wedge (linForm N) (linForm w) := by abel
            _ = _ := by rw [add_self, zero_add]
        rwa [this] at hsum
      have hw_R4 : wedge (linForm N) (linForm w) ∈ R4 := by
        rcases mem_T4_iff.mp hdec_T with ⟨cw, hcw⟩
        have hdec : IsDecomposable (targetForm cw) := isDecomposable_iff.mpr ⟨N, w, hcw.symm⟩
        rw [hcw]
        rcases rankOne_target_iff.mp hdec with rfl | rfl | rfl | rfl
        · rw [targetForm_zero]; exact Submodule.zero_mem R4
        · rw [← r0_eq_targetForm]; exact r0_mem_R4
        · rw [← rInf_eq_targetForm]; exact rInf_mem_R4
        · rw [← r1_eq_targetForm]; exact r1_mem_R4
      have htS : t ∈ S4 := by
        have hsum := Submodule.add_mem _ ht_sum_S4 (R4_le_S4 hw_R4)
        simpa [add_assoc, add_self] using hsum
      exact htnotS htS
    · -- `γ = 1`: `wedge (linForm N) G = wedge (linForm M) r0 ≠ 0`.
      rw [one_smul] at h3NG hq_eq
      have hG_ann : G ∈ targetAnn (wedge (linForm M) r0) := by
        refine mem_targetAnn_iff.mpr ⟨S4_le_T4 hG, ?_⟩
        rw [← h3NG, wedge_assoc,
          wedge_self_eq_zero ((mem_homogSpace_iff.mp (mulTargetSpace_le_homogSpace 4
            (S4_le_T4 hG))) ∅ (by decide)), map_zero]
      rw [(tail_place_classification hMP0).1 hMK0 |>.1] at hG_ann
      -- `G ∈ S4 ∩ span {E4 0, E4 1, E4 2} = span {E4 0, E4 1}`.
      have hG_E01 : G ∈ Submodule.span (ZMod 2) {E4 0, E4 1} := by
        rcases mem_S4_iff.mp hG with ⟨q0, q1, q6, qr, hG_S⟩
        rw [Submodule.mem_span_insert] at hG_ann
        rcases hG_ann with ⟨a0, u0, hu0, hG_A⟩
        rcases Submodule.mem_span_pair.mp hu0 with ⟨a1, a2, rfl⟩
        have htf_eq : targetForm ![q0 + qr, q1 + qr, qr, qr, qr, qr, q6 + qr] =
            targetForm ![a0, a1, a2, 0, 0, 0, 0] := by
          have h1 : G = targetForm ![q0 + qr, q1 + qr, qr, qr, qr, qr, q6 + qr] := by
            have hE1 : E4 1 = targetForm ![0, 1, 0, 0, 0, 0, 0] := by
              rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp
            rw [hG_S, ← r0_eq_E4_zero, ← rInf_eq_E4_six, r0_eq_targetForm, rInf_eq_targetForm,
              r1_eq_targetForm, hE1]
            simp only [← targetForm_smul, ← targetForm_add]
            congr 1; funext s
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r0Vec_apply, r1Vec_apply,
              rInfVec_apply]
            fin_cases s <;> simp
          have h2 : G = targetForm ![a0, a1, a2, 0, 0, 0, 0] := by
            rw [hG_A, targetForm_eq_sum, Fin.sum_univ_seven]; simp [add_assoc]
          exact h1.symm.trans h2
        have hvec := targetForm_injective htf_eq
        have hqr : qr = 0 := by simpa using congr_fun hvec 3
        have hq6 : q6 = 0 := by have := congr_fun hvec 6; simpa [hqr] using this
        rw [hG_S, hqr, hq6, zero_smul, zero_smul, add_zero, add_zero, Submodule.mem_span_pair]
        exact ⟨q0, q1, rfl⟩
      -- Show `N ∈ K0`.
      have hN_K0 : N ∈ K0 := by
        rcases Submodule.mem_span_pair.mp hG_E01 with ⟨g0, g1, hG_eq⟩
        rcases zmod2_eq_zero_or_one g1 with rfl | rfl
        · rcases zmod2_eq_zero_or_one g0 with rfl | rfl
          · exfalso; rw [zero_smul, zero_smul, add_zero] at hG_eq
            rw [← hG_eq, map_zero] at h3NG
            exact hMP0 ((cubic_rationalPlace_direct_sum (v₀ := M) (v₁ := 0) (vInf := 0)
              (by simpa using h3NG.symm)).1)
          · have hGr0 : G = r0 := by rw [← hG_eq, one_smul, zero_smul, add_zero, r0_eq_E4_zero]
            rw [hGr0] at h3NG
            have h0 : wedge (linForm (N + M)) r0 = 0 := by
              rw [linForm_add, map_add, LinearMap.add_apply, h3NG, add_self]
            have hNM := (cubic_rationalPlace_direct_sum (v₀ := N + M) (v₁ := 0) (vInf := 0)
              (by simpa using h0)).1
            have hNM_K0 : N + M ∈ K0 := by
              rw [P0_eq_span] at hNM
              refine (Submodule.span_le.mpr ?_) hNM
              rintro _ (rfl | rfl) <;> rw [K0_eq_span] <;> exact Submodule.subset_span (by simp)
            have hsum := Submodule.add_mem _ hNM_K0 hMK0
            have : (N + M) + M = N := by
              funext k; simp only [Pi.add_apply]
              have hz : ∀ a b : ZMod 2, a + b + b = a := by decide
              exact hz (N k) (M k)
            rwa [this] at hsum
        · rw [mem_K0_coord_iff]
          have hNk : ∀ k : Fin 8, (k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7) → N k = 0 := fun k hk ↦ by
            have hcoeff :=
              congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff ({0, 5, k} : Finset (Fin 8))) h3NG
            have h05 : (0 : Fin 8) ≠ 5 := by decide
            have h0k : (0 : Fin 8) ≠ k := by rcases hk with rfl | rfl | rfl | rfl <;> decide
            have h5k : (5 : Fin 8) ≠ k := by rcases hk with rfl | rfl | rfl | rfl <;> decide
            have hRHS : (wedge (linForm M) r0).coeff ({0, 5, k} : Finset (Fin 8)) = 0 := by
              rw [wedge_linForm_quad_coeff M h05 h0k h5k, r0_eq_E4_zero]
              have hMk : M k = 0 := by
                have h := (mem_K0_coord_iff M).mp hMK0
                rcases hk with rfl | rfl | rfl | rfl <;>
                  [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
              have hE0_0 : (E4 0).coeff ({5, k} : Finset (Fin 8)) = 0 :=
                supp_K0_of_mem_span_E0_E1 (Submodule.subset_span (Set.mem_insert _ _)) _
                  ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hk⟩
              have hE0_5 : (E4 0).coeff ({0, k} : Finset (Fin 8)) = 0 :=
                supp_K0_of_mem_span_E0_E1 (Submodule.subset_span (Set.mem_insert _ _)) _
                  ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hk⟩
              rw [hMk, hE0_0, hE0_5]; simp
            have hLHS : (wedge (linForm N) G).coeff ({0, 5, k} : Finset (Fin 8)) = N k := by
              rw [wedge_linForm_quad_coeff N h05 h0k h5k]
              have hG_0 : G.coeff ({5, k} : Finset (Fin 8)) = 0 :=
                supp_K0_of_mem_span_E0_E1 hG_E01 _
                  ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hk⟩
              have hG_5 : G.coeff ({0, k} : Finset (Fin 8)) = 0 :=
                supp_K0_of_mem_span_E0_E1 hG_E01 _
                  ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hk⟩
              have hG_05 : G.coeff ({0, 5} : Finset (Fin 8)) = 1 := by
                rw [← hG_eq, one_smul, add_coeff, smul_coeff]
                have hE0 : (E4 0).coeff ({0, 5} : Finset (Fin 8)) = 0 := by
                  rw [← r0_eq_E4_zero, r0_eq_targetForm]; exact targetForm_coeff_ab r0Vec 0 1
                have hE1 : (E4 1).coeff ({0, 5} : Finset (Fin 8)) = 1 := by
                  have hE1_tf : E4 1 = targetForm ![0, 1, 0, 0, 0, 0, 0] := by
                    rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp
                  rw [hE1_tf]; exact targetForm_coeff_ab _ 0 1
                rw [hE0, hE1]; simp
              rw [hG_0, hG_5, hG_05]; simp
            rw [hLHS, hRHS] at hcoeff; exact hcoeff
          exact ⟨hNk 2 (by decide), hNk 3 (by decide), hNk 6 (by decide), hNk 7 (by decide)⟩
      -- `quadPart (linForm N * G) ∈ wedgeTwoSubspace K0`.
      have hNG_K0 : quadPart (linForm N * G) ∈ wedgeTwoSubspace K0 :=
        quadPart_mem_wedgeTwoK0_of_supp fun S _ hS ↦
          mul_coeff_eq_zero_of_supp_K0 (supp_K0_of_linForm hN_K0)
            (supp_K0_of_mem_span_E0_E1 hG_E01) S hS
      -- Place `t ∈ T4 ∩ (S4 + Λ² K_0 + U ∧ L)` with `U = span {M, N}` and apply `lem:JS`!
      let U : Submodule (ZMod 2) (Fin 8 → ZMod 2) := Submodule.span (ZMod 2) {M, N}
      have hUK0 : U ≤ K0 := by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
      have hUdim : Module.finrank (ZMod 2) U ≤ 2 := by
        classical
        calc Module.finrank (ZMod 2) U
            ≤ ({M, N} : Finset (Fin 8 → ZMod 2)).card := by
              simpa [U, Finset.coe_insert, Finset.coe_singleton] using
                finrank_span_le_card (R := ZMod 2) ({M, N} : Set (Fin 8 → ZMod 2))
          _ ≤ 2 := Finset.card_le_two
      have hUne : U ≠ P0 := fun heq ↦ hMP0 (heq ▸ Submodule.subset_span (Set.mem_insert _ _))
      have ht_mem : t ∈ T4 ⊓ ((S4 ⊔ wedgeTwoSubspace K0) ⊔ wedgeWithSubspace U) := by
        refine ⟨htT, ?_⟩
        have hteq : t =
            ((quadPart ((ap + Q) * (aq + C)) + wedge (linForm N) (linForm w) +
                quadPart (linForm N * G)) +
              quadPart (linForm M * r0) + quadPart b + quadPart d) +
            quadPart (linForm N * G) +
            (wedge (linForm N) (linForm w) + wedge (linForm M) (linForm z)) := by
          rw [← hq_eq, hquad_g]; ring_nf; simp [hchar]
        rw [hteq]
        refine Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hq_diff
              (R4_le_S4 (linForm_mul_r0_quad_mem_R4 M)))
              (R4_le_S4 (quadPart_mem_R4_of_mem_aff_R4 hb)))
              (quadPart_mem_S4_of_mem_aff_S4 hd))))
          (Submodule.mem_sup_left (Submodule.mem_sup_right hNG_K0)))
          (Submodule.mem_sup_right (Submodule.add_mem _
            (wedge_mem_wedgeWithSubspace (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) w)
            (wedge_mem_wedgeWithSubspace (Submodule.subset_span (Set.mem_insert _ _)) z)))
      rw [jet_separation hUK0 hUdim hUne] at ht_mem
      exact htnotS ht_mem
  -- Handle all three dependent cases (`Q = 0`, `C = 0`, `Q = C`) uniformly first.
  have hdep_elim : Q = 0 ∨ C = 0 ∨ Q = C → False := by
    rintro (rfl | rfl | rfl)
    · -- `Q = 0`: take `G = C, N = ℓ, w = m`.
      apply hdep_case C hC ℓ m
      rw [add_zero, hap_eq, haq_eq]
      have heq : (α • (1 : BoolANF (Fin 8)) + linForm ℓ) *
            (β • (1 : BoolANF (Fin 8)) + linForm m + C) + linForm ℓ * (linForm m + C) =
          (α * β) • (1 : BoolANF (Fin 8)) + α • linForm m + β • linForm ℓ + α • C := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add]
        rw [smul_smul, mul_comm β α]; ring_nf; simp [hchar]
      rw [heq]
      exact Submodule.add_mem_sup
        (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_affSpace)
          (Submodule.smul_mem _ _ (linForm_mem_affSpace m)))
          (Submodule.smul_mem _ _ (linForm_mem_affSpace ℓ)))
        (Submodule.smul_mem _ _ hC)
    · -- `C = 0`: take `G = Q, N = m, w = ℓ`.
      apply hdep_case Q hQ m ℓ
      rw [add_zero, hap_eq, haq_eq]
      have heq : (α • (1 : BoolANF (Fin 8)) + linForm ℓ + Q) *
            (β • (1 : BoolANF (Fin 8)) + linForm m) + linForm m * (linForm ℓ + Q) =
          (α * β) • (1 : BoolANF (Fin 8)) + α • linForm m + β • linForm ℓ + β • Q := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add]
        rw [smul_smul, mul_comm β α]; ring_nf; simp [hchar]
      rw [heq]
      exact Submodule.add_mem_sup
        (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_affSpace)
          (Submodule.smul_mem _ _ (linForm_mem_affSpace m)))
          (Submodule.smul_mem _ _ (linForm_mem_affSpace ℓ)))
        (Submodule.smul_mem _ _ hQ)
    · -- `Q = C`: take `G = Q, N = ℓ + m, w = ℓ`.
      apply hdep_case Q hQ (ℓ + m) ℓ
      rw [hap_eq, haq_eq, linForm_add]
      have hLL : linForm ℓ * linForm ℓ = linForm ℓ := mul_self _
      have hQQ : Q * Q = Q := mul_self _
      have heq : (α • (1 : BoolANF (Fin 8)) + linForm ℓ + Q) *
            (β • (1 : BoolANF (Fin 8)) + linForm m + Q) +
          (linForm ℓ + linForm m) * (linForm ℓ + Q) =
          (α * β) • (1 : BoolANF (Fin 8)) + (β + 1) • linForm ℓ + α • linForm m +
            (α + β + 1) • Q := by
        have h1 : (α • (1 : BoolANF (Fin 8)) + linForm ℓ + Q) *
              (β • (1 : BoolANF (Fin 8)) + linForm m + Q) =
            (α * β) • 1 + α • linForm m + β • linForm ℓ + (α + β + 1) • Q +
              linForm ℓ * linForm m + (linForm ℓ + linForm m) * Q := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
            add_smul, one_smul, hQQ]
          rw [smul_smul, mul_comm β α, mul_comm Q (linForm m)]; abel
        have h2 : (linForm ℓ + linForm m) * (linForm ℓ + Q) =
            linForm ℓ + linForm ℓ * linForm m + (linForm ℓ + linForm m) * Q := by
          rw [mul_add, add_mul, hLL, mul_comm (linForm m) (linForm ℓ)]
        rw [h1, h2]; simp only [add_smul, one_smul]; ring_nf; simp [hchar]
      rw [heq]
      exact Submodule.add_mem_sup
        (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_affSpace)
          (Submodule.smul_mem _ _ (linForm_mem_affSpace ℓ)))
          (Submodule.smul_mem _ _ (linForm_mem_affSpace m)))
        (Submodule.smul_mem _ _ hQ)
  -- Now apply `zero_wedge_structure_S`!
  rcases zero_wedge_structure_S hQ hC hwQC with rfl | rfl | rfl | ⟨hQ01, hC01⟩
  · exact hdep_elim (Or.inl rfl)
  · exact hdep_elim (Or.inr (Or.inl rfl))
  · exact hdep_elim (Or.inr (Or.inr rfl))
  · -- Independent `Q, C ∈ span {E4 0, E4 1}` (exclude dependent subcases first).
    by_cases hdep : Q = 0 ∨ C = 0 ∨ Q = C
    · exact hdep_elim hdep
    · -- Truly independent `Q, C ∈ span {E4 0, E4 1}`: cubic equation forces `ℓ, m ∈ K0`.
      push Not at hdep
      rcases hdep with ⟨hQ0, hC0, hQCne⟩
      rcases Submodule.mem_span_pair.mp hQ01 with ⟨q0, q1, hQ_eq⟩
      rcases Submodule.mem_span_pair.mp hC01 with ⟨c0, c1, hC_eq⟩
      have hdet : q0 * c1 + q1 * c0 = 1 := by
        rcases zmod2_eq_zero_or_one q0 with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one q1 with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one c0 with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one c1 with rfl | rfl
        all_goals try exact absurd (by simpa using hQ_eq.symm) hQ0
        all_goals try exact absurd (by simpa using hC_eq.symm) hC0
        all_goals try exact absurd (hQ_eq.symm.trans hC_eq) hQCne
        all_goals decide
      -- On `{0, 4, k}` and `{0, 5, k}` (`k ∈ {2, 3, 6, 7}`), `(ap + Q) * (aq + C)` matches
      -- `wedge (linForm ℓ) C + wedge (linForm m) Q`, forcing `ℓ k = m k = 0`.
      have hcoeff_out : ∀ k : Fin 8, (k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7) →
          ℓ k = 0 ∧ m k = 0 := by
        intro k hk
        have h04 : (0 : Fin 8) ≠ 4 := by decide
        have h05 : (0 : Fin 8) ≠ 5 := by decide
        have h0k : (0 : Fin 8) ≠ k := by rcases hk with rfl | rfl | rfl | rfl <;> decide
        have h4k : (4 : Fin 8) ≠ k := by rcases hk with rfl | rfl | rfl | rfl <;> decide
        have h5k : (5 : Fin 8) ≠ k := by rcases hk with rfl | rfl | rfl | rfl <;> decide
        have hexp : (ap + Q) * (aq + C) =
            (ap * aq + α • C + β • Q) + linForm ℓ * C + linForm m * Q + Q * C := by
          have h1 : ap * C = α • C + linForm ℓ * C := by
            rw [hap_eq, add_mul, smul_mul_assoc, one_mul]
          have h2 : Q * aq = β • Q + linForm m * Q := by
            rw [haq_eq, mul_add, mul_smul_comm, mul_one, mul_comm Q]
          calc (ap + Q) * (aq + C) = ap * aq + ap * C + Q * aq + Q * C := by ring
            _ = (ap * aq + α • C + β • Q) + linForm ℓ * C + linForm m * Q + Q * C := by
                  rw [h1, h2]; abel
        have h3_linC : homogPart 3 (linForm ℓ * C) = wedge (linForm ℓ) C := by
          have := homogPart_mul_top (p := 1) (q := 2) (linForm_mem_affSpace ℓ)
            (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (S4_le_T4 hC)))
          rwa [homogPart_eq_self_of_mem (linForm_mem_linSpace ℓ),
            homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (S4_le_T4 hC))] at this
        have h3_linQ : homogPart 3 (linForm m * Q) = wedge (linForm m) Q := by
          have := homogPart_mul_top (p := 1) (q := 2) (linForm_mem_affSpace m)
            (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (S4_le_T4 hQ)))
          rwa [homogPart_eq_self_of_mem (linForm_mem_linSpace m),
            homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (S4_le_T4 hQ))] at this
        have hMk : M k = 0 := by
          have h := (mem_K0_coord_iff M).mp hMK0
          rcases hk with rfl | rfl | rfl | rfl <;>
            [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
        have hE1_tf : E4 1 = targetForm ![0, 1, 0, 0, 0, 0, 0] := by
          rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp
        have hE0_04 : (E4 0).coeff ({0, 4} : Finset (Fin 8)) = 1 := by
          rw [← r0_eq_E4_zero, r0_eq_targetForm]; exact targetForm_coeff_ab r0Vec 0 0
        have hE0_05 : (E4 0).coeff ({0, 5} : Finset (Fin 8)) = 0 := by
          rw [← r0_eq_E4_zero, r0_eq_targetForm]; exact targetForm_coeff_ab r0Vec 0 1
        have hE1_04 : (E4 1).coeff ({0, 4} : Finset (Fin 8)) = 0 := by
          rw [hE1_tf]; exact targetForm_coeff_ab _ 0 0
        have hE1_05 : (E4 1).coeff ({0, 5} : Finset (Fin 8)) = 1 := by
          rw [hE1_tf]; exact targetForm_coeff_ab _ 0 1
        have hC_04 : C.coeff ({0, 4} : Finset (Fin 8)) = c0 := by
          rw [← hC_eq, add_coeff, smul_coeff, smul_coeff, hE0_04, hE1_04]; simp
        have hC_05 : C.coeff ({0, 5} : Finset (Fin 8)) = c1 := by
          rw [← hC_eq, add_coeff, smul_coeff, smul_coeff, hE0_05, hE1_05]; simp
        have hQ_04 : Q.coeff ({0, 4} : Finset (Fin 8)) = q0 := by
          rw [← hQ_eq, add_coeff, smul_coeff, smul_coeff, hE0_04, hE1_04]; simp
        have hQ_05 : Q.coeff ({0, 5} : Finset (Fin 8)) = q1 := by
          rw [← hQ_eq, add_coeff, smul_coeff, smul_coeff, hE0_05, hE1_05]; simp
        -- Evaluate `h3pq` on `{0, j, k}` (`j = 4, 5`):
        have heq0j : ∀ (j : Fin 8), (0 : Fin 8) ≠ j → j ≠ k →
            ℓ k * C.coeff ({0, j} : Finset (Fin 8)) + m k * Q.coeff ({0, j} : Finset (Fin 8)) =
              0 := fun j h0j hjk ↦ by
          have hcard3 : ({0, j, k} : Finset (Fin 8)).card = 3 := by
            simp [Finset.card_insert_of_notMem, h0j, h0k, hjk]
          have hc3 := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff ({0, j, k} : Finset (Fin 8)))
            h3pq
          rw [hexp, map_add, map_add, map_add, h3_linC, h3_linQ] at hc3
          simp only [add_coeff, smul_coeff, homogPart_coeff, ite_eq_left hcard3] at hc3
          have hC_deg2 : C ∈ degLe (Fin 8) 2 :=
            homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (S4_le_T4 hC))
          have hQ_deg2 : Q ∈ degLe (Fin 8) 2 :=
            homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (S4_le_T4 hQ))
          rw [(mem_degLe_iff.mp (mul_mem_degLe hap haq)) {0, j, k} (by omega),
            (mem_degLe_iff.mp hC_deg2) {0, j, k} (by omega),
            (mem_degLe_iff.mp hQ_deg2) {0, j, k} (by omega),
            mul_coeff_eq_zero_of_supp_K0 (supp_K0_of_mem_span_E0_E1 hQ01)
              (supp_K0_of_mem_span_E0_E1 hC01) _
              ⟨k, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                hk⟩,
            wedge_linForm_quad_coeff ℓ h0j h0k hjk,
            wedge_linForm_quad_coeff m h0j h0k hjk,
            wedge_linForm_quad_coeff M h0j h0k hjk] at hc3
          have hk2 : ∀ a : Fin 8, k ∈ ({a, k} : Finset (Fin 8)) := fun _ ↦
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hr0_mem : r0 ∈ Submodule.span (ZMod 2) {E4 0, E4 1} :=
            r0_eq_E4_zero ▸ Submodule.subset_span (Set.mem_insert _ _)
          rw [supp_K0_of_mem_span_E0_E1 hC01 _ ⟨k, hk2 j, hk⟩,
            supp_K0_of_mem_span_E0_E1 hC01 _ ⟨k, hk2 0, hk⟩,
            supp_K0_of_mem_span_E0_E1 hQ01 _ ⟨k, hk2 j, hk⟩,
            supp_K0_of_mem_span_E0_E1 hQ01 _ ⟨k, hk2 0, hk⟩,
            supp_K0_of_mem_span_E0_E1 hr0_mem _ ⟨k, hk2 j, hk⟩,
            supp_K0_of_mem_span_E0_E1 hr0_mem _ ⟨k, hk2 0, hk⟩, hMk] at hc3
          simpa using hc3
        have heq04 : ℓ k * c0 + m k * q0 = 0 := by
          simpa only [hC_04, hQ_04] using heq0j 4 h04 h4k
        have heq05 : ℓ k * c1 + m k * q1 = 0 := by
          simpa only [hC_05, hQ_05] using heq0j 5 h05 h5k
        have hsolve : ∀ (q0' q1' c0' c1' a b : ZMod 2), a * c0' + b * q0' = 0 →
            a * c1' + b * q1' = 0 → q0' * c1' + q1' * c0' = 1 → a = 0 ∧ b = 0 := by decide
        exact hsolve q0 q1 c0 c1 (ℓ k) (m k) heq04 heq05 hdet
      have hℓ_K0 : ℓ ∈ K0 := (mem_K0_coord_iff ℓ).mpr
        ⟨(hcoeff_out 2 (by decide)).1, (hcoeff_out 3 (by decide)).1,
         (hcoeff_out 6 (by decide)).1, (hcoeff_out 7 (by decide)).1⟩
      have hm_K0 : m ∈ K0 := (mem_K0_coord_iff m).mpr
        ⟨(hcoeff_out 2 (by decide)).2, (hcoeff_out 3 (by decide)).2,
         (hcoeff_out 6 (by decide)).2, (hcoeff_out 7 (by decide)).2⟩
      have hsupp_p : ∀ S : Finset (Fin 8), (∃ k ∈ S, k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7) →
          (ap + Q).coeff S = 0 := fun S hS ↦ by
        rw [hap_eq, add_coeff, add_coeff, smul_coeff, supp_K0_of_linForm hℓ_K0 S hS,
          supp_K0_of_mem_span_E0_E1 hQ01 S hS]
        rcases hS with ⟨k, hkS, _⟩
        have hne : S ≠ ∅ := Finset.ne_empty_of_mem hkS
        rw [one_coeff, ite_eq_right hne]; simp
      have hsupp_q : ∀ S : Finset (Fin 8), (∃ k ∈ S, k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7) →
          (aq + C).coeff S = 0 := fun S hS ↦ by
        rw [haq_eq, add_coeff, add_coeff, smul_coeff, supp_K0_of_linForm hm_K0 S hS,
          supp_K0_of_mem_span_E0_E1 hC01 S hS]
        rcases hS with ⟨k, hkS, _⟩
        have hne : S ≠ ∅ := Finset.ne_empty_of_mem hkS
        rw [one_coeff, ite_eq_right hne]; simp
      have hpq_K0 : quadPart ((ap + Q) * (aq + C)) ∈ wedgeTwoSubspace K0 :=
        quadPart_mem_wedgeTwoK0_of_supp fun S _ hS ↦
          mul_coeff_eq_zero_of_supp_K0 hsupp_p hsupp_q S hS
      let U : Submodule (ZMod 2) (Fin 8 → ZMod 2) := Submodule.span (ZMod 2) {M}
      have hUK0 : U ≤ K0 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hMK0)
      have hUdim : Module.finrank (ZMod 2) U ≤ 2 := by
        have hM0 : M ≠ 0 := fun h ↦ hMP0 (h ▸ Submodule.zero_mem P0)
        rw [finrank_span_singleton hM0]; decide
      have hUne : U ≠ P0 := fun heq ↦ hMP0 (heq ▸ Submodule.subset_span rfl)
      have ht_mem : t ∈ T4 ⊓ ((S4 ⊔ wedgeTwoSubspace K0) ⊔ wedgeWithSubspace U) := by
        refine ⟨htT, ?_⟩
        rw [← hq_eq, hquad_g]
        have heq : quadPart ((ap + Q) * (aq + C)) +
              γ • (wedge (linForm M) (linForm z) + quadPart (linForm M * r0) + quadPart b) +
              quadPart d =
            (γ • quadPart (linForm M * r0) + γ • quadPart b + quadPart d) +
            quadPart ((ap + Q) * (aq + C)) +
            γ • wedge (linForm M) (linForm z) := by
          generalize quadPart ((ap + Q) * (aq + C)) = A
          generalize wedge (linForm M) (linForm z) = B
          generalize quadPart (linForm M * r0) = C'
          generalize quadPart b = D
          generalize quadPart d = E
          simp only [smul_add]; abel
        rw [heq]
        refine Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (R4_le_S4 (linForm_mul_r0_quad_mem_R4 M)))
            (Submodule.smul_mem _ _ (R4_le_S4 (quadPart_mem_R4_of_mem_aff_R4 hb))))
            (quadPart_mem_S4_of_mem_aff_S4 hd))))
          (Submodule.mem_sup_left (Submodule.mem_sup_right hpq_K0)))
          (Submodule.mem_sup_right (Submodule.smul_mem _ _
            (wedge_mem_wedgeWithSubspace (Submodule.subset_span rfl) z)))
      rw [jet_separation hUK0 hUdim hUne] at ht_mem
      exact htnotS ht_mem

end LowLowSecondFeedback

/-! ## Section 8.3: Proposition `prop:nogsecond` and Theorem `thm:jetsaturation` -/

section SeedUsingSecondFeedbackAndSaturation

/-- **Proposition `prop:nogsecond`** (*no `g`-using second feedback*):
in the normalized gate-five state `V_5 = (Aff + S_4) ⊔ ⟨g⟩` with anchored tangent seed
`g = linForm M * (linForm z + r_0) + b` (`M ∈ K_0 \ P_0`, `b ∈ Aff + R_4`), any useful gate six
`p * q` over `V_5` cannot use `g` (`p, q ∈ Aff + S_4`). -/
theorem no_seed_using_second_feedback {g : BoolANF (Fin 8)} {M z : Fin 8 → ZMod 2}
    {b : BoolANF (Fin 8)} (hMK0 : M ∈ K0) (hMP0 : M ∉ P0)
    (hb : b ∈ affSpace (Fin 8) ⊔ R4)
    (hg : g = linForm M * (linForm z + r0) + b)
    (hghigh : highPart 3 g = wedge (linForm M) r0)
    {p q : BoolANF (Fin 8)}
    (hp : p ∈ (affSpace (Fin 8) ⊔ S4) ⊔ Submodule.span (ZMod 2) {g})
    (hq : q ∈ (affSpace (Fin 8) ⊔ S4) ⊔ Submodule.span (ZMod 2) {g})
    (huse : IsUsefulExt T4 ((affSpace (Fin 8) ⊔ S4) ⊔ Submodule.span (ZMod 2) {g}) (p * q)) :
    p ∈ affSpace (Fin 8) ⊔ S4 ∧ q ∈ affSpace (Fin 8) ⊔ S4 := by
  set V5 := (affSpace (Fin 8) ⊔ S4) ⊔ Submodule.span (ZMod 2) {g}
  have hAffV5 : affSpace (Fin 8) ≤ V5 := le_sup_left.trans le_sup_left
  by_contra hnot
  rcases Submodule.mem_sup.mp hp with ⟨a', ha', zg, hzg, rfl⟩
  rcases Submodule.mem_sup.mp hq with ⟨b', hb', wg, hwg, rfl⟩
  rw [Submodule.mem_span_singleton] at hzg hwg
  obtain ⟨α, rfl⟩ := hzg
  obtain ⟨β, rfl⟩ := hwg
  have hnot00 : ¬ (α = 0 ∧ β = 0) := by
    rintro ⟨hα, hβ⟩
    simp only [hα, hβ, zero_smul, add_zero] at hnot
    exact hnot ⟨ha', hb'⟩
  have hex_one : ∃ a c : BoolANF (Fin 8), a ∈ affSpace (Fin 8) ⊔ S4 ∧ c ∈ affSpace (Fin 8) ⊔ S4 ∧
      IsUsefulExt T4 V5 ((g + a) * c) := by
    rcases zmod2_eq_zero_or_one α with rfl | rfl <;> rcases zmod2_eq_zero_or_one β with rfl | rfl
    · exact absurd ⟨rfl, rfl⟩ hnot00
    · refine ⟨b', a', hb', ha', by simpa [mul_comm, add_comm] using huse⟩
    · refine ⟨a', b', ha', hb', by simpa [add_comm] using huse⟩
    · refine ⟨a', a' + b', ha', Submodule.add_mem _ ha' hb', ?_⟩
      rw [isUsefulExt_iff_exists_target hAffV5] at huse ⊢
      rcases huse with ⟨t, htT, htnot, w, hwV, hEq⟩
      have hga : g + a' ∈ V5 := Submodule.add_mem _
        (Submodule.mem_sup_right (Submodule.subset_span rfl)) (Submodule.mem_sup_left ha')
      refine ⟨t, htT, htnot, w + (g + a'), Submodule.add_mem _ hwV hga, ?_⟩
      have hmul : (g + a') * (a' + b') + (g + a') =
          (a' + (1 : ZMod 2) • g) * (b' + (1 : ZMod 2) • g) := by
        have hsq : (g + a') * (g + a') = g + a' := mul_self _
        calc (g + a') * (a' + b') + (g + a')
            = (g + a') * (a' + b') + (g + a') * (g + a') := by rw [hsq]
          _ = (g + a') * ((a' + b') + (g + a')) := by rw [← mul_add]
          _ = (a' + (1 : ZMod 2) • g) * (b' + (1 : ZMod 2) • g) := by
              rw [one_smul, add_comm a' g, add_comm b' g]; congr 1
              calc (a' + b') + (g + a') = (a' + a') + (g + b') := by abel
                _ = g + b' := by rw [add_self, zero_add]
      rw [← hEq]; calc (g + a') * (a' + b') + (w + (g + a'))
          = ((g + a') * (a' + b') + (g + a')) + w := by abel
        _ = _ := by rw [hmul]
  obtain ⟨a, c, ha, hc, huse1⟩ := hex_one
  obtain ⟨c', hc', F, hF, hF2_notS, hUc⟩ : ∃ c' ∈ affSpace (Fin 8) ⊔ S4,
      ∃ F ∈ affSpace (Fin 8) ⊔ T4, quadPart F ∉ S4 ∧ (g + a) * c' = F := by
    rcases (isUsefulExt_iff_exists_target hAffV5 _).mp huse1 with ⟨t, htT, htnot, w, hwV, hEq⟩
    rcases Submodule.mem_sup.mp hwV with ⟨d, hd, wg', hwg', rfl⟩
    rw [Submodule.mem_span_singleton] at hwg'
    obtain ⟨γ, rfl⟩ := hwg'
    have hS4_le_V5 : S4 ≤ V5 := le_sup_right.trans le_sup_left
    rcases zmod2_eq_zero_or_one γ with rfl | rfl
    · simp only [zero_smul, add_zero] at hEq
      have hF_eq : (g + a) * c = d + t := by
        calc (g + a) * c = ((g + a) * c + d) + d := by rw [add_assoc, add_self, add_zero]
          _ = d + t := by rw [hEq, add_comm]
      refine ⟨c, hc, d + t, Submodule.add_mem _ ((sup_le_sup_left S4_le_T4 _) hd)
        (Submodule.mem_sup_right htT), ?_, hF_eq⟩
      intro hqS
      rw [map_add, homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htT)] at hqS
      have htS : t ∈ S4 := by
        have hsum := Submodule.add_mem _ hqS (quadPart_mem_S4_of_mem_aff_S4 hd)
        have hcancel : (quadPart d + t) + quadPart d = t := by
          calc (quadPart d + t) + quadPart d = (quadPart d + quadPart d) + t := by abel
            _ = t := by rw [add_self, zero_add]
        exact hcancel ▸ hsum
      exact htnot (hS4_le_V5 htS)
    · simp only [one_smul] at hEq
      have hF_eq : (g + a) * (c + 1) = (d + a) + t := by
        calc (g + a) * (c + 1) = ((g + a) * c + (d + g)) + (d + a) := by
              rw [mul_add, mul_one]
              calc (g + a) * c + (g + a)
                  = (g + a) * c + ((d + d) + (g + a)) := by rw [add_self, zero_add]
                _ = ((g + a) * c + (d + g)) + (d + a) := by abel
          _ = (d + a) + t := by rw [hEq, add_comm]
      have hda : d + a ∈ affSpace (Fin 8) ⊔ S4 := Submodule.add_mem _ hd ha
      refine ⟨c + 1, Submodule.add_mem _ hc (Submodule.mem_sup_left one_mem_affSpace), (d + a) + t,
        Submodule.add_mem _ ((sup_le_sup_left S4_le_T4 _) hda) (Submodule.mem_sup_right htT),
        ?_, hF_eq⟩
      intro hqS
      rw [map_add, homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htT)] at hqS
      have htS : t ∈ S4 := by
        have hsum := Submodule.add_mem _ hqS (quadPart_mem_S4_of_mem_aff_S4 hda)
        have hcancel : (quadPart (d + a) + t) + quadPart (d + a) = t := by
          calc (quadPart (d + a) + t) + quadPart (d + a)
              = (quadPart (d + a) + quadPart (d + a)) + t := by abel
            _ = t := by rw [add_self, zero_add]
        exact hcancel ▸ hsum
      exact htnot (hS4_le_V5 htS)
  set U := g + a
  have hg_deg3 : g ∈ degLe (Fin 8) 3 := by
    rw [hg]
    exact Submodule.add_mem _ (mul_mem_degLe (linForm_mem_affSpace M)
      (Submodule.add_mem _ (degLe_mono (by omega) (linForm_mem_affSpace z))
        (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r0_mem_R4)))))
      (degLe_mono (by omega) (mem_degLe_two_of_mem_aff_R4 hb))
  have hU_deg3 : U ∈ degLe (Fin 8) 3 :=
    Submodule.add_mem _ hg_deg3 (degLe_mono (by omega) (mem_degLe_two_of_mem_aff_S4 ha))
  have hU_high : homogPart 3 U = wedge (linForm M) r0 := by
    rw [map_add, ← highPart_three_eq_homogPart_three hg_deg3, hghigh]
    have ha3 : homogPart 3 a = 0 := by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h3s; exact (mem_degLe_iff.mp (mem_degLe_two_of_mem_aff_S4 ha)) S (by omega)
    rw [ha3, add_zero]
  have hUF : U * F = F := by rw [← hUc, ← mul_assoc, mul_self]
  have hFc : F * c' = F := by rw [← hUc, mul_assoc, mul_self]
  have hF_deg2 : F ∈ degLe (Fin 8) 2 := mem_degLe_two_of_mem_aff_T4 hF
  have hF2_T4 : quadPart F ∈ T4 := by
    rcases Submodule.mem_sup.mp hF with ⟨af, haf, tf, htf, rfl⟩
    rw [map_add, quadPart_eq_zero_of_mem_affSpace haf, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htf)]
    exact htf
  -- Degree 5 of `U * F = F` places `quadPart F ∈ targetAnn (M ∧ r_0) \ S4 = {E2 + α E1 + β E0}`.
  have hF2_ann : quadPart F ∈ targetAnn (wedge (linForm M) r0) := by
    refine mem_targetAnn_iff.mpr ⟨hF2_T4, ?_⟩
    have htop := homogPart_mul_top (p := 3) (q := 2) hU_deg3 hF_deg2
    rw [hUF, hU_high] at htop; rw [← htop]
    ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
    intro h5; exact (mem_degLe_iff.mp hF_deg2) S (by omega)
  rw [(tail_place_classification hMP0).1 hMK0 |>.1, Submodule.mem_span_insert] at hF2_ann
  rcases hF2_ann with ⟨β0, u0, hu0, hF2_eq⟩
  rcases Submodule.mem_span_pair.mp hu0 with ⟨α1, α2, rfl⟩
  have hα2 : α2 = 1 := by
    rcases zmod2_eq_zero_or_one α2 with rfl | rfl
    · exfalso; apply hF2_notS
      rw [hF2_eq, zero_smul, add_zero]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (R4_le_S4 (r0_eq_E4_zero ▸ r0_mem_R4)))
        (Submodule.smul_mem _ _ E4_1_mem_S4)
    · rfl
  subst hα2
  -- Degree 4 of `F * c' = F` gives `wedge (quadPart F) (quadPart c') = 0`, so `quadPart c' = 0`.
  have hwFC : wedge (quadPart F) (quadPart c') = 0 := by
    have htop := homogPart_mul_top (p := 2) (q := 2) hF_deg2 (mem_degLe_two_of_mem_aff_S4 hc')
    rw [hFc] at htop; rw [← htop]
    ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
    intro h4s; exact (mem_degLe_iff.mp hF_deg2) S (by omega)
  have hC0 : quadPart c' = 0 := by
    have hdec : ∀ (f0 f1 c0 c1 c6 cr : Bool),
        (∀ i j k l : Fin 4, i ≠ j → k ≠ l →
          wedge4Bool ![f0, f1, true, false, false, false, false]
            ![xor c0 cr, xor c1 cr, cr, cr, cr, cr, xor c6 cr] i j k l = false) →
        c0 = false ∧ c1 = false ∧ c6 = false ∧ cr = false := by
      decide
    rcases mem_S4_iff.mp (quadPart_mem_S4_of_mem_aff_S4 hc') with ⟨c0, c1, c6, cr, hC_eq⟩
    obtain ⟨f0b, hf0b⟩ := exists_b2z β0; obtain ⟨f1b, hf1b⟩ := exists_b2z α1
    obtain ⟨c0b, hc0b⟩ := exists_b2z c0; obtain ⟨c1b, hc1b⟩ := exists_b2z c1
    obtain ⟨c6b, hc6b⟩ := exists_b2z c6; obtain ⟨crb, hcrb⟩ := exists_b2z cr
    subst hf0b hf1b hc0b hc1b hc6b hcrb
    have hF2_tf : quadPart F = targetForm (fun i ↦ b2z ((![f0b, f1b, true, false, false, false,
        false] : Fin 7 → Bool) i)) := by
      rw [hF2_eq, targetForm_eq_sum, Fin.sum_univ_seven]
      cases f0b <;> cases f1b <;> simp [add_assoc]
    have hC_tf : quadPart c' = targetForm (fun i ↦ b2z ((![xor c0b crb, xor c1b crb, crb, crb, crb,
        crb, xor c6b crb] : Fin 7 → Bool) i)) := by
      rw [hC_eq, ← r0_eq_E4_zero, ← rInf_eq_E4_six, r0_eq_targetForm, rInf_eq_targetForm,
        r1_eq_targetForm]
      have hE1 : E4 1 = targetForm ![0, 1, 0, 0, 0, 0, 0] := by
        rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp
      rw [hE1]; simp only [← targetForm_smul, ← targetForm_add]
      congr 1; funext s; fin_cases s <;> cases c0b <;> cases c1b <;> cases c6b <;> cases crb <;>
        decide
    have hw4 : ∀ i j k l : Fin 4, i ≠ j → k ≠ l →
        wedge4Bool ![f0b, f1b, true, false, false, false, false]
          ![xor c0b crb, xor c1b crb, crb, crb, crb, crb, xor c6b crb] i j k l = false :=
      fun _ _ _ _ hij hkl ↦
        wedge4Bool_eq_false_of_wedge_eq_zero (by rwa [← hF2_tf, ← hC_tf]) hij hkl
    obtain ⟨h0, h1, h6, hr⟩ := hdec f0b f1b c0b c1b c6b crb hw4
    rw [hC_eq, h0, h1, h6, hr]; simp
  -- Hence `c' ∈ Aff`; degree 3 gives `wedge (linForm L) (quadPart F) = 0`, so `L = 0`, `c' = 1`,
  -- contradicting `homogPart 3 U = wedge (linForm M) r0 ≠ 0`.
  have hc'_aff : c' ∈ affSpace (Fin 8) := by
    rcases Submodule.mem_sup.mp hc' with ⟨ac, hac, sc, hsc, rfl⟩
    rw [map_add, quadPart_eq_zero_of_mem_affSpace hac, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (S4_le_T4 hsc))] at hC0
    rwa [hC0, add_zero]
  have hceq := eq_const_add_linForm_of_mem_affSpace hc'_aff
  have hwFL : wedge (linForm c'.linVec) (quadPart F) = 0 := by
    have htop := homogPart_mul_top (p := 2) (q := 1) hF_deg2 hc'_aff
    rw [hFc, hceq, map_add, map_smul] at htop
    have h1_hom : homogPart 1 (1 : BoolANF (Fin 8)) = 0 := by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h1s; rw [one_coeff, ite_eq_right (by intro h; simp [h] at h1s)]
    rw [h1_hom, smul_zero, zero_add,
      homogPart_eq_self_of_mem (linForm_mem_linSpace c'.linVec)] at htop
    rw [wedge_comm, ← htop]
    ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
    intro h3s; exact (mem_degLe_iff.mp hF_deg2) S (by omega)
  have h4rk : 4 ≤ altRank (quadPart F) := by
    rcases mem_T4_iff.mp hF2_T4 with ⟨cf, hcf⟩
    rw [hcf] at hF2_notS ⊢
    by_contra hlt
    have hrk1 : (hankelMatrix cf).rank ≤ 1 := by
      have := altRank_targetForm cf; omega
    rcases hankel_rank_le_one_of_rank hrk1 with rfl | rfl | rfl | rfl
    · exact hF2_notS (by rw [targetForm_zero]; exact Submodule.zero_mem S4)
    · exact hF2_notS (R4_le_S4 (by rw [← r0_eq_targetForm]; exact r0_mem_R4))
    · exact hF2_notS (R4_le_S4 (by rw [← rInf_eq_targetForm]; exact rInf_mem_R4))
    · exact hF2_notS (R4_le_S4 (by rw [← r1_eq_targetForm]; exact r1_mem_R4))
  have hL0 : c'.linVec = 0 :=
    eq_zero_of_wedge_linForm_eq_zero_of_four_le_altRank
      (mulTargetSpace_le_homogSpace 4 hF2_T4) h4rk hwFL
  rw [hL0, linForm_zero, add_zero] at hceq
  rcases zmod2_eq_zero_or_one (c'.coeff ∅) with h0 | h1
  · rw [hceq, h0, zero_smul, mul_zero] at hUc
    rw [← hUc, map_zero] at hF2_notS
    exact hF2_notS (Submodule.zero_mem S4)
  · rw [hceq, h1, one_smul, mul_one] at hUc
    have hF3 : homogPart 3 F = 0 := by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h3s; exact (mem_degLe_iff.mp hF_deg2) S (by omega)
    rw [← hUc, hU_high] at hF3
    exact hMP0 ((cubic_rationalPlace_direct_sum (v₀ := M) (v₁ := 0) (vInf := 0)
      (by simpa using hF3)).1)

/-- **Theorem `thm:jetsaturation`** (*no second useful gate after first feedback*):
in the normalized gate-five state `V_5 = (Aff + S_4) ⊔ ⟨g⟩` with anchored tangent seed
`g = linForm M * (linForm z + r_0) + b` (`M ∈ K_0 \ P_0`, `b ∈ Aff + R_4`), **no second useful
AND gate exists**, whether its factors are low--low or reuse `g`. -/
theorem no_second_useful_gate {g : BoolANF (Fin 8)} {M z : Fin 8 → ZMod 2}
    {b : BoolANF (Fin 8)} (hMK0 : M ∈ K0) (hMP0 : M ∉ P0)
    (hb : b ∈ affSpace (Fin 8) ⊔ R4)
    (hg : g = linForm M * (linForm z + r0) + b)
    (hghigh : highPart 3 g = wedge (linForm M) r0)
    {p q : BoolANF (Fin 8)}
    (hp : p ∈ (affSpace (Fin 8) ⊔ S4) ⊔ Submodule.span (ZMod 2) {g})
    (hq : q ∈ (affSpace (Fin 8) ⊔ S4) ⊔ Submodule.span (ZMod 2) {g}) :
    ¬ IsUsefulExt T4 ((affSpace (Fin 8) ⊔ S4) ⊔ Submodule.span (ZMod 2) {g}) (p * q) := by
  intro huse
  obtain ⟨hp_low, hq_low⟩ :=
    no_seed_using_second_feedback hMK0 hMP0 hb hg hghigh hp hq huse
  exact no_low_low_second_feedback hMK0 hMP0 hb hg hghigh hp_low hq_low huse

/-- Unconditional non-vacuity witness for **Theorem `thm:jetsaturation`**:
the explicit tangent seed `g = a_1 (b_1 + r_0)` satisfies every hypothesis of
`no_second_useful_gate` (with `M = aVec 1 ∈ K_0 \ P_0`, `z = bVec 1`, `b = 0`) and is genuinely
reachable by a useful first-jet gate `p * q = (a_1 + a_0)(b_1 + b_0 + r_0)` exposing `E_1`. -/
theorem jetsaturation_nonvacuous :
    ∃ (g : BoolANF (Fin 8)) (M z : Fin 8 → ZMod 2) (b : BoolANF (Fin 8)),
      M ∈ K0 ∧ M ∉ P0 ∧ b ∈ affSpace (Fin 8) ⊔ R4 ∧
      g = linForm M * (linForm z + r0) + b ∧
      highPart 3 g = wedge (linForm M) r0 ∧
      ∃ p q : BoolANF (Fin 8), p ∈ affSpace (Fin 8) ⊔ R4 ∧ q ∈ affSpace (Fin 8) ⊔ R4 ∧
        IsUsefulExt T4 ((affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {g}) (p * q) := by
  let M : Fin 8 → ZMod 2 := aVec 1
  let z : Fin 8 → ZMod 2 := bVec 1
  let g : BoolANF (Fin 8) := linForm M * (linForm z + r0)
  have hMK0 : M ∈ K0 := by
    rw [K0_eq_span]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hMP0 : M ∉ P0 := by
    intro h
    rcases Submodule.mem_span_pair.mp (P0_eq_span ▸ h) with ⟨a, c, heq⟩
    have h1 := congr_fun heq 1
    simp [M, aVec_apply, bVec_apply] at h1
  have hghigh : highPart 3 g = wedge (linForm M) r0 := by
    have hg_deg3 : g ∈ degLe (Fin 8) 3 :=
      mul_mem_degLe (linForm_mem_affSpace M) (Submodule.add_mem _
        (degLe_mono (by omega) (linForm_mem_affSpace z))
        (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r0_mem_R4))))
    rw [highPart_three_eq_homogPart_three hg_deg3]
    dsimp only [g]; rw [mul_add, map_add]
    have hz3 : homogPart 3 (linForm M * linForm z) = 0 := by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h3s; exact (mem_degLe_iff.mp (mul_mem_degLe (linForm_mem_affSpace M)
        (linForm_mem_affSpace z))) S (by omega)
    rw [hz3, zero_add]
    have htop := homogPart_mul_top (p := 1) (q := 2) (linForm_mem_affSpace M)
      (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r0_mem_R4)))
    rwa [homogPart_eq_self_of_mem (linForm_mem_linSpace M),
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r0_mem_R4))] at htop
  refine ⟨g, M, z, 0, hMK0, hMP0, Submodule.zero_mem _, by simp [g], hghigh,
    a4 1 + a4 0, b4 1 + b4 0 + r0,
    Submodule.mem_sup_left (Submodule.add_mem _ (by rw [a4_eq_var]; exact var_mem_affSpace _)
      (by rw [a4_eq_var]; exact var_mem_affSpace _)),
    Submodule.add_mem_sup (Submodule.add_mem _ (by rw [b4_eq_var]; exact var_mem_affSpace _)
      (by rw [b4_eq_var]; exact var_mem_affSpace _)) r0_mem_R4, ?_⟩
  rw [isUsefulExt_iff_exists_target (le_sup_left.trans le_sup_left)]
  refine ⟨E4 1, S4_le_T4 E4_1_mem_S4,
    ?_, g, Submodule.mem_sup_right (Submodule.subset_span rfl), ?_⟩
  · -- `E4 1 ∉ (Aff + R4) ⊔ span {g}`
    intro hmem
    rcases Submodule.mem_sup.mp hmem with ⟨d, hd, wg, hwg, hEq⟩
    rw [Submodule.mem_span_singleton] at hwg
    obtain ⟨γ, rfl⟩ := hwg
    rcases zmod2_eq_zero_or_one γ with rfl | rfl
    · simp only [zero_smul, add_zero] at hEq
      have hq : quadPart d = E4 1 := by
        rw [hEq, homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (S4_le_T4 E4_1_mem_S4))]
      have hE1R : E4 1 ∈ R4 := hq ▸ quadPart_mem_R4_of_mem_aff_R4 hd
      rcases mem_R4_iff.mp hE1R with ⟨a0, a1, ai, hR⟩
      have hE1_tf : E4 1 = targetForm ![0, 1, 0, 0, 0, 0, 0] := by
        rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp
      rw [hE1_tf, r0_eq_targetForm, r1_eq_targetForm, rInf_eq_targetForm, ← targetForm_smul,
        ← targetForm_smul, ← targetForm_smul, ← targetForm_add, ← targetForm_add] at hR
      have hv := targetForm_injective hR
      have h1 : (1 : ZMod 2) = a1 := by
        simpa [r0Vec_apply, r1Vec_apply, rInfVec_apply] using congr_fun hv 1
      have h2 : (0 : ZMod 2) = a1 := by
        simpa [r0Vec_apply, r1Vec_apply, rInfVec_apply] using congr_fun hv 2
      exact absurd (h1.trans h2.symm) (by decide)
    · rw [one_smul] at hEq
      have h3 := congr_arg (highPart 3) hEq
      have hd3 : highPart 3 d = 0 := by
        ext S; simp only [highPart_coeff, zero_coeff, ite_eq_right_iff]
        intro h3s; exact (mem_degLe_iff.mp (mem_degLe_two_of_mem_aff_R4 hd)) S (by omega)
      have hE1_3 : highPart 3 (E4 1) = 0 := by
        ext S; simp only [highPart_coeff, zero_coeff, ite_eq_right_iff]
        intro h3s; exact (mem_degLe_iff.mp (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4
          (S4_le_T4 E4_1_mem_S4)))) S (by omega)
      rw [map_add, hd3, zero_add, hghigh, hE1_3] at h3
      exact hMP0 ((cubic_rationalPlace_direct_sum (v₀ := M) (v₁ := 0) (vInf := 0)
        (by simpa using h3)).1)
  · -- `(a_1 + a_0) * (b_1 + b_0 + r_0) + a_1 * (b_1 + r_0) = E_1`!
    have hE1 : E4 1 = a4 0 * b4 1 + a4 1 * b4 0 := by
      simp [E4_eq_sum, Fin.sum_univ_four, a4_eq_var, b4_eq_var,
        monomial_pair_eq_var_mul_var]
    have hg_eq : g = a4 1 * (b4 1 + r0) := by simp [g, M, z, linForm_aVec, linForm_bVec]
    have ha0r0 : a4 0 * r0 = r0 := by rw [r0_eq_mul, ← mul_assoc, mul_self]
    have hchar : (2 : BoolANF (Fin 8)) = 0 := by rw [← one_add_one_eq_two]; exact add_self 1
    rw [hg_eq, hE1, add_mul, mul_add, mul_add, mul_add, ha0r0, r0_eq_mul]
    ring_nf; simp [hchar]

end SeedUsingSecondFeedbackAndSaturation

end Papers.arxiv_2608_30238
