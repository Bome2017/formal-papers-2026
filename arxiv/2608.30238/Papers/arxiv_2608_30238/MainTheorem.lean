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

public import Papers.arxiv_2608_30238.JetSaturation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Unrestricted Boolean Nine-AND Theorem `MC(Mul_4) = 9` and Five-Term Envelope (Sections 9–10)

Formalizes Sections 9 and 10 of the paper:

* **Theorem `thm:main`** (`mc_mul_four`): `multiplicativeComplexity (mulBool 4) = 9`, proved via
  the eight-gate contradiction chain (`exists_normalized_eight_flag` → `seed_highPart_ne_zero` →
  `quartic_exclusion` → `first_low_low_feedback` → `no_second_useful_gate`) and an explicit
  nine-AND two-level Karatsuba–Ofman circuit.
* Exact frontier `(0, 1, 3, 6, 9)` for `n = 0, 1, 2, 3, 4` (`mc_mul_frontier`).
* **Section 10**: three-defect quadratic capacity `threeDefectQuadraticCapacity` (`ρ_3(5)`),
  **Conjecture `conj:multidefect`** (`ThreeDefectBooleanEnvelopeConjecture : Prop`), and the
  conditional lower bound `ThreeDefectBooleanEnvelopeConjecture → 13 ≤ MC(Mul_5)`.
-/

public section

namespace Papers.arxiv_2608_30238

open Finset BoolANF Cslib.Circuits.Boolean.Zhegalkin

/-! ## Section 9: Theorem `thm:main` (`MC(Mul_4) = 9`) and the exact frontier -/

section MainTheorem

/-- **Theorem `thm:main`** (*the unrestricted Boolean nine-AND theorem*):
the unrestricted XOR--AND multiplicative complexity of four-term binary polynomial multiplication
is exactly `9`. -/
theorem mc_mul_four : multiplicativeComplexity (mulBool 4) = 9 := by
  apply le_antisymm
  · -- Upper bound: explicit 9-AND two-level Karatsuba–Ofman circuit (`TeX §9`).
    rw [multiplicativeComplexity_le_iff_exists_flag]
    let u : Fin 9 → BoolANF (Fin 8) :=
      ![a4 0, a4 1, a4 0 + a4 1, a4 2, a4 3, a4 2 + a4 3, a4 0 + a4 2, a4 1 + a4 3,
        a4 0 + a4 1 + a4 2 + a4 3]
    let v : Fin 9 → BoolANF (Fin 8) :=
      ![b4 0, b4 1, b4 0 + b4 1, b4 2, b4 3, b4 2 + b4 3, b4 0 + b4 2, b4 1 + b4 3,
        b4 0 + b4 1 + b4 2 + b4 3]
    have ha_mem : ∀ i : Fin 4, a4 i ∈ affSpace (Fin 8) := fun i ↦ by
      rw [a4_eq_var]; exact var_mem_affSpace _
    have hb_mem : ∀ j : Fin 4, b4 j ∈ affSpace (Fin 8) := fun j ↦ by
      rw [b4_eq_var]; exact var_mem_affSpace _
    have hu : ∀ k : Fin 9, u k ∈ affSpace (Fin 8) := fun k ↦ by
      fin_cases k
      · exact ha_mem 0
      · exact ha_mem 1
      · exact Submodule.add_mem _ (ha_mem 0) (ha_mem 1)
      · exact ha_mem 2
      · exact ha_mem 3
      · exact Submodule.add_mem _ (ha_mem 2) (ha_mem 3)
      · exact Submodule.add_mem _ (ha_mem 0) (ha_mem 2)
      · exact Submodule.add_mem _ (ha_mem 1) (ha_mem 3)
      · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (ha_mem 0) (ha_mem 1))
          (ha_mem 2)) (ha_mem 3)
    have hv : ∀ k : Fin 9, v k ∈ affSpace (Fin 8) := fun k ↦ by
      fin_cases k
      · exact hb_mem 0
      · exact hb_mem 1
      · exact Submodule.add_mem _ (hb_mem 0) (hb_mem 1)
      · exact hb_mem 2
      · exact hb_mem 3
      · exact Submodule.add_mem _ (hb_mem 2) (hb_mem 3)
      · exact Submodule.add_mem _ (hb_mem 0) (hb_mem 2)
      · exact Submodule.add_mem _ (hb_mem 1) (hb_mem 3)
      · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (hb_mem 0) (hb_mem 1))
          (hb_mem 2)) (hb_mem 3)
    let F : XorAndFlag 8 9 := XorAndFlag.ofAffineFactors u v hu hv
    refine ⟨F, (computes_mulBool_iff (n := 4) F).mpr ?_⟩
    rw [mulTargetSpace_eq_span, Submodule.span_le, Set.range_subset_iff]
    have hg_mem : ∀ k : Fin 9, F.gateOut k ∈ F.finalSpace := F.gateOut_mem_finalSpace
    have hg_eq : ∀ k : Fin 9, F.gateOut k = u k * v k :=
      XorAndFlag.ofAffineFactors_gateOut u v hu hv
    have hchar : (2 : BoolANF (Fin 8)) = 0 := by rw [← one_add_one_eq_two]; exact add_self 1
    intro s
    change E4 s ∈ F.finalSpace
    fin_cases s
    · change E4 0 ∈ F.finalSpace
      have heq : E4 0 = F.gateOut 0 := by
        rw [hg_eq 0]; simp [E4_eq_sum, Fin.sum_univ_four, u, v, a4_eq_var, b4_eq_var,
          monomial_pair_eq_var_mul_var]
      rw [heq]; exact hg_mem 0
    · change E4 1 ∈ F.finalSpace
      have heq : E4 1 = F.gateOut 2 + F.gateOut 0 + F.gateOut 1 := by
        rw [hg_eq 2, hg_eq 0, hg_eq 1]
        have hE : E4 1 = a4 0 * b4 1 + a4 1 * b4 0 := by
          simp [E4_eq_sum, Fin.sum_univ_four, a4_eq_var, b4_eq_var,
            monomial_pair_eq_var_mul_var]
        rw [hE]
        change _ = (a4 0 + a4 1) * (b4 0 + b4 1) + a4 0 * b4 0 + a4 1 * b4 1
        ring_nf; simp [hchar]
      rw [heq]; exact Submodule.add_mem _ (Submodule.add_mem _ (hg_mem 2) (hg_mem 0)) (hg_mem 1)
    · change E4 2 ∈ F.finalSpace
      have heq : E4 2 = F.gateOut 1 + F.gateOut 6 + F.gateOut 0 + F.gateOut 3 := by
        rw [hg_eq 1, hg_eq 6, hg_eq 0, hg_eq 3]
        have hE : E4 2 = a4 0 * b4 2 + a4 1 * b4 1 + a4 2 * b4 0 := by
          simp [E4_eq_sum, Fin.sum_univ_four, a4_eq_var, b4_eq_var,
            monomial_pair_eq_var_mul_var]
        rw [hE]
        change _ = a4 1 * b4 1 + (a4 0 + a4 2) * (b4 0 + b4 2) + a4 0 * b4 0 + a4 2 * b4 2
        ring_nf; simp [hchar]
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (hg_mem 1) (hg_mem 6)) (hg_mem 0)) (hg_mem 3)
    · change E4 3 ∈ F.finalSpace
      have heq : E4 3 = (F.gateOut 8 + F.gateOut 6 + F.gateOut 7) +
          (F.gateOut 2 + F.gateOut 0 + F.gateOut 1) +
          (F.gateOut 5 + F.gateOut 3 + F.gateOut 4) := by
        rw [hg_eq 8, hg_eq 6, hg_eq 7, hg_eq 2, hg_eq 0, hg_eq 1, hg_eq 5, hg_eq 3, hg_eq 4]
        have hE : E4 3 = a4 0 * b4 3 + a4 1 * b4 2 + a4 2 * b4 1 + a4 3 * b4 0 := by
          simp [E4_eq_sum, Fin.sum_univ_four, a4_eq_var, b4_eq_var,
            monomial_pair_eq_var_mul_var]
        rw [hE]
        change _ = ((a4 0 + a4 1 + a4 2 + a4 3) * (b4 0 + b4 1 + b4 2 + b4 3) +
            (a4 0 + a4 2) * (b4 0 + b4 2) + (a4 1 + a4 3) * (b4 1 + b4 3)) +
            ((a4 0 + a4 1) * (b4 0 + b4 1) + a4 0 * b4 0 + a4 1 * b4 1) +
            ((a4 2 + a4 3) * (b4 2 + b4 3) + a4 2 * b4 2 + a4 3 * b4 3)
        have hchar4 : (4 : BoolANF (Fin 8)) = 0 := by
          rw [show (4 : BoolANF (Fin 8)) = 2 + 2 by ring, hchar, add_zero]
        ring_nf; simp [hchar, hchar4]
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.add_mem _ (hg_mem 8) (hg_mem 6)) (hg_mem 7))
        (Submodule.add_mem _ (Submodule.add_mem _ (hg_mem 2) (hg_mem 0)) (hg_mem 1)))
        (Submodule.add_mem _ (Submodule.add_mem _ (hg_mem 5) (hg_mem 3)) (hg_mem 4))
    · change E4 4 ∈ F.finalSpace
      have heq : E4 4 = F.gateOut 3 + F.gateOut 7 + F.gateOut 1 + F.gateOut 4 := by
        rw [hg_eq 3, hg_eq 7, hg_eq 1, hg_eq 4]
        have hE : E4 4 = a4 1 * b4 3 + a4 2 * b4 2 + a4 3 * b4 1 := by
          simp [E4_eq_sum, Fin.sum_univ_four, a4_eq_var, b4_eq_var,
            monomial_pair_eq_var_mul_var]
        rw [hE]
        change _ = a4 2 * b4 2 + (a4 1 + a4 3) * (b4 1 + b4 3) + a4 1 * b4 1 + a4 3 * b4 3
        ring_nf; simp [hchar]
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (hg_mem 3) (hg_mem 7)) (hg_mem 1)) (hg_mem 4)
    · change E4 5 ∈ F.finalSpace
      have heq : E4 5 = F.gateOut 5 + F.gateOut 3 + F.gateOut 4 := by
        rw [hg_eq 5, hg_eq 3, hg_eq 4]
        have hE : E4 5 = a4 2 * b4 3 + a4 3 * b4 2 := by
          simp [E4_eq_sum, Fin.sum_univ_four, a4_eq_var, b4_eq_var,
            monomial_pair_eq_var_mul_var]
        rw [hE]
        change _ = (a4 2 + a4 3) * (b4 2 + b4 3) + a4 2 * b4 2 + a4 3 * b4 3
        ring_nf; simp [hchar]
      rw [heq]; exact Submodule.add_mem _ (Submodule.add_mem _ (hg_mem 5) (hg_mem 3)) (hg_mem 4)
    · change E4 6 ∈ F.finalSpace
      have heq : E4 6 = F.gateOut 4 := by
        rw [hg_eq 4]; simp [E4_eq_sum, Fin.sum_univ_four, u, v, a4_eq_var, b4_eq_var,
          monomial_pair_eq_var_mul_var]
      rw [heq]; exact hg_mem 4
  · -- Lower bound: assume `MC(Mul_4) ≤ 8` and chain Lemmas `lem:normalized` → `thm:jetsaturation`.
    by_contra hlt
    have hle8 : multiplicativeComplexity (mulBool 4) ≤ 8 := by omega
    obtain ⟨F₀, hF₀⟩ := multiplicativeComplexity_le_iff_exists_flag.mp hle8
    obtain ⟨F, hF⟩ := exists_normalized_eight_flag hF₀
    have hV3 : F.wireSpace 3 = affSpace (Fin 8) ⊔ R4 := wireSpace_three_eq_of_normalized hF
    have hV4 : F.wireSpace 4 = (affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {F.gateOut 3} := by
      change F.wireSpace ((3 : Fin 8).1 + 1) = _
      rw [F.wireSpace_succ 3]; change F.wireSpace 3 ⊔ _ = _; rw [hV3]
    have hV5 : F.wireSpace 5 = ((affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {F.gateOut 3}) ⊔
        Submodule.span (ZMod 2) {F.gateOut 4} := by
      change F.wireSpace ((4 : Fin 8).1 + 1) = _
      rw [F.wireSpace_succ 4]; change F.wireSpace 4 ⊔ _ = _; rw [hV4]
    have hu : F.left 3 ∈ affSpace (Fin 8) ⊔ R4 := hV3 ▸ F.left_mem_wireSpace 3
    have hv : F.right 3 ∈ affSpace (Fin 8) ⊔ R4 := hV3 ▸ F.right_mem_wireSpace 3
    have hg3_eq : F.gateOut 3 = F.left 3 * F.right 3 := F.gateOut_eq 3
    have hhigh3 : highPart 3 (F.left 3 * F.right 3) ≠ 0 := hg3_eq ▸ seed_highPart_ne_zero hF
    have hp4 : F.left 4 ∈ (affSpace (Fin 8) ⊔ R4) ⊔
        Submodule.span (ZMod 2) {F.left 3 * F.right 3} := by
      rw [← hg3_eq, ← hV4]; exact F.left_mem_wireSpace 4
    have hq4 : F.right 4 ∈ (affSpace (Fin 8) ⊔ R4) ⊔
        Submodule.span (ZMod 2) {F.left 3 * F.right 3} := by
      rw [← hg3_eq, ← hV4]; exact F.right_mem_wireSpace 4
    have huse4 : IsUsefulExt T4 ((affSpace (Fin 8) ⊔ R4) ⊔
        Submodule.span (ZMod 2) {F.left 3 * F.right 3}) (F.left 4 * F.right 4) := by
      have h := (XorAndFlag.isUsefulGate_iff T4 F 4).mp
        ((isNormalizedEightFlag_iff.mp hF).2.2.2.2.2 4 (by decide))
      rw [show (4 : Fin 8).1 = 4 from rfl, hV4, hg3_eq, F.gateOut_eq 4] at h
      exact h
    -- Proposition `prop:quartic`: `homogPart 4 (F.left 3 * F.right 3) = 0`.
    have h4zero : homogPart 4 (F.left 3 * F.right 3) = 0 :=
      quartic_exclusion hu hv hp4 hq4 huse4
    -- Proposition `prop:firstjet`: `φ ∈ {refl, swap01Aut, swap0InfAut}` aligns state 5.
    obtain ⟨φ, hφ_cases, M, z, b, hMK0, hMP0, hb, hg_rep, hghigh, hV5_img⟩ :=
      first_low_low_feedback hu hv h4zero hhigh3 hp4 hq4 huse4
    -- Gate 5 is useful over `F.wireSpace 5`; transport via `φ` to contradict `thm:jetsaturation`!
    have hφ_inv : ∀ f, φ (φ f) = f := by
      rcases hφ_cases with rfl | rfl | rfl
      · intro _; rfl
      · exact swap01Aut_invol
      · exact swap0InfAut_invol
    have hφ_Aff : ∀ f ∈ affSpace (Fin 8), φ f ∈ affSpace (Fin 8) := by
      rcases hφ_cases with rfl | rfl | rfl
      · intro _ h; exact h
      · exact fun _ ↦ swap01Aut_mem_affSpace
      · exact fun _ ↦ swap0InfAut_mem_affSpace
    have hφ_R4 : ∀ f ∈ R4, φ f ∈ R4 := by
      rcases hφ_cases with rfl | rfl | rfl
      · intro _ h; exact h
      · exact fun _ ↦ swap01Aut_mem_R4
      · exact fun _ ↦ swap0InfAut_mem_R4
    have hφ_T4 : ∀ f ∈ T4, φ f ∈ T4 := by
      rcases hφ_cases with rfl | rfl | rfl
      · intro _ h; exact h
      · exact fun _ ↦ swap01Aut_mem_T4
      · exact fun _ ↦ swap0InfAut_mem_T4
    have hφ_V5_mem : ∀ x ∈ F.wireSpace 5,
        φ x ∈ (affSpace (Fin 8) ⊔ S4) ⊔ Submodule.span (ZMod 2) {φ (F.left 3 * F.right 3)} := by
      intro x hx
      rw [← hV5_img]
      rw [hV5, hg3_eq, F.gateOut_eq 4] at hx
      rcases Submodule.mem_sup.mp hx with ⟨v4, hv4, w4, hw4, rfl⟩
      rcases Submodule.mem_sup.mp hv4 with ⟨v3, hv3, w3, hw3, rfl⟩
      rcases Submodule.mem_sup.mp hv3 with ⟨a3, ha3, r3, hr3, rfl⟩
      rw [Submodule.mem_span_singleton] at hw3 hw4
      obtain ⟨c3, rfl⟩ := hw3; obtain ⟨c4, rfl⟩ := hw4
      simp only [map_add, map_smul]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.add_mem_sup (hφ_Aff a3 ha3) (hφ_R4 r3 hr3)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ c3 (Submodule.subset_span rfl)))))
        (Submodule.mem_sup_right (Submodule.smul_mem _ c4 (Submodule.subset_span rfl)))
    have huse5 := (XorAndFlag.isUsefulGate_iff T4 F 5).mp
      ((isNormalizedEightFlag_iff.mp hF).2.2.2.2.2 5 (by decide))
    rw [show (5 : Fin 8).1 = 5 from rfl, F.gateOut_eq 5] at huse5
    rcases (isUsefulExt_iff_exists_target (F.affSpace_le_wireSpace 5) _).mp huse5 with
      ⟨t5, ht5T, ht5not, w5, hw5, hEq5⟩
    have huse5_img : IsUsefulExt T4
        ((affSpace (Fin 8) ⊔ S4) ⊔ Submodule.span (ZMod 2) {φ (F.left 3 * F.right 3)})
        (φ (F.left 5) * φ (F.right 5)) := by
      rw [isUsefulExt_iff_exists_target (le_sup_left.trans le_sup_left)]
      refine ⟨φ t5, hφ_T4 t5 ht5T, ?_, φ w5, hφ_V5_mem w5 hw5, by rw [← map_mul, ← map_add, hEq5]⟩
      intro hmem
      apply ht5not
      rw [← hV5_img] at hmem
      rcases Submodule.mem_sup.mp hmem with ⟨v4, hv4, w4, hw4, hsum⟩
      rcases Submodule.mem_sup.mp hv4 with ⟨v3, hv3, w3, hw3, rfl⟩
      rcases Submodule.mem_sup.mp hv3 with ⟨a3, ha3, r3, hr3, rfl⟩
      rw [Submodule.mem_span_singleton] at hw3 hw4
      obtain ⟨c3, rfl⟩ := hw3; obtain ⟨c4, rfl⟩ := hw4
      have hback := congr_arg φ hsum
      simp only [map_add, map_smul, hφ_inv] at hback
      rw [← hback, hV5, hg3_eq, F.gateOut_eq 4]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.add_mem_sup (hφ_Aff a3 ha3) (hφ_R4 r3 hr3)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ c3 (Submodule.subset_span rfl)))))
        (Submodule.mem_sup_right (Submodule.smul_mem _ c4 (Submodule.subset_span rfl)))
    exact no_second_useful_gate hMK0 hMP0 hb hg_rep hghigh
      (hφ_V5_mem _ (F.left_mem_wireSpace 5)) (hφ_V5_mem _ (F.right_mem_wireSpace 5)) huse5_img

/-- Exact multiplicative complexity frontier `(0, 1, 3, 6, 9)` for `n = 0, 1, 2, 3, 4`
(**Propositions `prop:smallbase`, `prop:n3`**, and **Theorem `thm:main`**). -/
theorem mc_mul_frontier :
    multiplicativeComplexity (mulBool 0) = 0 ∧
    multiplicativeComplexity (mulBool 1) = 1 ∧
    multiplicativeComplexity (mulBool 2) = 3 ∧
    multiplicativeComplexity (mulBool 3) = 6 ∧
    multiplicativeComplexity (mulBool 4) = 9 :=
  ⟨mc_mul_zero, mc_mul_one, mc_mul_two, mc_mul_three, mc_mul_four⟩

end MainTheorem

/-! ## Section 10: Three-defect quadratic capacity and Conjecture `conj:multidefect` -/

section FiveTermEnvelope

/-- **Three-defect quadratic capacity `ρ_3(5)`** (Section 10):
the maximum five-term target dimension `targetDim (mulTargetSpace 5) F.finalSpace` achievable by
a purely quadratic XOR--AND circuit flag `F : XorAndFlag 10 r` with at most `3` non-useful
(defect) gates, i.e., `r ≤ targetDim (mulTargetSpace 5) F.finalSpace + 3`. -/
noncomputable def threeDefectQuadraticCapacity : ℕ :=
  sSup { d : ℕ | ∃ (r : ℕ) (F : XorAndFlag 10 r),
    IsQuadraticFlag F ∧
    r ≤ targetDim (mulTargetSpace 5) F.finalSpace + 3 ∧
    d = targetDim (mulTargetSpace 5) F.finalSpace }

/-- **Conjecture `conj:multidefect`** (*three-defect Boolean envelope*, Section 10):
every unrestricted five-term XOR--AND flag `F : XorAndFlag 10 r` with at most `3` total non-useful
(defect) gates satisfies `targetDim (mulTargetSpace 5) F.finalSpace ≤ 7` (even when defect gates
carry nonzero cubic or quartic parts). Stated strictly as a `Prop` predicate with zero axioms. -/
def ThreeDefectBooleanEnvelopeConjecture : Prop :=
  ∀ (r : ℕ) (F : XorAndFlag 10 r),
    r ≤ targetDim (mulTargetSpace 5) F.finalSpace + 3 →
    targetDim (mulTargetSpace 5) F.finalSpace ≤ 7

/-- Under **Conjecture `conj:multidefect`**, no twelve-AND unrestricted Boolean circuit computes
five-term binary polynomial multiplication, so `13 ≤ MC(Mul_5)`. -/
theorem mc_mul_five_ge_thirteen_of_conjecture (hconj : ThreeDefectBooleanEnvelopeConjecture) :
    13 ≤ multiplicativeComplexity (mulBool 5) := by
  by_contra hlt
  have hle12 : multiplicativeComplexity (mulBool 5) ≤ 12 := by omega
  obtain ⟨F, hF⟩ := multiplicativeComplexity_le_iff_exists_flag.mp hle12
  have hT5 : mulTargetSpace 5 ≤ F.finalSpace := (computes_mulBool_iff (n := 5) F).mp hF
  have hdim := targetDim_finalSpace_eq_finrank F hT5 (mulTargetSpace_inf_affSpace 5)
  have hfin5 : Module.finrank (ZMod 2) (mulTargetSpace 5) = 9 := finrank_mulTargetSpace 5
  rw [hfin5] at hdim
  have hle7 : targetDim (mulTargetSpace 5) F.finalSpace ≤ 7 := hconj 12 F (by omega)
  omega

/-- Under **Conjecture `conj:multidefect`**, the three-defect quadratic capacity satisfies
`ρ_3(5) ≤ 7`. -/
theorem threeDefectQuadraticCapacity_le_seven_of_conjecture
    (hconj : ThreeDefectBooleanEnvelopeConjecture) :
    threeDefectQuadraticCapacity ≤ 7 := by
  apply csSup_le
  · refine ⟨0, 0, XorAndFlag.ofAffineFactors Fin.elim0 Fin.elim0
      (fun k ↦ k.elim0) (fun k ↦ k.elim0), isQuadraticFlag_iff.mpr (fun k ↦ k.elim0), ?_, ?_⟩
    · omega
    · have h0 : (XorAndFlag.ofAffineFactors (n := 10) (r := 0) Fin.elim0 Fin.elim0
          (fun k ↦ k.elim0) (fun k ↦ k.elim0)).finalSpace = affSpace (Fin 10) := by
        rw [XorAndFlag.finalSpace_eq_wireSpace, XorAndFlag.wireSpace_zero]
      rw [h0, targetDim_affSpace]
  · rintro d ⟨r, F, _, hbud, rfl⟩
    exact hconj r F hbud

end FiveTermEnvelope

end Papers.arxiv_2608_30238

