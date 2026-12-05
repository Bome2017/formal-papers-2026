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

public import Papers.arxiv_2608_30238.CubicFeedback
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# First Low--Low Feedback Forces the First Hasse Jet (Section 7.4)

Formalizes **Proposition `prop:firstjet`** (`first_low_low_feedback`): any useful gate five
over `V_4 = (Aff + R4) ⊔ ⟨g⟩` forces, after a `PGL₂(𝔽₂)` rational-place symmetry,
`h = M ∧ r_0` with `M ∈ K_0 \ P_0` and state `V_5 = Aff + S_4 + ⟨g⟩`.
-/

public section

namespace Papers.arxiv_2608_30238

open Finset BoolANF
open scoped Matrix

private theorem zmod2_eq_of_add_eq_zero_anf {n : ℕ} {a b : BoolANF (Fin n)} (h : a + b = 0) :
    a = b := by
  calc a = a + (b + b) := by rw [add_self, add_zero]
    _ = (a + b) + b := by abel
    _ = b := by rw [h, zero_add]

/-! ## Proposition `prop:firstjet` (first low--low feedback forces the first Hasse jet) -/

section FirstJetForcing

/-- None of the four rank-two support spaces `{K0, K1, KInf, Kdeg2}` can meet two distinct
rational-place planes among `P0, P1, PInf` nontrivially. -/
private theorem no_ranktwo_supp_meets_two_places {K : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hK : K = K0 ∨ K = K1 ∨ K = KInf ∨ K = Kdeg2) :
    (∀ u ∈ P0, u ≠ 0 → ∀ v ∈ P1, v ≠ 0 → ¬ (u ∈ K ∧ v ∈ K)) ∧
    (∀ u ∈ P0, u ≠ 0 → ∀ v ∈ PInf, v ≠ 0 → ¬ (u ∈ K ∧ v ∈ K)) ∧
    (∀ u ∈ P1, u ≠ 0 → ∀ v ∈ PInf, v ≠ 0 → ¬ (u ∈ K ∧ v ∈ K)) := by
  have hK0_eq : ∀ w ∈ K0, w 2 = 0 ∧ w 3 = 0 ∧ w 6 = 0 ∧ w 7 = 0 := fun w hw ↦ by
    rw [K0_eq_span] at hw
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun c _ _ ha ↦ by simp [ha]) hw
    rintro _ (rfl | rfl | rfl | rfl) <;> decide
  have hKInf_eq : ∀ w ∈ KInf, w 0 = 0 ∧ w 1 = 0 ∧ w 4 = 0 ∧ w 5 = 0 := fun w hw ↦ by
    rw [KInf_eq_span] at hw
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun c _ _ ha ↦ by simp [ha]) hw
    rintro _ (rfl | rfl | rfl | rfl) <;> decide
  have hK1_eq : ∀ w ∈ K1,
      w 0 + w 1 + w 2 + w 3 = 0 ∧ w 1 + w 3 = 0 ∧
      w 4 + w 5 + w 6 + w 7 = 0 ∧ w 5 + w 7 = 0 := fun w hw ↦ by
    rw [K1_eq_span] at hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply]
        · calc a 0 + b 0 + (a 1 + b 1) + (a 2 + b 2) + (a 3 + b 3) =
                (a 0 + a 1 + a 2 + a 3) + (b 0 + b 1 + b 2 + b 3) := by abel
            _ = 0 := by rw [ha.1, hb.1, add_zero]
        · calc a 1 + b 1 + (a 3 + b 3) = (a 1 + a 3) + (b 1 + b 3) := by abel
            _ = 0 := by rw [ha.2.1, hb.2.1, add_zero]
        · calc a 4 + b 4 + (a 5 + b 5) + (a 6 + b 6) + (a 7 + b 7) =
                (a 4 + a 5 + a 6 + a 7) + (b 4 + b 5 + b 6 + b 7) := by abel
            _ = 0 := by rw [ha.2.2.1, hb.2.2.1, add_zero]
        · calc a 5 + b 5 + (a 7 + b 7) = (a 5 + a 7) + (b 5 + b 7) := by abel
            _ = 0 := by rw [ha.2.2.2, hb.2.2.2, add_zero])
      (fun c a _ ha ↦ by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
        · rw [← mul_add, ← mul_add, ← mul_add, ha.1, mul_zero]
        · rw [← mul_add, ha.2.1, mul_zero]
        · rw [← mul_add, ← mul_add, ← mul_add, ha.2.2.1, mul_zero]
        · rw [← mul_add, ha.2.2.2, mul_zero]) hw
    rintro _ (rfl | rfl | rfl | rfl) <;> decide
  have hKdeg2_eq : ∀ w ∈ Kdeg2, w 0 + w 3 = 0 ∧ w 0 + w 1 + w 2 = 0 ∧
      w 4 + w 7 = 0 ∧ w 4 + w 5 + w 6 = 0 := fun w hw ↦ by
    rw [Kdeg2_eq_span] at hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply]
        · calc a 0 + b 0 + (a 3 + b 3) = (a 0 + a 3) + (b 0 + b 3) := by abel
            _ = 0 := by rw [ha.1, hb.1, add_zero]
        · calc a 0 + b 0 + (a 1 + b 1) + (a 2 + b 2) =
                (a 0 + a 1 + a 2) + (b 0 + b 1 + b 2) := by abel
            _ = 0 := by rw [ha.2.1, hb.2.1, add_zero]
        · calc a 4 + b 4 + (a 7 + b 7) = (a 4 + a 7) + (b 4 + b 7) := by abel
            _ = 0 := by rw [ha.2.2.1, hb.2.2.1, add_zero]
        · calc a 4 + b 4 + (a 5 + b 5) + (a 6 + b 6) =
                (a 4 + a 5 + a 6) + (b 4 + b 5 + b 6) := by abel
            _ = 0 := by rw [ha.2.2.2, hb.2.2.2, add_zero])
      (fun c a _ ha ↦ by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
        · rw [← mul_add, ha.1, mul_zero]
        · rw [← mul_add, ← mul_add, ha.2.1, mul_zero]
        · rw [← mul_add, ha.2.2.1, mul_zero]
        · rw [← mul_add, ← mul_add, ha.2.2.2, mul_zero]) hw
    rintro _ (rfl | rfl | rfl | rfl) <;> decide
  have hP0_not_in : ∀ w ∈ P0, w ≠ 0 → w ∉ K1 ∧ w ∉ KInf ∧ w ∉ Kdeg2 := fun w hw hw0 ↦ by
    obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.mp (P0_eq_span ▸ hw)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have he := hK1_eq _ h; have hx : x = 0 := by simpa [aVec_apply, bVec_apply] using he.1
      have hy : y = 0 := by simpa [aVec_apply, bVec_apply] using he.2.2.1
      subst hx hy; exact hw0 (by simp)
    · have he := hKInf_eq _ h; have hx : x = 0 := by simpa [aVec_apply, bVec_apply] using he.1
      have hy : y = 0 := by simpa [aVec_apply, bVec_apply] using he.2.2.1
      subst hx hy; exact hw0 (by simp)
    · have he := hKdeg2_eq _ h; have hx : x = 0 := by simpa [aVec_apply, bVec_apply] using he.1
      have hy : y = 0 := by simpa [aVec_apply, bVec_apply] using he.2.2.1
      subst hx hy; exact hw0 (by simp)
  have hPInf_not_in : ∀ w ∈ PInf, w ≠ 0 → w ∉ K0 ∧ w ∉ K1 ∧ w ∉ Kdeg2 := fun w hw hw0 ↦ by
    obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.mp (PInf_eq_span ▸ hw)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have he := hK0_eq _ h; have hx : x = 0 := by simpa [aVec_apply, bVec_apply] using he.2.1
      have hy : y = 0 := by simpa [aVec_apply, bVec_apply] using he.2.2.2
      subst hx hy; exact hw0 (by simp)
    · have he := hK1_eq _ h; have hx : x = 0 := by simpa [aVec_apply, bVec_apply] using he.1
      have hy : y = 0 := by simpa [aVec_apply, bVec_apply] using he.2.2.1
      subst hx hy; exact hw0 (by simp)
    · have he := hKdeg2_eq _ h; have hx : x = 0 := by simpa [aVec_apply, bVec_apply] using he.1
      have hy : y = 0 := by simpa [aVec_apply, bVec_apply] using he.2.2.1
      subst hx hy; exact hw0 (by simp)
  have hP1_not_in : ∀ w ∈ P1, w ≠ 0 → w ∉ K0 ∧ w ∉ KInf ∧ w ∉ Kdeg2 := fun w hw hw0 ↦ by
    obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.mp (P1_eq_span ▸ hw)
    have h3z : ∀ z : ZMod 2, z + z + z = z := by decide
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have he := hK0_eq _ h; have hx : x = 0 := by simpa [A1Vec_apply, B1Vec_apply] using he.1
      have hy : y = 0 := by simpa [A1Vec_apply, B1Vec_apply] using he.2.2.1
      subst hx hy; exact hw0 (by simp)
    · have he := hKInf_eq _ h; have hx : x = 0 := by simpa [A1Vec_apply, B1Vec_apply] using he.1
      have hy : y = 0 := by simpa [A1Vec_apply, B1Vec_apply] using he.2.2.1
      subst hx hy; exact hw0 (by simp)
    · have he := hKdeg2_eq _ h
      have h1 : x = 0 := by simpa [A1Vec_apply, B1Vec_apply, h3z] using he.2.1
      have h2 : y = 0 := by simpa [A1Vec_apply, B1Vec_apply, h3z] using he.2.2.2
      subst h1 h2; exact hw0 (by simp)
  refine ⟨fun u hu hu0 v hv hv0 ↦ no_ranktwo_supp_meets_P0_and_P1 hK hu hu0 hv hv0,
    fun u hu hu0 v hv hv0 ⟨huK, hvK⟩ ↦ ?_, fun u hu hu0 v hv hv0 ⟨huK, hvK⟩ ↦ ?_⟩
  · rcases hK with rfl | rfl | rfl | rfl
    · exact (hPInf_not_in v hv hv0).1 hvK
    · exact (hP0_not_in u hu hu0).1 huK
    · exact (hP0_not_in u hu hu0).2.1 huK
    · exact (hP0_not_in u hu hu0).2.2 huK
  · rcases hK with rfl | rfl | rfl | rfl
    · exact (hPInf_not_in v hv hv0).1 hvK
    · exact (hPInf_not_in v hv hv0).2.1 hvK
    · exact (hP1_not_in u hu hu0).2.1 huK
    · exact (hP1_not_in u hu hu0).2.2 huK

/-- Two distinct nonzero vectors over `ZMod 2` span a 2-dimensional subspace. -/
private theorem finrank_span_pair_of_ne_zmod2 {u v : Fin 8 → ZMod 2}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({u, v} : Set (Fin 8 → ZMod 2))) = 2 := by
  have hli : LinearIndependent (ZMod 2) ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
    · fin_cases i <;> assumption
    · rw [h0, h1, zero_smul, one_smul, zero_add] at hc; exact absurd hc hv
    · rw [h0, h1, one_smul, zero_smul, add_zero] at hc; exact absurd hc hu
    · rw [h0, h1, one_smul, one_smul] at hc
      have heq : u = v := by
        funext k; have hk := congr_fun hc k; simp only [Pi.add_apply, Pi.zero_apply] at hk
        have hz : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
        exact hz _ _ hk
      exact absurd heq huv
  have hrange : Set.range ![u, v] = {u, v} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Proposition `prop:firstjet`** (*first low--low feedback forces the first Hasse jet*):
if `g = u * v` (`u, v ∈ Aff + R4`) has `homogPart 4 g = 0` and `highPart 3 g ≠ 0`, and gate five
`p * q` is useful over `V_4 = (Aff + R4) ⊔ ⟨g⟩`, then after a `PGL₂(𝔽₂)` rational-place symmetry
`φ ∈ {id, swap01Aut, swap0InfAut}`:
1. `φ g` admits an anchored tangent representative `linForm M * (linForm z + r_0) + b`
   (`b ∈ Aff + R4`) with `M ∈ K_0 \ P_0` and `highPart 3 (φ g) = wedge (linForm M) r_0`;
2. the resulting gate-five wire space equals `(Aff + S_4) ⊔ ⟨φ g⟩`. -/
theorem first_low_low_feedback {u v : BoolANF (Fin 8)}
    (hu : u ∈ affSpace (Fin 8) ⊔ R4) (hv : v ∈ affSpace (Fin 8) ⊔ R4)
    (h4 : homogPart 4 (u * v) = 0) (h3 : highPart 3 (u * v) ≠ 0)
    {p q : BoolANF (Fin 8)}
    (hp : p ∈ (affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {u * v})
    (hq : q ∈ (affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {u * v})
    (huse : IsUsefulExt T4 ((affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {u * v}) (p * q)) :
    ∃ φ : BoolANF (Fin 8) ≃ₐ[ZMod 2] BoolANF (Fin 8),
      (φ = AlgEquiv.refl ∨ φ = swap01Aut ∨ φ = swap0InfAut) ∧
      ∃ (M z : Fin 8 → ZMod 2) (b : BoolANF (Fin 8)),
        M ∈ K0 ∧ M ∉ P0 ∧ b ∈ affSpace (Fin 8) ⊔ R4 ∧
        φ (u * v) = linForm M * (linForm z + r0) + b ∧
        highPart 3 (φ (u * v)) = wedge (linForm M) r0 ∧
        ((affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {φ (u * v)}) ⊔
          Submodule.span (ZMod 2) {φ (p * q)} =
        (affSpace (Fin 8) ⊔ S4) ⊔ Submodule.span (ZMod 2) {φ (u * v)} := by
  -- Step 1: by `prop:nogfirst`, `p, q ∈ Aff + R4`.
  obtain ⟨hp_low, hq_low⟩ := no_seed_using_first_feedback hu hv h4 h3 hp hq huse
  -- Helper: given a low-low useful extension already anchored at `r_0`, finish directly.
  have hfinish_r0 : ∀ {u' v' p' q' : BoolANF (Fin 8)}
      (hu' : u' ∈ affSpace (Fin 8) ⊔ R4) (hv' : v' ∈ affSpace (Fin 8) ⊔ R4)
      (hp' : p' ∈ affSpace (Fin 8) ⊔ R4) (hq' : q' ∈ affSpace (Fin 8) ⊔ R4)
      (h4' : homogPart 4 (u' * v') = 0) (h3' : highPart 3 (u' * v') ≠ 0)
      (huse' : IsUsefulExt T4 ((affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {u' * v'})
        (p' * q')),
      (∃ N0 : Fin 8 → ZMod 2, highPart 3 (u' * v') = wedge (linForm N0) r0) →
      ∃ (M z : Fin 8 → ZMod 2) (b : BoolANF (Fin 8)),
        M ∈ K0 ∧ M ∉ P0 ∧ b ∈ affSpace (Fin 8) ⊔ R4 ∧
        u' * v' = linForm M * (linForm z + r0) + b ∧
        highPart 3 (u' * v') = wedge (linForm M) r0 ∧
        ((affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {u' * v'}) ⊔
          Submodule.span (ZMod 2) {p' * q'} =
        (affSpace (Fin 8) ⊔ S4) ⊔ Submodule.span (ZMod 2) {u' * v'} := by
    intro u' v' p' q' hu' hv' hp' hq' h4' h3' huse' ⟨N0, hN0⟩
    set g' := u' * v'
    set V4' := (affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {g'}
    have hAffV4' : affSpace (Fin 8) ≤ V4' := le_sup_left.trans le_sup_left
    rcases (isUsefulExt_iff_exists_target hAffV4' (p' * q')).mp huse' with
      ⟨t, htT, htnot, w, hwV, hEq⟩
    rcases Submodule.mem_sup.mp hwV with ⟨d, hd, wg, hwg, rfl⟩
    rw [Submodule.mem_span_singleton] at hwg
    obtain ⟨γ, rfl⟩ := hwg
    have hγ : γ = 1 := by
      rcases zmod2_eq_zero_or_one γ with rfl | rfl
      · exfalso
        simp only [zero_smul, add_zero] at hEq
        apply no_useful_ext_from_R4 hp' hq'
        rw [isUsefulExt_iff_exists_target le_sup_left]
        refine ⟨t, htT, fun htR ↦ htnot (Submodule.mem_sup_left htR), d, hd, hEq⟩
      · rfl
    subst hγ; rw [one_smul] at hEq
    -- So `p' * q' + g' + d = t ∈ T4 \ R4`.
    have htnotR : t ∉ R4 := fun h ↦ htnot (Submodule.mem_sup_left (Submodule.mem_sup_right h))
    have hg'_deg3 : g' ∈ degLe (Fin 8) 3 := by
      have hdeg4 := mul_mem_degLe
        (mem_degLe_two_of_mem_aff_R4 hu') (mem_degLe_two_of_mem_aff_R4 hv')
      rw [mem_degLe_iff]; intro S hS
      by_cases h4s : S.card = 4
      · have := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff S) h4'
        simpa [homogPart_coeff, h4s] using this
      · exact (mem_degLe_iff.mp hdeg4) S (by omega)
    have hpq_eq : p' * q' = g' + d + t := by
      calc p' * q' = (p' * q' + (d + g')) + (d + g') := by rw [add_assoc, add_self, add_zero]
        _ = g' + d + t := by rw [hEq]; abel
    have hpq_deg3 : p' * q' ∈ degLe (Fin 8) 3 := by
      rw [hpq_eq]
      exact Submodule.add_mem _ (Submodule.add_mem _ hg'_deg3
        (degLe_mono (by omega) (mem_degLe_two_of_mem_aff_R4 hd)))
        (degLe_mono (by omega) (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 htT)))
    have h4pq : homogPart 4 (p' * q') = 0 := by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h4s; exact (mem_degLe_iff.mp hpq_deg3) S (by omega)
    have hhigh_pq : highPart 3 (p' * q') = highPart 3 g' := by
      rw [highPart_three_eq_homogPart_three hpq_deg3, highPart_three_eq_homogPart_three hg'_deg3,
        hpq_eq, map_add, map_add]
      have hd3 : homogPart 3 d = 0 := by
        ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
        intro h3s; exact (mem_degLe_iff.mp (mem_degLe_two_of_mem_aff_R4 hd)) S (by omega)
      have ht3 : homogPart 3 t = 0 := by
        ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
        intro h3s; exact (mem_degLe_iff.mp (homogSpace_le_degLe 2
          (mulTargetSpace_le_homogSpace 4 htT))) S (by omega)
      rw [hd3, ht3, add_zero, add_zero]
    have h3pq_ne : homogPart 3 (p' * q') ≠ 0 := by
      rw [← highPart_three_eq_homogPart_three hpq_deg3, hhigh_pq]; exact h3'
    obtain ⟨M, z, b, hb, hMN0, hg'_rep⟩ :=
      exists_anchored_seed_rep hu' hv' h4' hN0 (hN0 ▸ h3')
    have hhigh_M : highPart 3 g' = wedge (linForm M) r0 := by
      rw [hN0]
      have h0 := linForm_wedge_r0_eq_zero_of_mem_P0 hMN0
      rw [linForm_add, map_add, LinearMap.add_apply] at h0
      exact (zmod2_eq_of_add_eq_zero_anf h0).symm
    have hMP0 : M ∉ P0 := fun h ↦ h3' (hhigh_M.trans (linForm_wedge_r0_eq_zero_of_mem_P0 h))
    -- Anchor `p' * q'` as well!
    obtain ⟨M', z', b', hb', hM'M, hpq_rep⟩ :=
      exists_anchored_seed_rep hp' hq' h4pq (hhigh_pq.trans hhigh_M) (hhigh_M ▸ h3')
    -- Compare quadratic parts: `t' := z ∧ M + z' ∧ M'` equals `t` mod `R4`!
    let t' : BoolANF (Fin 8) := wedge (linForm z) (linForm M) + wedge (linForm z') (linForm M')
    have hquad_r0 : ∀ (w : Fin 8 → ZMod 2), quadPart (linForm w * r0) ∈ R4 := fun w ↦ by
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
          have := linForm_mul_r0_of_mem_P0 (v := w 0 • aVec 0 + w 4 • bVec 0)
            (P0_eq_span ▸ Submodule.mem_span_pair.mpr ⟨w 0, w 4, rfl⟩)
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
            suffices hq0 : quadPart (monomial ({k, 0, 4} : Finset (Fin 8))) = 0 by
              rw [hq0, smul_zero]
            ext S; simp only [homogPart_coeff, zero_coeff, monomial_coeff, ite_eq_right_iff]
            intro h2s
            have hne : S ≠ {k, 0, 4} := fun h ↦ by rw [h, hcard3] at h2s; omega
            simp [hne]
        rw [hp0, hrest, add_zero,
          homogPart_eq_self_of_mem (Submodule.smul_mem _ _
            (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r0_mem_R4)))]
      rw [heq]; exact Submodule.smul_mem _ _ r0_mem_R4
    have ht'_sub_R4 : t' + t ∈ R4 := by
      have hq1 : quadPart g' = wedge (linForm z) (linForm M) + quadPart (linForm M * r0) +
          quadPart b := by
        rw [show g' = u' * v' from rfl, hg'_rep, mul_add, map_add, map_add,
          quadPart_mul_lin (linForm_mem_linSpace M) (linForm_mem_linSpace z),
          wedge_comm (linForm M) (linForm z)]
      have hq2 : quadPart (p' * q') = wedge (linForm z') (linForm M') +
          quadPart (linForm M' * r0) + quadPart b' := by
        rw [hpq_rep, mul_add, map_add, map_add,
          quadPart_mul_lin (linForm_mem_linSpace M') (linForm_mem_linSpace z'),
          wedge_comm (linForm M') (linForm z')]
      have hq3 : quadPart (p' * q') + quadPart g' + quadPart d = t := by
        rw [hpq_eq, map_add, map_add,
          homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htT)]
        calc (quadPart g' + quadPart d + t) + quadPart g' + quadPart d
            = (quadPart g' + quadPart g') + (quadPart d + quadPart d) + t := by abel
          _ = t := by rw [add_self, add_self, zero_add, zero_add]
      have heq : t' + t =
          (quadPart (linForm M * r0) + quadPart (linForm M' * r0)) +
          (quadPart b + quadPart b' + quadPart d) := by
        rw [← hq3, hq1, hq2]; dsimp only [t']
        have hchar : (2 : BoolANF (Fin 8)) = 0 := by rw [← one_add_one_eq_two]; exact add_self 1
        ring_nf; simp [hchar]
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (hquad_r0 M) (hquad_r0 M'))
        (Submodule.add_mem _ (Submodule.add_mem _ (quadPart_mem_R4_of_mem_aff_R4 hb)
          (quadPart_mem_R4_of_mem_aff_R4 hb')) (quadPart_mem_R4_of_mem_aff_R4 hd))
    have ht'_T4 : t' ∈ T4 := by
      have hsum := Submodule.add_mem _ (R4_le_T4 ht'_sub_R4) htT
      have : (t' + t) + t = t' := by rw [add_assoc, add_self, add_zero]
      rwa [this] at hsum
    have ht'_notR4 : t' ∉ R4 := fun h ↦ htnotR (by
      have hsum := Submodule.add_mem _ ht'_sub_R4 h
      have : (t' + t) + t' = t := by
        calc (t' + t) + t' = (t' + t') + t := by abel
          _ = t := by rw [add_self, zero_add]
      rwa [this] at hsum)
    have hMM'_ne : M ≠ M' := by
      intro hEqM; subst hEqM
      have hdec : IsDecomposable t' := by
        have : t' = wedge (linForm (z + z')) (linForm M) := by
          dsimp only [t']; rw [linForm_add, map_add, LinearMap.add_apply]
        exact isDecomposable_iff.mpr ⟨z + z', M, this⟩
      rcases mem_T4_iff.mp ht'_T4 with ⟨ct, hct⟩
      rw [hct] at hdec ht'_notR4
      rcases rankOne_target_iff.mp hdec with rfl | rfl | rfl | rfl
      · exact ht'_notR4 (by rw [targetForm_zero]; exact Submodule.zero_mem R4)
      · exact ht'_notR4 (by rw [← r0_eq_targetForm]; exact r0_mem_R4)
      · exact ht'_notR4 (by rw [← rInf_eq_targetForm]; exact rInf_mem_R4)
      · exact ht'_notR4 (by rw [← r1_eq_targetForm]; exact r1_mem_R4)
    have hM0 : M ≠ 0 := fun h ↦ hMP0 (h ▸ Submodule.zero_mem P0)
    have hM'0 : M' ≠ 0 := fun h ↦ hMP0 (by rw [h, zero_add] at hM'M; exact hM'M)
    rcases mem_T4_iff.mp ht'_T4 with ⟨ct, hct⟩
    have halt4 : altRank t' = 4 := by
      have hle4 : altRank t' ≤ 4 :=
        (altRank_add_le _ _).trans (Nat.add_le_add (altRank_wedge_linForm_le_two z M)
          (altRank_wedge_linForm_le_two z' M'))
      have hge4 : 4 ≤ altRank t' := by
        by_contra hlt
        have hrk1 : (hankelMatrix ct).rank ≤ 1 := by
          have := altRank_targetForm ct; rw [← hct] at this; omega
        rcases hankel_rank_le_one_of_rank hrk1 with rfl | rfl | rfl | rfl
        · exact ht'_notR4 (by rw [hct, targetForm_zero]; exact Submodule.zero_mem R4)
        · exact ht'_notR4 (by rw [hct, ← r0_eq_targetForm]; exact r0_mem_R4)
        · exact ht'_notR4 (by rw [hct, ← rInf_eq_targetForm]; exact rInf_mem_R4)
        · exact ht'_notR4 (by rw [hct, ← r1_eq_targetForm]; exact r1_mem_R4)
      omega
    have hrk2 : (hankelMatrix ct).rank ≤ 2 := by
      have := altRank_targetForm ct; rw [← hct, halt4] at this; omega
    let U : Submodule (ZMod 2) (Fin 8 → ZMod 2) := Submodule.span (ZMod 2) {M, M'}
    have hU2 : Module.finrank (ZMod 2) U = 2 := finrank_span_pair_of_ne_zmod2 hM0 hM'0 hMM'_ne
    have ht'_in_UL : t' ∈ wedgeWithSubspace U := by
      dsimp only [t']
      rw [wedge_comm (linForm z) (linForm M), wedge_comm (linForm z') (linForm M')]
      exact Submodule.add_mem _
        (wedge_mem_wedgeWithSubspace (Submodule.subset_span (Set.mem_insert _ _)) z)
        (wedge_mem_wedgeWithSubspace (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) z')
    have hU_le_supp : U ≤ altSupp t' := rank_four_support halt4 hU2 ht'_in_UL
    have hp0_ne : M' + M ≠ 0 := by
      intro h0; apply hMM'_ne
      funext k; have hk := congr_fun h0 k; simp only [Pi.add_apply, Pi.zero_apply] at hk
      have hz : ∀ x y : ZMod 2, y + x = 0 → x = y := by decide
      exact hz _ _ hk
    have hp0_supp : M' + M ∈ altSupp (targetForm ct) := by
      rw [← hct]
      exact hU_le_supp (Submodule.add_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
        (Submodule.subset_span (Set.mem_insert _ _)))
    obtain ⟨ht'_E1, hsupp_K0⟩ :=
      rankTwo_outside_R4_meets_P0 hrk2 (by rwa [← hct]) hM'M hp0_ne hp0_supp
    have hM_K0 : M ∈ K0 := by
      rw [← hsupp_K0, ← hct]; exact hU_le_supp (Submodule.subset_span (Set.mem_insert _ _))
    have ht_E1_R4 : t + E4 1 ∈ R4 := by
      rcases ht'_E1 with hE1 | hE01
      · rw [← hE1, ← hct]; simpa [add_comm] using ht'_sub_R4
      · have hE0_R4 : E4 0 ∈ R4 := r0_eq_E4_zero ▸ r0_mem_R4
        have hsum := Submodule.add_mem _ ht'_sub_R4 hE0_R4
        rw [hct, hE01] at hsum
        have : (E4 0 + E4 1 + t) + E4 0 = t + E4 1 := by
          calc (E4 0 + E4 1 + t) + E4 0 = (E4 0 + E4 0) + (t + E4 1) := by abel
            _ = t + E4 1 := by rw [add_self, zero_add]
        rwa [this] at hsum
    refine ⟨M, z, b, hM_K0, hMP0, hb, hg'_rep, hhigh_M, ?_⟩
    -- Prove `V4' ⊔ span {p' * q'} = (Aff + S4) ⊔ span {g'}`.
    have hE1_in : E4 1 ∈ V4' ⊔ Submodule.span (ZMod 2) {p' * q'} := by
      have heqE1 : E4 1 = p' * q' + (g' + (d + (t + E4 1))) := by
        rw [hpq_eq]
        have hchar : (2 : BoolANF (Fin 8)) = 0 := by rw [← one_add_one_eq_two]; exact add_self 1
        ring_nf; simp [hchar]
      rw [heqE1]
      exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
        (Submodule.mem_sup_left (Submodule.add_mem _
          (Submodule.mem_sup_right (Submodule.subset_span rfl))
          (Submodule.mem_sup_left (Submodule.add_mem _ hd (Submodule.mem_sup_right ht_E1_R4)))))
    have hpq_in : p' * q' ∈ (affSpace (Fin 8) ⊔ S4) ⊔ Submodule.span (ZMod 2) {g'} := by
      have heqpq : p' * q' = g' + (d + (t + E4 1) + E4 1) := by
        rw [hpq_eq]
        have hchar : (2 : BoolANF (Fin 8)) = 0 := by rw [← one_add_one_eq_two]; exact add_self 1
        ring_nf; simp [hchar]
      rw [heqpq]
      exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
        (Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.add_mem _
          ((sup_le_sup_left R4_le_S4 _) hd)
          (Submodule.mem_sup_right (R4_le_S4 ht_E1_R4)))
          (Submodule.mem_sup_right E4_1_mem_S4)))
    apply le_antisymm
    · refine sup_le (sup_le (sup_le_sup_left R4_le_S4 _ |>.trans le_sup_left) le_sup_right)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hpq_in))
    · rw [S4_eq_R4_sup_E4_1, ← sup_assoc]
      refine sup_le (sup_le (le_sup_left.trans le_sup_left)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hE1_in)))
        (le_sup_right.trans le_sup_left)
  -- Step 2: show `highPart 3 (u * v)` is anchored at a single rational place `r_θ` (`θ ∈ {0,1,∞}`)
  -- by comparing `low_product_normal_form` for `u * v` and `p * q`!
  set g := u * v
  set V4 := (affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {g}
  have hAffV4 : affSpace (Fin 8) ≤ V4 := le_sup_left.trans le_sup_left
  rcases (isUsefulExt_iff_exists_target hAffV4 (p * q)).mp huse with
    ⟨t, htT, htnot, w, hwV, hEq⟩
  rcases Submodule.mem_sup.mp hwV with ⟨d, hd, wg, hwg, rfl⟩
  rw [Submodule.mem_span_singleton] at hwg
  obtain ⟨γ, rfl⟩ := hwg
  have hγ : γ = 1 := by
    rcases zmod2_eq_zero_or_one γ with rfl | rfl
    · exfalso; simp only [zero_smul, add_zero] at hEq
      apply no_useful_ext_from_R4 hp_low hq_low
      rw [isUsefulExt_iff_exists_target le_sup_left]
      exact ⟨t, htT, fun h ↦ htnot (Submodule.mem_sup_left h), d, hd, hEq⟩
    · rfl
  subst hγ; rw [one_smul] at hEq
  have htnotR : t ∉ R4 := fun h ↦ htnot (Submodule.mem_sup_left (Submodule.mem_sup_right h))
  have hg_deg3 : g ∈ degLe (Fin 8) 3 := by
    have hdeg4 := mul_mem_degLe (mem_degLe_two_of_mem_aff_R4 hu) (mem_degLe_two_of_mem_aff_R4 hv)
    rw [mem_degLe_iff]; intro S hS
    by_cases h4s : S.card = 4
    · have := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff S) h4
      simpa [homogPart_coeff, h4s] using this
    · exact (mem_degLe_iff.mp hdeg4) S (by omega)
  have hpq_eq : p * q = g + d + t := by
    calc p * q = (p * q + (d + g)) + (d + g) := by rw [add_assoc, add_self, add_zero]
      _ = g + d + t := by rw [hEq]; abel
  have hpq_deg3 : p * q ∈ degLe (Fin 8) 3 := by
    rw [hpq_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ hg_deg3
      (degLe_mono (by omega) (mem_degLe_two_of_mem_aff_R4 hd)))
      (degLe_mono (by omega) (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 htT)))
  have h4pq : homogPart 4 (p * q) = 0 := by
    ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
    intro h4s; exact (mem_degLe_iff.mp hpq_deg3) S (by omega)
  have hhigh_pq : highPart 3 (p * q) = highPart 3 g := by
    rw [highPart_three_eq_homogPart_three hpq_deg3, highPart_three_eq_homogPart_three hg_deg3,
      hpq_eq, map_add, map_add]
    have hd3 : homogPart 3 d = 0 := by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h3s; exact (mem_degLe_iff.mp (mem_degLe_two_of_mem_aff_R4 hd)) S (by omega)
    have ht3 : homogPart 3 t = 0 := by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h3s; exact (mem_degLe_iff.mp (homogSpace_le_degLe 2
        (mulTargetSpace_le_homogSpace 4 htT))) S (by omega)
    rw [hd3, ht3, add_zero, add_zero]
  have h3g_ne : homogPart 3 g ≠ 0 := by rw [← highPart_three_eq_homogPart_three hg_deg3]; exact h3
  have h3pq_ne : homogPart 3 (p * q) ≠ 0 := by
    rw [← highPart_three_eq_homogPart_three hpq_deg3, hhigh_pq]; exact h3
  obtain ⟨G, hG, hG0, N, z, _, hhighG, hqG⟩ := low_product_normal_form hu hv h4 h3g_ne
  obtain ⟨G', hG', hG'0, N', z', _, hhighG', hqG'⟩ :=
    low_product_normal_form hp_low hq_low h4pq h3pq_ne
  rcases mem_R4_iff.mp hG with ⟨a0, a1, ai, rfl⟩
  rcases mem_R4_iff.mp hG' with ⟨b0, b1, bi, rfl⟩
  have hsum0 : wedge (linForm (a0 • N + b0 • N')) r0 + wedge (linForm (a1 • N + b1 • N')) r1 +
      wedge (linForm (ai • N + bi • N')) rInf = 0 := by
    have hEqW : wedge (linForm N) (a0 • r0 + a1 • r1 + ai • rInf) =
        wedge (linForm N') (b0 • r0 + b1 • r1 + bi • rInf) :=
      hhighG.symm.trans (hhigh_pq.symm.trans hhighG')
    have h1 : wedge (linForm N) (a0 • r0 + a1 • r1 + ai • rInf) +
        wedge (linForm N') (b0 • r0 + b1 • r1 + bi • rInf) = 0 := by rw [hEqW, add_self]
    simp only [map_add, map_smul, linForm_add, linForm_smul, LinearMap.add_apply,
      LinearMap.smul_apply] at h1 ⊢
    rw [← h1]; abel
  obtain ⟨hP0, hP1, hPInf⟩ := cubic_rationalPlace_direct_sum hsum0
  -- Contraction difference lies in `R4`!
  have hcontr_R4 : quadPart (linForm N * (a0 • r0 + a1 • r1 + ai • rInf)) +
      quadPart (linForm N' * (b0 • r0 + b1 • r1 + bi • rInf)) ∈ R4 := by
    rw [← map_add]
    have hsum_R4 : linForm N * (a0 • r0 + a1 • r1 + ai • rInf) +
        linForm N' * (b0 • r0 + b1 • r1 + bi • rInf) ∈ R4 := by
      have heq : linForm N * (a0 • r0 + a1 • r1 + ai • rInf) +
          linForm N' * (b0 • r0 + b1 • r1 + bi • rInf) =
          linForm (a0 • N + b0 • N') * r0 + linForm (a1 • N + b1 • N') * r1 +
            linForm (ai • N + bi • N') * rInf := by
        simp only [linForm_add, linForm_smul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
        abel
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (linForm_mul_r0_of_mem_P0 hP0)
        (linForm_mul_r1_of_mem_P1 hP1)) (linForm_mul_rInf_of_mem_PInf hPInf)
    rw [homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hsum_R4))]
    exact hsum_R4
  let t' : BoolANF (Fin 8) := wedge (linForm z) (linForm N) + wedge (linForm z') (linForm N')
  have ht'_sub_R4 : t' + t ∈ R4 := by
    have hq3 : quadPart (p * q) + quadPart g + quadPart d = t := by
      rw [hpq_eq, map_add, map_add, homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htT)]
      calc (quadPart g + quadPart d + t) + quadPart g + quadPart d
          = (quadPart g + quadPart g) + (quadPart d + quadPart d) + t := by abel
        _ = t := by rw [add_self, add_self, zero_add, zero_add]
    have hsum := Submodule.add_mem _ (Submodule.add_mem _ hqG hqG')
      (Submodule.add_mem _ hcontr_R4 (quadPart_mem_R4_of_mem_aff_R4 hd))
    have heq : (quadPart g + wedge (linForm z) (linForm N) +
          quadPart (linForm N * (a0 • r0 + a1 • r1 + ai • rInf))) +
        (quadPart (p * q) + wedge (linForm z') (linForm N') +
          quadPart (linForm N' * (b0 • r0 + b1 • r1 + bi • rInf))) +
        ((quadPart (linForm N * (a0 • r0 + a1 • r1 + ai • rInf)) +
          quadPart (linForm N' * (b0 • r0 + b1 • r1 + bi • rInf))) + quadPart d) = t' + t := by
      rw [← hq3]; dsimp only [t']
      have hchar : (2 : BoolANF (Fin 8)) = 0 := by rw [← one_add_one_eq_two]; exact add_self 1
      ring_nf; simp [hchar]
    rwa [heq] at hsum
  have ht'_T4 : t' ∈ T4 := by
    have hsum := Submodule.add_mem _ (R4_le_T4 ht'_sub_R4) htT
    have : (t' + t) + t = t' := by rw [add_assoc, add_self, add_zero]
    rwa [this] at hsum
  have ht'_notR4 : t' ∉ R4 := fun h ↦ htnotR (by
    have hsum := Submodule.add_mem _ ht'_sub_R4 h
    have : (t' + t) + t' = t := by
      calc (t' + t) + t' = (t' + t') + t := by abel
        _ = t := by rw [add_self, zero_add]
    rwa [this] at hsum)
  have hNN'_ne : N ≠ N' := by
    intro hEqN; subst hEqN
    have hdec : IsDecomposable t' := by
      have : t' = wedge (linForm (z + z')) (linForm N) := by
        dsimp only [t']; rw [linForm_add, map_add, LinearMap.add_apply]
      exact isDecomposable_iff.mpr ⟨z + z', N, this⟩
    rcases mem_T4_iff.mp ht'_T4 with ⟨ct, hct⟩
    rw [hct] at hdec ht'_notR4
    rcases rankOne_target_iff.mp hdec with rfl | rfl | rfl | rfl
    · exact ht'_notR4 (by rw [targetForm_zero]; exact Submodule.zero_mem R4)
    · exact ht'_notR4 (by rw [← r0_eq_targetForm]; exact r0_mem_R4)
    · exact ht'_notR4 (by rw [← rInf_eq_targetForm]; exact rInf_mem_R4)
    · exact ht'_notR4 (by rw [← r1_eq_targetForm]; exact r1_mem_R4)
  have hN0 : N ≠ 0 := fun h ↦
    h3 (hhighG.trans (by rw [h, linForm_zero, map_zero, LinearMap.zero_apply]))
  have hN'0 : N' ≠ 0 := fun h ↦ h3 (hhigh_pq.symm.trans
    (hhighG'.trans (by rw [h, linForm_zero, map_zero, LinearMap.zero_apply])))
  have hNN'_add0 : N + N' ≠ 0 := by
    intro h0; apply hNN'_ne
    funext k; have hk := congr_fun h0 k; simp only [Pi.add_apply, Pi.zero_apply] at hk
    have hz : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    exact hz _ _ hk
  rcases mem_T4_iff.mp ht'_T4 with ⟨ct, hct⟩
  have halt4 : altRank t' = 4 := by
    have hle4 : altRank t' ≤ 4 :=
      (altRank_add_le _ _).trans (Nat.add_le_add (altRank_wedge_linForm_le_two z N)
        (altRank_wedge_linForm_le_two z' N'))
    have hge4 : 4 ≤ altRank t' := by
      by_contra hlt
      have hrk1 : (hankelMatrix ct).rank ≤ 1 := by
        have := altRank_targetForm ct; rw [← hct] at this; omega
      rcases hankel_rank_le_one_of_rank hrk1 with rfl | rfl | rfl | rfl
      · exact ht'_notR4 (by rw [hct, targetForm_zero]; exact Submodule.zero_mem R4)
      · exact ht'_notR4 (by rw [hct, ← r0_eq_targetForm]; exact r0_mem_R4)
      · exact ht'_notR4 (by rw [hct, ← rInf_eq_targetForm]; exact rInf_mem_R4)
      · exact ht'_notR4 (by rw [hct, ← r1_eq_targetForm]; exact r1_mem_R4)
    omega
  have hrk2 : (hankelMatrix ct).rank ≤ 2 := by
    have := altRank_targetForm ct; rw [← hct, halt4] at this; omega
  have hsupp_cases := (rankTwo_outside_R4_support hrk2 (by rwa [← hct])).2
  rw [← hct] at hsupp_cases
  have hno2 := no_ranktwo_supp_meets_two_places hsupp_cases
  have hU_le_supp : Submodule.span (ZMod 2) {N, N'} ≤ altSupp t' := by
    refine rank_four_support halt4 (finrank_span_pair_of_ne_zmod2 hN0 hN'0 hNN'_ne) ?_
    dsimp only [t']
    rw [wedge_comm (linForm z) (linForm N), wedge_comm (linForm z') (linForm N')]
    exact Submodule.add_mem _
      (wedge_mem_wedgeWithSubspace (Submodule.subset_span (Set.mem_insert _ _)) z)
      (wedge_mem_wedgeWithSubspace (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) z')
  have hN_supp : N ∈ altSupp t' := hU_le_supp (Submodule.subset_span (Set.mem_insert _ _))
  have hN'_supp : N' ∈ altSupp t' :=
    hU_le_supp (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  -- Force `highPart 3 g` onto a single rational place `r0`, `r1`, or `rInf`!
  have hsingle : (∃ M0, highPart 3 g = wedge (linForm M0) r0) ∨
      (∃ M0, highPart 3 g = wedge (linForm M0) r1) ∨
      (∃ M0, highPart 3 g = wedge (linForm M0) rInf) := by
    have hdisj01 : ∀ x, x ∈ P0 → x ∈ P1 → x = 0 := fun x h0 h1 ↦
      (P0_P1_PInf_disjoint (Submodule.zero_mem PInf) h1 (by simpa using h0)).2
    have hdisj0I : ∀ x, x ∈ P0 → x ∈ PInf → x = 0 := fun x h0 hI ↦
      (P0_P1_PInf_disjoint hI (Submodule.zero_mem P1) (by simpa using h0)).1
    have hdisj1I : ∀ x, x ∈ P1 → x ∈ PInf → x = 0 := fun x h1 hI ↦
      (P0_P1_PInf_disjoint hI h1 (by
        have hxx : x + x = 0 := funext fun k ↦ CharTwo.add_self_eq_zero (x k)
        rw [hxx]; exact Submodule.zero_mem P0)).1
    -- Eliminate all combinations of `(a0, a1, ai)` and `(b0, b1, bi)` except singletons!
    rcases zmod2_eq_zero_or_one a0 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a1 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one ai with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b0 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one bi with rfl | rfl
    all_goals simp only [zero_smul, one_smul, zero_add, add_zero] at hG0 hG'0 hP0 hP1 hPInf
    all_goals simp only [zero_smul, one_smul, zero_add, add_zero] at hhighG hhighG'
    all_goals try exact absurd rfl hG0
    all_goals try exact absurd rfl hG'0
    -- Singletons `(G = r0)`, `(G = r1)`, `(G = rInf)`, or `(G' = r0/r1/rInf)`:
    all_goals try exact Or.inl ⟨N, hhighG⟩
    all_goals try exact Or.inr (Or.inl ⟨N, hhighG⟩)
    all_goals try exact Or.inr (Or.inr ⟨N, hhighG⟩)
    all_goals try exact Or.inl ⟨N', hhigh_pq.symm.trans hhighG'⟩
    all_goals try exact Or.inr (Or.inl ⟨N', hhigh_pq.symm.trans hhighG'⟩)
    all_goals try exact Or.inr (Or.inr ⟨N', hhigh_pq.symm.trans hhighG'⟩)
    -- Remaining cases all have weight ≥ 2 for BOTH `G` and `G'`:
    all_goals try exact absurd (hdisj01 _ hP0 hP1) hNN'_add0
    all_goals try exact absurd (hdisj0I _ hP0 hPInf) hNN'_add0
    all_goals try exact absurd (hdisj1I _ hP1 hPInf) hNN'_add0
    all_goals try exact absurd ⟨hN_supp, hN'_supp⟩ (hno2.1 N hP0 hN0 N' hP1 hN'0)
    all_goals try exact absurd ⟨hN'_supp, hN_supp⟩ (hno2.1 N' hP0 hN'0 N hP1 hN0)
    all_goals try exact absurd ⟨hN_supp, hN'_supp⟩ (hno2.2.1 N hP0 hN0 N' hPInf hN'0)
    all_goals try exact absurd ⟨hN'_supp, hN_supp⟩ (hno2.2.1 N' hP0 hN'0 N hPInf hN0)
    all_goals try exact absurd ⟨hN_supp, hN'_supp⟩ (hno2.2.2 N hP1 hN0 N' hPInf hN'0)
    exact absurd ⟨hN'_supp, hN_supp⟩ (hno2.2.2 N' hP1 hN'0 N hPInf hN0)
  -- Step 3: apply `φ ∈ {refl, swap01Aut, swap0InfAut}` and invoke `hfinish_r0`.
  have htransport_use : ∀ (e : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2))
      (he_inv : ∀ f, linAut e (linAut e f) = f)
      (heAff : ∀ f ∈ affSpace (Fin 8), linAut e f ∈ affSpace (Fin 8))
      (heR4 : ∀ f ∈ R4, linAut e f ∈ R4)
      (heT4 : ∀ f ∈ T4, linAut e f ∈ T4)
      (q0 : BoolANF (Fin 8)) (hq0 : q0 ∈ R4) (heq0 : linAut e q0 = r0)
      (M0 : Fin 8 → ZMod 2), highPart 3 g = wedge (linForm M0) q0 →
      ∃ (M z : Fin 8 → ZMod 2) (b : BoolANF (Fin 8)),
        M ∈ K0 ∧ M ∉ P0 ∧ b ∈ affSpace (Fin 8) ⊔ R4 ∧
        linAut e (u * v) = linForm M * (linForm z + r0) + b ∧
        highPart 3 (linAut e (u * v)) = wedge (linForm M) r0 ∧
        ((affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {linAut e (u * v)}) ⊔
          Submodule.span (ZMod 2) {linAut e (p * q)} =
        (affSpace (Fin 8) ⊔ S4) ⊔ Submodule.span (ZMod 2) {linAut e (u * v)} := by
    intro e he_inv heAff heR4 heT4 q0 hq0 heq0 M0 hhigh_q0
    have heAffR : ∀ f ∈ affSpace (Fin 8) ⊔ R4, linAut e f ∈ affSpace (Fin 8) ⊔ R4 := fun f hf ↦ by
      rcases Submodule.mem_sup.mp hf with ⟨x, hx, y, hy, rfl⟩
      rw [map_add]; exact Submodule.add_mem_sup (heAff x hx) (heR4 y hy)
    have himg_deg3 : linAut e u * linAut e v ∈ degLe (Fin 8) 3 := by
      rw [← map_mul]; exact linAut_mem_degLe e hg_deg3
    have h4' : homogPart 4 (linAut e u * linAut e v) = 0 := by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h4s; exact (mem_degLe_iff.mp himg_deg3) S (by omega)
    obtain ⟨M1, hM1, hwedge_diff⟩ :=
      linAut_wedge_linForm_T4 e M0 (R4_le_T4 hq0) (heq0 ▸ R4_le_T4 r0_mem_R4)
    rw [heq0] at hwedge_diff
    have hdeg2_diff : g + wedge (linForm M0) q0 ∈ degLe (Fin 8) 2 := by
      rw [mem_degLe_iff]; intro S hS
      by_cases h3s : S.card = 3
      · have h1 := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff S)
          ((highPart_three_eq_homogPart_three hg_deg3).symm.trans hhigh_q0)
        rw [homogPart_coeff, ite_eq_left h3s] at h1
        rw [add_coeff, h1, CharTwo.add_self_eq_zero]
      · rw [add_coeff, (mem_degLe_iff.mp hg_deg3) S (by omega),
          (mem_homogSpace_iff.mp (wedge_mem_homogSpace (linForm_mem_linSpace M0)
            (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hq0)))) S h3s, add_zero]
    have hdeg2_img : linAut e u * linAut e v + wedge (linForm M1) r0 ∈ degLe (Fin 8) 2 := by
      have h1 := linAut_mem_degLe e hdeg2_diff
      rw [map_add, map_mul] at h1
      have hsum := Submodule.add_mem _ h1 hwedge_diff
      have hcancel : (linAut e u * linAut e v + linAut e (wedge (linForm M0) q0)) +
          (linAut e (wedge (linForm M0) q0) + wedge (linForm M1) r0) =
          linAut e u * linAut e v + wedge (linForm M1) r0 := by
        calc _ = linAut e u * linAut e v +
              (linAut e (wedge (linForm M0) q0) + linAut e (wedge (linForm M0) q0)) +
              wedge (linForm M1) r0 := by abel
          _ = _ := by rw [add_self, add_zero]
      rwa [hcancel] at hsum
    have h3_img : highPart 3 (linAut e u * linAut e v) = wedge (linForm M1) r0 := by
      rw [highPart_three_eq_homogPart_three himg_deg3]
      have h0 : homogPart 3 (linAut e u * linAut e v + wedge (linForm M1) r0) = 0 := by
        ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
        intro h3s; exact (mem_degLe_iff.mp hdeg2_img) S (by omega)
      rw [map_add, homogPart_eq_self_of_mem (wedge_mem_homogSpace (linForm_mem_linSpace M1)
        (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r0_mem_R4)))] at h0
      exact zmod2_eq_of_add_eq_zero_anf h0
    have h3'_ne : highPart 3 (linAut e u * linAut e v) ≠ 0 := by
      rw [h3_img]
      exact fun h0 ↦ (hhigh_q0 ▸ h3) ((linAut_wedge_eq_zero_iff e he_inv (R4_le_T4 hq0)
        (heq0 ▸ R4_le_T4 r0_mem_R4) hM1).mp (heq0.symm ▸ h0))
    have huse' : IsUsefulExt T4
        ((affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {linAut e u * linAut e v})
        (linAut e p * linAut e q) := by
      rw [isUsefulExt_iff_exists_target (le_sup_left.trans le_sup_left)]
      refine ⟨linAut e t, heT4 t htT, ?_, linAut e d + linAut e g, ?_, ?_⟩
      · intro hmem
        apply htnot
        rcases Submodule.mem_sup.mp hmem with ⟨x, hx, y, hy, hxy⟩
        rw [Submodule.mem_span_singleton] at hy
        obtain ⟨c, rfl⟩ := hy
        have hback := congr_arg (linAut e) hxy
        rw [map_add, map_smul, ← map_mul, he_inv, he_inv] at hback
        rw [← hback]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (heAffR x hx))
          (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl)))
      · exact Submodule.add_mem _ (Submodule.mem_sup_left (heAffR d hd))
          (Submodule.mem_sup_right (by rw [map_mul]; exact Submodule.subset_span rfl))
      · rw [← map_mul, ← map_add, ← map_add, hEq]
    simpa only [map_mul] using hfinish_r0 (heAffR u hu) (heAffR v hv) (heAffR p hp_low)
      (heAffR q hq_low) h4' h3'_ne huse' ⟨M1, h3_img⟩
  rcases hsingle with ⟨M0, hM0⟩ | ⟨M0, hM0⟩ | ⟨M0, hM0⟩
  · exact ⟨AlgEquiv.refl, Or.inl rfl, hfinish_r0 hu hv hp_low hq_low h4 h3 huse ⟨M0, hM0⟩⟩
  · refine ⟨swap01Aut, Or.inr (Or.inl rfl), ?_⟩
    rw [swap01Aut_eq_linAut]
    exact htransport_use swap01Lin
      (fun f ↦ by simpa only [← swap01Aut_eq_linAut] using swap01Aut_invol f)
      (fun f hf ↦ by simpa only [← swap01Aut_eq_linAut] using swap01Aut_mem_affSpace hf)
      (fun f hf ↦ by simpa only [← swap01Aut_eq_linAut] using swap01Aut_mem_R4 hf)
      (fun f hf ↦ by simpa only [← swap01Aut_eq_linAut] using swap01Aut_mem_T4 hf)
      r1 r1_mem_R4 (by rw [← swap01Aut_eq_linAut]; exact swap01Aut_r1) M0 hM0
  · refine ⟨swap0InfAut, Or.inr (Or.inr rfl), ?_⟩
    rw [swap0InfAut_eq_linAut]
    exact htransport_use swap0InfLin
      (fun f ↦ by simpa only [← swap0InfAut_eq_linAut] using swap0InfAut_invol f)
      (fun f hf ↦ by simpa only [← swap0InfAut_eq_linAut] using swap0InfAut_mem_affSpace hf)
      (fun f hf ↦ by simpa only [← swap0InfAut_eq_linAut] using swap0InfAut_mem_R4 hf)
      (fun f hf ↦ by simpa only [← swap0InfAut_eq_linAut] using swap0InfAut_mem_T4 hf)
      rInf rInf_mem_R4 (by rw [← swap0InfAut_eq_linAut]; exact swap0InfAut_rInf) M0 hM0

end FirstJetForcing

end Papers.arxiv_2608_30238
