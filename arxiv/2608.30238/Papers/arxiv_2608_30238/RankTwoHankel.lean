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

public import Papers.arxiv_2608_30238.HankelGeometry
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Rank-Two Binary Hankel Forms and the Degree-Two Closed Place

Formalizes Section 4 of the paper:

* **Lemma `lem:ranktwo`** (`hankel_rank_le_two_iff`): exact 16-word classification of binary
  `4 × 4` Hankel matrices of rank at most `2`.
* Exact support classification of all nine outside-`R4` rank-two target forms
  (`K0, K1, KInf, Kdeg2`).
* Support disjointness (`no_ranktwo_supp_meets_P0_and_P1`, `rankTwo_outside_R4_meets_P0`).
* The degree-two closed place identity `T4 ⊓ wedgeTwoSubspace Kdeg2 = Dstar`.
-/

public section

namespace Papers.arxiv_2608_30238

open Finset BoolANF
open scoped Matrix

/-! ## Lemma `lem:ranktwo`, degree-two closed place, and support disjointness -/

section RankTwoAndDegreeTwo

/-- Exact finite set of the 16 binary coefficient words `c₀c₁⋯c₆` with `rank H(c) ≤ 2`
(**Lemma `lem:ranktwo`**). -/
def rankTwoWords : Finset (Fin 7 → ZMod 2) :=
  { ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1, 1],
    ![0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 1, 0], ![0, 1, 1, 0, 1, 1, 0], ![0, 1, 1, 1, 1, 1, 1],
    ![1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 1, 0, 1], ![1, 0, 1, 1, 0, 1, 1],
    ![1, 1, 0, 0, 0, 0, 0], ![1, 1, 0, 1, 1, 0, 1], ![1, 1, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 1, 1, 1] }

/-- **Lemma `lem:ranktwo`** (*binary rank-two Hankels*):
`rank H(c) ≤ 2` if and only if `c` is one of the 16 listed words in `rankTwoWords`. -/
theorem hankel_rank_le_two_iff (c : Fin 7 → ZMod 2) :
    (hankelMatrix c).rank ≤ 2 ↔ c ∈ rankTwoWords := by
  have hdec : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool),
      4 ≤ hankelKerCount b0 b1 b2 b3 b4 b5 b6 ↔
      (![b2z b0, b2z b1, b2z b2, b2z b3, b2z b4, b2z b5, b2z b6] : Fin 7 → ZMod 2) ∈
        rankTwoWords := by
    decide
  obtain ⟨b0, hb0⟩ := exists_b2z (c 0); obtain ⟨b1, hb1⟩ := exists_b2z (c 1)
  obtain ⟨b2, hb2⟩ := exists_b2z (c 2); obtain ⟨b3, hb3⟩ := exists_b2z (c 3)
  obtain ⟨b4, hb4⟩ := exists_b2z (c 4); obtain ⟨b5, hb5⟩ := exists_b2z (c 5)
  obtain ⟨b6, hb6⟩ := exists_b2z (c 6)
  have hceq : c = ![b2z b0, b2z b1, b2z b2, b2z b3, b2z b4, b2z b5, b2z b6] := by
    funext s; fin_cases s <;> assumption
  rw [hceq]
  have hmul := two_pow_rank_mul_hankelKerCount b0 b1 b2 b3 b4 b5 b6
  have hker_iff :
      (hankelMatrix ![b2z b0, b2z b1, b2z b2, b2z b3, b2z b4, b2z b5, b2z b6]).rank ≤ 2 ↔
      4 ≤ hankelKerCount b0 b1 b2 b3 b4 b5 b6 := by
    constructor
    · intro hr
      have hpow : 2 ^ (hankelMatrix ![b2z b0, b2z b1, b2z b2, b2z b3, b2z b4, b2z b5,
          b2z b6]).rank ≤ 4 :=
        calc 2 ^ _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hr
          _ = 4 := rfl
      have h16 : 16 ≤ 4 * hankelKerCount b0 b1 b2 b3 b4 b5 b6 :=
        hmul ▸ Nat.mul_le_mul_right _ hpow
      omega
    · intro hk
      by_contra hgt
      have h3 : 3 ≤ (hankelMatrix ![b2z b0, b2z b1, b2z b2, b2z b3, b2z b4, b2z b5,
          b2z b6]).rank := by omega
      have hpow : 8 ≤ 2 ^ (hankelMatrix ![b2z b0, b2z b1, b2z b2, b2z b3, b2z b4, b2z b5,
          b2z b6]).rank :=
        calc 8 = 2 ^ 3 := rfl
          _ ≤ 2 ^ _ := Nat.pow_le_pow_right (by omega) h3
      have h32 : 8 * 4 ≤ 16 := hmul ▸ Nat.mul_le_mul hpow hk
      omega
  rw [hker_iff]
  exact hdec b0 b1 b2 b3 b4 b5 b6

/-- There are exactly 16 binary Hankel words of rank at most `2` (hence 15 nonzero ones). -/
theorem card_rankTwoWords : rankTwoWords.card = 16 := by
  decide

/-- There are exactly 15 nonzero binary Hankel words of rank at most `2`. -/
theorem card_rankTwoWords_erase_zero : (rankTwoWords.erase 0).card = 15 := by
  decide

/-- Helper: verifying `altSupp (targetForm c) = K` when `K` has explicit `4` generators in
`Fin 8 → ZMod 2` and `rank H(c) = 2`. -/
private theorem altSupp_targetForm_eq_span4 {c : Fin 7 → ZMod 2}
    {v₁ v₂ v₃ v₄ : Fin 8 → ZMod 2}
    (hrank : (hankelMatrix c).rank = 2)
    (h1 : v₁ ∈ altSupp (targetForm c)) (h2 : v₂ ∈ altSupp (targetForm c))
    (h3 : v₃ ∈ altSupp (targetForm c)) (h4 : v₄ ∈ altSupp (targetForm c))
    (hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v₁, v₂, v₃, v₄}) = 4) :
    altSupp (targetForm c) = Submodule.span (ZMod 2) {v₁, v₂, v₃, v₄} := by
  have hle : Submodule.span (ZMod 2) {v₁, v₂, v₃, v₄} ≤ altSupp (targetForm c) := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl | rfl | rfl) <;> assumption
  exact (Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_altSupp, altRank_targetForm, hrank, hdim])).symm

private theorem finrank_span4_eq_four {v₁ v₂ v₃ v₄ : Fin 8 → ZMod 2}
    (h : (Finset.univ.image (fun a : Fin 4 → ZMod 2 ↦
      a 0 • v₁ + a 1 • v₂ + a 2 • v₃ + a 3 • v₄)).card = 16) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v₁, v₂, v₃, v₄}) = 4 := by
  classical
  let S := Submodule.span (ZMod 2) ({v₁, v₂, v₃, v₄} : Set (Fin 8 → ZMod 2))
  have hcard : Fintype.card S = 16 := by
    have hmem_iff : ∀ x : Fin 8 → ZMod 2,
        x ∈ S ↔ x ∈ Finset.univ.image (fun a : Fin 4 → ZMod 2 ↦
          a 0 • v₁ + a 1 • v₂ + a 2 • v₃ + a 3 • v₄) := by
      intro x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ (rfl | rfl | rfl | rfl)
          · exact ⟨![1, 0, 0, 0], by simp⟩
          · exact ⟨![0, 1, 0, 0], by simp⟩
          · exact ⟨![0, 0, 1, 0], by simp⟩
          · exact ⟨![0, 0, 0, 1], by simp⟩
        · exact ⟨0, by simp⟩
        · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
          exact ⟨a + b, by simp [add_smul]; abel⟩
        · rintro c _ _ ⟨a, rfl⟩
          exact ⟨c • a, by simp [smul_add, smul_smul]⟩
      · rintro ⟨a, rfl⟩
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
            (Set.mem_insert _ _)))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))))
    have heq : Fintype.card S =
        (Finset.univ.image (fun a : Fin 4 → ZMod 2 ↦
          a 0 • v₁ + a 1 • v₂ + a 2 • v₃ + a 3 • v₄)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun y ↦ ⟨y.1, (hmem_iff y.1).mp y.2⟩
          invFun := fun y ↦ ⟨y.1, (hmem_iff y.1).mpr y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, h]
  have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := S)
  rw [ZMod.card, hcard] at hpow
  have : 2 ^ 4 = 2 ^ Module.finrank (ZMod 2) S := hpow
  exact (Nat.pow_right_injective (by omega) this).symm

private theorem mem_altSupp_targetForm_of_witness {c : Fin 7 → ZMod 2} {v w : Fin 8 → ZMod 2}
    (h1 : hankelMatrix c *ᵥ (splitABEquiv w).2 = (splitABEquiv v).1)
    (h2 : hankelMatrix c *ᵥ (splitABEquiv w).1 = (splitABEquiv v).2) :
    v ∈ altSupp (targetForm c) := by
  refine mem_altSupp_iff.mpr ⟨w, ?_⟩
  apply splitABEquiv.injective
  change splitABEquiv (altMatrix (targetForm c) *ᵥ w) = splitABEquiv v
  rw [splitABEquiv_altMatrix_mulVec]
  exact Prod.ext h1 h2

/-- Support classification of all nine rank-two target forms outside `R4`:
each has alternating rank `4` and support equal to one of `K_0, K_1, K_∞, K_{deg 2}`. -/
theorem rankTwo_outside_R4_support {c : Fin 7 → ZMod 2}
    (hrk : (hankelMatrix c).rank ≤ 2) (hnotR : targetForm c ∉ R4) :
    altRank (targetForm c) = 4 ∧
    (altSupp (targetForm c) = K0 ∨ altSupp (targetForm c) = K1 ∨
      altSupp (targetForm c) = KInf ∨ altSupp (targetForm c) = Kdeg2) := by
  have hmem := (hankel_rank_le_two_iff c).mp hrk
  have hrk2 : (hankelMatrix c).rank = 2 := by
    by_contra hne
    have hle1 : (hankelMatrix c).rank ≤ 1 := by omega
    rcases hankel_rank_le_one_of_rank hle1 with rfl | rfl | rfl | rfl
    · rw [targetForm_zero] at hnotR; exact hnotR (Submodule.zero_mem _)
    · rw [← r0_eq_targetForm] at hnotR; exact hnotR r0_mem_R4
    · rw [← rInf_eq_targetForm] at hnotR; exact hnotR rInf_mem_R4
    · rw [← r1_eq_targetForm] at hnotR; exact hnotR r1_mem_R4
  refine ⟨by rw [altRank_targetForm, hrk2], ?_⟩
  have hdimK0 : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) {aVec 0, aVec 1, bVec 0, bVec 1}) = 4 :=
    finrank_span4_eq_four (by decide)
  have hdimK1 : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) {A1Vec, aVec 1 + aVec 3, B1Vec, bVec 1 + bVec 3}) = 4 :=
    finrank_span4_eq_four (by decide)
  have hdimKInf : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) {aVec 3, aVec 2, bVec 3, bVec 2}) = 4 :=
    finrank_span4_eq_four (by decide)
  have hdimKdeg2 : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) {uAVec, vAVec, uBVec, vBVec}) = 4 :=
    finrank_span4_eq_four (by decide)
  have hnot_in_R_check : ∀ (v : Fin 7 → ZMod 2),
      v ∈ ({![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0],
        ![1, 0, 0, 0, 0, 0, 1], ![0, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 0],
        ![1, 1, 1, 1, 1, 1, 1]} : Finset (Fin 7 → ZMod 2)) → targetForm v ∈ R4 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 : (![0, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) = 0 := by decide
      rw [h0, targetForm_zero]; exact Submodule.zero_mem R4
    · rw [show ![0, 0, 0, 0, 0, 0, 1] = rInfVec from rfl, ← rInf_eq_targetForm]; exact rInf_mem_R4
    · rw [show ![1, 0, 0, 0, 0, 0, 0] = r0Vec from rfl, ← r0_eq_targetForm]; exact r0_mem_R4
    · have : targetForm ![1, 0, 0, 0, 0, 0, 1] = r0 + rInf := by
        rw [r0_eq_targetForm, rInf_eq_targetForm, ← targetForm_add]; congr 1; decide
      rw [this]; exact Submodule.add_mem _ r0_mem_R4 rInf_mem_R4
    · have : targetForm ![0, 1, 1, 1, 1, 1, 1] = r0 + r1 := by
        rw [r0_eq_targetForm, r1_eq_targetForm, ← targetForm_add]; congr 1; decide
      rw [this]; exact Submodule.add_mem _ r0_mem_R4 r1_mem_R4
    · have : targetForm ![1, 1, 1, 1, 1, 1, 0] = r1 + rInf := by
        rw [r1_eq_targetForm, rInf_eq_targetForm, ← targetForm_add]; congr 1; decide
      rw [this]; exact Submodule.add_mem _ r1_mem_R4 rInf_mem_R4
    · rw [show ![1, 1, 1, 1, 1, 1, 1] = r1Vec from rfl, ← r1_eq_targetForm]; exact r1_mem_R4
  simp only [rankTwoWords, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (hnot_in_R_check _ (by simp)) hnotR
  · -- `0000010` (`E_5`, support `KInf`)
    right; right; left; rw [KInf_eq_span]
    exact altSupp_targetForm_eq_span4 hrk2
      (mem_altSupp_targetForm_of_witness (w := bVec 2) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := bVec 3) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 2) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 3) (by decide) (by decide)) hdimKInf
  · exact absurd (hnot_in_R_check _ (by simp)) hnotR
  · -- `0000011` (`E_5 + E_6`, support `KInf`)
    right; right; left; rw [KInf_eq_span]
    exact altSupp_targetForm_eq_span4 hrk2
      (mem_altSupp_targetForm_of_witness (w := bVec 2) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := bVec 2 + bVec 3) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 2) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 2 + aVec 3) (by decide) (by decide)) hdimKInf
  · -- `0100000` (`E_1`, support `K0`)
    left; rw [K0_eq_span]
    exact altSupp_targetForm_eq_span4 hrk2
      (mem_altSupp_targetForm_of_witness (w := bVec 1) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := bVec 0) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 1) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 0) (by decide) (by decide)) hdimK0
  · -- `0101010` (`E_1 + E_3 + E_5`, support `K1`)
    right; left; rw [K1_eq_span]
    exact altSupp_targetForm_eq_span4 hrk2
      (mem_altSupp_targetForm_of_witness (w := bVec 0 + bVec 1) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := bVec 0) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 0 + aVec 1) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 0) (by decide) (by decide)) hdimK1
  · -- `0110110` (`Dstar`, support `Kdeg2`)
    right; right; right; rw [Kdeg2_eq_span]
    exact altSupp_targetForm_eq_span4 hrk2
      (mem_altSupp_targetForm_of_witness (w := bVec 2) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := bVec 0) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 2) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 0) (by decide) (by decide)) hdimKdeg2
  · exact absurd (hnot_in_R_check _ (by simp)) hnotR
  · exact absurd (hnot_in_R_check _ (by simp)) hnotR
  · exact absurd (hnot_in_R_check _ (by simp)) hnotR
  · -- `1010101` (`E_0 + E_2 + E_4 + E_6`, support `K1`)
    right; left; rw [K1_eq_span]
    exact altSupp_targetForm_eq_span4 hrk2
      (mem_altSupp_targetForm_of_witness (w := bVec 0 + bVec 1) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := bVec 1) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 0 + aVec 1) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 1) (by decide) (by decide)) hdimK1
  · -- `1011011` (`Dstar`, support `Kdeg2`)
    right; right; right; rw [Kdeg2_eq_span]
    exact altSupp_targetForm_eq_span4 hrk2
      (mem_altSupp_targetForm_of_witness (w := bVec 0) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := bVec 1) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 0) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 1) (by decide) (by decide)) hdimKdeg2
  · -- `1100000` (`E_0 + E_1`, support `K0`)
    left; rw [K0_eq_span]
    exact altSupp_targetForm_eq_span4 hrk2
      (mem_altSupp_targetForm_of_witness (w := bVec 1) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := bVec 0 + bVec 1) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 1) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 0 + aVec 1) (by decide) (by decide)) hdimK0
  · -- `1101101` (`Dstar`, support `Kdeg2`)
    right; right; right; rw [Kdeg2_eq_span]
    exact altSupp_targetForm_eq_span4 hrk2
      (mem_altSupp_targetForm_of_witness (w := bVec 1) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := bVec 0 + bVec 1) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 1) (by decide) (by decide))
      (mem_altSupp_targetForm_of_witness (w := aVec 0 + aVec 1) (by decide) (by decide)) hdimKdeg2
  · exact absurd (hnot_in_R_check _ (by simp)) hnotR
  · exact absurd (hnot_in_R_check _ (by simp)) hnotR

/-- Exact linear-equation characterization of the four support spaces `K_0, K_1, K_∞, K_{deg 2}`:
no single space among them contains simultaneously a nonzero vector of `P_0` and a nonzero vector
of `P_1`. -/
theorem no_ranktwo_supp_meets_P0_and_P1 {K : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hK : K = K0 ∨ K = K1 ∨ K = KInf ∨ K = Kdeg2)
    {u v : Fin 8 → ZMod 2} (hu : u ∈ P0) (hu0 : u ≠ 0) (hv : v ∈ P1) (hv0 : v ≠ 0) :
    ¬ (u ∈ K ∧ v ∈ K) := by
  have hmemP0 : ∀ w ∈ P0, ∃ x y : ZMod 2, x • aVec 0 + y • bVec 0 = w := fun w hw ↦ by
    rw [P0_eq_span] at hw; exact Submodule.mem_span_pair.mp hw
  have hmemP1 : ∀ w ∈ P1, ∃ x y : ZMod 2, x • A1Vec + y • B1Vec = w := fun w hw ↦ by
    rw [P1_eq_span] at hw; exact Submodule.mem_span_pair.mp hw
  have hK0_eq : ∀ w ∈ K0, w 2 = 0 ∧ w 3 = 0 ∧ w 6 = 0 ∧ w 7 = 0 := fun w hw ↦ by
    rw [K0_eq_span] at hw
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun c _ _ ha ↦ by simp [ha]) hw
    rintro _ (rfl | rfl | rfl | rfl) <;> decide
  have hK1_eq : ∀ w ∈ K1,
      w 0 + w 2 = 0 ∧ w 1 + w 3 = 0 ∧ w 4 + w 6 = 0 ∧ w 5 + w 7 = 0 := fun w hw ↦ by
    rw [K1_eq_span] at hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply]
        · calc a 0 + b 0 + (a 2 + b 2) = (a 0 + a 2) + (b 0 + b 2) := by abel
            _ = 0 := by rw [ha.1, hb.1, add_zero]
        · calc a 1 + b 1 + (a 3 + b 3) = (a 1 + a 3) + (b 1 + b 3) := by abel
            _ = 0 := by rw [ha.2.1, hb.2.1, add_zero]
        · calc a 4 + b 4 + (a 6 + b 6) = (a 4 + a 6) + (b 4 + b 6) := by abel
            _ = 0 := by rw [ha.2.2.1, hb.2.2.1, add_zero]
        · calc a 5 + b 5 + (a 7 + b 7) = (a 5 + a 7) + (b 5 + b 7) := by abel
            _ = 0 := by rw [ha.2.2.2, hb.2.2.2, add_zero])
      (fun c a _ ha ↦ by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
        · rw [← mul_add, ha.1, mul_zero]
        · rw [← mul_add, ha.2.1, mul_zero]
        · rw [← mul_add, ha.2.2.1, mul_zero]
        · rw [← mul_add, ha.2.2.2, mul_zero]) hw
    rintro _ (rfl | rfl | rfl | rfl) <;> decide
  have hKInf_eq : ∀ w ∈ KInf, w 0 = 0 ∧ w 1 = 0 ∧ w 4 = 0 ∧ w 5 = 0 := fun w hw ↦ by
    rw [KInf_eq_span] at hw
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun c _ _ ha ↦ by simp [ha]) hw
    rintro _ (rfl | rfl | rfl | rfl) <;> decide
  have hKdeg2_eq : ∀ w ∈ Kdeg2,
      w 0 + w 3 = 0 ∧ w 0 + w 1 + w 2 = 0 ∧ w 4 + w 7 = 0 ∧ w 4 + w 5 + w 6 = 0 := fun w hw ↦ by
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
  obtain ⟨xu, yu, rfl⟩ := hmemP0 u hu
  obtain ⟨xv, yv, rfl⟩ := hmemP1 v hv
  rintro ⟨huK, hvK⟩
  rcases hK with rfl | rfl | rfl | rfl
  · have h := hK0_eq _ hvK
    have hxv : xv = 0 := by simpa [A1Vec_apply, B1Vec_apply] using h.1
    have hyv : yv = 0 := by simpa [A1Vec_apply, B1Vec_apply] using h.2.2.1
    subst hxv; subst hyv; exact hv0 (by simp)
  · have h := hK1_eq _ huK
    have hxu : xu = 0 := by simpa [aVec_apply, bVec_apply] using h.1
    have hyu : yu = 0 := by simpa [aVec_apply, bVec_apply] using h.2.2.1
    subst hxu; subst hyu; exact hu0 (by simp)
  · have h := hKInf_eq _ huK
    have hxu : xu = 0 := by simpa [aVec_apply, bVec_apply] using h.1
    have hyu : yu = 0 := by simpa [aVec_apply, bVec_apply] using h.2.2.1
    subst hxu; subst hyu; exact hu0 (by simp)
  · have h := hKdeg2_eq _ huK
    have hxu : xu = 0 := by simpa [aVec_apply, bVec_apply] using h.1
    have hyu : yu = 0 := by simpa [aVec_apply, bVec_apply] using h.2.2.1
    subst hxu; subst hyu; exact hu0 (by simp)

/-- Among the nine rank-two target forms outside `R4`, the ONLY ones whose alternating support
contains a nonzero vector of `P_0` are the two tangent forms `E_1` and `E_0 + E_1` (supported on
`K_0`). -/
theorem rankTwo_outside_R4_meets_P0 {c : Fin 7 → ZMod 2}
    (hrk : (hankelMatrix c).rank ≤ 2) (hnotR : targetForm c ∉ R4)
    {p : Fin 8 → ZMod 2} (hp : p ∈ P0) (hp0 : p ≠ 0) (hpS : p ∈ altSupp (targetForm c)) :
    (targetForm c = E4 1 ∨ targetForm c = E4 0 + E4 1) ∧ altSupp (targetForm c) = K0 := by
  have hmem := (hankel_rank_le_two_iff c).mp hrk
  have hsupp_cases := rankTwo_outside_R4_support hrk hnotR
  have hK0 : altSupp (targetForm c) = K0 := by
    rcases hsupp_cases.2 with h | h | h | h
    · exact h
    · exfalso
      have hv : A1Vec ∈ P1 := by rw [P1_eq_span]; exact Submodule.subset_span (Set.mem_insert _ _)
      have hv0 : A1Vec ≠ 0 := by decide
      have hvK : A1Vec ∈ K1 := by rw [K1_eq_span]; exact Submodule.subset_span (Set.mem_insert _ _)
      exact no_ranktwo_supp_meets_P0_and_P1 (Or.inr (Or.inl rfl)) hp hp0 hv hv0 ⟨h ▸ hpS, hvK⟩
    · exfalso
      have hKInf_eq : ∀ w ∈ KInf, w 0 = 0 ∧ w 4 = 0 := fun w hw ↦ by
        rw [KInf_eq_span] at hw
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
          (fun d _ _ ha ↦ by simp [ha]) hw
        rintro _ (rfl | rfl | rfl | rfl) <;> decide
      obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.mp (P0_eq_span ▸ hp)
      have he := hKInf_eq _ (h ▸ hpS)
      have hx : x = 0 := by simpa [aVec_apply, bVec_apply] using he.1
      have hy : y = 0 := by simpa [aVec_apply, bVec_apply] using he.2
      subst hx; subst hy; exact hp0 (by simp)
    · exfalso
      have hKdeg2_eq : ∀ w ∈ Kdeg2, w 0 + w 3 = 0 ∧ w 4 + w 7 = 0 := fun w hw ↦ by
        rw [Kdeg2_eq_span] at hw
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by
            refine ⟨?_, ?_⟩ <;> simp only [Pi.add_apply]
            · calc a 0 + b 0 + (a 3 + b 3) = (a 0 + a 3) + (b 0 + b 3) := by abel
                _ = 0 := by rw [ha.1, hb.1, add_zero]
            · calc a 4 + b 4 + (a 7 + b 7) = (a 4 + a 7) + (b 4 + b 7) := by abel
                _ = 0 := by rw [ha.2, hb.2, add_zero])
          (fun d a _ ha ↦ by
            refine ⟨?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
            · rw [← mul_add, ha.1, mul_zero]
            · rw [← mul_add, ha.2, mul_zero]) hw
        rintro _ (rfl | rfl | rfl | rfl) <;> decide
      obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.mp (P0_eq_span ▸ hp)
      have he := hKdeg2_eq _ (h ▸ hpS)
      have hx : x = 0 := by simpa [aVec_apply, bVec_apply] using he.1
      have hy : y = 0 := by simpa [aVec_apply, bVec_apply] using he.2
      subst hx; subst hy; exact hp0 (by simp)
  refine ⟨?_, hK0⟩
  have hK0_eq : ∀ w ∈ K0, w 2 = 0 ∧ w 3 = 0 ∧ w 6 = 0 ∧ w 7 = 0 := fun w hw ↦ by
    rw [K0_eq_span] at hw
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun d _ _ ha ↦ by simp [ha]) hw
    rintro _ (rfl | rfl | rfl | rfl) <;> decide
  -- Rows `2, 3` of `H(c)` vanish (`c 2 .. c 6 = 0`) whenever `altSupp (targetForm c) = K0`.
  have hzero_ge2 : ∀ s : Fin 7, 2 ≤ s.1 → c s = 0 := by
    intro s hs
    have hex : ∃ (i j : Fin 4), 2 ≤ i.1 ∧ i.1 + j.1 = s.1 := by
      by_cases hs5 : s.1 ≤ 5
      · exact ⟨⟨2, by decide⟩, ⟨s.1 - 2, by omega⟩, by decide, by dsimp; omega⟩
      · exact ⟨⟨3, by decide⟩, ⟨s.1 - 3, by omega⟩, by decide, by dsimp; omega⟩
    obtain ⟨i, j, hi2, hij⟩ := hex
    have hmem_col : altMatrix (targetForm c) *ᵥ bVec j ∈ K0 :=
      hK0 ▸ mem_altSupp_iff.mpr ⟨bVec j, rfl⟩
    have hcol := hK0_eq _ hmem_col
    have hev : (altMatrix (targetForm c) *ᵥ bVec j) ⟨i.1, by omega⟩ = c s := by
      have h1 := congr_arg Prod.fst (splitABEquiv_altMatrix_mulVec c (bVec j))
      have h2 := congr_fun h1 i
      change (altMatrix (targetForm c) *ᵥ bVec j) ⟨i.1, by omega⟩ =
        (hankelMatrix c *ᵥ (splitABEquiv (bVec j)).2) i at h2
      rw [h2]
      have hbj : (splitABEquiv (bVec j)).2 = Pi.single j (1 : ZMod 2) := by
        funext k; simp [splitABEquiv_apply, bVec_apply, Pi.single_apply, Fin.ext_iff]
      rw [hbj, Matrix.mulVec_single]
      simp only [MulOpposite.op_one, one_smul, Matrix.col_apply, hankelMatrix_apply]
      exact congr_arg c (Fin.ext hij)
    rw [← hev]
    have hi_cases : i.1 = 2 ∨ i.1 = 3 := by omega
    rcases hi_cases with h2 | h3
    · have : (⟨i.1, by omega⟩ : Fin 8) = 2 := Fin.ext h2
      rw [this]; exact hcol.1
    · have : (⟨i.1, by omega⟩ : Fin 8) = 3 := Fin.ext h3
      rw [this]; exact hcol.2.1
  have hE01 : targetForm c = c 0 • E4 0 + c 1 • E4 1 := by
    rw [targetForm_eq_sum, Fin.sum_univ_seven]
    simp only [hzero_ge2 2 (by decide), hzero_ge2 3 (by decide), hzero_ge2 4 (by decide),
      hzero_ge2 5 (by decide), hzero_ge2 6 (by decide), zero_smul, add_zero]
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h01 (c 1) with hc1 | hc1
  · exfalso; apply hnotR
    rw [hE01, hc1, zero_smul, add_zero, ← r0_eq_E4_zero]
    exact Submodule.smul_mem _ _ r0_mem_R4
  · rcases h01 (c 0) with hc0 | hc0
    · left; simpa [hc0, hc1] using hE01
    · right; simpa [hc0, hc1] using hE01

/-- Exact identity `T ∩ Λ² K_{deg 2} = D_*` from Section 4 of the paper. -/
theorem T4_inf_wedgeTwo_Kdeg2 : T4 ⊓ wedgeTwoSubspace Kdeg2 = Dstar := by
  have hD_le_T : Dstar ≤ T4 := by
    rw [Dstar_eq_span, Submodule.span_le]
    rintro _ (rfl | rfl) <;> exact targetForm_mem_T4 _
  have huA_mem : uAVec ∈ Kdeg2 := by
    rw [Kdeg2_eq_span]; exact Submodule.subset_span (Set.mem_insert _ _)
  have hvA_mem : vAVec ∈ Kdeg2 := by
    rw [Kdeg2_eq_span]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have huB_mem : uBVec ∈ Kdeg2 := by
    rw [Kdeg2_eq_span]
    exact Submodule.subset_span (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hvB_mem : vBVec ∈ Kdeg2 := by
    rw [Kdeg2_eq_span]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ rfl)))
  have hD_le_W : Dstar ≤ wedgeTwoSubspace Kdeg2 := by
    rw [Dstar_eq_span, Submodule.span_le]
    rintro _ (rfl | rfl)
    · have h1 : targetForm ![0, 1, 1, 0, 1, 1, 0] =
          wedge (linForm uAVec) (linForm vBVec) + wedge (linForm vAVec) (linForm uBVec) +
          wedge (linForm vAVec) (linForm vBVec) := by
        have hhom : targetForm ![0, 1, 1, 0, 1, 1, 0] +
            (wedge (linForm uAVec) (linForm vBVec) + wedge (linForm vAVec) (linForm uBVec) +
              wedge (linForm vAVec) (linForm vBVec)) ∈ homogSpace (Fin 8) 2 :=
          Submodule.add_mem _ (targetForm_mem_homogSpace _)
            (Submodule.add_mem _ (Submodule.add_mem _
              (wedge_mem_homogSpace (linForm_mem_linSpace _) (linForm_mem_linSpace _))
              (wedge_mem_homogSpace (linForm_mem_linSpace _) (linForm_mem_linSpace _)))
              (wedge_mem_homogSpace (linForm_mem_linSpace _) (linForm_mem_linSpace _)))
        have hsum0 : targetForm ![0, 1, 1, 0, 1, 1, 0] +
            (wedge (linForm uAVec) (linForm vBVec) + wedge (linForm vAVec) (linForm uBVec) +
              wedge (linForm vAVec) (linForm vBVec)) = 0 := by
          rw [← altMatrix_eq_zero_iff hhom]
          ext i j
          rw [altMatrix_add, altMatrix_add, altMatrix_add]
          simp only [Matrix.add_apply, Matrix.zero_apply, altMatrix_wedge_linForm]
          have hM : ∀ a b : Fin 8, altMatrix (targetForm ![0, 1, 1, 0, 1, 1, 0]) a b =
              if ha : a.1 < 4 then
                if hb : b.1 < 4 then 0
                else hankelMatrix ![0, 1, 1, 0, 1, 1, 0] ⟨a.1, ha⟩ ⟨b.1 - 4, by omega⟩
              else
                if hb : b.1 < 4 then
                  hankelMatrix ![0, 1, 1, 0, 1, 1, 0] ⟨b.1, hb⟩ ⟨a.1 - 4, by omega⟩
                else 0 := by
            intro a b
            by_cases ha : a.1 < 4 <;> by_cases hb : b.1 < 4
            · simp only [ha, hb, ↓reduceDIte]
              exact altMatrix_targetForm_aa _ ⟨a.1, ha⟩ ⟨b.1, hb⟩
            · simp only [ha, hb, ↓reduceDIte]
              convert altMatrix_targetForm_ab ![0, 1, 1, 0, 1, 1, 0] ⟨a.1, ha⟩
                ⟨b.1 - 4, by omega⟩ using 2
              exact Fin.ext (by dsimp; omega)
            · simp only [ha, hb, ↓reduceDIte]
              convert altMatrix_targetForm_ba ![0, 1, 1, 0, 1, 1, 0] ⟨b.1, hb⟩
                ⟨a.1 - 4, by omega⟩ using 2
              exact Fin.ext (by dsimp; omega)
            · simp only [ha, hb, ↓reduceDIte]
              convert altMatrix_targetForm_bb ![0, 1, 1, 0, 1, 1, 0] ⟨a.1 - 4, by omega⟩
                ⟨b.1 - 4, by omega⟩ using 2 <;> exact Fin.ext (by dsimp; omega)
          rw [hM i j]
          revert i j; decide
        let X := wedge (linForm uAVec) (linForm vBVec) + wedge (linForm vAVec) (linForm uBVec) +
          wedge (linForm vAVec) (linForm vBVec)
        calc targetForm ![0, 1, 1, 0, 1, 1, 0]
            = targetForm ![0, 1, 1, 0, 1, 1, 0] + (X + X) := by rw [add_self, add_zero]
          _ = (targetForm ![0, 1, 1, 0, 1, 1, 0] + X) + X := by abel
          _ = X := by rw [hsum0, zero_add]
      rw [h1]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (wedge_mem_wedgeTwoSubspace huA_mem hvB_mem)
        (wedge_mem_wedgeTwoSubspace hvA_mem huB_mem))
        (wedge_mem_wedgeTwoSubspace hvA_mem hvB_mem)
    · have h2 : targetForm ![1, 1, 0, 1, 1, 0, 1] =
          wedge (linForm uAVec) (linForm uBVec) + wedge (linForm uAVec) (linForm vBVec) +
          wedge (linForm vAVec) (linForm uBVec) := by
        have hhom : targetForm ![1, 1, 0, 1, 1, 0, 1] +
            (wedge (linForm uAVec) (linForm uBVec) + wedge (linForm uAVec) (linForm vBVec) +
              wedge (linForm vAVec) (linForm uBVec)) ∈ homogSpace (Fin 8) 2 :=
          Submodule.add_mem _ (targetForm_mem_homogSpace _)
            (Submodule.add_mem _ (Submodule.add_mem _
              (wedge_mem_homogSpace (linForm_mem_linSpace _) (linForm_mem_linSpace _))
              (wedge_mem_homogSpace (linForm_mem_linSpace _) (linForm_mem_linSpace _)))
              (wedge_mem_homogSpace (linForm_mem_linSpace _) (linForm_mem_linSpace _)))
        have hsum0 : targetForm ![1, 1, 0, 1, 1, 0, 1] +
            (wedge (linForm uAVec) (linForm uBVec) + wedge (linForm uAVec) (linForm vBVec) +
              wedge (linForm vAVec) (linForm uBVec)) = 0 := by
          rw [← altMatrix_eq_zero_iff hhom]
          ext i j
          rw [altMatrix_add, altMatrix_add, altMatrix_add]
          simp only [Matrix.add_apply, Matrix.zero_apply, altMatrix_wedge_linForm]
          have hM : ∀ a b : Fin 8, altMatrix (targetForm ![1, 1, 0, 1, 1, 0, 1]) a b =
              if ha : a.1 < 4 then
                if hb : b.1 < 4 then 0
                else hankelMatrix ![1, 1, 0, 1, 1, 0, 1] ⟨a.1, ha⟩ ⟨b.1 - 4, by omega⟩
              else
                if hb : b.1 < 4 then
                  hankelMatrix ![1, 1, 0, 1, 1, 0, 1] ⟨b.1, hb⟩ ⟨a.1 - 4, by omega⟩
                else 0 := by
            intro a b
            by_cases ha : a.1 < 4 <;> by_cases hb : b.1 < 4
            · simp only [ha, hb, ↓reduceDIte]
              exact altMatrix_targetForm_aa _ ⟨a.1, ha⟩ ⟨b.1, hb⟩
            · simp only [ha, hb, ↓reduceDIte]
              convert altMatrix_targetForm_ab ![1, 1, 0, 1, 1, 0, 1] ⟨a.1, ha⟩
                ⟨b.1 - 4, by omega⟩ using 2
              exact Fin.ext (by dsimp; omega)
            · simp only [ha, hb, ↓reduceDIte]
              convert altMatrix_targetForm_ba ![1, 1, 0, 1, 1, 0, 1] ⟨b.1, hb⟩
                ⟨a.1 - 4, by omega⟩ using 2
              exact Fin.ext (by dsimp; omega)
            · simp only [ha, hb, ↓reduceDIte]
              convert altMatrix_targetForm_bb ![1, 1, 0, 1, 1, 0, 1] ⟨a.1 - 4, by omega⟩
                ⟨b.1 - 4, by omega⟩ using 2 <;> exact Fin.ext (by dsimp; omega)
          rw [hM i j]
          revert i j; decide
        let X := wedge (linForm uAVec) (linForm uBVec) + wedge (linForm uAVec) (linForm vBVec) +
          wedge (linForm vAVec) (linForm uBVec)
        calc targetForm ![1, 1, 0, 1, 1, 0, 1]
            = targetForm ![1, 1, 0, 1, 1, 0, 1] + (X + X) := by rw [add_self, add_zero]
          _ = (targetForm ![1, 1, 0, 1, 1, 0, 1] + X) + X := by abel
          _ = X := by rw [hsum0, zero_add]
      rw [h2]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (wedge_mem_wedgeTwoSubspace huA_mem huB_mem)
        (wedge_mem_wedgeTwoSubspace huA_mem hvB_mem))
        (wedge_mem_wedgeTwoSubspace hvA_mem huB_mem)
  apply le_antisymm _ (le_inf hD_le_T hD_le_W)
  rintro t ⟨htT, htW⟩
  rcases mem_T4_iff.mp htT with ⟨c, rfl⟩
  have hsupp : altSupp (targetForm c) ≤ Kdeg2 := altSupp_le_of_mem_wedgeTwoSubspace htW
  have hKdeg2_eq : ∀ w ∈ Kdeg2, w 0 + w 3 = 0 ∧ w 0 + w 1 + w 2 = 0 := fun w hw ↦ by
    rw [Kdeg2_eq_span] at hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by
        refine ⟨?_, ?_⟩ <;> simp only [Pi.add_apply]
        · calc a 0 + b 0 + (a 3 + b 3) = (a 0 + a 3) + (b 0 + b 3) := by abel
            _ = 0 := by rw [ha.1, hb.1, add_zero]
        · calc a 0 + b 0 + (a 1 + b 1) + (a 2 + b 2) =
                (a 0 + a 1 + a 2) + (b 0 + b 1 + b 2) := by abel
            _ = 0 := by rw [ha.2, hb.2, add_zero])
      (fun d a _ ha ↦ by
        refine ⟨?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
        · rw [← mul_add, ha.1, mul_zero]
        · rw [← mul_add, ← mul_add, ha.2, mul_zero]) hw
    rintro _ (rfl | rfl | rfl | rfl) <;> decide
  have hcol : ∀ j : Fin 4,
      c ⟨j.1, by omega⟩ + c ⟨3 + j.1, by omega⟩ = 0 ∧
      c ⟨j.1, by omega⟩ + c ⟨1 + j.1, by omega⟩ + c ⟨2 + j.1, by omega⟩ = 0 := by
    intro j
    have hmem : altMatrix (targetForm c) *ᵥ bVec j ∈ Kdeg2 :=
      hsupp (mem_altSupp_iff.mpr ⟨bVec j, rfl⟩)
    have heq := hKdeg2_eq _ hmem
    have hev : ∀ i : Fin 4, (altMatrix (targetForm c) *ᵥ bVec j) ⟨i.1, by omega⟩ =
        c ⟨i.1 + j.1, by omega⟩ := by
      intro i
      have h1 := congr_fun (congr_arg Prod.fst (splitABEquiv_altMatrix_mulVec c (bVec j))) i
      change (altMatrix (targetForm c) *ᵥ bVec j) ⟨i.1, by omega⟩ =
        (hankelMatrix c *ᵥ (splitABEquiv (bVec j)).2) i at h1
      rw [h1]
      have hbj : (splitABEquiv (bVec j)).2 = Pi.single j (1 : ZMod 2) := by
        funext k; simp [splitABEquiv_apply, bVec_apply, Pi.single_apply, Fin.ext_iff]
      rw [hbj, Matrix.mulVec_single]
      simp only [MulOpposite.op_one, one_smul, Matrix.col_apply, hankelMatrix_apply]
    refine ⟨?_, ?_⟩
    · have h0 : (altMatrix (targetForm c) *ᵥ bVec j) 0 = c ⟨j.1, by omega⟩ := by
        simpa using hev 0
      have h3 : (altMatrix (targetForm c) *ᵥ bVec j) 3 = c ⟨3 + j.1, by omega⟩ := by
        simpa using hev 3
      rw [← h0, ← h3]; exact heq.1
    · have h0 : (altMatrix (targetForm c) *ᵥ bVec j) 0 = c ⟨j.1, by omega⟩ := by
        simpa using hev 0
      have h1 : (altMatrix (targetForm c) *ᵥ bVec j) 1 = c ⟨1 + j.1, by omega⟩ := by
        simpa using hev 1
      have h2 : (altMatrix (targetForm c) *ᵥ bVec j) 2 = c ⟨2 + j.1, by omega⟩ := by
        simpa using hev 2
      rw [← h0, ← h1, ← h2]; exact heq.2
  have hrec : c = (c 0 + c 1) • ![0, 1, 1, 0, 1, 1, 0] + c 0 • ![1, 1, 0, 1, 1, 0, 1] := by
    have h0 := hcol 0; have h1 := hcol 1; have h2 := hcol 2; have h3 := hcol 3
    have hadd2 : ∀ x y : ZMod 2, x + y = 0 → y = x := by decide
    have hadd3 : ∀ x y z : ZMod 2, x + y + z = 0 → z = x + y := by decide
    have hc3 : c 3 = c 0 := hadd2 _ _ h0.1
    have hc2 : c 2 = c 0 + c 1 := hadd3 _ _ _ h0.2
    have hc4 : c 4 = c 1 := hadd2 _ _ h1.1
    have hc5 : c 5 = c 2 := hadd2 _ _ h2.1
    have hc6 : c 6 = c 3 := hadd2 _ _ h3.1
    have hsub : ∀ x y : ZMod 2, y = (x + y) + x := by decide
    funext s
    fin_cases s
    · simp
    · simpa using hsub (c 0) (c 1)
    · simp [hc2]
    · simp [hc3]
    · simpa [hc4] using hsub (c 0) (c 1)
    · simp [hc5, hc2]
    · simp [hc6, hc3]
  rw [hrec, targetForm_add, targetForm_smul, targetForm_smul, Dstar_eq_span]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

end RankTwoAndDegreeTwo

end Papers.arxiv_2608_30238
