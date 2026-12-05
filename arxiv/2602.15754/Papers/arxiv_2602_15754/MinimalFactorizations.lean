module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, "Power monoids and
   their arithmetic: a survey", arXiv:2602.15754, https://arxiv.org/abs/2602.15754. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2602_15754.MinimalFactorizationsHelpers

/-!
# Minimal Factorizations in Reduced Finitary Power Monoids (Section 4.4)

This module formalizes Theorem 4.17(i)–(ii) of Salvatore Tringali, *Power monoids and
their arithmetic: a survey* (`arXiv:2602.15754`): the characterizations of when
$\mathcal{P}_{\mathrm{fin},1}(H)$ is `UmF-atomic` and `HmF-atomic`.

## Main declarations

- `Papers.arxiv_2602_15754.reducedFinPowerMonoid_isAtomicUmFMonoid_iff`: Theorem 4.17(i)
  ($\mathcal{P}_{\mathrm{fin},1}(H)$ is `UmF-atomic` iff $H$ is trivial).
- `Papers.arxiv_2602_15754.reducedFinPowerMonoid_isAtomicHmFMonoid_iff`: Theorem 4.17(ii)
  ($\mathcal{P}_{\mathrm{fin},1}(H)$ is `HmF-atomic` iff $H$ is trivial or a cyclic group of
  order $3$).

## Source correspondence

- `sec_04.tex` (Section 4.4):
  - Theorem 4.17(i)–(ii) (`thm:PMs-minimal-factorizations(i)`,
    `thm:PMs-minimal-factorizations(ii)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_15754

open scoped Pointwise

/-! ### Theorem 4.17(i) (`thm:PMs-minimal-factorizations(i)`) -/

section Theorem417i

/-- **Theorem 4.17(i) (`thm:PMs-minimal-factorizations(i)`)**: $\mathcal{P}_{\mathrm{fin},1}(H)$
is `UmF-atomic` if and only if $H$ is trivial. -/
theorem reducedFinPowerMonoid_isAtomicUmFMonoid_iff (H : Type*) [Monoid H] :
    IsAtomicUmFMonoid (ReducedFinPowerMonoid H) ↔ Subsingleton H := by
  constructor
  · intro humf
    refine ⟨fun a b ↦ ?_⟩
    suffices h1 : ∀ x : H, x = 1 by rw [h1 a, h1 b]
    intro x
    by_contra hx
    obtain ⟨hsq1, hsqx⟩ :=
      sq_ne_of_isAtomicMonoid_reducedFinPowerMonoid humf.toIsAtomicMonoid hx
    obtain ⟨hq1, hqx⟩ :=
      sq_ne_of_isAtomicMonoid_reducedFinPowerMonoid humf.toIsAtomicMonoid hsq1
    let A := ReducedFinPowerMonoid.pair x
    let B := ReducedFinPowerMonoid.pair (x ^ 2)
    have hA : Irreducible A := reducedFinPowerMonoid_pair_irreducible_of_sq_ne hx hsq1 hsqx
    have hB : Irreducible B := reducedFinPowerMonoid_pair_irreducible_of_sq_ne hsq1 hq1 hqx
    have hAB_ne : A ≠ B := fun h ↦ hsqx (ReducedFinPowerMonoid.pair_inj.mp h).symm
    by_cases hx3 : x ^ 3 ∈ ({1, x, x ^ 2} : Set H)
    · let X := A * A
      have hX1 : X ≠ 1 := fun h1 ↦ by
        have hmem : x ∈ (1 : ReducedFinPowerMonoid H) := by
          rw [← h1]
          change x ∈ ((A * A : ReducedFinPowerMonoid H) : Set H)
          rw [reducedFinPowerMonoid_pair_sq]
          simp
        exact hx (ReducedFinPowerMonoid.mem_one_iff.mp hmem)
      have hXnot : ¬Irreducible X := fun hirr ↦ by
        rcases hirr.isUnit_or_isUnit (rfl : X = A * A) with hu | hu <;> exact hA.not_isUnit hu
      have hAB_eq : A * B = X := by
        apply SetLike.coe_injective
        change ((A * B : ReducedFinPowerMonoid H) : Set H) =
          ((A * A : ReducedFinPowerMonoid H) : Set H)
        rw [reducedFinPowerMonoid_pair_mul_pair, reducedFinPowerMonoid_pair_sq, ← pow_succ',
          show (2 + 1 : ℕ) = 3 from rfl]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx3
        rcases hx3 with hx3 | hx3 | hx3 <;> rw [hx3] <;> ext z <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto
      have hw1 := minimalAtomicFactorizations_of_len_two hX1 hXnot hA hA rfl
      have hw2 := minimalAtomicFactorizations_of_len_two hX1 hXnot hA hB hAB_eq
      obtain ⟨_, σ, hσ⟩ := humf.minimalAtomicFactorizationEquiv X hw1.1.1 _ hw1 _ hw2
      let w1 := FreeSemigroup.of A * FreeSemigroup.of A
      let w2 := FreeSemigroup.of A * FreeSemigroup.of B
      have hlen_w2 : wordLength w2 = 2 := rfl
      let idx1 : Fin (wordLength w2) := ⟨1, hlen_w2 ▸ (by decide : 1 < 2)⟩
      have hsym : (wordLetters w1)[(σ.symm idx1).1] = (wordLetters w2)[(σ (σ.symm idx1)).1] :=
        reducedFinPowerMonoid_twoSidedAssoc_iff_eq.mp (hσ (σ.symm idx1))
      have hidx1 : σ (σ.symm idx1) = idx1 := σ.apply_symm_apply idx1
      have h1lt_w2 : 1 < (wordLetters w2).length := by
        rw [← wordLength_eq_length_wordLetters]; omega
      have hsym' : (wordLetters w1)[(σ.symm idx1).1] = (wordLetters w2)[1]'h1lt_w2 := by
        convert hsym using 2
        exact (congrArg Fin.val hidx1).symm
      have hr2 : (wordLetters w2)[1]'h1lt_w2 = B := rfl
      have hl2 : (wordLetters w1)[(σ.symm idx1).1] = A := by
        have hlen_w1 : wordLength w1 = 2 := rfl
        have hfin2 : (σ.symm idx1).1 < 2 := hlen_w1 ▸ (σ.symm idx1).2
        have h0lt : 0 < (wordLetters w1).length := by
          rw [← wordLength_eq_length_wordLetters]; omega
        have h1lt : 1 < (wordLetters w1).length := by
          rw [← wordLength_eq_length_wordLetters]; omega
        rcases (by omega : (σ.symm idx1).1 = 0 ∨ (σ.symm idx1).1 = 1) with k0 | k1
        · have h0 : (wordLetters w1)[(σ.symm idx1).1] = (wordLetters w1)[0]'h0lt := by congr 1
          exact h0.trans rfl
        · have h1 : (wordLetters w1)[(σ.symm idx1).1] = (wordLetters w1)[1]'h1lt := by congr 1
          exact h1.trans rfl
      exact hAB_ne (hl2.symm.trans (hsym'.trans hr2))
    · let X := A * A * A
      have hX1 : X ≠ 1 := fun h1 ↦ by
        have hmem : x ∈ (1 : ReducedFinPowerMonoid H) := by
          rw [← h1]
          exact ReducedFinPowerMonoid.mem_mul.mpr
            ⟨x, ReducedFinPowerMonoid.mem_mul.mpr ⟨x, by simp [A], 1, by simp [A], mul_one x⟩,
             1, by simp [A], mul_one x⟩
        exact hx (ReducedFinPowerMonoid.mem_one_iff.mp hmem)
      have hXnot : ¬Irreducible X := fun hirr ↦ by
        have : IsDedekindFiniteMonoid (ReducedFinPowerMonoid H) :=
          reducedFinPowerMonoid_isDedekindFiniteMonoid H
        rcases hirr.isUnit_or_isUnit (rfl : X = (A * A) * A) with hu | hu
        · exact hA.not_isUnit (isUnit_of_mul_isUnit_left hu)
        · exact hA.not_isUnit hu
      have hAB_eq : A * B = X := by
        apply SetLike.coe_injective
        have hXset : (X : Set H) = {1, x, x ^ 2, x ^ 3} := by
          ext z
          simp only [X, ReducedFinPowerMonoid.coe_mul, Set.mem_mul,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, t, ht, rfl⟩
            change u ∈ ({1, x} : Set H) at hu
            change v ∈ ({1, x} : Set H) at hv
            change t ∈ ({1, x} : Set H) at ht
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ht
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases ht with rfl | rfl
            · exact Or.inl (by simp)
            · exact Or.inr (Or.inl (by simp))
            · exact Or.inr (Or.inl (by simp))
            · exact Or.inr (Or.inr (Or.inl (by simp [sq])))
            · exact Or.inr (Or.inl (by simp))
            · exact Or.inr (Or.inr (Or.inl (by simp [sq])))
            · exact Or.inr (Or.inr (Or.inl (by simp [sq])))
            · exact Or.inr (Or.inr (Or.inr (by simp [pow_succ, mul_assoc])))
          · rintro (hz1 | hzx | hzx2 | hzx3)
            · exact ⟨1, ⟨1, by simp [A], 1, by simp [A], mul_one 1⟩, 1, by simp [A], by simp [hz1]⟩
            · exact ⟨x, ⟨x, by simp [A], 1, by simp [A], mul_one x⟩, 1, by simp [A], by simp [hzx]⟩
            · exact ⟨x ^ 2, ⟨x, by simp [A], x, by simp [A], (sq x).symm⟩,
                1, by simp [A], by simp [hzx2]⟩
            · exact ⟨x ^ 2, ⟨x, by simp [A], x, by simp [A], (sq x).symm⟩,
                x, by simp [A], by rw [hzx3, ← pow_succ]⟩
        rw [hXset, reducedFinPowerMonoid_pair_mul_pair, ← pow_succ',
          show (2 + 1 : ℕ) = 3 from rfl]
      have hw2 := minimalAtomicFactorizations_of_len_two hX1 hXnot hA hB hAB_eq
      let w3 := FreeSemigroup.of A * FreeSemigroup.of A * FreeSemigroup.of A
      have hw3 : w3 ∈ minimalAtomicFactorizations (ReducedFinPowerMonoid H) X := by
        refine ⟨⟨hw2.1.1, fun c hc ↦ ?_, rfl⟩, fun w' hw' ⟨hlt, τ, hτ⟩ ↦ ?_⟩
        · simp only [w3, wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> exact hA
        · have hallA : ∀ c ∈ wordLetters w', c = A := by
            intro c hc
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
            have hassoc := hτ ⟨i, wordLength_eq_length_wordLetters w' ▸ hi⟩
            have heq := reducedFinPowerMonoid_twoSidedAssoc_iff_eq.mp hassoc
            have hmem3 : (wordLetters w3)[(τ ⟨i, wordLength_eq_length_wordLetters w' ▸ hi⟩).1] ∈
                wordLetters w3 := List.getElem_mem _
            simp only [w3, wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
              List.mem_cons, List.not_mem_nil, or_false] at hmem3
            rcases hmem3 with h | h | h <;> exact heq.trans h
          have hlen3 : wordLength w3 = 3 := rfl
          have hlen_pos := wordLength_pos w'
          rcases (by omega : wordLength w' = 1 ∨ wordLength w' = 2) with hlen1 | hlen2
          · have hsingle := freeSemigroup_eq_of_of_wordLength_eq_one w' hlen1
            have hhd : w'.head = A := hallA w'.head (by
              rw [hsingle]; exact List.mem_singleton.mpr rfl)
            have hevalA : A = X := by
              have := hw'.2.2
              rwa [hsingle, hhd, wordEval_of] at this
            have hx3mem : x ^ 3 ∈ (A : Set H) := by
              rw [hevalA]
              exact ReducedFinPowerMonoid.mem_mul.mpr
                ⟨x ^ 2, ReducedFinPowerMonoid.mem_mul.mpr
                  ⟨x, by simp [A], x, by simp [A], (sq x).symm⟩,
                 x, by simp [A], (pow_succ x 2).symm⟩
            rw [ReducedFinPowerMonoid.coe_pair] at hx3mem
            exact hx3 (by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx3mem ⊢
              tauto)
          · obtain ⟨a, b, rfl⟩ := freeSemigroup_eq_of_mul_of_of_wordLength_eq_two w' hlen2
            have ha : a = A := hallA a (by simp)
            have hb : b = A := hallA b (by simp)
            have hevalAA : A * A = X := by
              have := hw'.2.2
              simpa [ha, hb, wordEval_mul, wordEval_of] using this
            have hx3mem : x ^ 3 ∈ ((A * A : ReducedFinPowerMonoid H) : Set H) := by
              rw [hevalAA]
              exact ReducedFinPowerMonoid.mem_mul.mpr
                ⟨x ^ 2, ReducedFinPowerMonoid.mem_mul.mpr
                  ⟨x, by simp [A], x, by simp [A], (sq x).symm⟩,
                 x, by simp [A], (pow_succ x 2).symm⟩
            rw [reducedFinPowerMonoid_pair_sq] at hx3mem
            exact hx3 hx3mem
      obtain ⟨hlen_eq, _, _⟩ := humf.minimalAtomicFactorizationEquiv X hw2.1.1 _ hw2 _ hw3
      have h2 : wordLength (FreeSemigroup.of A * FreeSemigroup.of B) = 2 := rfl
      have h3 : wordLength w3 = 3 := rfl
      omega
  · intro _
    have hsub : Subsingleton (ReducedFinPowerMonoid H) := by
      refine ⟨fun X Y ↦ ReducedFinPowerMonoid.ext fun x ↦ ?_⟩
      simp [Subsingleton.elim x 1, X.one_mem, Y.one_mem]
    refine
      { atomicFactorizations_nonempty := fun X hX ↦ False.elim (hX (by
          rw [Subsingleton.elim X 1]
          exact twoSidedDvd_refl 1))
        minimalAtomicFactorizationEquiv := fun X hX ↦ False.elim (hX (by
          rw [Subsingleton.elim X 1]
          exact twoSidedDvd_refl 1)) }

end Theorem417i

/-! ### Theorem 4.17(ii) (`thm:PMs-minimal-factorizations(ii)`) -/

section Theorem417ii

private lemma reducedFinPowerMonoid_isAtomicHmFMonoid_of_group_card_three
    (H : Type*) [Group H] (hcard : Nat.card H = 3) :
    IsAtomicHmFMonoid (ReducedFinPowerMonoid H) := by
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype H := Fintype.ofFinite H
  have hcardF : Fintype.card H = 3 := by rwa [← Nat.card_eq_fintype_card]
  have : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g, hg1⟩ := exists_ne (1 : H)
  have hg3 : g ^ 3 = 1 := by rw [← hcardF]; exact pow_card_eq_one
  have hg2_1 : g ^ 2 ≠ 1 := fun h1 ↦ by
    have hord : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one h1
    have hord3 : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one hg3
    have hord1 : orderOf g = 1 := Nat.eq_one_of_dvd_coprimes (by decide) hord hord3
    exact hg1 (orderOf_eq_one_iff.mp hord1)
  have hg2_g : g ^ 2 ≠ g := fun h2 ↦ hg1 (by
    calc g = g ^ 2 * g⁻¹ := by rw [sq, mul_inv_cancel_right]
      _ = g * g⁻¹ := by rw [h2]
      _ = 1 := mul_inv_cancel g)
  have huniv : (Set.univ : Set H) = {1, g, g ^ 2} := by
    have hsub : ({1, g, g ^ 2} : Set H) ⊆ Set.univ := Set.subset_univ _
    have hcard3 : ({1, g, g ^ 2} : Set H).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
      · simp [hg2_g.symm]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hg1.symm, hg2_1.symm⟩
    exact (Set.eq_of_subset_of_ncard_le hsub (by
      rw [Set.ncard_univ, hcard, hcard3])).symm
  let A := ReducedFinPowerMonoid.pair g
  let B := ReducedFinPowerMonoid.pair (g ^ 2)
  have hA : Irreducible A := reducedFinPowerMonoid_pair_irreducible_of_sq_ne hg1 hg2_1 hg2_g
  have hB : Irreducible B := by
    have hq1 : (g ^ 2) ^ 2 ≠ 1 := by
      have : (g ^ 2) ^ 2 = g := by
        calc (g ^ 2) ^ 2 = g ^ 3 * g := by
              rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, pow_one]
          _ = g := by rw [hg3, one_mul]
      rw [this]; exact hg1
    have hqg : (g ^ 2) ^ 2 ≠ g ^ 2 := by
      have : (g ^ 2) ^ 2 = g := by
        calc (g ^ 2) ^ 2 = g ^ 3 * g := by
              rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, pow_one]
          _ = g := by rw [hg3, one_mul]
      rw [this]; exact hg2_g.symm
    exact reducedFinPowerMonoid_pair_irreducible_of_sq_ne hg2_1 hq1 hqg
  have hAB_ne : A ≠ B := fun h ↦ hg2_g (ReducedFinPowerMonoid.pair_inj.mp h).symm
  let U : ReducedFinPowerMonoid H := ⟨{1, g, g ^ 2}, by simp, Set.mem_insert 1 _⟩
  have hmul_U : ∀ C D : ReducedFinPowerMonoid H, (C = A ∨ C = B) → (D = A ∨ D = B) → C * D = U := by
    intro C D hC hD
    apply SetLike.coe_injective
    change ((C * D : ReducedFinPowerMonoid H) : Set H) = ({1, g, g ^ 2} : Set H)
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
    · rw [reducedFinPowerMonoid_pair_sq]
    · rw [reducedFinPowerMonoid_pair_mul_pair, ← pow_succ', hg3]
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [reducedFinPowerMonoid_pair_mul_pair, ← pow_succ, hg3]
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [reducedFinPowerMonoid_pair_sq]
      have hq : (g ^ 2) ^ 2 = g := by
        calc (g ^ 2) ^ 2 = g ^ 3 * g := by
              rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, pow_one]
          _ = g := by rw [hg3, one_mul]
      rw [hq]
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hclass : ∀ X : ReducedFinPowerMonoid H, X = 1 ∨ X = A ∨ X = B ∨ X = U := by
    intro X
    have hXsub : (X : Set H) ⊆ {1, g, g ^ 2} := huniv ▸ Set.subset_univ _
    by_cases hgX : g ∈ X <;> by_cases hg2X : g ^ 2 ∈ X
    · right; right; right
      apply ReducedFinPowerMonoid.ext; intro z
      refine ⟨fun hz ↦ hXsub hz, fun hz ↦ ?_⟩
      rcases hz with rfl | rfl | rfl
      · exact X.one_mem
      · exact hgX
      · exact hg2X
    · right; left
      apply ReducedFinPowerMonoid.ext; intro z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have := hXsub hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        rcases this with rfl | rfl | rfl
        · exact ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inl rfl)
        · exact ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inr rfl)
        · exact False.elim (hg2X hz)
      · rcases ReducedFinPowerMonoid.mem_pair_iff.mp hz with rfl | rfl
        · exact X.one_mem
        · exact hgX
    · right; right; left
      apply ReducedFinPowerMonoid.ext; intro z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have := hXsub hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        rcases this with rfl | rfl | rfl
        · exact ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inl rfl)
        · exact False.elim (hgX hz)
        · exact ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inr rfl)
      · rcases ReducedFinPowerMonoid.mem_pair_iff.mp hz with rfl | rfl
        · exact X.one_mem
        · exact hg2X
    · left
      apply ReducedFinPowerMonoid.ext; intro z
      refine ⟨fun hz ↦ ?_, fun hz ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hz) ▸ X.one_mem⟩
      have := hXsub hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with rfl | rfl | rfl
      · exact ReducedFinPowerMonoid.mem_one_iff.mpr rfl
      · exact False.elim (hgX hz)
      · exact False.elim (hg2X hz)
  have hU_notAtom : ¬Irreducible U := fun hirr ↦ by
    rcases hirr.isUnit_or_isUnit (hmul_U A A (Or.inl rfl) (Or.inl rfl)).symm with hu | hu <;>
      exact hA.not_isUnit hu
  have hAtom_cases : ∀ C : ReducedFinPowerMonoid H, Irreducible C → C = A ∨ C = B := by
    intro C hC
    rcases hclass C with rfl | rfl | rfl | rfl
    · exact False.elim (hC.not_isUnit isUnit_one)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hU_notAtom hC)
  refine
    { atomicFactorizations_nonempty := fun X hX ↦ ?_
      subsingleton_minimalAtomicLengthSet := fun X ↦ ?_ }
  · have hX1 : X ≠ 1 := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mp hX
    rcases hclass X with rfl | rfl | rfl | rfl
    · exact False.elim (hX1 rfl)
    · exact ⟨FreeSemigroup.of A, hX, fun c hc ↦ by
        simp only [wordLetters_of, List.mem_singleton] at hc; exact hc ▸ hA, rfl⟩
    · exact ⟨FreeSemigroup.of B, hX, fun c hc ↦ by
        simp only [wordLetters_of, List.mem_singleton] at hc; exact hc ▸ hB, rfl⟩
    · exact ⟨FreeSemigroup.of A * FreeSemigroup.of A, hX,
        fun c hc ↦ by
          simp only [wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> exact hA,
        hmul_U A A (Or.inl rfl) (Or.inl rfl)⟩
  · classical
    rcases hclass X with rfl | rfl | rfl | rfl
    · simp [minimalAtomicLengthSet_def]
    · have hA1 : A ≠ 1 := fun h1 ↦ hg1 (ReducedFinPowerMonoid.pair_eq_one_iff.mp h1)
      rw [minimalAtomicLengthSet_def, ite_eq_right hA1]
      rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
      have hlen1 : ∀ w ∈ minimalAtomicFactorizations (ReducedFinPowerMonoid H) A,
          wordLength w = 1 := by
        intro w hw
        by_contra hne1
        have hpos := wordLength_pos w
        have hlt : wordLength (FreeSemigroup.of A) < wordLength w := by
          have : wordLength (FreeSemigroup.of A) = 1 := rfl; omega
        refine hw.2 (FreeSemigroup.of A)
          ⟨hw.1.1, fun c hc ↦ by
            simp only [wordLetters_of, List.mem_singleton] at hc; exact hc ▸ hA, rfl⟩
          ⟨hlt, ⟨fun _ ↦ ⟨0, hpos⟩, fun _ _ _ ↦ Fin.ext (by
            have : wordLength (FreeSemigroup.of A) = 1 := rfl; omega)⟩, fun i ↦ ?_⟩
        have hi0 : i.1 = 0 := by
          have hi := i.2; have : wordLength (FreeSemigroup.of A) = 1 := rfl; omega
        have hlA : (wordLetters (FreeSemigroup.of A))[i.1] = A := by simp [hi0]
        change TwoSidedAssoc (ReducedFinPowerMonoid H)
          (wordLetters (FreeSemigroup.of A))[i.1] (wordLetters w)[0]
        rw [hlA]
        have h0mem : (wordLetters w)[0] ∈ wordLetters w := List.getElem_mem _
        rcases hAtom_cases _ (hw.1.2.1 _ h0mem) with heq | heq <;> rw [heq]
        · exact twoSidedAssoc_refl A
        · exfalso
          have hsub : (B : Set H) ⊆ (A : Set H) := by
            rw [← heq]
            obtain ⟨a, tl, ha⟩ : ∃ a tl, wordLetters w = a :: tl :=
              ⟨w.head, w.tail, by cases w; rfl⟩
            have heval : (wordLetters w).prod = A := by
              rw [← wordEval_eq_prod_wordLetters, hw.1.2.2]
            have ha_eq : (wordLetters w)[0] = a := by simp [ha]
            rw [ha_eq]
            exact reducedFinPowerMonoid_subset_of_twoSidedDvd
              ⟨1, tl.prod, by rw [← heval, ha, List.prod_cons, one_mul]⟩
          have hg2mem : g ^ 2 ∈ (A : Set H) := hsub (by simp [B])
          rw [ReducedFinPowerMonoid.coe_pair] at hg2mem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg2mem
          tauto
      rw [hlen1 w₁ hw₁, hlen1 w₂ hw₂]
    · have hB1 : B ≠ 1 := fun h1 ↦ hg2_1 (ReducedFinPowerMonoid.pair_eq_one_iff.mp h1)
      rw [minimalAtomicLengthSet_def, ite_eq_right hB1]
      rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
      have hlen1 : ∀ w ∈ minimalAtomicFactorizations (ReducedFinPowerMonoid H) B,
          wordLength w = 1 := by
        intro w hw
        by_contra hne1
        have hpos := wordLength_pos w
        have hlt : wordLength (FreeSemigroup.of B) < wordLength w := by
          have : wordLength (FreeSemigroup.of B) = 1 := rfl; omega
        refine hw.2 (FreeSemigroup.of B)
          ⟨hw.1.1, fun c hc ↦ by
            simp only [wordLetters_of, List.mem_singleton] at hc; exact hc ▸ hB, rfl⟩
          ⟨hlt, ⟨fun _ ↦ ⟨0, hpos⟩, fun _ _ _ ↦ Fin.ext (by
            have : wordLength (FreeSemigroup.of B) = 1 := rfl; omega)⟩, fun i ↦ ?_⟩
        have hi0 : i.1 = 0 := by
          have hi := i.2; have : wordLength (FreeSemigroup.of B) = 1 := rfl; omega
        have hlB : (wordLetters (FreeSemigroup.of B))[i.1] = B := by simp [hi0]
        change TwoSidedAssoc (ReducedFinPowerMonoid H)
          (wordLetters (FreeSemigroup.of B))[i.1] (wordLetters w)[0]
        rw [hlB]
        have h0mem : (wordLetters w)[0] ∈ wordLetters w := List.getElem_mem _
        rcases hAtom_cases _ (hw.1.2.1 _ h0mem) with heq | heq <;> rw [heq]
        · exfalso
          have hsub : (A : Set H) ⊆ (B : Set H) := by
            rw [← heq]
            obtain ⟨a, tl, ha⟩ : ∃ a tl, wordLetters w = a :: tl :=
              ⟨w.head, w.tail, by cases w; rfl⟩
            have heval : (wordLetters w).prod = B := by
              rw [← wordEval_eq_prod_wordLetters, hw.1.2.2]
            have ha_eq : (wordLetters w)[0] = a := by simp [ha]
            rw [ha_eq]
            exact reducedFinPowerMonoid_subset_of_twoSidedDvd
              ⟨1, tl.prod, by rw [← heval, ha, List.prod_cons, one_mul]⟩
          have hgmem : g ∈ (B : Set H) := hsub (by simp [A])
          rw [ReducedFinPowerMonoid.coe_pair] at hgmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgmem
          tauto
        · exact twoSidedAssoc_refl B
      rw [hlen1 w₁ hw₁, hlen1 w₂ hw₂]
    · have hU1 : U ≠ 1 := fun h1 ↦ by
        have hgmem : g ∈ (1 : ReducedFinPowerMonoid H) :=
          h1 ▸ (by change g ∈ ({1, g, g ^ 2} : Set H); simp)
        exact hg1 (ReducedFinPowerMonoid.mem_one_iff.mp hgmem)
      rw [minimalAtomicLengthSet_def, ite_eq_right hU1]
      rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
      have hlen2 : ∀ w ∈ minimalAtomicFactorizations (ReducedFinPowerMonoid H) U,
          wordLength w = 2 := by
        intro w hw
        have hpos := wordLength_pos w
        have hne1 : wordLength w ≠ 1 := fun h1 ↦ by
          have hsingle := freeSemigroup_eq_of_of_wordLength_eq_one w h1
          have heval := hw.1.2.2
          rw [hsingle, wordEval_of] at heval
          exact hU_notAtom (heval ▸ hw.1.2.1 w.head (by
            rw [hsingle]; exact List.mem_singleton.mpr rfl))
        by_contra hne2
        have hge3 : 3 ≤ wordLength w := by omega
        have hw_len1 : 1 < (wordLetters w).length := by
          rw [← wordLength_eq_length_wordLetters]; omega
        let c₀ := (wordLetters w)[0]
        let c₁ := (wordLetters w)[1]'hw_len1
        let w' := FreeSemigroup.of c₀ * FreeSemigroup.of c₁
        have hc₀ : c₀ = A ∨ c₀ = B := hAtom_cases c₀ (hw.1.2.1 c₀ (List.getElem_mem _))
        have hc₁ : c₁ = A ∨ c₁ = B := hAtom_cases c₁ (hw.1.2.1 c₁ (List.getElem_mem _))
        refine hw.2 w'
          ⟨hw.1.1, fun c hc ↦ by
            simp only [w', wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact hw.1.2.1 c₀ (List.getElem_mem _)
            · exact hw.1.2.1 c₁ (List.getElem_mem _),
           hmul_U c₀ c₁ hc₀ hc₁⟩
          ⟨by have : wordLength w' = 2 := rfl; omega,
           ⟨fun i ↦ ⟨i.1, by have hi := i.2; have : wordLength w' = 2 := rfl; omega⟩,
            fun i j h ↦ Fin.ext (Fin.mk.inj h)⟩,
           fun i ↦ ?_⟩
        have hlen_w' : wordLength w' = 2 := rfl
        have hi2 : i.1 < 2 := hlen_w' ▸ i.2
        have h0lt' : 0 < (wordLetters w').length := by
          rw [← wordLength_eq_length_wordLetters]; omega
        have h1lt' : 1 < (wordLetters w').length := by
          rw [← wordLength_eq_length_wordLetters]; omega
        rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hiv | hiv
        · have hi0 : (wordLetters w')[i.1] = c₀ := by
            have h0 : (wordLetters w')[i.1] = (wordLetters w')[0]'h0lt' := by congr 1
            exact h0.trans rfl
          have hiw : (wordLetters w)[i.1]'(by
              rw [← wordLength_eq_length_wordLetters]; omega) = c₀ := by congr 1
          change TwoSidedAssoc (ReducedFinPowerMonoid H) (wordLetters w')[i.1]
            ((wordLetters w)[i.1]'(by rw [← wordLength_eq_length_wordLetters]; omega))
          rw [hi0, hiw]; exact twoSidedAssoc_refl c₀
        · have hi1 : (wordLetters w')[i.1] = c₁ := by
            have h1 : (wordLetters w')[i.1] = (wordLetters w')[1]'h1lt' := by congr 1
            exact h1.trans rfl
          have hiw : (wordLetters w)[i.1]'(by
              rw [← wordLength_eq_length_wordLetters]; omega) = c₁ := by congr 1
          change TwoSidedAssoc (ReducedFinPowerMonoid H) (wordLetters w')[i.1]
            ((wordLetters w)[i.1]'(by rw [← wordLength_eq_length_wordLetters]; omega))
          rw [hi1, hiw]; exact twoSidedAssoc_refl c₁
      rw [hlen2 w₁ hw₁, hlen2 w₂ hw₂]

private lemma reducedFinPowerMonoid_cube_eq_one_of_isAtomicHmFMonoid
    {H : Type*} [Monoid H] (hhmf : IsAtomicHmFMonoid (ReducedFinPowerMonoid H))
    {y : H} (hy : y ≠ 1) : y ^ 3 = 1 := by
        obtain ⟨hsq1, hsqy⟩ :=
          sq_ne_of_isAtomicMonoid_reducedFinPowerMonoid hhmf.toIsAtomicMonoid hy
        obtain ⟨hq1, hqy⟩ :=
          sq_ne_of_isAtomicMonoid_reducedFinPowerMonoid hhmf.toIsAtomicMonoid hsq1
        let A := ReducedFinPowerMonoid.pair y
        let B := ReducedFinPowerMonoid.pair (y ^ 2)
        have hA : Irreducible A := reducedFinPowerMonoid_pair_irreducible_of_sq_ne hy hsq1 hsqy
        have hB : Irreducible B := reducedFinPowerMonoid_pair_irreducible_of_sq_ne hsq1 hq1 hqy
        by_contra hy3
        let X := A * A * A
        have hX1 : X ≠ 1 := fun h1 ↦ by
          have hmem : y ∈ (1 : ReducedFinPowerMonoid H) := by
            rw [← h1]
            exact ReducedFinPowerMonoid.mem_mul.mpr
              ⟨y, ReducedFinPowerMonoid.mem_mul.mpr ⟨y, by simp [A], 1, by simp [A], mul_one y⟩,
               1, by simp [A], mul_one y⟩
          exact hy (ReducedFinPowerMonoid.mem_one_iff.mp hmem)
        have hXnot : ¬Irreducible X := fun hirr ↦ by
          rcases hirr.isUnit_or_isUnit (rfl : X = (A * A) * A) with hu | hu
          · have hAA1 : A * A = 1 := reducedFinPowerMonoid_isUnit_iff_eq_one.mp hu
            have hymem : y ∈ (1 : ReducedFinPowerMonoid H) := by
              rw [← hAA1]
              change y ∈ ((A * A : ReducedFinPowerMonoid H) : Set H)
              rw [reducedFinPowerMonoid_pair_sq]; simp
            exact hy (ReducedFinPowerMonoid.mem_one_iff.mp hymem)
          · exact hA.not_isUnit hu
        have hy3_not : y ^ 3 ∉ ({1, y, y ^ 2} : Set H) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro (h1 | h2 | h3)
          · exact hy3 h1
          · have : (y ^ 2) ^ 2 = y ^ 2 := by
              calc (y ^ 2) ^ 2 = y ^ 3 * y := by
                    rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, pow_one]
                _ = y * y := by rw [h2]
                _ = y ^ 2 := (sq y).symm
            exact hqy this
          · have : (y ^ 2) ^ 2 = y ^ 2 := by
              calc (y ^ 2) ^ 2 = y ^ 3 * y := by
                    rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, pow_one]
                _ = y ^ 2 * y := by rw [h3]
                _ = y ^ 3 := (pow_succ y 2).symm
                _ = y ^ 2 := h3
            exact hqy this
        have hAB_eq : A * B = X := by
          apply SetLike.coe_injective
          have hXset : (X : Set H) = {1, y, y ^ 2, y ^ 3} := by
            ext z
            simp only [X, ReducedFinPowerMonoid.coe_mul, Set.mem_mul,
              Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, t, ht, rfl⟩
              change u ∈ ({1, y} : Set H) at hu
              change v ∈ ({1, y} : Set H) at hv
              change t ∈ ({1, y} : Set H) at ht
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ht
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases ht with rfl | rfl
              · exact Or.inl (by simp)
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inr (Or.inl (by simp [sq])))
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inr (Or.inl (by simp [sq])))
              · exact Or.inr (Or.inr (Or.inl (by simp [sq])))
              · exact Or.inr (Or.inr (Or.inr (by simp [pow_succ, mul_assoc])))
            · rintro (hz1 | hzy | hzy2 | hzy3)
              · exact ⟨1, ⟨1, by simp [A], 1, by simp [A], mul_one 1⟩, 1, by simp [A],
                  by simp [hz1]⟩
              · exact ⟨y, ⟨y, by simp [A], 1, by simp [A], mul_one y⟩, 1, by simp [A],
                  by simp [hzy]⟩
              · exact ⟨y ^ 2, ⟨y, by simp [A], y, by simp [A], (sq y).symm⟩,
                  1, by simp [A], by simp [hzy2]⟩
              · exact ⟨y ^ 2, ⟨y, by simp [A], y, by simp [A], (sq y).symm⟩,
                  y, by simp [A], by rw [hzy3, ← pow_succ]⟩
          rw [hXset, reducedFinPowerMonoid_pair_mul_pair, ← pow_succ',
            show (2 + 1 : ℕ) = 3 from rfl]
        have hw2 := minimalAtomicFactorizations_of_len_two hX1 hXnot hA hB hAB_eq
        let w3 := FreeSemigroup.of A * FreeSemigroup.of A * FreeSemigroup.of A
        have hw3 : w3 ∈ minimalAtomicFactorizations (ReducedFinPowerMonoid H) X := by
          refine ⟨⟨hw2.1.1, fun c hc ↦ ?_, rfl⟩, fun w' hw' ⟨hlt, τ, hτ⟩ ↦ ?_⟩
          · simp only [w3, wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl <;> exact hA
          · have hallA : ∀ c ∈ wordLetters w', c = A := by
              intro c hc
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
              have hassoc := hτ ⟨i, wordLength_eq_length_wordLetters w' ▸ hi⟩
              have heq := reducedFinPowerMonoid_twoSidedAssoc_iff_eq.mp hassoc
              have hmem3 : (wordLetters w3)[(τ ⟨i, wordLength_eq_length_wordLetters w' ▸ hi⟩).1] ∈
                  wordLetters w3 := List.getElem_mem _
              simp only [w3, wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
                List.mem_cons, List.not_mem_nil, or_false] at hmem3
              rcases hmem3 with h | h | h <;> exact heq.trans h
            have hlen3 : wordLength w3 = 3 := rfl
            have hlen_pos := wordLength_pos w'
            rcases (by omega : wordLength w' = 1 ∨ wordLength w' = 2) with hlen1 | hlen2
            · have hsingle := freeSemigroup_eq_of_of_wordLength_eq_one w' hlen1
              have hhd : w'.head = A := hallA w'.head (by
                rw [hsingle]; exact List.mem_singleton.mpr rfl)
              have hevalA : A = X := by
                have := hw'.2.2
                rwa [hsingle, hhd, wordEval_of] at this
              have hy3mem : y ^ 3 ∈ (A : Set H) := by
                rw [hevalA]
                exact ReducedFinPowerMonoid.mem_mul.mpr
                  ⟨y ^ 2, ReducedFinPowerMonoid.mem_mul.mpr
                    ⟨y, by simp [A], y, by simp [A], (sq y).symm⟩,
                   y, by simp [A], (pow_succ y 2).symm⟩
              rw [ReducedFinPowerMonoid.coe_pair] at hy3mem
              exact hy3_not (by
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy3mem ⊢; tauto)
            · obtain ⟨a, b, rfl⟩ := freeSemigroup_eq_of_mul_of_of_wordLength_eq_two w' hlen2
              have ha : a = A := hallA a (by simp)
              have hb : b = A := hallA b (by simp)
              have hevalAA : A * A = X := by
                have := hw'.2.2
                simpa [ha, hb, wordEval_mul, wordEval_of] using this
              have hy3mem : y ^ 3 ∈ ((A * A : ReducedFinPowerMonoid H) : Set H) := by
                rw [hevalAA]
                exact ReducedFinPowerMonoid.mem_mul.mpr
                  ⟨y ^ 2, ReducedFinPowerMonoid.mem_mul.mpr
                    ⟨y, by simp [A], y, by simp [A], (sq y).symm⟩,
                   y, by simp [A], (pow_succ y 2).symm⟩
              rw [reducedFinPowerMonoid_pair_sq] at hy3mem
              exact hy3_not hy3mem
        have hlen2_mem : 2 ∈ minimalAtomicLengthSet (ReducedFinPowerMonoid H) X := by
          classical
          rw [minimalAtomicLengthSet_def, ite_eq_right hX1]
          exact ⟨_, hw2, rfl⟩
        have hlen3_mem : 3 ∈ minimalAtomicLengthSet (ReducedFinPowerMonoid H) X := by
          classical
          rw [minimalAtomicLengthSet_def, ite_eq_right hX1]
          exact ⟨w3, hw3, rfl⟩
        exact absurd (hhmf.subsingleton_minimalAtomicLengthSet X hlen2_mem hlen3_mem) (by decide)

private lemma reducedFinPowerMonoid_card_eq_three_of_isAtomicHmFMonoid
    {H : Type*} [grp : Group H] (hhmf : IsAtomicHmFMonoid (ReducedFinPowerMonoid H))
    (hexp3 : ∀ g : H, g ^ 3 = 1) {x : H} (hx : x ≠ 1) :
    Nat.card H = 3 := by
      have hall : ∀ z : H, z ∈ ({1, x, x ^ 2} : Set H) := by
        intro z
        by_contra hz
        obtain ⟨a, b, ha1, hb_not, hcomm⟩ :=
          @exists_commuting_pair_of_exponent_three H grp hexp3 x z hx hz
        have ha3 : a ^ 3 = 1 := hexp3 a
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb_not
        obtain ⟨hb1, hba, hba2⟩ := hb_not
        have hb3 : b ^ 3 = 1 := hexp3 b
        obtain ⟨ha2_1, ha2_a⟩ :=
          sq_ne_of_isAtomicMonoid_reducedFinPowerMonoid hhmf.toIsAtomicMonoid ha1
        obtain ⟨hb2_1, hb2_b⟩ :=
          sq_ne_of_isAtomicMonoid_reducedFinPowerMonoid hhmf.toIsAtomicMonoid hb1
        have ha_mul_a2 : a * a ^ 2 = 1 := by rw [← pow_succ', ha3]
        have ha2_mul_a : a ^ 2 * a = 1 := by rw [← pow_succ, ha3]
        have ha2_sq : a ^ 2 * a ^ 2 = a := by
          calc a ^ 2 * a ^ 2 = (a ^ 2 * a) * a := by rw [sq a, ← mul_assoc]
            _ = a := by rw [ha2_mul_a, one_mul]
        have hb_mul_b2 : b * b ^ 2 = 1 := by rw [← pow_succ', hb3]
        have hb2_mul_b : b ^ 2 * b = 1 := by rw [← pow_succ, hb3]
        have hb2_sq : b ^ 2 * b ^ 2 = b := by
          calc b ^ 2 * b ^ 2 = (b ^ 2 * b) * b := by rw [sq b, ← mul_assoc]
            _ = b := by rw [hb2_mul_b, one_mul]
        have hab_ne_a : ∀ (u v : H), u ∈ ({a, a ^ 2} : Set H) → v ∈ ({b, b ^ 2} : Set H) →
            u * v ∉ ({1, a, a ^ 2} : Set H) := by
          intro u v hu hv huv
          have hv_in : v ∈ ({1, a, a ^ 2} : Set H) := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
            rcases hu with hua | hua2
            · rw [hua] at huv
              have : v = a ^ 2 * (a * v) := by rw [← mul_assoc, ha2_mul_a, one_mul]
              rw [this]
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huv ⊢
              rcases huv with h | h | h
              · rw [h, mul_one]; exact Or.inr (Or.inr rfl)
              · rw [h, ha2_mul_a]; exact Or.inl rfl
              · rw [h, ha2_sq]; exact Or.inr (Or.inl rfl)
            · rw [hua2] at huv
              have : v = a * (a ^ 2 * v) := by rw [← mul_assoc, ha_mul_a2, one_mul]
              rw [this]
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huv ⊢
              rcases huv with h | h | h
              · rw [h, mul_one]; exact Or.inr (Or.inl rfl)
              · rw [h, ← sq]; exact Or.inr (Or.inr rfl)
              · rw [h, ha_mul_a2]; exact Or.inl rfl
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          rcases hv with hvb | hvb2
          · rw [hvb] at hv_in
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_in; tauto
          · rw [hvb2] at hv_in
            have hb_in : b ∈ ({1, a, a ^ 2} : Set H) := by
              rw [← hb2_sq]
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_in ⊢
              rcases hv_in with h | h | h
              · rw [h, mul_one]; exact Or.inl rfl
              · rw [h, ← sq]; exact Or.inr (Or.inr rfl)
              · rw [h, ha2_sq]; exact Or.inr (Or.inl rfl)
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb_in; tauto
        let Pa := ReducedFinPowerMonoid.pair a
        let Pb := ReducedFinPowerMonoid.pair b
        let Q₁ : ReducedFinPowerMonoid H := ⟨{1, a, b}, by simp, Set.mem_insert 1 _⟩
        let Q₂ : ReducedFinPowerMonoid H := ⟨{1, a ^ 2, b ^ 2}, by simp, Set.mem_insert 1 _⟩
        have hPa_irr : Irreducible Pa :=
          reducedFinPowerMonoid_pair_irreducible_of_sq_ne ha1 ha2_1 ha2_a
        have hPb_irr : Irreducible Pb :=
          reducedFinPowerMonoid_pair_irreducible_of_sq_ne hb1 hb2_1 hb2_b
        have hQ₁_irr : Irreducible Q₁ := by
          have hQ₁_ne1 : Q₁ ≠ 1 := fun h1 ↦ by
            have hbmem : b ∈ (1 : ReducedFinPowerMonoid H) :=
              h1 ▸ (by change b ∈ ({1, a, b} : Set H); simp)
            exact hb1 (ReducedFinPowerMonoid.mem_one_iff.mp hbmem)
          refine ⟨fun hu ↦ hQ₁_ne1 (reducedFinPowerMonoid_isUnit_iff_eq_one.mp hu),
            fun {U V} hUV ↦ ?_⟩
          by_contra hboth; push Not at hboth
          have hU1 : U ≠ 1 := fun h1 ↦ hboth.1 (h1 ▸ isUnit_one)
          have hV1 : V ≠ 1 := fun h1 ↦ hboth.2 (h1 ▸ isUnit_one)
          have hUsub : (U : Set H) ⊆ {1, a, b} :=
            reducedFinPowerMonoid_subset_of_twoSidedDvd
              ⟨1, V, hUV.trans (congrArg (· * V) (one_mul U).symm)⟩
          have hVsub : (V : Set H) ⊆ {1, a, b} :=
            reducedFinPowerMonoid_subset_of_twoSidedDvd ⟨U, 1, hUV.trans (mul_one _).symm⟩
          obtain ⟨u, huU, hu1⟩ : ∃ u ∈ U, u ≠ 1 := by
            by_contra hall1; push Not at hall1
            exact hU1 (ReducedFinPowerMonoid.ext fun w ↦
              ⟨fun hw ↦ ReducedFinPowerMonoid.mem_one_iff.mpr (hall1 w hw),
               fun hw ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hw) ▸ U.one_mem⟩)
          obtain ⟨v, hvV, hv1⟩ : ∃ v ∈ V, v ≠ 1 := by
            by_contra hall1; push Not at hall1
            exact hV1 (ReducedFinPowerMonoid.ext fun w ↦
              ⟨fun hw ↦ ReducedFinPowerMonoid.mem_one_iff.mpr (hall1 w hw),
               fun hw ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hw) ▸ V.one_mem⟩)
          have huv_mem : u * v ∈ ({1, a, b} : Set H) := by
            have hmem : u * v ∈ (Q₁ : Set H) :=
              hUV ▸ ReducedFinPowerMonoid.mem_mul.mpr ⟨u, huU, v, hvV, rfl⟩
            exact hmem
          have hu_c : u = a ∨ u = b := by
            have := hUsub huU; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; tauto
          have hv_c : v = a ∨ v = b := by
            have := hVsub hvV; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; tauto
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huv_mem
          rcases hu_c with hua | hub <;> rcases hv_c with hva | hvb
          · rw [hua, hva, ← sq] at huv_mem
            rcases huv_mem with h | h | h
            exacts [ha2_1 h, ha2_a h, hba2 h.symm]
          · rw [hua, hvb] at huv_mem
            refine hab_ne_a a b (Or.inl rfl) (Or.inl rfl) ?_
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            rcases huv_mem with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exfalso; exact ha1 (by
                calc a = a * (b * b ^ 2) := by rw [hb_mul_b2, mul_one]
                  _ = (a * b) * b ^ 2 := (mul_assoc _ _ _).symm
                  _ = b * b ^ 2 := by rw [h]
                  _ = 1 := hb_mul_b2)
          · rw [hub, hva, ← hcomm] at huv_mem
            refine hab_ne_a a b (Or.inl rfl) (Or.inl rfl) ?_
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            rcases huv_mem with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exfalso; exact ha1 (by
                calc a = a * (b * b ^ 2) := by rw [hb_mul_b2, mul_one]
                  _ = (a * b) * b ^ 2 := (mul_assoc _ _ _).symm
                  _ = b * b ^ 2 := by rw [h]
                  _ = 1 := hb_mul_b2)
          · rw [hub, hvb, ← sq] at huv_mem
            rcases huv_mem with h | h | h
            · exact hb2_1 h
            · exact hab_ne_a a b (Or.inl rfl) (Or.inl rfl)
                (by rw [← h, hb2_mul_b]; exact Or.inl rfl)
            · exact hb2_b h
        have hQ₂_irr : Irreducible Q₂ := by
          have hQ₂_ne1 : Q₂ ≠ 1 := fun h1 ↦ by
            have hbmem : b ^ 2 ∈ (1 : ReducedFinPowerMonoid H) :=
              h1 ▸ (by change b ^ 2 ∈ ({1, a ^ 2, b ^ 2} : Set H); simp)
            exact hb2_1 (ReducedFinPowerMonoid.mem_one_iff.mp hbmem)
          refine ⟨fun hu ↦ hQ₂_ne1 (reducedFinPowerMonoid_isUnit_iff_eq_one.mp hu),
            fun {U V} hUV ↦ ?_⟩
          by_contra hboth; push Not at hboth
          have hU1 : U ≠ 1 := fun h1 ↦ hboth.1 (h1 ▸ isUnit_one)
          have hV1 : V ≠ 1 := fun h1 ↦ hboth.2 (h1 ▸ isUnit_one)
          have hUsub : (U : Set H) ⊆ {1, a ^ 2, b ^ 2} :=
            reducedFinPowerMonoid_subset_of_twoSidedDvd
              ⟨1, V, hUV.trans (congrArg (· * V) (one_mul U).symm)⟩
          have hVsub : (V : Set H) ⊆ {1, a ^ 2, b ^ 2} :=
            reducedFinPowerMonoid_subset_of_twoSidedDvd ⟨U, 1, hUV.trans (mul_one _).symm⟩
          obtain ⟨u, huU, hu1⟩ : ∃ u ∈ U, u ≠ 1 := by
            by_contra hall1; push Not at hall1
            exact hU1 (ReducedFinPowerMonoid.ext fun w ↦
              ⟨fun hw ↦ ReducedFinPowerMonoid.mem_one_iff.mpr (hall1 w hw),
               fun hw ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hw) ▸ U.one_mem⟩)
          obtain ⟨v, hvV, hv1⟩ : ∃ v ∈ V, v ≠ 1 := by
            by_contra hall1; push Not at hall1
            exact hV1 (ReducedFinPowerMonoid.ext fun w ↦
              ⟨fun hw ↦ ReducedFinPowerMonoid.mem_one_iff.mpr (hall1 w hw),
               fun hw ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hw) ▸ V.one_mem⟩)
          have huv_mem : u * v ∈ ({1, a ^ 2, b ^ 2} : Set H) := by
            have hmem : u * v ∈ (Q₂ : Set H) :=
              hUV ▸ ReducedFinPowerMonoid.mem_mul.mpr ⟨u, huU, v, hvV, rfl⟩
            exact hmem
          have hu_c : u = a ^ 2 ∨ u = b ^ 2 := by
            have := hUsub huU; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; tauto
          have hv_c : v = a ^ 2 ∨ v = b ^ 2 := by
            have := hVsub hvV; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; tauto
          have hcomm2 : a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2 := by
            calc a ^ 2 * b ^ 2 = (a * a) * (b * b) := by simp [sq]
              _ = a * ((a * b) * b) := by simp [mul_assoc]
              _ = a * ((b * a) * b) := by rw [hcomm]
              _ = a * (b * (a * b)) := by simp [mul_assoc]
              _ = a * (b * (b * a)) := by rw [hcomm]
              _ = (a * b) * (b * a) := by simp [mul_assoc]
              _ = (b * a) * (b * a) := by rw [hcomm]
              _ = b * (a * (b * a)) := by simp [mul_assoc]
              _ = b * ((a * b) * a) := by simp [mul_assoc]
              _ = b * ((b * a) * a) := by rw [hcomm]
              _ = (b * b) * (a * a) := by simp [mul_assoc]
              _ = b ^ 2 * a ^ 2 := by simp [sq]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huv_mem
          rcases hu_c with hua2 | hub2 <;> rcases hv_c with hva2 | hvb2
          · rw [hua2, hva2, ha2_sq] at huv_mem
            rcases huv_mem with h | h | h
            · exact ha1 h
            · exact ha2_a h.symm
            · exact hab_ne_a a b (Or.inl rfl) (Or.inl rfl)
                (by rw [h, hb2_mul_b]; exact Or.inl rfl)
          · rw [hua2, hvb2] at huv_mem
            refine hab_ne_a (a ^ 2) (b ^ 2) (Or.inr rfl) (Or.inr rfl) ?_
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            rcases huv_mem with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · exfalso; exact ha2_1 (by
                calc a ^ 2 = a ^ 2 * (b ^ 2 * b) := by rw [hb2_mul_b, mul_one]
                  _ = (a ^ 2 * b ^ 2) * b := (mul_assoc _ _ _).symm
                  _ = b ^ 2 * b := by rw [h]
                  _ = 1 := hb2_mul_b)
          · rw [hub2, hva2, ← hcomm2] at huv_mem
            refine hab_ne_a (a ^ 2) (b ^ 2) (Or.inr rfl) (Or.inr rfl) ?_
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            rcases huv_mem with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · exfalso; exact ha2_1 (by
                calc a ^ 2 = a ^ 2 * (b ^ 2 * b) := by rw [hb2_mul_b, mul_one]
                  _ = (a ^ 2 * b ^ 2) * b := (mul_assoc _ _ _).symm
                  _ = b ^ 2 * b := by rw [h]
                  _ = 1 := hb2_mul_b)
          · rw [hub2, hvb2, hb2_sq] at huv_mem
            rcases huv_mem with h | h | h
            exacts [hb1 h, hba2 h, hb2_b h.symm]
        let X_ab := (Pa * Pa) * (Pb * Pb)
        let f : Fin 3 × Fin 3 → H := fun p ↦ a ^ p.1.1 * b ^ p.2.1
        have hset : (X_ab : Set H) = Set.range f := by
          ext w
          simp only [X_ab, ReducedFinPowerMonoid.coe_mul, Set.mem_mul, Set.mem_range, Prod.exists]
          constructor
          · rintro ⟨u, hu, v, hv, rfl⟩
            change u ∈ ((Pa * Pa : ReducedFinPowerMonoid H) : Set H) at hu
            change v ∈ ((Pb * Pb : ReducedFinPowerMonoid H) : Set H) at hv
            rw [reducedFinPowerMonoid_pair_sq] at hu hv
            have hu' : ∃ i : Fin 3, a ^ i.1 = u := by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
              rcases hu with hu1 | hua | hua2
              · exact ⟨⟨0, by decide⟩, (pow_zero a).trans hu1.symm⟩
              · exact ⟨⟨1, by decide⟩, (pow_one a).trans hua.symm⟩
              · exact ⟨⟨2, by decide⟩, hua2.symm⟩
            have hv' : ∃ j : Fin 3, b ^ j.1 = v := by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
              rcases hv with hv1 | hvb | hvb2
              · exact ⟨⟨0, by decide⟩, (pow_zero b).trans hv1.symm⟩
              · exact ⟨⟨1, by decide⟩, (pow_one b).trans hvb.symm⟩
              · exact ⟨⟨2, by decide⟩, hvb2.symm⟩
            obtain ⟨i, rfl⟩ := hu'
            obtain ⟨j, rfl⟩ := hv'
            exact ⟨i, j, rfl⟩
          · rintro ⟨i, j, rfl⟩
            refine ⟨a ^ i.1, ?_, b ^ j.1, ?_, rfl⟩
            · change a ^ i.1 ∈ ((Pa * Pa : ReducedFinPowerMonoid H) : Set H)
              rw [reducedFinPowerMonoid_pair_sq]
              have hi := i.2; interval_cases iv : i.1 <;> simp
            · change b ^ j.1 ∈ ((Pb * Pb : ReducedFinPowerMonoid H) : Set H)
              rw [reducedFinPowerMonoid_pair_sq]
              have hj := j.2; interval_cases jv : j.1 <;> simp
        have hX_card : (X_ab : Set H).ncard = 9 := by
          have hinj : Function.Injective f := by
            intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
            dsimp only [f] at h
            have ha_diff : a ^ (3 - i₂.1) * a ^ i₁.1 = b ^ j₂.1 * b ^ (3 - j₁.1) := by
              have h1 : a ^ (3 - i₂.1) * (a ^ i₁.1 * b ^ j₁.1) * b ^ (3 - j₁.1) =
                  a ^ (3 - i₂.1) * (a ^ i₂.1 * b ^ j₂.1) * b ^ (3 - j₁.1) := by rw [h]
              have ha_cancel : a ^ (3 - i₂.1) * a ^ i₂.1 = 1 := by
                rw [← pow_add, Nat.sub_add_cancel (by omega), ha3]
              have hb_cancel : b ^ j₁.1 * b ^ (3 - j₁.1) = 1 := by
                rw [← pow_add, Nat.add_sub_cancel' (by omega), hb3]
              calc a ^ (3 - i₂.1) * a ^ i₁.1
                  = (a ^ (3 - i₂.1) * (a ^ i₁.1 * b ^ j₁.1)) * b ^ (3 - j₁.1) := by
                      simp [mul_assoc, hb_cancel]
                _ = (a ^ (3 - i₂.1) * (a ^ i₂.1 * b ^ j₂.1)) * b ^ (3 - j₁.1) := h1
                _ = b ^ j₂.1 * b ^ (3 - j₁.1) := by simp [← mul_assoc, ha_cancel]
            have hi_eq : i₁ = i₂ := by
              by_contra hne
              have hne' : i₁.1 ≠ i₂.1 := Fin.val_ne_of_ne hne
              have hl_mem : a ^ (3 - i₂.1) * a ^ i₁.1 ∈ ({a, a ^ 2} : Set H) := by
                have hi1 := i₁.2; have hi2 := i₂.2
                interval_cases h1v : i₁.1 <;> interval_cases h2v : i₂.1 <;>
                  simp_all [← sq]
              have hr_mem : b ^ j₂.1 * b ^ (3 - j₁.1) ∈ ({1, b, b ^ 2} : Set H) := by
                have hj1 := j₁.2; have hj2 := j₂.2
                interval_cases k1v : j₁.1 <;> interval_cases k2v : j₂.1 <;>
                  simp_all [← sq]
              rcases hl_mem with hl1 | hl2
              · rw [← ha_diff] at hr_mem; rw [hl1] at hr_mem
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr_mem
                rcases hr_mem with h1 | h2 | h3
                · exact ha1 h1
                · exact hba h2.symm
                · exact hba2 (by rw [h3, sq (b ^ 2), hb2_sq])
              · rw [← ha_diff] at hr_mem; rw [hl2] at hr_mem
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr_mem
                rcases hr_mem with h1 | h2 | h3
                · exact ha2_1 h1
                · exact hba2 h2.symm
                · have h3' : a = b := by
                    calc a = (a ^ 2) ^ 2 := by rw [sq (a ^ 2), ha2_sq]
                      _ = (b ^ 2) ^ 2 := by rw [h3]
                      _ = b := by rw [sq (b ^ 2), hb2_sq]
                  exact hba h3'.symm
            subst hi_eq
            have hb_eq : b ^ j₁.1 = b ^ j₂.1 := by
              calc b ^ j₁.1 = a ^ (3 - i₁.1) * (a ^ i₁.1 * b ^ j₁.1) := by
                    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), ha3, one_mul]
                _ = a ^ (3 - i₁.1) * (a ^ i₁.1 * b ^ j₂.1) := by rw [h]
                _ = b ^ j₂.1 := by
                    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), ha3, one_mul]
            have hj_eq : j₁ = j₂ := by
              have hj1 := j₁.2; have hj2 := j₂.2
              ext
              interval_cases k1v : j₁.1 <;> interval_cases k2v : j₂.1 <;> simp_all [sq]
            rw [hj_eq]
          rw [hset, Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_fin]
        have hX_ne1 : X_ab ≠ 1 := fun h1 ↦ by
          rw [h1, ReducedFinPowerMonoid.coe_one, Set.ncard_singleton] at hX_card
          omega
        have hcomm2 : a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2 := by
          calc a ^ 2 * b ^ 2 = a * ((a * b) * b) := by simp [sq, mul_assoc]
            _ = a * ((b * a) * b) := by rw [hcomm]
            _ = (a * b) * (a * b) := by simp [mul_assoc]
            _ = (b * a) * (b * a) := by rw [hcomm]
            _ = b * ((a * b) * a) := by simp [mul_assoc]
            _ = b * ((b * a) * a) := by rw [hcomm]
            _ = b ^ 2 * a ^ 2 := by simp [sq, mul_assoc]
        have hQ_eq : (Q₁ * Q₁) * Q₂ = X_ab := by
          have hf_mul : ∀ p q : Fin 3 × Fin 3, f p * f q ∈ Set.range f := by
            intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
            refine ⟨⟨⟨(i₁.1 + i₂.1) % 3, Nat.mod_lt _ (by decide)⟩,
              ⟨(j₁.1 + j₂.1) % 3, Nat.mod_lt _ (by decide)⟩⟩, ?_⟩
            dsimp only [f]
            have hcomm_pow : b ^ j₁.1 * a ^ i₂.1 = a ^ i₂.1 * b ^ j₁.1 :=
              (Commute.pow_pow hcomm.symm j₁.1 i₂.1)
            have ha_mod : a ^ ((i₁.1 + i₂.1) % 3) = a ^ (i₁.1 + i₂.1) := by
              conv_rhs => rw [← Nat.div_add_mod (i₁.1 + i₂.1) 3]
              rw [pow_add, pow_mul, ha3, one_pow, one_mul]
            have hb_mod : b ^ ((j₁.1 + j₂.1) % 3) = b ^ (j₁.1 + j₂.1) := by
              conv_rhs => rw [← Nat.div_add_mod (j₁.1 + j₂.1) 3]
              rw [pow_add, pow_mul, hb3, one_pow, one_mul]
            rw [ha_mod, hb_mod, pow_add, pow_add]
            calc (a ^ i₁.1 * a ^ i₂.1) * (b ^ j₁.1 * b ^ j₂.1)
                = a ^ i₁.1 * ((a ^ i₂.1 * b ^ j₁.1) * b ^ j₂.1) := by simp [mul_assoc]
              _ = a ^ i₁.1 * ((b ^ j₁.1 * a ^ i₂.1) * b ^ j₂.1) := by rw [hcomm_pow]
              _ = (a ^ i₁.1 * b ^ j₁.1) * (a ^ i₂.1 * b ^ j₂.1) := by simp [mul_assoc]
          have hQ₁_sub : (Q₁ : Set H) ⊆ Set.range f := by
            intro w hw
            change w ∈ ({1, a, b} : Set H) at hw
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hw with rfl | rfl | rfl
            · exact ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, by simp [f]⟩
            · exact ⟨⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩, by simp [f]⟩
            · exact ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, by simp [f]⟩
          have hQ₂_sub : (Q₂ : Set H) ⊆ Set.range f := by
            intro w hw
            change w ∈ ({1, a ^ 2, b ^ 2} : Set H) at hw
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hw with rfl | rfl | rfl
            · exact ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, by simp [f]⟩
            · exact ⟨⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩, by simp [f]⟩
            · exact ⟨⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩, by simp [f]⟩
          apply SetLike.coe_injective
          rw [hset]
          ext w
          simp only [ReducedFinPowerMonoid.coe_mul, Set.mem_mul]
          constructor
          · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, t, ht, rfl⟩
            obtain ⟨pu, rfl⟩ := hQ₁_sub hu
            obtain ⟨pv, rfl⟩ := hQ₁_sub hv
            obtain ⟨pt, rfl⟩ := hQ₂_sub ht
            obtain ⟨puv, hpuv⟩ := hf_mul pu pv
            rw [← hpuv]
            exact hf_mul puv pt
          · rintro ⟨⟨i, j⟩, rfl⟩
            dsimp only [f]
            have haQ₁ : a ∈ (Q₁ : Set H) := by change a ∈ ({1, a, b} : Set H); simp
            have hbQ₁ : b ∈ (Q₁ : Set H) := by change b ∈ ({1, a, b} : Set H); simp
            have hb2Q₂ : b ^ 2 ∈ (Q₂ : Set H) := by change b ^ 2 ∈ ({1, a ^ 2, b ^ 2} : Set H); simp
            have hai : a ^ i.1 ∈ ((Q₁ * Q₁ : ReducedFinPowerMonoid H) : Set H) := by
              rw [ReducedFinPowerMonoid.coe_mul, Set.mem_mul]
              have hi := i.2
              interval_cases iv : i.1
              · exact ⟨1, Q₁.one_mem, 1, Q₁.one_mem, by simp⟩
              · exact ⟨a, haQ₁, 1, Q₁.one_mem, by simp⟩
              · exact ⟨a, haQ₁, a, haQ₁, (sq a).symm⟩
            have hj := j.2
            interval_cases jv : j.1
            · exact ⟨a ^ i.1, hai, 1, Q₂.one_mem, by simp⟩
            · have hi := i.2
              interval_cases iv : i.1
              · refine ⟨b, ?_, 1, Q₂.one_mem, by simp⟩
                change b ∈ ((Q₁ * Q₁ : ReducedFinPowerMonoid H) : Set H)
                exact ReducedFinPowerMonoid.mem_mul.mpr ⟨1, Q₁.one_mem, b, hbQ₁, one_mul b⟩
              · refine ⟨a * b, ?_, 1, Q₂.one_mem, by simp⟩
                change a * b ∈ ((Q₁ * Q₁ : ReducedFinPowerMonoid H) : Set H)
                exact ReducedFinPowerMonoid.mem_mul.mpr ⟨a, haQ₁, b, hbQ₁, rfl⟩
              · have ha2Q₂ : a ^ 2 ∈ (Q₂ : Set H) := by
                  change a ^ 2 ∈ ({1, a ^ 2, b ^ 2} : Set H); simp
                have h_a2b_comm : a ^ 2 * b = b * a ^ 2 := by
                  calc a ^ 2 * b = a * (a * b) := by simp [sq, mul_assoc]
                    _ = a * (b * a) := by rw [hcomm]
                    _ = (a * b) * a := (mul_assoc _ _ _).symm
                    _ = (b * a) * a := by rw [hcomm]
                    _ = b * a ^ 2 := by simp [sq, mul_assoc]
                refine ⟨b, ?_, a ^ 2, ha2Q₂, by rw [pow_one, h_a2b_comm]⟩
                change b ∈ ((Q₁ * Q₁ : ReducedFinPowerMonoid H) : Set H)
                exact ReducedFinPowerMonoid.mem_mul.mpr ⟨1, Q₁.one_mem, b, hbQ₁, one_mul b⟩
            · exact ⟨a ^ i.1, hai, b ^ 2, hb2Q₂, rfl⟩
        let w4 := FreeSemigroup.of Pa * FreeSemigroup.of Pa *
            FreeSemigroup.of Pb * FreeSemigroup.of Pb
        let w3 := FreeSemigroup.of Q₁ * FreeSemigroup.of Q₁ * FreeSemigroup.of Q₂
        have hsharpX : X_ab ∈ nonUnitDivisors (ReducedFinPowerMonoid H) :=
          reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr hX_ne1
        have hw4 : w4 ∈ minimalAtomicFactorizations (ReducedFinPowerMonoid H) X_ab := by
          refine ⟨⟨hsharpX, fun c hc ↦ ?_, by simp [w4, X_ab, mul_assoc]⟩, fun w' hw' hsub ↦ ?_⟩
          · simp only [w4, wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl <;> assumption
          · obtain ⟨hlt, τ, hτ⟩ := hsub
            have hall_le2 : ∀ c ∈ wordLetters w', (c : Set H).ncard ≤ 2 := by
              intro c hc
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
              have heq := reducedFinPowerMonoid_twoSidedAssoc_iff_eq.mp
                (hτ ⟨i, wordLength_eq_length_wordLetters w' ▸ hi⟩)
              have hmem4 : (wordLetters w4)[(τ ⟨i, wordLength_eq_length_wordLetters w' ▸ hi⟩).1] ∈
                  wordLetters w4 := List.getElem_mem _
              change ((wordLetters w')[i] : Set H).ncard ≤ 2
              rw [heq]
              simp only [w4, wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
                List.mem_cons, List.not_mem_nil, or_false] at hmem4 ⊢
              rcases hmem4 with h | h | h | h <;>
                (rw [h]; change ({1, _} : Set H).ncard ≤ 2;
                 exact (Set.ncard_insert_le _ _).trans (by simp))
            have hcard_le : ∀ w : FreeSemigroup (ReducedFinPowerMonoid H),
                (∀ c ∈ wordLetters w, (c : Set H).ncard ≤ 2) →
                ((wordEval w : ReducedFinPowerMonoid H) : Set H).ncard ≤ 2 ^ wordLength w := by
              intro w hw_c
              cases w with
              | mk hd tl =>
                induction tl generalizing hd with
                | nil =>
                  rw [wordLength_def, List.length_nil, zero_add, pow_one,
                    show (⟨hd, []⟩ : FreeSemigroup _) = FreeSemigroup.of hd from rfl, wordEval_of]
                  exact hw_c hd (by simp [wordLetters_def])
                | cons b t ih =>
                  have hsplit : (⟨hd, b :: t⟩ : FreeSemigroup (ReducedFinPowerMonoid H)) =
                      FreeSemigroup.of hd * ⟨b, t⟩ := rfl
                  rw [hsplit, wordEval_mul, wordLength_mul, pow_add]
                  have hhd_le : (hd : Set H).ncard ≤ 2 := hw_c hd (by simp [wordLetters_def])
                  let wtail : FreeSemigroup (ReducedFinPowerMonoid H) := ⟨b, t⟩
                  have ht_le : ((wordEval wtail : ReducedFinPowerMonoid H) : Set H).ncard ≤
                      2 ^ wordLength wtail :=
                    ih b fun c hc ↦ hw_c c (by
                      simp only [wordLetters_def, List.mem_cons] at hc ⊢; exact Or.inr hc)
                  have hmul_le : ((hd * wordEval wtail :
                      ReducedFinPowerMonoid H) : Set H).ncard ≤
                      (hd : Set H).ncard *
                        ((wordEval wtail : ReducedFinPowerMonoid H) : Set H).ncard := by
                    have hsub_img : ((hd * wordEval wtail :
                        ReducedFinPowerMonoid H) : Set H) ⊆
                        (fun p : H × H ↦ p.1 * p.2) ''
                          ((hd : Set H) ×ˢ ((wordEval wtail :
                            ReducedFinPowerMonoid H) : Set H)) := by
                      rintro z hz
                      obtain ⟨u, hu, v, hv, rfl⟩ := ReducedFinPowerMonoid.mem_mul.mp hz
                      exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
                    exact (Set.ncard_le_ncard hsub_img
                        ((hd.coe_finite.prod (wordEval wtail).coe_finite).image _)).trans
                      ((Set.ncard_image_le (hd.coe_finite.prod (wordEval wtail).coe_finite)).trans
                        (by rw [Set.ncard_prod]))
                  have hlen_hd : wordLength (FreeSemigroup.of hd) = 1 := rfl
                  rw [hlen_hd, pow_one]
                  exact hmul_le.trans (Nat.mul_le_mul hhd_le ht_le)
            have hle9 := hcard_le w' hall_le2
            rw [hw'.2.2, hX_card] at hle9
            have hlen4 : wordLength w4 = 4 := rfl
            have hpow_le : 2 ^ wordLength w' ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        have hw3 : w3 ∈ minimalAtomicFactorizations (ReducedFinPowerMonoid H) X_ab := by
          refine ⟨⟨hsharpX, fun c hc ↦ ?_, hQ_eq⟩, fun w' hw' hsub ↦ ?_⟩
          · simp only [w3, wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl <;> assumption
          · obtain ⟨hlt, τ, hτ⟩ := hsub
            have hallQ : ∀ c ∈ wordLetters w', c = Q₁ ∨ c = Q₂ := by
              intro c hc
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
              have heq := reducedFinPowerMonoid_twoSidedAssoc_iff_eq.mp
                (hτ ⟨i, wordLength_eq_length_wordLetters w' ▸ hi⟩)
              have hmem3 : (wordLetters w3)[(τ ⟨i, wordLength_eq_length_wordLetters w' ▸ hi⟩).1] ∈
                  wordLetters w3 := List.getElem_mem _
              simp only [w3, wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
                List.mem_cons, List.not_mem_nil, or_false] at hmem3
              rcases hmem3 with h | h | h
              · exact Or.inl (heq.trans h)
              · exact Or.inl (heq.trans h)
              · exact Or.inr (heq.trans h)
            have hlen3 : wordLength w3 = 3 := rfl
            have hlen_pos := wordLength_pos w'
            rcases (by omega : wordLength w' = 1 ∨ wordLength w' = 2) with hlen1 | hlen2
            · have hsingle := freeSemigroup_eq_of_of_wordLength_eq_one w' hlen1
              have heval1 : w'.head = X_ab := by
                have := hw'.2.2; rwa [hsingle, wordEval_of] at this
              have hcard_le3 : (X_ab : Set H).ncard ≤ 3 := by
                rw [← heval1]
                rcases hallQ w'.head (by
                  rw [hsingle]; exact List.mem_singleton.mpr rfl) with hq | hq <;>
                  rw [hq] <;>
                  change ({1, _, _} : Set H).ncard ≤ 3 <;>
                  exact (Set.ncard_insert_le _ _).trans
                    (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp)))
              omega
            · obtain ⟨c₁, c₂, rfl⟩ := freeSemigroup_eq_of_mul_of_of_wordLength_eq_two w' hlen2
              have heval2 : c₁ * c₂ = X_ab := by
                have := hw'.2.2; simpa [wordEval_mul, wordEval_of] using this
              have hcard_le7 : (X_ab : Set H).ncard ≤ 7 := by
                rw [← heval2]
                rcases hallQ c₁ (by simp) with rfl | rfl <;>
                  rcases hallQ c₂ (by simp) with rfl | rfl
                · have hsub7 : ((Q₁ * Q₁ : ReducedFinPowerMonoid H) : Set H) ⊆
                      {1, a, b, a ^ 2, a * b, b ^ 2} := by
                    intro w hw7
                    obtain ⟨u, hu, v, hv, rfl⟩ := ReducedFinPowerMonoid.mem_mul.mp hw7
                    change u ∈ ({1, a, b} : Set H) at hu
                    change v ∈ ({1, a, b} : Set H) at hv
                    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ⊢
                    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
                      simp [sq, hcomm]
                  exact (Set.ncard_le_ncard hsub7 (by simp)).trans
                    ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                      ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                        ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                          ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                            ((Set.ncard_insert_le _ _).trans (by simp))))))))))
                · have hsub7 : ((Q₁ * Q₂ : ReducedFinPowerMonoid H) : Set H) ⊆
                      {1, a, b, a ^ 2, b ^ 2, a * b ^ 2, b * a ^ 2} := by
                    intro w hw7
                    obtain ⟨u, hu, v, hv, rfl⟩ := ReducedFinPowerMonoid.mem_mul.mp hw7
                    change u ∈ ({1, a, b} : Set H) at hu
                    change v ∈ ({1, a ^ 2, b ^ 2} : Set H) at hv
                    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ⊢
                    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
                      simp [ha_mul_a2, hb_mul_b2]
                  exact (Set.ncard_le_ncard hsub7 (by simp)).trans
                    ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                      ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                        ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                          ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                            ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                              ((Set.ncard_insert_le _ _).trans (by simp))))))))))))
                · have hsub7 : ((Q₂ * Q₁ : ReducedFinPowerMonoid H) : Set H) ⊆
                      {1, a, b, a ^ 2, b ^ 2, a ^ 2 * b, b ^ 2 * a} := by
                    intro w hw7
                    obtain ⟨u, hu, v, hv, rfl⟩ := ReducedFinPowerMonoid.mem_mul.mp hw7
                    change u ∈ ({1, a ^ 2, b ^ 2} : Set H) at hu
                    change v ∈ ({1, a, b} : Set H) at hv
                    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ⊢
                    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
                      simp [ha2_mul_a, hb2_mul_b]
                  exact (Set.ncard_le_ncard hsub7 (by simp)).trans
                    ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                      ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                        ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                          ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                            ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                              ((Set.ncard_insert_le _ _).trans (by simp))))))))))))
                · have hsub7 : ((Q₂ * Q₂ : ReducedFinPowerMonoid H) : Set H) ⊆
                      {1, a, b, a ^ 2, b ^ 2, a ^ 2 * b ^ 2} := by
                    intro w hw7
                    obtain ⟨u, hu, v, hv, rfl⟩ := ReducedFinPowerMonoid.mem_mul.mp hw7
                    change u ∈ ({1, a ^ 2, b ^ 2} : Set H) at hu
                    change v ∈ ({1, a ^ 2, b ^ 2} : Set H) at hv
                    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ⊢
                    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
                      simp [ha2_sq, hb2_sq, hcomm2]
                  exact (Set.ncard_le_ncard hsub7 (by simp)).trans
                    ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                      ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                        ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                          ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
                            ((Set.ncard_insert_le _ _).trans (by simp))))))))))
              omega
        have hlen4_mem : 4 ∈ minimalAtomicLengthSet (ReducedFinPowerMonoid H) X_ab := by
          classical
          rw [minimalAtomicLengthSet_def, ite_eq_right hX_ne1]
          exact ⟨w4, hw4, rfl⟩
        have hlen3_mem : 3 ∈ minimalAtomicLengthSet (ReducedFinPowerMonoid H) X_ab := by
          classical
          rw [minimalAtomicLengthSet_def, ite_eq_right hX_ne1]
          exact ⟨w3, hw3, rfl⟩
        exact absurd (hhmf.subsingleton_minimalAtomicLengthSet X_ab hlen4_mem hlen3_mem) (by decide)
      obtain ⟨hx2_1, hx2_x⟩ :=
        sq_ne_of_isAtomicMonoid_reducedFinPowerMonoid hhmf.toIsAtomicMonoid hx
      have huniv : (Set.univ : Set H) = {1, x, x ^ 2} :=
        (Set.eq_univ_of_forall hall).symm
      rw [← Set.ncard_univ, huniv]
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
      · simp [hx2_x.symm]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hx.symm, hx2_1.symm⟩

/-- **Theorem 4.17(ii) (`thm:PMs-minimal-factorizations(ii)`)**: $\mathcal{P}_{\mathrm{fin},1}(H)$
is `HmF-atomic` if and only if $H$ is trivial or a cyclic group of order $3$. -/
theorem reducedFinPowerMonoid_isAtomicHmFMonoid_iff (H : Type*) [Monoid H] :
    IsAtomicHmFMonoid (ReducedFinPowerMonoid H) ↔
      Subsingleton H ∨
        ∃ (grp : Group H), grp.toMonoid = ‹Monoid H› ∧ Nat.card H = 3 ∧
          @IsCyclic H (@ZPow.toPow H grp.toZPow) := by
  constructor
  · intro hhmf
    by_cases hsub : Subsingleton H
    · exact Or.inl hsub
    · right
      rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨x, hx⟩ := exists_ne (1 : H)
      have hcube : ∀ y : H, y ≠ 1 → y ^ 3 = 1 :=
        fun _ hy ↦ reducedFinPowerMonoid_cube_eq_one_of_isAtomicHmFMonoid hhmf hy
      let invFn : H → H := by
        classical
        exact fun y ↦ if y = 1 then 1 else y ^ 2
      have hmul_left_inv : ∀ y : H, invFn y * y = 1 := by
        intro y
        dsimp only [invFn]
        split_ifs with hy
        · subst hy; exact mul_one 1
        · rw [← pow_succ, hcube y hy]
      let grp : Group H :=
        { toMonoid := ‹Monoid H›
          inv := invFn
          div := fun a b ↦ a * invFn b
          div_eq_mul_inv := fun _ _ ↦ rfl
          zpow := @zpowRec H _ _ ⟨invFn⟩ npowRec
          zpow_zero' := fun _ ↦ rfl
          zpow_succ' := fun _ _ ↦ rfl
          zpow_neg' := fun _ _ ↦ rfl
          inv_mul_cancel := hmul_left_inv }
      have hexp3 : ∀ g : H, g ^ 3 = 1 := fun g ↦ by
        by_cases hg : g = 1
        · subst hg; exact one_pow 3
        · exact hcube g (fun h ↦ hg h)
      have hcard3 : Nat.card H = 3 :=
        @reducedFinPowerMonoid_card_eq_three_of_isAtomicHmFMonoid H grp hhmf hexp3 x hx
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      refine ⟨grp, rfl, hcard3, @isCyclic_of_prime_card H grp 3 _ hcard3⟩
  · rintro (hsub | ⟨grp, hmon, hcard, _⟩)
    · have humf := (reducedFinPowerMonoid_isAtomicUmFMonoid_iff H).mpr hsub
      exact
        { atomicFactorizations_nonempty := humf.atomicFactorizations_nonempty
          subsingleton_minimalAtomicLengthSet := fun X ↦ by
            classical
            by_cases hX : X = 1
            · subst hX; simp [minimalAtomicLengthSet_def]
            · rw [minimalAtomicLengthSet_def, ite_eq_right hX]
              rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
              exact (humf.minimalAtomicFactorizationEquiv X hw₁.1.1 w₁ hw₁ w₂ hw₂).1 }
    · rw [← hmon]
      exact @reducedFinPowerMonoid_isAtomicHmFMonoid_of_group_card_three H grp hcard

end Theorem417ii

end Papers.arxiv_2602_15754
