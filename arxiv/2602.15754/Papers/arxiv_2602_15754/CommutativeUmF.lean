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

public import Papers.arxiv_2602_15754.MinimalFactorizationsHelpers

/-!
# Commutative Reduced Finitary Power Monoids with Unique Minimal Factorizations (Section 4.4)

This module formalizes Theorem 4.18 of Salvatore Tringali, *Power monoids and their arithmetic: a
survey* (`arXiv:2602.15754`): for a commutative monoid $H$, $\mathcal{P}_{\mathrm{fin},1}(H)$ is
`UmF` if and only if $H \setminus H^\times$ is a breakable subsemigroup of $H$, $H^\times$ is
trivial or cyclic of order $2$, and $ux = x$ for all $u \in H^\times$ and
$x \in H \setminus H^\times$.

## Main declarations

- `Papers.arxiv_2602_15754.reducedFinPowerMonoid_isUmFMonoid_iff_of_commMonoid`: Theorem 4.18
  (`sec_04.tex`, line 462).

## Source correspondence

- `sec_04.tex` (Section 4.4): Theorem 4.18 (`sec_04.tex`, line 462).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_15754

open scoped Pointwise

section Theorem418

private lemma exists_perm_getElem_of_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ (hlen : l₁.length = l₂.length) (σ : Equiv.Perm (Fin l₁.length)),
      ∀ i : Fin l₁.length, l₁[i] = l₂[(σ i).1]'(hlen ▸ (σ i).2) := by
  induction h with
  | nil => exact ⟨rfl, Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ h ih =>
    obtain ⟨hlen, σ, hσ⟩ := ih
    refine ⟨congrArg Nat.succ hlen, ?_, ?_⟩
    · exact
        { toFun := Fin.cases ⟨0, Nat.succ_pos _⟩ fun i ↦ (σ i).succ
          invFun := Fin.cases ⟨0, Nat.succ_pos _⟩ fun i ↦ (σ.symm i).succ
          left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
          right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
    · intro i
      refine Fin.cases rfl (fun j ↦ ?_) i
      exact hσ j
  | @swap x y l =>
    refine ⟨rfl, Equiv.swap ⟨0, Nat.succ_pos _⟩ ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩, fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | k, hk⟩
    · simp [Equiv.swap_apply_left]
    · simp [Equiv.swap_apply_right]
    · have hne0 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ ⟨0, Nat.succ_pos _⟩ :=
        Fin.ne_of_val_ne (by simp)
      have hne1 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠
          ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ :=
        Fin.ne_of_val_ne (by simp)
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      rfl
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ =>
    obtain ⟨hlen₁, σ₁, hσ₁⟩ := ih₁
    obtain ⟨hlen₂, σ₂, hσ₂⟩ := ih₂
    let cast12 : Fin l₁.length ≃ Fin l₂.length := finCongr hlen₁
    refine ⟨hlen₁.trans hlen₂, (σ₁.trans cast12).trans (σ₂.trans cast12.symm), fun i ↦ ?_⟩
    exact (hσ₁ i).trans (hσ₂ (cast12 (σ₁ i)))

private lemma mem_minimalFactorizations_pair_mul
    {M : Type*} [Monoid M] {X A B : M}
    (hsharpX : X ∈ nonUnitDivisors M)
    (hA_irr : IsPreorderIrreducible M A) (hB_irr : IsPreorderIrreducible M B)
    (hAB : A * B = X) (hX_notIrr : ¬IsPreorderIrreducible M X) :
    FreeSemigroup.of A * FreeSemigroup.of B ∈ minimalFactorizations M X := by
  refine ⟨⟨hsharpX, fun c hc ↦ ?_, by simp [hAB]⟩,
    fun w' hw' ⟨hlt, _, _⟩ ↦ ?_⟩
  · simp only [wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> assumption
  · have hlen1 : wordLength w' = 1 := by
      have := wordLength_pos w'
      have : wordLength (FreeSemigroup.of A * FreeSemigroup.of B) = 2 := rfl; omega
    have hsingle := freeSemigroup_eq_of_of_wordLength_eq_one w' hlen1
    have heqX : w'.head = X := by have := hw'.2.2; rwa [hsingle, wordEval_of] at this
    exact hX_notIrr (heqX ▸ hw'.2.1 w'.head (by
      rw [hsingle]; exact List.mem_singleton.mpr rfl))

private lemma eq_or_eq_of_factorizationEquiv_pair_mul
    {H : Type*} [Monoid H] {A B C D : ReducedFinPowerMonoid H}
    (heq : FactorizationEquiv (ReducedFinPowerMonoid H)
      (FreeSemigroup.of A * FreeSemigroup.of B)
      (FreeSemigroup.of C * FreeSemigroup.of D)) :
    D = A ∨ D = B := by
  obtain ⟨_, σ, hσ⟩ := heq
  let w1 := FreeSemigroup.of A * FreeSemigroup.of B
  let w2 := FreeSemigroup.of C * FreeSemigroup.of D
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
  have hr2 : (wordLetters w2)[1]'h1lt_w2 = D := rfl
  have hl2 : (wordLetters w1)[(σ.symm idx1).1] ∈ ({A, B} : Set _) := by
    have hlen_w1 : wordLength w1 = 2 := rfl
    have hfin2 : (σ.symm idx1).1 < 2 := hlen_w1 ▸ (σ.symm idx1).2
    have h0lt : 0 < (wordLetters w1).length := by
      rw [← wordLength_eq_length_wordLetters]; omega
    have h1lt : 1 < (wordLetters w1).length := by
      rw [← wordLength_eq_length_wordLetters]; omega
    rcases (by omega : (σ.symm idx1).1 = 0 ∨ (σ.symm idx1).1 = 1) with k0 | k1
    · have h0 : (wordLetters w1)[(σ.symm idx1).1] = (wordLetters w1)[0]'h0lt := by congr 1
      have hmem0 : (wordLetters w1)[0]'h0lt ∈ ({A, B} : Set _) := Set.mem_insert A _
      rwa [← h0] at hmem0
    · have h1 : (wordLetters w1)[(σ.symm idx1).1] = (wordLetters w1)[1]'h1lt := by congr 1
      have hmem1 : (wordLetters w1)[1]'h1lt ∈ ({A, B} : Set _) :=
        Set.mem_insert_of_mem A (Set.mem_singleton B)
      rwa [← h1] at hmem1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl2
  rcases hl2 with h | h
  · exact Or.inl (hr2.symm.trans (hsym'.symm.trans h))
  · exact Or.inr (hr2.symm.trans (hsym'.symm.trans h))

private lemma reducedFinPowerMonoid_unit_sq_of_isUmF {H : Type*} [CommMonoid H]
    (humf : IsUmFMonoid (ReducedFinPowerMonoid H)) (u : Hˣ) : u ^ 2 = 1 := by
      by_contra hu2
      have hu1 : (u : H) ≠ 1 := fun h ↦ hu2 (by ext; simp [h])
      have hu2_val : (u : H) ^ 2 ≠ 1 := fun h ↦ hu2 (by ext; simp [h])
      have hu2_u : (u : H) ^ 2 ≠ (u : H) := fun h ↦ hu1 (u.mul_right_inj.mp (by
        calc (u : H) * (u : H) = (u : H) ^ 2 := (sq _).symm
          _ = (u : H) * 1 := by rw [h, mul_one]))
      let A := ReducedFinPowerMonoid.pair (u : H)
      let B := ReducedFinPowerMonoid.pair ((u : H) ^ 2)
      have hA_irr := (reducedFinPowerMonoid_pair_isQuark hu1).isPreorderIrreducible
      have hB_irr := (reducedFinPowerMonoid_pair_isQuark hu2_val).isPreorderIrreducible
      let X := A * A
      have hX1 : X ≠ 1 := fun h1 ↦ hu1 (ReducedFinPowerMonoid.mem_one_iff.mp (h1 ▸ by
        change (u : H) ∈ ((A * A : ReducedFinPowerMonoid H) : Set H)
        rw [reducedFinPowerMonoid_pair_sq]; simp))
      have hX_notIrr : ¬IsPreorderIrreducible (ReducedFinPowerMonoid H) X := by
        rintro ⟨_, hno⟩
        have hA_nu := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr
          (fun h ↦ hu1 (ReducedFinPowerMonoid.pair_eq_one_iff.mp h))
        have hA_prop : ProperTwoSidedDvd (ReducedFinPowerMonoid H) A X :=
          ⟨⟨1, A, by simp [X]⟩, fun hXA ↦ hu2_val (by
            have hsub := reducedFinPowerMonoid_subset_of_twoSidedDvd hXA
            have hmem : (u : H) ^ 2 ∈ (A : Set H) :=
              hsub (by
                change (u : H) ^ 2 ∈ ((A * A : ReducedFinPowerMonoid H) : Set H)
                rw [reducedFinPowerMonoid_pair_sq]; simp)
            rw [ReducedFinPowerMonoid.coe_pair] at hmem
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with h | h
            · exact h
            · exact False.elim (hu2_u h))⟩
        exact hno A A hA_nu hA_nu hA_prop hA_prop rfl
      have hu3 : (u : H) ^ 3 = 1 ∨ (u : H) ^ 3 = (u : H) := by
        have h3eq : (u : H) * (u : H) ^ 2 = (u : H) ^ 3 := by
          rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]
        have hu3_mem : (u : H) ^ 3 ∈ ({1, (u : H), (u : H) ^ 2} : Set H) := by
          by_contra hu3_not
          let Y := A * A * A
          have hY1 : Y ≠ 1 := fun h1 ↦ hu1 (ReducedFinPowerMonoid.mem_one_iff.mp (h1 ▸ by
            exact ReducedFinPowerMonoid.mem_mul.mpr
              ⟨(u : H), ReducedFinPowerMonoid.mem_mul.mpr
                ⟨(u : H), by simp [A], 1, by simp [A], mul_one _⟩,
               1, by simp [A], mul_one _⟩))
          have hY_notIrr : ¬IsPreorderIrreducible (ReducedFinPowerMonoid H) Y := by
            rintro ⟨_, hno⟩
            have hA_nu := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr
              (fun h ↦ hu1 (ReducedFinPowerMonoid.pair_eq_one_iff.mp h))
            have hX_nu := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr hX1
            have hX_prop : ProperTwoSidedDvd (ReducedFinPowerMonoid H) X Y :=
              ⟨⟨1, A, by simp [Y, X]⟩, fun hYX ↦ hu3_not (by
                have hsub := reducedFinPowerMonoid_subset_of_twoSidedDvd hYX
                have hmem : (u : H) ^ 3 ∈ (X : Set H) := hsub (by
                  rw [← h3eq]
                  exact ReducedFinPowerMonoid.mem_mul.mpr
                    ⟨(u : H) * (u : H), ReducedFinPowerMonoid.mem_mul.mpr
                      ⟨(u : H), by simp [A], (u : H), by simp [A], rfl⟩,
                     (u : H), by simp [A], by rw [sq, mul_assoc]⟩)
                change (u : H) ^ 3 ∈ ((A * A : ReducedFinPowerMonoid H) : Set H) at hmem
                rwa [reducedFinPowerMonoid_pair_sq] at hmem)⟩
            have hA_prop : ProperTwoSidedDvd (ReducedFinPowerMonoid H) A Y :=
              ⟨⟨X, 1, by simp [Y, X]⟩, fun hYA ↦ hu2_val (by
                have hsub := reducedFinPowerMonoid_subset_of_twoSidedDvd hYA
                have hmem : (u : H) ^ 2 ∈ (A : Set H) := hsub (by
                  exact ReducedFinPowerMonoid.mem_mul.mpr
                    ⟨(u : H) ^ 2, by
                      change (u : H) ^ 2 ∈ ((A * A : ReducedFinPowerMonoid H) : Set H)
                      rw [reducedFinPowerMonoid_pair_sq]; simp,
                     1, by simp [A], mul_one _⟩)
                rw [ReducedFinPowerMonoid.coe_pair] at hmem
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
                rcases hmem with h | h
                · exact h
                · exact False.elim (hu2_u h))⟩
            exact hno X A hX_nu hA_nu hX_prop hA_prop rfl
          have hAB_Y : A * B = Y := by
            apply SetLike.coe_injective
            have hYset : (Y : Set H) = {1, (u : H), (u : H) ^ 2, (u : H) ^ 3} := by
              ext w
              simp only [Y, ReducedFinPowerMonoid.coe_mul, Set.mem_mul,
                Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
                rw [ReducedFinPowerMonoid.coe_pair] at ha hb hc
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
                · exact Or.inl (by simp)
                · exact Or.inr (Or.inl (by simp))
                · exact Or.inr (Or.inl (by simp))
                · exact Or.inr (Or.inr (Or.inl (by simp [sq])))
                · exact Or.inr (Or.inl (by simp))
                · exact Or.inr (Or.inr (Or.inl (by simp [sq])))
                · exact Or.inr (Or.inr (Or.inl (by simp [sq])))
                · exact Or.inr (Or.inr (Or.inr (by
                    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one])))
              · rintro (hw1 | hwu | hwu2 | hwu3)
                · exact ⟨1, ⟨1, by simp [A], 1, by simp [A], mul_one 1⟩, 1, by simp [A],
                    by simp [hw1]⟩
                · exact ⟨(u : H), ⟨(u : H), by simp [A], 1, by simp [A], mul_one _⟩,
                    1, by simp [A], by simp [hwu]⟩
                · exact ⟨(u : H) ^ 2, ⟨(u : H), by simp [A], (u : H), by simp [A], (sq _).symm⟩,
                    1, by simp [A], by simp [hwu2]⟩
                · exact ⟨(u : H) ^ 2, ⟨(u : H), by simp [A], (u : H), by simp [A], (sq _).symm⟩,
                    (u : H), by simp [A], by
                      rw [hwu3, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one]⟩
            rw [hYset, reducedFinPowerMonoid_pair_mul_pair, h3eq]
          have hsharpY := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr hY1
          have hw2 := mem_minimalFactorizations_pair_mul hsharpY hA_irr hB_irr hAB_Y hY_notIrr
          let w3 := FreeSemigroup.of A * FreeSemigroup.of A * FreeSemigroup.of A
          have hw3 : w3 ∈ minimalFactorizations (ReducedFinPowerMonoid H) Y := by
            refine ⟨⟨hsharpY, fun c hc ↦ ?_, rfl⟩, fun w' hw' ⟨hlt, τ, hτ⟩ ↦ ?_⟩
            · simp only [w3, wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
                List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl | rfl <;> exact hA_irr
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
                have hevalA : A = Y := by
                  have := hw'.2.2; rwa [hsingle, hhd, wordEval_of] at this
                have hu3mem : (u : H) ^ 3 ∈ (A : Set H) := by
                  rw [hevalA, ← h3eq]
                  exact ReducedFinPowerMonoid.mem_mul.mpr
                    ⟨(u : H) * (u : H), ReducedFinPowerMonoid.mem_mul.mpr
                      ⟨(u : H), by simp [A], (u : H), by simp [A], rfl⟩,
                     (u : H), by simp [A], by rw [sq, mul_assoc]⟩
                rw [ReducedFinPowerMonoid.coe_pair] at hu3mem
                exact hu3_not (by
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu3mem ⊢; tauto)
              · obtain ⟨a, b, rfl⟩ := freeSemigroup_eq_of_mul_of_of_wordLength_eq_two w' hlen2
                have ha : a = A := hallA a (by simp)
                have hb : b = A := hallA b (by simp)
                have hevalAA : A * A = Y := by
                  have := hw'.2.2; simpa [ha, hb, wordEval_mul, wordEval_of] using this
                have hu3mem : (u : H) ^ 3 ∈ ((A * A : ReducedFinPowerMonoid H) : Set H) := by
                  rw [hevalAA, ← h3eq]
                  exact ReducedFinPowerMonoid.mem_mul.mpr
                    ⟨(u : H) * (u : H), ReducedFinPowerMonoid.mem_mul.mpr
                      ⟨(u : H), by simp [A], (u : H), by simp [A], rfl⟩,
                     (u : H), by simp [A], by rw [sq, mul_assoc]⟩
                rw [reducedFinPowerMonoid_pair_sq] at hu3mem
                exact hu3_not hu3mem
          obtain ⟨hlen_eq, _, _⟩ := humf.minimalFactorizationEquiv Y hsharpY _ hw2 _ hw3
          have h2 : wordLength (FreeSemigroup.of A * FreeSemigroup.of B) = 2 := rfl
          have h3 : wordLength w3 = 3 := rfl
          rw [h2, h3] at hlen_eq
          exact absurd hlen_eq (by decide)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu3_mem
        rcases hu3_mem with h1 | h2 | h3'
        · exact Or.inl h1
        · exact Or.inr h2
        · exfalso; apply hu1
          calc (u : H) = (u : H) ^ 3 * (((u ^ 2)⁻¹ : Hˣ) : H) := by
                rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, mul_assoc]
                have : (u : H) ^ 2 * (((u ^ 2)⁻¹ : Hˣ) : H) = 1 := Units.mul_inv (u ^ 2)
                rw [this, mul_one]
            _ = (u : H) ^ 2 * (((u ^ 2)⁻¹ : Hˣ) : H) := by rw [h3']
            _ = 1 := Units.mul_inv (u ^ 2)
      have hAB_eq : A * B = X := by
        apply SetLike.coe_injective
        change ((A * B : ReducedFinPowerMonoid H) : Set H) =
          ((A * A : ReducedFinPowerMonoid H) : Set H)
        rw [reducedFinPowerMonoid_pair_mul_pair, reducedFinPowerMonoid_pair_sq, ← pow_succ',
          show (2 + 1 : ℕ) = 3 from rfl]
        ext z
        rcases hu3 with h | h <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h] <;> tauto
      have hsharpX := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr hX1
      have hw1 := mem_minimalFactorizations_pair_mul hsharpX hA_irr hA_irr rfl hX_notIrr
      have hw2 := mem_minimalFactorizations_pair_mul hsharpX hA_irr hB_irr hAB_eq hX_notIrr
      have hBeq := eq_or_eq_of_factorizationEquiv_pair_mul
        (humf.minimalFactorizationEquiv X hsharpX _ hw1 _ hw2)
      rcases hBeq with h | h
      · exact hu2_u (ReducedFinPowerMonoid.pair_inj.mp h)
      · exact hu2_u (ReducedFinPowerMonoid.pair_inj.mp h)

private lemma reducedFinPowerMonoid_units_le_two_of_isUmF {H : Type*} [CommMonoid H]
    (humf : IsUmFMonoid (ReducedFinPowerMonoid H)) (u v : Hˣ) : u = 1 ∨ v = 1 ∨ u = v := by
      have hu_sq := reducedFinPowerMonoid_unit_sq_of_isUmF humf
      by_cases hu : u = 1
      · exact Or.inl hu
      · by_cases hv : v = 1
        · exact Or.inr (Or.inl hv)
        · right; right
          by_contra huv
          have hu1 : (u : H) ≠ 1 := fun h ↦ hu (Units.ext h)
          have hv1 : (v : H) ≠ 1 := fun h ↦ hv (Units.ext h)
          have huv1 : ((u * v : Hˣ) : H) ≠ 1 := fun h ↦ by
            have huv' : u * v = 1 := Units.ext h
            have hu_sq1 : u * u = 1 := by rw [← sq, hu_sq u]
            exact huv (mul_left_cancel (hu_sq1.trans huv'.symm))
          have huv_u : ((u * v : Hˣ) : H) ≠ (u : H) := fun h ↦ hv1 (u.mul_right_inj.mp (by
            simpa using h))
          have huv_v : ((u * v : Hˣ) : H) ≠ (v : H) := fun h ↦ hu1 (v.mul_left_inj.mp (by
            simpa using h))
          let A := ReducedFinPowerMonoid.pair (u : H)
          let B := ReducedFinPowerMonoid.pair (v : H)
          let C := ReducedFinPowerMonoid.pair ((u * v : Hˣ) : H)
          have hA_irr := (reducedFinPowerMonoid_pair_isQuark hu1).isPreorderIrreducible
          have hB_irr := (reducedFinPowerMonoid_pair_isQuark hv1).isPreorderIrreducible
          have hC_irr := (reducedFinPowerMonoid_pair_isQuark huv1).isPreorderIrreducible
          let X := A * B
          have hX_eq : A * C = X := by
            apply SetLike.coe_injective
            change ((A * C : ReducedFinPowerMonoid H) : Set H) =
              ((A * B : ReducedFinPowerMonoid H) : Set H)
            rw [reducedFinPowerMonoid_pair_mul_pair, reducedFinPowerMonoid_pair_mul_pair]
            have hu2 : (u : H) * ((u : H) * (v : H)) = (v : H) := by
              have : u * (u * v) = v := by rw [← mul_assoc, ← sq, hu_sq u, one_mul]
              exact congrArg Units.val this
            ext z; simp only [Units.val_mul, hu2, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          have hX1 : X ≠ 1 := fun h1 ↦ hu1 (ReducedFinPowerMonoid.mem_one_iff.mp (h1 ▸ by
            change (u : H) ∈ ((A * B : ReducedFinPowerMonoid H) : Set H)
            rw [reducedFinPowerMonoid_pair_mul_pair]; simp))
          have hX_notIrr : ¬IsPreorderIrreducible (ReducedFinPowerMonoid H) X := by
            rintro ⟨_, hno⟩
            have hA_nu := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr
              (fun h ↦ hu1 (ReducedFinPowerMonoid.pair_eq_one_iff.mp h))
            have hB_nu := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr
              (fun h ↦ hv1 (ReducedFinPowerMonoid.pair_eq_one_iff.mp h))
            have hA_prop : ProperTwoSidedDvd (ReducedFinPowerMonoid H) A X :=
              ⟨⟨1, B, by simp [X]⟩, fun hXA ↦ hv1 (by
                have hsub := reducedFinPowerMonoid_subset_of_twoSidedDvd hXA
                have hmem : (v : H) ∈ (A : Set H) := hsub (by
                  change (v : H) ∈ ((A * B : ReducedFinPowerMonoid H) : Set H)
                  rw [reducedFinPowerMonoid_pair_mul_pair]; simp)
                rw [ReducedFinPowerMonoid.coe_pair] at hmem
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
                rcases hmem with h | h
                · exact h
                · exact False.elim (huv (Units.ext h.symm)))⟩
            have hB_prop : ProperTwoSidedDvd (ReducedFinPowerMonoid H) B X :=
              ⟨⟨A, 1, by simp [X]⟩, fun hXB ↦ hu1 (by
                have hsub := reducedFinPowerMonoid_subset_of_twoSidedDvd hXB
                have hmem : (u : H) ∈ (B : Set H) := hsub (by
                  change (u : H) ∈ ((A * B : ReducedFinPowerMonoid H) : Set H)
                  rw [reducedFinPowerMonoid_pair_mul_pair]; simp)
                rw [ReducedFinPowerMonoid.coe_pair] at hmem
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
                rcases hmem with h | h
                · exact h
                · exact False.elim (huv (Units.ext h)))⟩
            exact hno A B hA_nu hB_nu hA_prop hB_prop rfl
          have hsharpX := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr hX1
          have hw1 := mem_minimalFactorizations_pair_mul hsharpX hA_irr hB_irr rfl hX_notIrr
          have hw2 := mem_minimalFactorizations_pair_mul hsharpX hA_irr hC_irr hX_eq hX_notIrr
          rcases eq_or_eq_of_factorizationEquiv_pair_mul
            (humf.minimalFactorizationEquiv X hsharpX _ hw1 _ hw2) with h | h
          · exact huv_u (ReducedFinPowerMonoid.pair_inj.mp h)
          · exact huv_v (ReducedFinPowerMonoid.pair_inj.mp h)

private lemma reducedFinPowerMonoid_unit_act_of_isUmF {H : Type*} [CommMonoid H]
    (humf : IsUmFMonoid (ReducedFinPowerMonoid H)) (u : Hˣ) (x : H) (hx_nu : ¬IsUnit x) :
    (u : H) * x = x := by
      have hu_sq := reducedFinPowerMonoid_unit_sq_of_isUmF humf
      have hunits_le2 := reducedFinPowerMonoid_units_le_two_of_isUmF humf
      by_cases hu : u = 1
      · subst hu; simp
      · by_contra hux
        have hu1 : (u : H) ≠ 1 := fun h ↦ hu (Units.ext h)
        have hx1 : x ≠ 1 := fun h ↦ hx_nu (h ▸ isUnit_one)
        have hux_nu : ¬IsUnit ((u : H) * x) := fun hux_u ↦
          hx_nu (isUnit_of_mul_isUnit_right hux_u)
        have hux1 : (u : H) * x ≠ 1 := fun h ↦ hux_nu (h ▸ isUnit_one)
        have hux_u : (u : H) * x ≠ (u : H) := fun h ↦ hux_nu (h.symm ▸ u.isUnit)
        let A := ReducedFinPowerMonoid.pair (u : H)
        let B := ReducedFinPowerMonoid.pair x
        let C := ReducedFinPowerMonoid.pair ((u : H) * x)
        have hA_irr := (reducedFinPowerMonoid_pair_isQuark hu1).isPreorderIrreducible
        have hB_irr := (reducedFinPowerMonoid_pair_isQuark hx1).isPreorderIrreducible
        have hC_irr := (reducedFinPowerMonoid_pair_isQuark hux1).isPreorderIrreducible
        let X := A * B
        have hX_eq : A * C = X := by
          apply SetLike.coe_injective
          change ((A * C : ReducedFinPowerMonoid H) : Set H) =
            ((A * B : ReducedFinPowerMonoid H) : Set H)
          rw [reducedFinPowerMonoid_pair_mul_pair, reducedFinPowerMonoid_pair_mul_pair]
          have hu2 : (u : H) * ((u : H) * x) = x := by
            have : ((u ^ 2 : Hˣ) : H) * x = x := by rw [hu_sq u]; simp
            simpa [sq, mul_assoc] using this
          ext z; simp only [hu2, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hX1 : X ≠ 1 := fun h1 ↦ hu1 (ReducedFinPowerMonoid.mem_one_iff.mp (h1 ▸ by
          change (u : H) ∈ ((A * B : ReducedFinPowerMonoid H) : Set H)
          rw [reducedFinPowerMonoid_pair_mul_pair]; simp))
        have hX_notIrr : ¬IsPreorderIrreducible (ReducedFinPowerMonoid H) X := by
          rintro ⟨_, hno⟩
          have hA_nu := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr
            (fun h ↦ hu1 (ReducedFinPowerMonoid.pair_eq_one_iff.mp h))
          have hB_nu := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr
            (fun h ↦ hx1 (ReducedFinPowerMonoid.pair_eq_one_iff.mp h))
          have hA_prop : ProperTwoSidedDvd (ReducedFinPowerMonoid H) A X :=
            ⟨⟨1, B, by simp [X]⟩, fun hXA ↦ hx1 (by
              have hsub := reducedFinPowerMonoid_subset_of_twoSidedDvd hXA
              have hmem : x ∈ (A : Set H) := hsub (by
                change x ∈ ((A * B : ReducedFinPowerMonoid H) : Set H)
                rw [reducedFinPowerMonoid_pair_mul_pair]; simp)
              rw [ReducedFinPowerMonoid.coe_pair] at hmem
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
              rcases hmem with h | h
              · exact h
              · exact False.elim (hx_nu (h ▸ u.isUnit)))⟩
          have hB_prop : ProperTwoSidedDvd (ReducedFinPowerMonoid H) B X :=
            ⟨⟨A, 1, by simp [X]⟩, fun hXB ↦ hu1 (by
              have hsub := reducedFinPowerMonoid_subset_of_twoSidedDvd hXB
              have hmem : (u : H) ∈ (B : Set H) := hsub (by
                change (u : H) ∈ ((A * B : ReducedFinPowerMonoid H) : Set H)
                rw [reducedFinPowerMonoid_pair_mul_pair]; simp)
              rw [ReducedFinPowerMonoid.coe_pair] at hmem
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
              rcases hmem with h | h
              · exact h
              · exact False.elim (hx_nu (h.symm ▸ u.isUnit)))⟩
          exact hno A B hA_nu hB_nu hA_prop hB_prop rfl
        have hsharpX := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr hX1
        have hw1 := mem_minimalFactorizations_pair_mul hsharpX hA_irr hB_irr rfl hX_notIrr
        have hw2 := mem_minimalFactorizations_pair_mul hsharpX hA_irr hC_irr hX_eq hX_notIrr
        rcases eq_or_eq_of_factorizationEquiv_pair_mul
          (humf.minimalFactorizationEquiv X hsharpX _ hw1 _ hw2) with h | h
        · exact hux_u (ReducedFinPowerMonoid.pair_inj.mp h)
        · exact hux (ReducedFinPowerMonoid.pair_inj.mp h)

private lemma reducedFinPowerMonoid_conditions_of_isUmFMonoid {H : Type*} [CommMonoid H]
    (humf : IsUmFMonoid (ReducedFinPowerMonoid H)) :
    (∀ x y : H, ¬IsUnit x → ¬IsUnit y → ¬IsUnit (x * y) ∧ (x * y = x ∨ x * y = y)) ∧
    (∀ u v : Hˣ, u = 1 ∨ v = 1 ∨ u = v) ∧
    (∀ (u : Hˣ) (x : H), ¬IsUnit x → (u : H) * x = x) := by
    have hu_sq := reducedFinPowerMonoid_unit_sq_of_isUmF humf
    have hunits_le2 := reducedFinPowerMonoid_units_le_two_of_isUmF humf
    have hunit_act := reducedFinPowerMonoid_unit_act_of_isUmF humf
    -- Step 3: `H \ Hˣ` is a breakable subsemigroup of `H`.
    refine ⟨fun x y hx_nu hy_nu ↦ ?_, hunits_le2, hunit_act⟩
    have hxy_nu : ¬IsUnit (x * y) := fun hxy_u ↦
      hx_nu (isUnit_of_mul_isUnit_left hxy_u)
    refine ⟨hxy_nu, ?_⟩
    by_contra hnot_br
    push Not at hnot_br
    obtain ⟨hxy_x, hxy_y⟩ := hnot_br
    have hx1 : x ≠ 1 := fun h ↦ hx_nu (h ▸ isUnit_one)
    have hy1 : y ≠ 1 := fun h ↦ hy_nu (h ▸ isUnit_one)
    have hidem : ∀ z : H, ¬IsUnit z → z * z = z := by
      intro z hz_nu
      by_contra hzz
      have hz1 : z ≠ 1 := fun h ↦ hz_nu (h ▸ isUnit_one)
      have hzz_nu : ¬IsUnit (z * z) := fun h ↦ hz_nu (isUnit_of_mul_isUnit_left h)
      have hzz1 : z * z ≠ 1 := fun h ↦ hzz_nu (h ▸ isUnit_one)
      let A := ReducedFinPowerMonoid.pair z
      let B := ReducedFinPowerMonoid.pair (z * z)
      have hA_irr := (reducedFinPowerMonoid_pair_isQuark hz1).isPreorderIrreducible
      have hB_irr := (reducedFinPowerMonoid_pair_isQuark hzz1).isPreorderIrreducible
      by_cases hz3 : z * (z * z) ∈ ({1, z, z * z} : Set H)
      · let X := A * A
        have hAB_eq : A * B = X := by
          apply SetLike.coe_injective
          change ((A * B : ReducedFinPowerMonoid H) : Set H) =
            ((A * A : ReducedFinPowerMonoid H) : Set H)
          rw [reducedFinPowerMonoid_pair_mul_pair, reducedFinPowerMonoid_pair_sq, sq]
          ext w
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz3 ⊢
          rcases hz3 with h | h | h <;> simp [h] <;> tauto
        have hX1 : X ≠ 1 := fun h1 ↦ hz1 (ReducedFinPowerMonoid.mem_one_iff.mp (h1 ▸ by
          change z ∈ ((A * A : ReducedFinPowerMonoid H) : Set H)
          rw [reducedFinPowerMonoid_pair_sq]; simp))
        have hX_notIrr : ¬IsPreorderIrreducible (ReducedFinPowerMonoid H) X := by
          rintro ⟨_, hno⟩
          have hA_nu := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr
            (fun h ↦ hz1 (ReducedFinPowerMonoid.pair_eq_one_iff.mp h))
          have hA_prop : ProperTwoSidedDvd (ReducedFinPowerMonoid H) A X :=
            ⟨⟨1, A, by simp [X]⟩, fun hXA ↦ hzz1 (by
              have hsub := reducedFinPowerMonoid_subset_of_twoSidedDvd hXA
              have hmem : z * z ∈ (A : Set H) := hsub (by
                change z * z ∈ ((A * A : ReducedFinPowerMonoid H) : Set H)
                rw [reducedFinPowerMonoid_pair_sq, sq]; simp)
              rw [ReducedFinPowerMonoid.coe_pair] at hmem
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
              rcases hmem with h | h
              · exact h
              · exact False.elim (hzz h))⟩
          exact hno A A hA_nu hA_nu hA_prop hA_prop rfl
        have hsharpX := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr hX1
        have hw1 := mem_minimalFactorizations_pair_mul hsharpX hA_irr hA_irr rfl hX_notIrr
        have hw2 := mem_minimalFactorizations_pair_mul hsharpX hA_irr hB_irr hAB_eq hX_notIrr
        rcases eq_or_eq_of_factorizationEquiv_pair_mul
          (humf.minimalFactorizationEquiv X hsharpX _ hw1 _ hw2) with h | h
        · exact hzz (ReducedFinPowerMonoid.pair_inj.mp h)
        · exact hzz (ReducedFinPowerMonoid.pair_inj.mp h)
      · let X := A * A * A
        have hX1 : X ≠ 1 := fun h1 ↦ hz1 (ReducedFinPowerMonoid.mem_one_iff.mp (h1 ▸ by
          exact ReducedFinPowerMonoid.mem_mul.mpr
            ⟨z, ReducedFinPowerMonoid.mem_mul.mpr ⟨z, by simp [A], 1, by simp [A], mul_one z⟩,
             1, by simp [A], mul_one z⟩))
        have hX_notIrr : ¬IsPreorderIrreducible (ReducedFinPowerMonoid H) X := by
          rintro ⟨_, hno⟩
          have hA_nu := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr
            (fun h ↦ hz1 (ReducedFinPowerMonoid.pair_eq_one_iff.mp h))
          have hAA_nu : A * A ∈ nonUnitDivisors (ReducedFinPowerMonoid H) :=
            reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr (fun h1 ↦ hz1
              (ReducedFinPowerMonoid.mem_one_iff.mp (h1 ▸ by
                change z ∈ ((A * A : ReducedFinPowerMonoid H) : Set H)
                rw [reducedFinPowerMonoid_pair_sq]; simp)))
          have hAA_prop : ProperTwoSidedDvd (ReducedFinPowerMonoid H) (A * A) X :=
            ⟨⟨1, A, by simp [X]⟩, fun hXAA ↦ hz3 (by
              have hsub := reducedFinPowerMonoid_subset_of_twoSidedDvd hXAA
              have hmem : z * (z * z) ∈ ((A * A : ReducedFinPowerMonoid H) : Set H) :=
                hsub (ReducedFinPowerMonoid.mem_mul.mpr
                  ⟨z * z, ReducedFinPowerMonoid.mem_mul.mpr
                    ⟨z, by simp [A], z, by simp [A], rfl⟩,
                   z, by simp [A], mul_comm _ _⟩)
              rwa [reducedFinPowerMonoid_pair_sq, sq] at hmem)⟩
          have hA_prop : ProperTwoSidedDvd (ReducedFinPowerMonoid H) A X :=
            ⟨⟨A * A, 1, by simp [X]⟩, fun hXA ↦ hzz1 (by
              have hsub := reducedFinPowerMonoid_subset_of_twoSidedDvd hXA
              have hmem : z * z ∈ (A : Set H) := hsub (ReducedFinPowerMonoid.mem_mul.mpr
                ⟨z * z, ReducedFinPowerMonoid.mem_mul.mpr
                  ⟨z, by simp [A], z, by simp [A], rfl⟩,
                 1, by simp [A], mul_one _⟩)
              rw [ReducedFinPowerMonoid.coe_pair] at hmem
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
              rcases hmem with h | h
              · exact h
              · exact False.elim (hzz h))⟩
          exact hno (A * A) A hAA_nu hA_nu hAA_prop hA_prop rfl
        have hAB_eq : A * B = X := by
          apply SetLike.coe_injective
          have hXset : (X : Set H) = {1, z, z * z, z * (z * z)} := by
            ext w
            simp only [X, ReducedFinPowerMonoid.coe_mul, Set.mem_mul,
              Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, t, ht, rfl⟩
              change u ∈ ({1, z} : Set H) at hu
              change v ∈ ({1, z} : Set H) at hv
              change t ∈ ({1, z} : Set H) at ht
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ht
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases ht with rfl | rfl
              · exact Or.inl (by simp)
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inr (Or.inl (by simp)))
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inr (Or.inl (by simp)))
              · exact Or.inr (Or.inr (Or.inl (by simp)))
              · exact Or.inr (Or.inr (Or.inr (by simp [mul_assoc])))
            · rintro (hw1 | hwz | hwz2 | hwz3)
              · exact ⟨1, ⟨1, by simp [A], 1, by simp [A], mul_one 1⟩, 1, by simp [A],
                  by simp [hw1]⟩
              · exact ⟨z, ⟨z, by simp [A], 1, by simp [A], mul_one z⟩, 1, by simp [A],
                  by simp [hwz]⟩
              · exact ⟨z * z, ⟨z, by simp [A], z, by simp [A], rfl⟩, 1, by simp [A],
                  by simp [hwz2]⟩
              · exact ⟨z * z, ⟨z, by simp [A], z, by simp [A], rfl⟩,
                  z, by simp [A], by rw [hwz3, mul_assoc]⟩
          rw [hXset, reducedFinPowerMonoid_pair_mul_pair]
        have hsharpX := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr hX1
        have hw2 := mem_minimalFactorizations_pair_mul hsharpX hA_irr hB_irr hAB_eq hX_notIrr
        let w3 := FreeSemigroup.of A * FreeSemigroup.of A * FreeSemigroup.of A
        have hw3 : w3 ∈ minimalFactorizations (ReducedFinPowerMonoid H) X := by
          refine ⟨⟨hsharpX, fun c hc ↦ ?_, rfl⟩, fun w' hw' ⟨hlt, τ, hτ⟩ ↦ ?_⟩
          · simp only [w3, wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl <;> exact hA_irr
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
                have := hw'.2.2; rwa [hsingle, hhd, wordEval_of] at this
              have hz3mem : z * (z * z) ∈ (A : Set H) := by
                rw [hevalA]
                exact ReducedFinPowerMonoid.mem_mul.mpr
                  ⟨z * z, ReducedFinPowerMonoid.mem_mul.mpr
                    ⟨z, by simp [A], z, by simp [A], rfl⟩,
                   z, by simp [A], mul_assoc z z z⟩
              rw [ReducedFinPowerMonoid.coe_pair] at hz3mem
              exact hz3 (by
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz3mem ⊢; tauto)
            · obtain ⟨a, b, rfl⟩ := freeSemigroup_eq_of_mul_of_of_wordLength_eq_two w' hlen2
              have ha : a = A := hallA a (by simp)
              have hb : b = A := hallA b (by simp)
              have hevalAA : A * A = X := by
                have := hw'.2.2; simpa [ha, hb, wordEval_mul, wordEval_of] using this
              have hz3mem : z * (z * z) ∈ ((A * A : ReducedFinPowerMonoid H) : Set H) := by
                rw [hevalAA]
                exact ReducedFinPowerMonoid.mem_mul.mpr
                  ⟨z * z, ReducedFinPowerMonoid.mem_mul.mpr
                    ⟨z, by simp [A], z, by simp [A], rfl⟩,
                   z, by simp [A], mul_assoc z z z⟩
              rw [reducedFinPowerMonoid_pair_sq, sq] at hz3mem
              exact hz3 hz3mem
        obtain ⟨hlen_eq, _, _⟩ := humf.minimalFactorizationEquiv X hsharpX _ hw2 _ hw3
        have h2 : wordLength (FreeSemigroup.of A * FreeSemigroup.of B) = 2 := rfl
        have h3 : wordLength w3 = 3 := rfl
        rw [h2, h3] at hlen_eq
        exact absurd hlen_eq (by decide)
    have hxx : x * x = x := hidem x hx_nu
    have hyy : y * y = y := hidem y hy_nu
    have hxy_neq : x ≠ y := fun h ↦ hxy_x (h ▸ hxx)
    let A := ReducedFinPowerMonoid.pair x
    let B := ReducedFinPowerMonoid.pair y
    let T : ReducedFinPowerMonoid H := ⟨{1, x, y}, by simp, Set.mem_insert 1 _⟩
    have hA_irr := (reducedFinPowerMonoid_pair_isQuark hx1).isPreorderIrreducible
    have hB_irr := (reducedFinPowerMonoid_pair_isQuark hy1).isPreorderIrreducible
    have hT_irr : IsPreorderIrreducible (ReducedFinPowerMonoid H) T := by
      have hT1 : T ≠ 1 := fun h1 ↦ hx1 (ReducedFinPowerMonoid.mem_one_iff.mp (h1 ▸ by
        change x ∈ ({1, x, y} : Set H); simp))
      refine ⟨reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr hT1,
        fun U V hUnu hVnu hUT hVT hTUV ↦ ?_⟩
      have hUsub : (U : Set H) ⊆ {1, x, y} := reducedFinPowerMonoid_subset_of_twoSidedDvd hUT.1
      have hVsub : (V : Set H) ⊆ {1, x, y} := reducedFinPowerMonoid_subset_of_twoSidedDvd hVT.1
      have hU_eq : U = A ∨ U = B := by
        have hU1 : U ≠ 1 := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mp hUnu
        have hUneT : U ≠ T := fun h ↦ hUT.2 (h ▸ twoSidedDvd_refl T)
        by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
        · apply False.elim (hUneT (ReducedFinPowerMonoid.ext fun w ↦
            ⟨fun hw ↦ hUsub hw, fun hw ↦ by
              change w ∈ ({1, x, y} : Set H) at hw
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
              rcases hw with rfl | rfl | rfl
              · exact U.one_mem
              · exact hxU
              · exact hyU⟩))
        · left
          apply ReducedFinPowerMonoid.ext; intro w
          refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
          · have := hUsub hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
            rcases this with rfl | rfl | rfl
            · exact ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inl rfl)
            · exact ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inr rfl)
            · exact False.elim (hyU hw)
          · rcases ReducedFinPowerMonoid.mem_pair_iff.mp hw with rfl | rfl
            · exact U.one_mem
            · exact hxU
        · right
          apply ReducedFinPowerMonoid.ext; intro w
          refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
          · have := hUsub hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
            rcases this with rfl | rfl | rfl
            · exact ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inl rfl)
            · exact False.elim (hxU hw)
            · exact ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inr rfl)
          · rcases ReducedFinPowerMonoid.mem_pair_iff.mp hw with rfl | rfl
            · exact U.one_mem
            · exact hyU
        · apply False.elim (hU1 (ReducedFinPowerMonoid.ext fun w ↦
            ⟨fun hw ↦ ?_, fun hw ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hw) ▸ U.one_mem⟩))
          have := hUsub hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
          rcases this with rfl | rfl | rfl
          · exact ReducedFinPowerMonoid.mem_one_iff.mpr rfl
          · exact False.elim (hxU hw)
          · exact False.elim (hyU hw)
      have hV_eq : V = A ∨ V = B := by
        have hV1 : V ≠ 1 := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mp hVnu
        have hVneT : V ≠ T := fun h ↦ hVT.2 (h ▸ twoSidedDvd_refl T)
        by_cases hxV : x ∈ V <;> by_cases hyV : y ∈ V
        · apply False.elim (hVneT (ReducedFinPowerMonoid.ext fun w ↦
            ⟨fun hw ↦ hVsub hw, fun hw ↦ by
              change w ∈ ({1, x, y} : Set H) at hw
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
              rcases hw with rfl | rfl | rfl
              · exact V.one_mem
              · exact hxV
              · exact hyV⟩))
        · left
          apply ReducedFinPowerMonoid.ext; intro w
          refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
          · have := hVsub hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
            rcases this with rfl | rfl | rfl
            · exact ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inl rfl)
            · exact ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inr rfl)
            · exact False.elim (hyV hw)
          · rcases ReducedFinPowerMonoid.mem_pair_iff.mp hw with rfl | rfl
            · exact V.one_mem
            · exact hxV
        · right
          apply ReducedFinPowerMonoid.ext; intro w
          refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
          · have := hVsub hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
            rcases this with rfl | rfl | rfl
            · exact ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inl rfl)
            · exact False.elim (hxV hw)
            · exact ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inr rfl)
          · rcases ReducedFinPowerMonoid.mem_pair_iff.mp hw with rfl | rfl
            · exact V.one_mem
            · exact hyV
        · apply False.elim (hV1 (ReducedFinPowerMonoid.ext fun w ↦
            ⟨fun hw ↦ ?_, fun hw ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hw) ▸ V.one_mem⟩))
          have := hVsub hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
          rcases this with rfl | rfl | rfl
          · exact ReducedFinPowerMonoid.mem_one_iff.mpr rfl
          · exact False.elim (hxV hw)
          · exact False.elim (hyV hw)
      rcases hU_eq with rfl | rfl <;> rcases hV_eq with rfl | rfl
      · have hxymem : y ∈ (T : Set H) := by change y ∈ ({1, x, y} : Set H); simp
        rw [hTUV, reducedFinPowerMonoid_pair_sq, sq, hxx] at hxymem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxymem
        tauto
      · have hxymem : x * y ∈ (T : Set H) := by
          rw [hTUV, reducedFinPowerMonoid_pair_mul_pair]; simp
        change x * y ∈ ({1, x, y} : Set H) at hxymem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxymem
        rcases hxymem with h1 | h2 | h3
        · exact hxy_nu (h1 ▸ isUnit_one)
        · exact hxy_x h2
        · exact hxy_y h3
      · have hxymem : x * y ∈ (T : Set H) := by
          rw [hTUV, reducedFinPowerMonoid_pair_mul_pair, mul_comm y x]; simp
        change x * y ∈ ({1, x, y} : Set H) at hxymem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxymem
        rcases hxymem with h1 | h2 | h3
        · exact hxy_nu (h1 ▸ isUnit_one)
        · exact hxy_x h2
        · exact hxy_y h3
      · have hxmem : x ∈ (T : Set H) := by change x ∈ ({1, x, y} : Set H); simp
        rw [hTUV, reducedFinPowerMonoid_pair_sq, sq, hyy] at hxmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxmem
        tauto
    let X := A * B
    have hTT_eq : T * T = X := by
      apply SetLike.coe_injective
      change ((T * T : ReducedFinPowerMonoid H) : Set H) =
        ((A * B : ReducedFinPowerMonoid H) : Set H)
      rw [reducedFinPowerMonoid_pair_mul_pair]
      ext w
      simp only [ReducedFinPowerMonoid.coe_mul, Set.mem_mul,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        change u ∈ ({1, x, y} : Set H) at hu
        change v ∈ ({1, x, y} : Set H) at hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with hu1 | hux | huy <;> rcases hv with hv1 | hvx | hvy <;>
          simp [*, mul_comm y x]
      · have hxT : x ∈ T := by change x ∈ ({1, x, y} : Set H); simp
        have hyT : y ∈ T := by change y ∈ ({1, x, y} : Set H); simp
        rintro (hw1 | hwx | hwy | hwxy)
        · exact ⟨1, T.one_mem, 1, T.one_mem, (mul_one 1).trans hw1.symm⟩
        · exact ⟨x, hxT, 1, T.one_mem, (mul_one x).trans hwx.symm⟩
        · exact ⟨y, hyT, 1, T.one_mem, (mul_one y).trans hwy.symm⟩
        · exact ⟨x, hxT, y, hyT, hwxy.symm⟩
    have hX1 : X ≠ 1 := fun h1 ↦ hx1 (ReducedFinPowerMonoid.mem_one_iff.mp (h1 ▸ by
      change x ∈ ((A * B : ReducedFinPowerMonoid H) : Set H)
      rw [reducedFinPowerMonoid_pair_mul_pair]; simp))
    have hX_notIrr : ¬IsPreorderIrreducible (ReducedFinPowerMonoid H) X := by
      rintro ⟨_, hno⟩
      have hA_nu := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr
        (fun h ↦ hx1 (ReducedFinPowerMonoid.pair_eq_one_iff.mp h))
      have hB_nu := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr
        (fun h ↦ hy1 (ReducedFinPowerMonoid.pair_eq_one_iff.mp h))
      have hA_prop : ProperTwoSidedDvd (ReducedFinPowerMonoid H) A X :=
        ⟨⟨1, B, by simp [X]⟩, fun hXA ↦ hy1 (by
          have hsub := reducedFinPowerMonoid_subset_of_twoSidedDvd hXA
          have hmem : y ∈ (A : Set H) := hsub (by
            change y ∈ ((A * B : ReducedFinPowerMonoid H) : Set H)
            rw [reducedFinPowerMonoid_pair_mul_pair]; simp)
          rw [ReducedFinPowerMonoid.coe_pair] at hmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; tauto)⟩
      have hB_prop : ProperTwoSidedDvd (ReducedFinPowerMonoid H) B X :=
        ⟨⟨A, 1, by simp [X]⟩, fun hXB ↦ hx1 (by
          have hsub := reducedFinPowerMonoid_subset_of_twoSidedDvd hXB
          have hmem : x ∈ (B : Set H) := hsub (by
            change x ∈ ((A * B : ReducedFinPowerMonoid H) : Set H)
            rw [reducedFinPowerMonoid_pair_mul_pair]; simp)
          rw [ReducedFinPowerMonoid.coe_pair] at hmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; tauto)⟩
      exact hno A B hA_nu hB_nu hA_prop hB_prop rfl
    have hsharpX := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr hX1
    have hw1 := mem_minimalFactorizations_pair_mul hsharpX hA_irr hB_irr rfl hX_notIrr
    have hw2 := mem_minimalFactorizations_pair_mul hsharpX hT_irr hT_irr hTT_eq hX_notIrr
    obtain ⟨_, σ, hσ⟩ := humf.minimalFactorizationEquiv X hsharpX _ hw1 _ hw2
    let w1 := FreeSemigroup.of A * FreeSemigroup.of B
    let w2 := FreeSemigroup.of T * FreeSemigroup.of T
    have hlen_w1 : wordLength w1 = 2 := rfl
    let idx0 : Fin (wordLength w1) := ⟨0, hlen_w1 ▸ (by decide : 0 < 2)⟩
    have hsym := reducedFinPowerMonoid_twoSidedAssoc_iff_eq.mp (hσ idx0)
    have hl1 : (wordLetters w1)[idx0.1] = A := rfl
    have hr1 : (wordLetters w2)[(σ idx0).1] = T := by
      have hlen_w2 : wordLength w2 = 2 := rfl
      have hfin2 : (σ idx0).1 < 2 := hlen_w2 ▸ (σ idx0).2
      have h0lt : 0 < (wordLetters w2).length := by
        rw [← wordLength_eq_length_wordLetters]; omega
      have h1lt : 1 < (wordLetters w2).length := by
        rw [← wordLength_eq_length_wordLetters]; omega
      rcases (by omega : (σ idx0).1 = 0 ∨ (σ idx0).1 = 1) with k0 | k1
      · have h0 : (wordLetters w2)[(σ idx0).1] = (wordLetters w2)[0]'h0lt := by
          congr 1
        exact h0.trans rfl
      · have h1 : (wordLetters w2)[(σ idx0).1] = (wordLetters w2)[1]'h1lt := by
          congr 1
        exact h1.trans rfl
    have hAT : A = T := hl1.symm.trans (hsym.trans hr1)
    have hymem : y ∈ (A : Set H) := by
      rw [hAT]; change y ∈ ({1, x, y} : Set H); simp
    rw [ReducedFinPowerMonoid.coe_pair] at hymem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hymem
    tauto

private lemma reducedFinPowerMonoid_isUmFMonoid_of_conditions {H : Type*} [CommMonoid H]
    (hbreak : ∀ x y : H, ¬IsUnit x → ¬IsUnit y → ¬IsUnit (x * y) ∧ (x * y = x ∨ x * y = y))
    (hunits : ∀ u v : Hˣ, u = 1 ∨ v = 1 ∨ u = v)
    (hact : ∀ (u : Hˣ) (x : H), ¬IsUnit x → (u : H) * x = x) :
    IsUmFMonoid (ReducedFinPowerMonoid H) := by
    have hmul_eq_union : ∀ A B : ReducedFinPowerMonoid H,
        ((A * B : ReducedFinPowerMonoid H) : Set H) = (A : Set H) ∪ (B : Set H) := by
      intro A B
      ext z
      simp only [ReducedFinPowerMonoid.coe_mul, Set.mem_mul, Set.mem_union]
      constructor
      · rintro ⟨a, haA, b, hbB, rfl⟩
        by_cases ha_u : IsUnit a <;> by_cases hb_u : IsUnit b
        · obtain ⟨u, rfl⟩ := ha_u
          obtain ⟨v, rfl⟩ := hb_u
          rcases hunits u v with rfl | rfl | rfl
          · exact Or.inr (by simpa using hbB)
          · exact Or.inl (by simpa using haA)
          · have hu_inv : u⁻¹ = u := by
              rcases hunits u u⁻¹ with h1 | h2 | h3
              · rw [h1, inv_one]
              · rw [h2, inv_eq_one.mp h2]
              · exact h3.symm
            have hu2 : (u : H) * (u : H) = 1 := by
              calc (u : H) * (u : H) = (u : H) * ((u⁻¹ : Hˣ) : H) := by rw [hu_inv]
                _ = 1 := Units.mul_inv u
            rw [hu2]
            exact Or.inl A.one_mem
        · obtain ⟨u, rfl⟩ := ha_u
          rw [hact u b hb_u]
          exact Or.inr hbB
        · obtain ⟨v, rfl⟩ := hb_u
          rw [mul_comm, hact v a ha_u]
          exact Or.inl haA
        · rcases (hbreak a b ha_u hb_u).2 with h | h <;> rw [h]
          · exact Or.inl haA
          · exact Or.inr hbB
      · rintro (hzA | hzB)
        · exact ⟨z, hzA, 1, B.one_mem, mul_one z⟩
        · exact ⟨1, A.one_mem, z, hzB, one_mul z⟩
    have hirr_pair : ∀ C : ReducedFinPowerMonoid H,
        IsPreorderIrreducible (ReducedFinPowerMonoid H) C →
        ∃ a : H, a ≠ 1 ∧ C = ReducedFinPowerMonoid.pair a := by
      intro C hC
      have hC1 : C ≠ 1 := reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mp hC.1
      obtain ⟨a, haC, ha1⟩ : ∃ a ∈ C, a ≠ 1 := by
        by_contra hall1; push Not at hall1
        exact hC1 (ReducedFinPowerMonoid.ext fun w ↦
          ⟨fun hw ↦ ReducedFinPowerMonoid.mem_one_iff.mpr (hall1 w hw),
           fun hw ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hw) ▸ C.one_mem⟩)
      refine ⟨a, ha1, ?_⟩
      by_contra hne_pair
      let D : ReducedFinPowerMonoid H :=
        ⟨(C : Set H) \ {a}, C.coe_finite.sdiff, ⟨C.one_mem, ha1.symm⟩⟩
      have hD1 : D ≠ 1 := fun h1 ↦ hne_pair (ReducedFinPowerMonoid.ext fun w ↦ by
        refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
        · by_cases hwa : w = a
          · exact ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inr hwa)
          · have hwD : w ∈ (1 : ReducedFinPowerMonoid H) := h1 ▸ (⟨hw, hwa⟩ : w ∈ D)
            exact ReducedFinPowerMonoid.mem_pair_iff.mpr
              (Or.inl (ReducedFinPowerMonoid.mem_one_iff.mp hwD))
        · rcases ReducedFinPowerMonoid.mem_pair_iff.mp hw with rfl | rfl
          · exact C.one_mem
          · exact haC)
      have hCD : D * ReducedFinPowerMonoid.pair a = C := by
        apply SetLike.coe_injective
        rw [hmul_eq_union, ReducedFinPowerMonoid.coe_pair]
        ext w
        change (w ∈ (C : Set H) ∧ w ≠ a) ∨ w ∈ ({1, a} : Set H) ↔ w ∈ (C : Set H)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (⟨hw, _⟩ | rfl | rfl)
          · exact hw
          · exact C.one_mem
          · exact haC
        · intro hw
          by_cases hwa : w = a
          · exact Or.inr (Or.inr hwa)
          · exact Or.inl ⟨hw, hwa⟩
      have hD_prop : ProperTwoSidedDvd (ReducedFinPowerMonoid H) D C :=
        ⟨⟨1, ReducedFinPowerMonoid.pair a, by simp [hCD]⟩, fun hCD' ↦ by
          have hsub := reducedFinPowerMonoid_subset_of_twoSidedDvd hCD'
          exact (hsub haC).2 rfl⟩
      have hP_prop : ProperTwoSidedDvd (ReducedFinPowerMonoid H) (ReducedFinPowerMonoid.pair a) C :=
        ⟨⟨D, 1, by simp [hCD]⟩, fun hCP ↦ hne_pair (ReducedFinPowerMonoid.ext fun w ↦
          ⟨fun hw ↦ reducedFinPowerMonoid_subset_of_twoSidedDvd hCP hw,
           fun hw ↦ by
             rcases ReducedFinPowerMonoid.mem_pair_iff.mp hw with rfl | rfl
             · exact C.one_mem
             · exact haC⟩)⟩
      exact hC.2 D (ReducedFinPowerMonoid.pair a)
        (reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr hD1)
        (reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr
          (fun h ↦ ha1 (ReducedFinPowerMonoid.pair_eq_one_iff.mp h)))
        hD_prop hP_prop hCD.symm
    refine
      { factorizations_nonempty :=
          (reducedFinPowerMonoid_isFactorableMonoid H).factorizations_nonempty
        minimalFactorizationEquiv := fun X hX w₁ hw₁ w₂ hw₂ ↦ ?_ }
    have hword_union : ∀ w : FreeSemigroup (ReducedFinPowerMonoid H),
        ((wordEval w : ReducedFinPowerMonoid H) : Set H) = ⋃ c ∈ wordLetters w, (c : Set H) := by
      intro w
      cases w with
      | mk hd tl =>
        induction tl generalizing hd with
        | nil =>
          rw [show (⟨hd, []⟩ : FreeSemigroup _) = FreeSemigroup.of hd from rfl, wordEval_of,
            wordLetters_of]
          simp
        | cons b t ih =>
          have hsplit : (⟨hd, b :: t⟩ : FreeSemigroup (ReducedFinPowerMonoid H)) =
              FreeSemigroup.of hd * ⟨b, t⟩ := rfl
          rw [hsplit, wordEval_mul, hmul_eq_union, ih b, wordLetters_mul, wordLetters_of]
          ext z; simp
    have hmin_props : ∀ w ∈ minimalFactorizations (ReducedFinPowerMonoid H) X,
        (wordLetters w).Nodup ∧
        ∀ a : H, a ∈ X ∧ a ≠ 1 ↔ ReducedFinPowerMonoid.pair a ∈ wordLetters w := by
      intro w hw
      have hletters_pair : ∀ c ∈ wordLetters w, ∃ a : H, a ≠ 1 ∧ c = ReducedFinPowerMonoid.pair a :=
        fun c hc ↦ hirr_pair c (hw.1.2.1 c hc)
      have hcov : ∀ a : H, a ∈ X ∧ a ≠ 1 → ReducedFinPowerMonoid.pair a ∈ wordLetters w := by
        rintro a ⟨haX, ha1⟩
        have ha_eval : a ∈ ((wordEval w : ReducedFinPowerMonoid H) : Set H) := hw.1.2.2 ▸ haX
        rw [hword_union, Set.mem_iUnion] at ha_eval
        obtain ⟨c, hc⟩ := ha_eval
        rw [Set.mem_iUnion] at hc
        obtain ⟨hcw, hac⟩ := hc
        obtain ⟨b, hb1, rfl⟩ := hletters_pair c hcw
        change a ∈ ({1, b} : Set H) at hac
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hac
        rcases hac with rfl | rfl
        · exact False.elim (ha1 rfl)
        · exact hcw
      have hmem_of : ∀ a : H, ReducedFinPowerMonoid.pair a ∈ wordLetters w → a ∈ X ∧ a ≠ 1 := by
        intro a ha_mem
        obtain ⟨b, hb1, heq⟩ := hletters_pair _ ha_mem
        have hab : a = b := ReducedFinPowerMonoid.pair_inj.mp heq
        subst hab
        refine ⟨?_, hb1⟩
        rw [← SetLike.mem_coe, ← hw.1.2.2, hword_union]
        exact Set.mem_iUnion₂.mpr ⟨ReducedFinPowerMonoid.pair a, ha_mem,
          ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inr rfl)⟩
      refine ⟨?_, fun a ↦ ⟨hcov a, hmem_of a⟩⟩
      by_contra hnot_nodup
      rw [List.nodup_iff_injective_getElem, Function.Injective] at hnot_nodup
      push Not at hnot_nodup
      obtain ⟨i₀, j₀, heq_ij, hne_ij⟩ := hnot_nodup
      have hne_val : i₀.1 ≠ j₀.1 := Fin.val_ne_of_ne hne_ij
      have hi₀_lt : i₀.1 < (wordLetters w).length := i₀.2
      have hj₀_lt : j₀.1 < (wordLetters w).length := j₀.2
      let l' := (wordLetters w).eraseIdx j₀.1
      have hl'_len : l'.length = (wordLetters w).length - 1 := List.length_eraseIdx_of_lt hj₀_lt
      have hl'_ne : l' ≠ [] := List.ne_nil_of_length_pos (by omega)
      cases hl' : l' with
      | nil => exact False.elim (hl'_ne hl')
      | cons hd' tl' =>
        let w' : FreeSemigroup (ReducedFinPowerMonoid H) := ⟨hd', tl'⟩
        have hw'_letters : wordLetters w' = l' := by rw [wordLetters_def, ← hl']
        have hw'_len : wordLength w' = l'.length := by
          rw [wordLength_eq_length_wordLetters, hw'_letters]
        have hw'_eval : wordEval w' = X := by
          apply SetLike.coe_injective
          rw [hword_union w', ← hw.1.2.2, hword_union w, hw'_letters]
          ext z
          simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨c, hc, hzc⟩
            exact ⟨c, List.mem_of_mem_eraseIdx hc, hzc⟩
          · rintro ⟨c, hc, hzc⟩
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
            refine ⟨(wordLetters w)[k], ?_, hzc⟩
            by_cases hkj : k = j₀.1
            · subst hkj
              rw [← heq_ij]
              by_cases hilt : i₀.1 < j₀.1
              · have hi_len : i₀.1 < l'.length := by omega
                have hi_eq : l'[i₀.1] = (wordLetters w)[i₀.1] :=
                  List.getElem_eraseIdx_of_lt hi_len hilt
                rw [← hi_eq]
                exact List.getElem_mem _
              · have hi1_len : i₀.1 - 1 < l'.length := by omega
                have hi1_eq : l'[i₀.1 - 1] = (wordLetters w)[i₀.1 - 1 + 1] :=
                  List.getElem_eraseIdx_of_ge hi1_len (by omega)
                simp only [Nat.sub_add_cancel (by omega : 1 ≤ i₀.1)] at hi1_eq
                rw [← hi1_eq]
                exact List.getElem_mem _
            · by_cases hlt_kj : k < j₀.1
              · have hk_len : k < l'.length := by omega
                have hk_eq : l'[k] = (wordLetters w)[k] :=
                  List.getElem_eraseIdx_of_lt hk_len hlt_kj
                rw [← hk_eq]
                exact List.getElem_mem _
              · have hk1_len : k - 1 < l'.length := by omega
                have hk1_eq : l'[k - 1] = (wordLetters w)[k - 1 + 1] :=
                  List.getElem_eraseIdx_of_ge hk1_len (by omega)
                simp only [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hk1_eq
                rw [← hk1_eq]
                exact List.getElem_mem _
        have hw'_fac : w' ∈ factorizations (ReducedFinPowerMonoid H) X :=
          ⟨hX, fun c hc ↦ hw.1.2.1 c (List.mem_of_mem_eraseIdx (hw'_letters ▸ hc)), hw'_eval⟩
        have hlt_len : wordLength w' < wordLength w := by
          rw [hw'_len, hl'_len, wordLength_eq_length_wordLetters]
          omega
        let f : Fin (wordLength w') → Fin (wordLength w) := fun k ↦
          ⟨if k.1 < j₀.1 then k.1 else k.1 + 1, by
            have hk : k.1 < l'.length := hw'_len ▸ k.2
            have hw_len : wordLength w = (wordLetters w).length :=
              wordLength_eq_length_wordLetters w
            rw [hw_len]
            split_ifs <;> omega⟩
        have hf_inj : Function.Injective f := by
          intro k₁ k₂ hfk
          have hval : (if k₁.1 < j₀.1 then k₁.1 else k₁.1 + 1) =
              (if k₂.1 < j₀.1 then k₂.1 else k₂.1 + 1) := congrArg Fin.val hfk
          ext
          split_ifs at hval <;> omega
        refine hw.2 w' hw'_fac ⟨hlt_len, ⟨f, hf_inj⟩, fun k ↦ ?_⟩
        have hk_len : k.1 < l'.length := hw'_len ▸ k.2
        have hget_w' : (wordLetters w')[k.1] = l'[k.1] := by
          simp only [hw'_letters]
        change TwoSidedAssoc (ReducedFinPowerMonoid H)
          (wordLetters w')[k.1] (wordLetters w)[(f k).1]
        rw [hget_w']
        by_cases hkj : k.1 < j₀.1
        · rw [List.getElem_eraseIdx_of_lt hk_len hkj]
          have hget_w : (wordLetters w)[(f k).1] = (wordLetters w)[k.1] := by
            simp only [f, ite_eq_left hkj]
          rw [hget_w]
          exact twoSidedAssoc_refl _
        · rw [List.getElem_eraseIdx_of_ge hk_len (by omega)]
          have hget_w : (wordLetters w)[(f k).1] = (wordLetters w)[k.1 + 1] := by
            simp only [f, ite_eq_right hkj]
          rw [hget_w]
          exact twoSidedAssoc_refl _
    obtain ⟨hnodup₁, hiff₁⟩ := hmin_props w₁ hw₁
    obtain ⟨hnodup₂, hiff₂⟩ := hmin_props w₂ hw₂
    have hmem_iff : ∀ c : ReducedFinPowerMonoid H, c ∈ wordLetters w₁ ↔ c ∈ wordLetters w₂ := by
      intro c
      constructor
      · intro hc₁
        obtain ⟨a, ha1, rfl⟩ := hirr_pair c (hw₁.1.2.1 c hc₁)
        exact (hiff₂ a).mp ((hiff₁ a).mpr hc₁)
      · intro hc₂
        obtain ⟨a, ha1, rfl⟩ := hirr_pair c (hw₂.1.2.1 c hc₂)
        exact (hiff₁ a).mp ((hiff₂ a).mpr hc₂)
    have hperm : (wordLetters w₁).Perm (wordLetters w₂) :=
      (List.perm_ext_iff_of_nodup hnodup₁ hnodup₂).mpr hmem_iff
    obtain ⟨hlen_list, σ₀, hσ₀⟩ := exists_perm_getElem_of_perm hperm
    have hlen_w : wordLength w₁ = wordLength w₂ := by
      rw [wordLength_eq_length_wordLetters, wordLength_eq_length_wordLetters, hlen_list]
    let cast₁ : Fin (wordLength w₁) ≃ Fin (wordLetters w₁).length :=
      finCongr (wordLength_eq_length_wordLetters w₁)
    let cast₂ : Fin (wordLength w₂) ≃ Fin (wordLetters w₂).length :=
      finCongr (wordLength_eq_length_wordLetters w₂)
    let castList : Fin (wordLetters w₁).length ≃ Fin (wordLetters w₂).length :=
      finCongr hlen_list
    let σ : Equiv.Perm (Fin (wordLength w₁)) :=
      (cast₁.trans (σ₀.trans (castList.trans cast₂.symm))).trans (finCongr hlen_w.symm)
    refine ⟨hlen_w, σ, fun i ↦ ?_⟩
    have hget : (wordLetters w₁)[i.1] =
        (wordLetters w₂)[(σ i).1]'(by
          rw [← wordLength_eq_length_wordLetters, ← hlen_w]; exact (σ i).2) := hσ₀ (cast₁ i)
    exact hget ▸ twoSidedAssoc_refl _

/-- **Theorem 4.18 (`sec_04.tex`, line 462)**: For a commutative monoid $H$,
$\mathcal{P}_{\mathrm{fin},1}(H)$ is `UmF` if and only if:
1. $H \setminus H^\times$ is a breakable subsemigroup of $H$ ($xy \notin H^\times$ and
   $xy \in \{x, y\}$ for all non-units $x, y \in H$),
2. $H^\times$ is trivial or cyclic of order $2$ (any two non-identity units coincide), and
3. $ux = x$ for all $u \in H^\times$ and $x \in H \setminus H^\times$. -/
theorem reducedFinPowerMonoid_isUmFMonoid_iff_of_commMonoid (H : Type*) [CommMonoid H] :
    IsUmFMonoid (ReducedFinPowerMonoid H) ↔
      (∀ x y : H, ¬IsUnit x → ¬IsUnit y → ¬IsUnit (x * y) ∧ (x * y = x ∨ x * y = y)) ∧
      (∀ u v : Hˣ, u = 1 ∨ v = 1 ∨ u = v) ∧
      (∀ (u : Hˣ) (x : H), ¬IsUnit x → (u : H) * x = x) :=
  ⟨reducedFinPowerMonoid_conditions_of_isUmFMonoid,
   fun ⟨hbreak, hunits, hact⟩ ↦ reducedFinPowerMonoid_isUmFMonoid_of_conditions hbreak hunits hact⟩

end Theorem418

end Papers.arxiv_2602_15754
