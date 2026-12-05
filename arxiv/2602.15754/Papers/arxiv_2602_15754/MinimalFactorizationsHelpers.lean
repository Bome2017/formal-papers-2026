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

public import Papers.arxiv_2602_15754.PowerMonoidOrderAndQuarks

/-!
# Helper Lemmas for Minimal Factorizations in Reduced Finitary Power Monoids

This module provides structural helper lemmas for words in `FreeSemigroup`, two-element sets in
`ReducedFinPowerMonoid`, and groups of exponent $3$, supporting the proofs of Theorems 4.17 and 4.18
in Salvatore Tringali, *Power monoids and their arithmetic: a survey* (`arXiv:2602.15754`).

## Main declarations

- `Papers.arxiv_2602_15754.freeSemigroup_eq_of_of_wordLength_eq_one`,
  `Papers.arxiv_2602_15754.freeSemigroup_eq_of_mul_of_of_wordLength_eq_two`: short-word
  characterizations in `FreeSemigroup`.
- `Papers.arxiv_2602_15754.reducedFinPowerMonoid_pair_irreducible_of_sq_ne`,
  `Papers.arxiv_2602_15754.sq_ne_of_isAtomicMonoid_reducedFinPowerMonoid`,
  `Papers.arxiv_2602_15754.minimalAtomicFactorizations_of_len_two`: atomicity and minimal
  factorization criteria for two-element sets in $\mathcal{P}_{\mathrm{fin},1}(H)$.
- `Papers.arxiv_2602_15754.exists_commuting_pair_of_exponent_three`: existence of two commuting
  independent elements in any group of exponent $3$ with more than $3$ elements.

## Source correspondence

- `sec_04.tex` (Section 4.4): supporting lemmas for Theorems 4.17 and 4.18.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_15754

open scoped Pointwise

/-! ### Short-Word Characterizations in Free Semigroups -/

section WordHelpers

/-- A word in `FreeSemigroup α` of length `1` is a single letter `FreeSemigroup.of w.head`. -/
lemma freeSemigroup_eq_of_of_wordLength_eq_one {α : Type*} (w : FreeSemigroup α)
    (h : wordLength w = 1) : w = FreeSemigroup.of w.head := by
  cases w with
  | mk hd tl =>
    rw [wordLength_def] at h
    cases tl with
    | nil => rfl
    | cons _ _ => simp at h

/-- A word in `FreeSemigroup α` of length `2` is a product
`FreeSemigroup.of a * FreeSemigroup.of b`. -/
lemma freeSemigroup_eq_of_mul_of_of_wordLength_eq_two {α : Type*} (w : FreeSemigroup α)
    (h : wordLength w = 2) : ∃ a b : α, w = FreeSemigroup.of a * FreeSemigroup.of b := by
  cases w with
  | mk hd tl =>
    rw [wordLength_def] at h
    cases tl with
    | nil => simp at h
    | cons b tl' =>
      cases tl' with
      | nil => exact ⟨hd, b, rfl⟩
      | cons _ _ => simp at h

end WordHelpers

/-! ### Two-Element Sets and Atomicity in Reduced Finitary Power Monoids -/

section ReducedPowerPairHelpers

variable {H : Type*} [Monoid H]

/-- An element of `ReducedFinPowerMonoid H` is a unit iff it equals `1`. -/
lemma reducedFinPowerMonoid_isUnit_iff_eq_one {A : ReducedFinPowerMonoid H} :
    IsUnit A ↔ A = 1 := by
  refine ⟨?_, fun h ↦ h ▸ isUnit_one⟩
  rintro ⟨u, rfl⟩
  have := reducedFinPowerMonoid_subsingleton_units H
  exact congrArg Units.val (Subsingleton.elim u 1)

/-- Membership in `nonUnitDivisors (ReducedFinPowerMonoid H)` is equivalent to `A ≠ 1`. -/
lemma reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one {A : ReducedFinPowerMonoid H} :
    A ∈ nonUnitDivisors (ReducedFinPowerMonoid H) ↔ A ≠ 1 := by
  rw [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
    (reducedFinPowerMonoid_isDedekindFiniteMonoid H), Set.mem_ofPred_eq,
    reducedFinPowerMonoid_isUnit_iff_eq_one]

/-- Two-sided associatedness in `ReducedFinPowerMonoid H` coincides with equality. -/
lemma reducedFinPowerMonoid_twoSidedAssoc_iff_eq {A B : ReducedFinPowerMonoid H} :
    TwoSidedAssoc (ReducedFinPowerMonoid H) A B ↔ A = B := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h ▸ twoSidedAssoc_refl A⟩
  exact ReducedFinPowerMonoid.ext fun x ↦
    ⟨fun hx ↦ reducedFinPowerMonoid_subset_of_twoSidedDvd h1 hx,
     fun hx ↦ reducedFinPowerMonoid_subset_of_twoSidedDvd h2 hx⟩

/-- Underlying set of `{1, x} * {1, y}` in `ReducedFinPowerMonoid H`. -/
lemma reducedFinPowerMonoid_pair_mul_pair (x y : H) :
    ((ReducedFinPowerMonoid.pair x * ReducedFinPowerMonoid.pair y :
      ReducedFinPowerMonoid H) : Set H) = {1, x, y, x * y} := by
  ext z
  simp only [ReducedFinPowerMonoid.coe_mul, Set.mem_mul, ReducedFinPowerMonoid.coe_pair,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with ha1 | hax <;> rcases hb with hb1 | hby <;> simp [*]
  · rintro (hz1 | hzx | hzy | hzxy)
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp [hz1]⟩
    · exact ⟨x, Or.inr rfl, 1, Or.inl rfl, by simp [hzx]⟩
    · exact ⟨1, Or.inl rfl, y, Or.inr rfl, by simp [hzy]⟩
    · exact ⟨x, Or.inr rfl, y, Or.inr rfl, hzxy.symm⟩

/-- Underlying set of `{1, x} * {1, x}` in `ReducedFinPowerMonoid H`. -/
lemma reducedFinPowerMonoid_pair_sq (x : H) :
    ((ReducedFinPowerMonoid.pair x * ReducedFinPowerMonoid.pair x :
      ReducedFinPowerMonoid H) : Set H) = {1, x, x ^ 2} := by
  rw [reducedFinPowerMonoid_pair_mul_pair, sq]
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- When `x^2 = 1` or `x^2 = x`, `{1, x}` is idempotent in `ReducedFinPowerMonoid H`. -/
lemma reducedFinPowerMonoid_pair_sq_eq_self {x : H} (hsq : x ^ 2 = 1 ∨ x ^ 2 = x) :
    ReducedFinPowerMonoid.pair x * ReducedFinPowerMonoid.pair x = ReducedFinPowerMonoid.pair x := by
  apply SetLike.coe_injective
  rw [reducedFinPowerMonoid_pair_sq, ReducedFinPowerMonoid.coe_pair]
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hsq with h1 | h2
  · rw [h1]; tauto
  · rw [h2]; tauto

/-- If `x ≠ 1`, `x^2 ≠ 1`, and `x^2 ≠ x`, then `{1, x}` is an atom (`Irreducible`) in
`ReducedFinPowerMonoid H`. -/
lemma reducedFinPowerMonoid_pair_irreducible_of_sq_ne {x : H} (hx : x ≠ 1)
    (hsq1 : x ^ 2 ≠ 1) (hsqx : x ^ 2 ≠ x) :
    Irreducible (ReducedFinPowerMonoid.pair x) := by
  have hnu : ¬IsUnit (ReducedFinPowerMonoid.pair x) := fun hu ↦
    hx (ReducedFinPowerMonoid.pair_eq_one_iff.mp
      (reducedFinPowerMonoid_isUnit_iff_eq_one.mp hu))
  refine ⟨hnu, fun {A B} hAB ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  have hA1 : A ≠ 1 := fun h1 ↦ hboth.1 (h1 ▸ isUnit_one)
  have hB1 : B ≠ 1 := fun h1 ↦ hboth.2 (h1 ▸ isUnit_one)
  have hAsub : (A : Set H) ⊆ {1, x} :=
    reducedFinPowerMonoid_subset_of_twoSidedDvd ⟨1, B, by rw [one_mul, ← hAB]⟩
  have hBsub : (B : Set H) ⊆ {1, x} :=
    reducedFinPowerMonoid_subset_of_twoSidedDvd ⟨A, 1, by rw [mul_one, ← hAB]⟩
  have hsub_eq : ∀ C : ReducedFinPowerMonoid H, C ≠ 1 → (C : Set H) ⊆ {1, x} →
      C = ReducedFinPowerMonoid.pair x := by
    intro C hC1 hCsub
    have hxC : x ∈ C := by
      by_contra hxC
      apply hC1
      apply ReducedFinPowerMonoid.ext
      intro w
      refine ⟨fun hw ↦ ?_, fun hw ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hw) ▸ C.one_mem⟩
      rcases Set.mem_insert_iff.mp (hCsub hw) with rfl | hwx
      · exact ReducedFinPowerMonoid.mem_one_iff.mpr rfl
      · exact False.elim (hxC ((Set.mem_singleton_iff.mp hwx) ▸ hw))
    apply ReducedFinPowerMonoid.ext
    intro z
    refine ⟨fun hz ↦ hCsub hz, fun hz ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hz with rfl | hzx
    · exact C.one_mem
    · rw [Set.mem_singleton_iff] at hzx
      exact hzx ▸ hxC
  have hAeq : A = ReducedFinPowerMonoid.pair x := hsub_eq A hA1 hAsub
  have hBeq : B = ReducedFinPowerMonoid.pair x := hsub_eq B hB1 hBsub
  rw [hAeq, hBeq] at hAB
  have hmem : x ^ 2 ∈ (ReducedFinPowerMonoid.pair x : Set H) := by
    rw [hAB, reducedFinPowerMonoid_pair_sq]
    simp
  rw [ReducedFinPowerMonoid.coe_pair] at hmem
  rcases Set.mem_insert_iff.mp hmem with h1 | h2
  · exact hsq1 h1
  · exact hsqx (Set.mem_singleton_iff.mp h2)

/-- If $\mathcal{P}_{\mathrm{fin},1}(H)$ is atomic, then no $x \ne 1$ satisfies $x^2 = 1$ or
$x^2 = x$. -/
lemma sq_ne_of_isAtomicMonoid_reducedFinPowerMonoid
    (hat : IsAtomicMonoid (ReducedFinPowerMonoid H)) {x : H} (hx : x ≠ 1) :
    x ^ 2 ≠ 1 ∧ x ^ 2 ≠ x := by
  have hsharp : ReducedFinPowerMonoid.pair x ∈ nonUnitDivisors (ReducedFinPowerMonoid H) :=
    (reducedFinPowerMonoid_pair_isQuark hx).1
  obtain ⟨w, hw⟩ := hat.atomicFactorizations_nonempty _ hsharp
  have hlen1 : wordLength w = 1 := by
    by_contra hne1
    have hpos := wordLength_pos w
    have hge2 : 2 ≤ wordLength w := by omega
    obtain ⟨a, b, t', hab⟩ : ∃ a b t', wordLetters w = a :: b :: t' := by
      cases h : wordLetters w with
      | nil => simp [h] at hge2
      | cons a t =>
        cases t with
        | nil => simp [h] at hge2
        | cons b t' => exact ⟨a, b, t', rfl⟩
    have heval : (wordLetters w).prod = ReducedFinPowerMonoid.pair x := by
      rw [← wordEval_eq_prod_wordLetters, hw.2.2]
    have ha_mem : a ∈ wordLetters w := by simp [hab]
    have hb_mem : b ∈ wordLetters w := by simp [hab]
    have hdvd_a : TwoSidedDvd (ReducedFinPowerMonoid H) a (ReducedFinPowerMonoid.pair x) :=
      ⟨1, (b :: t').prod, by rw [← heval, hab, List.prod_cons, one_mul]⟩
    have hdvd_b : TwoSidedDvd (ReducedFinPowerMonoid H) b (ReducedFinPowerMonoid.pair x) :=
      ⟨a, t'.prod, by rw [← heval, hab, List.prod_cons, List.prod_cons, mul_assoc]⟩
    have ha_nu : a ∈ nonUnitDivisors (ReducedFinPowerMonoid H) :=
      reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr fun h1 ↦
        (hw.2.1 a ha_mem).not_isUnit (h1 ▸ isUnit_one)
    have hb_nu : b ∈ nonUnitDivisors (ReducedFinPowerMonoid H) :=
      reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr fun h1 ↦
        (hw.2.1 b hb_mem).not_isUnit (h1 ▸ isUnit_one)
    have heq_a : a = ReducedFinPowerMonoid.pair x :=
      reducedFinPowerMonoid_twoSidedAssoc_iff_eq.mp
        ⟨hdvd_a, (reducedFinPowerMonoid_pair_isQuark hx).2 a hdvd_a ha_nu⟩
    have heq_b : b = ReducedFinPowerMonoid.pair x :=
      reducedFinPowerMonoid_twoSidedAssoc_iff_eq.mp
        ⟨hdvd_b, (reducedFinPowerMonoid_pair_isQuark hx).2 b hdvd_b hb_nu⟩
    have hsub2 : ((ReducedFinPowerMonoid.pair x * ReducedFinPowerMonoid.pair x :
        ReducedFinPowerMonoid H) : Set H) ⊆ (ReducedFinPowerMonoid.pair x : Set H) := by
      have hab_pair : a * b = ReducedFinPowerMonoid.pair x * ReducedFinPowerMonoid.pair x := by
        rw [heq_a, heq_b]
      rw [← hab_pair]
      exact reducedFinPowerMonoid_subset_of_twoSidedDvd
        ⟨1, t'.prod, by rw [← heval, hab, List.prod_cons, List.prod_cons, one_mul, mul_assoc]⟩
    have hmem : x ^ 2 ∈ (ReducedFinPowerMonoid.pair x : Set H) :=
      hsub2 (by rw [reducedFinPowerMonoid_pair_sq]; simp)
    rw [ReducedFinPowerMonoid.coe_pair] at hmem
    rcases Set.mem_insert_iff.mp hmem with h1 | h2
    · have hpair_idem := reducedFinPowerMonoid_pair_sq_eq_self (Or.inl h1)
      have ha_irr := hw.2.1 a ha_mem
      rw [heq_a] at ha_irr
      rcases ha_irr.isUnit_or_isUnit hpair_idem.symm with hu | hu <;>
        exact hx (ReducedFinPowerMonoid.pair_eq_one_iff.mp
          (reducedFinPowerMonoid_isUnit_iff_eq_one.mp hu))
    · have hx2 : x ^ 2 = x := Set.mem_singleton_iff.mp h2
      have hpair_idem := reducedFinPowerMonoid_pair_sq_eq_self (Or.inr hx2)
      have ha_irr := hw.2.1 a ha_mem
      rw [heq_a] at ha_irr
      rcases ha_irr.isUnit_or_isUnit hpair_idem.symm with hu | hu <;>
        exact hx (ReducedFinPowerMonoid.pair_eq_one_iff.mp
          (reducedFinPowerMonoid_isUnit_iff_eq_one.mp hu))
  have hsingle := freeSemigroup_eq_of_of_wordLength_eq_one w hlen1
  have hirr : Irreducible (ReducedFinPowerMonoid.pair x) := by
    have heval := hw.2.2
    rw [hsingle, wordEval_of] at heval
    rw [← heval]
    exact hw.2.1 w.head (by rw [hsingle]; exact List.mem_singleton.mpr rfl)
  refine ⟨fun h1 ↦ ?_, fun hx2 ↦ ?_⟩
  · have hpair_idem := reducedFinPowerMonoid_pair_sq_eq_self (Or.inl h1)
    rcases hirr.isUnit_or_isUnit hpair_idem.symm with hu | hu <;>
      exact hx (ReducedFinPowerMonoid.pair_eq_one_iff.mp
        (reducedFinPowerMonoid_isUnit_iff_eq_one.mp hu))
  · have hpair_idem := reducedFinPowerMonoid_pair_sq_eq_self (Or.inr hx2)
    rcases hirr.isUnit_or_isUnit hpair_idem.symm with hu | hu <;>
      exact hx (ReducedFinPowerMonoid.pair_eq_one_iff.mp
        (reducedFinPowerMonoid_isUnit_iff_eq_one.mp hu))

/-- Any two-atom factorization `A * B = X` of a non-atom `X ≠ 1` is minimal atomic. -/
lemma minimalAtomicFactorizations_of_len_two
    {X A B : ReducedFinPowerMonoid H} (hX : X ≠ 1) (hXnotAtom : ¬Irreducible X)
    (hA : Irreducible A) (hB : Irreducible B) (heval : A * B = X) :
    FreeSemigroup.of A * FreeSemigroup.of B ∈
      minimalAtomicFactorizations (ReducedFinPowerMonoid H) X := by
  have hsharp : X ∈ nonUnitDivisors (ReducedFinPowerMonoid H) :=
    reducedFinPowerMonoid_nonUnitDivisors_iff_ne_one.mpr hX
  refine ⟨⟨hsharp, fun c hc ↦ ?_, by simp [heval]⟩, fun w' hw' ⟨hlt, _, _⟩ ↦ ?_⟩
  · simp only [wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hA
    · exact hB
  · have hlen1 : wordLength w' = 1 := by
      have := wordLength_pos w'
      have hlen2 : wordLength (FreeSemigroup.of A * FreeSemigroup.of B) = 2 := rfl
      omega
    have hsingle := freeSemigroup_eq_of_of_wordLength_eq_one w' hlen1
    have heqX : w'.head = X := by
      have := hw'.2.2
      rwa [hsingle, wordEval_of] at this
    exact hXnotAtom (heqX ▸ hw'.2.1 w'.head (by rw [hsingle]; exact List.mem_singleton.mpr rfl))

end ReducedPowerPairHelpers

/-! ### Commuting Independent Elements in Groups of Exponent 3 -/

section ExponentThreeGroup

/-- In any group $G$ of exponent $3$ ($g^3 = 1$ for all $g \in G$), if $x \ne 1$ and there exists
$z \notin \{1, x, x^2\}$, then there exist $a \ne 1$ and $b \notin \{1, a, a^2\}$ that commute
($ab = ba$). -/
lemma exists_commuting_pair_of_exponent_three {G : Type*} [Group G]
    (hexp : ∀ g : G, g ^ 3 = 1) {x z : G} (hx : x ≠ 1) (hz : z ∉ ({1, x, x ^ 2} : Set G)) :
    ∃ a b : G, a ≠ 1 ∧ b ∉ ({1, a, a ^ 2} : Set G) ∧ a * b = b * a := by
  by_cases hxz : x * z = z * x
  · exact ⟨x, z, hx, hz, hxz⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    obtain ⟨hz1, hzx, hzx2⟩ := hz
    have hinv_eq_sq : ∀ g : G, g⁻¹ = g ^ 2 := fun g ↦
      inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hexp g])
    have hx_sq_ne1 : x ^ 2 ≠ 1 := fun h1 ↦ hx (by
      calc x = x * 1 := (mul_one x).symm
        _ = x * x ^ 2 := by rw [h1]
        _ = x ^ 3 := (pow_succ' x 2).symm
        _ = 1 := hexp x)
    have hx_sq_ne_x : x ^ 2 ≠ x := fun h2 ↦ hx (by
      calc x = x ^ 2 * x⁻¹ := by rw [sq, mul_inv_cancel_right]
        _ = x * x⁻¹ := by rw [h2]
        _ = 1 := mul_inv_cancel x)
    let w := z * x ^ 2 * z⁻¹
    have hw_not_x : w ∉ ({1, x, x ^ 2} : Set G) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (h1 | h2 | h3)
      · have : x ^ 2 = 1 := by
          calc x ^ 2 = z⁻¹ * w * z := by simp [w, mul_assoc]
            _ = 1 := by rw [h1, mul_one, inv_mul_cancel]
        exact hx_sq_ne1 this
      · have hconj1 : z * x * z⁻¹ = x ^ 2 := by
          have hx4 : x ^ 2 * x ^ 2 = x := by
            calc x ^ 2 * x ^ 2 = (x ^ 2) ^ 2 := (sq _).symm
              _ = x ^ 3 * x := by
                  rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, pow_one]
              _ = x := by rw [hexp x, one_mul]
          calc z * x * z⁻¹ = z * (x ^ 2 * x ^ 2) * z⁻¹ := by rw [hx4]
            _ = (z * x ^ 2 * z⁻¹) * (z * x ^ 2 * z⁻¹) := by simp [mul_assoc]
            _ = w * w := rfl
            _ = x ^ 2 := by rw [h2, ← sq]
        have hconj2 : z ^ 2 * x * (z ^ 2)⁻¹ = x := by
          calc z ^ 2 * x * (z ^ 2)⁻¹ = z * (z * x * z⁻¹) * z⁻¹ := by
                simp [sq, mul_inv_rev, mul_assoc]
            _ = w := by rw [hconj1]
            _ = x := h2
        have hconj3 : z ^ 3 * x * (z ^ 3)⁻¹ = x ^ 2 := by
          calc z ^ 3 * x * (z ^ 3)⁻¹ = z * (z ^ 2 * x * (z ^ 2)⁻¹) * z⁻¹ := by
                simp [pow_succ', mul_inv_rev, mul_assoc]
            _ = z * x * z⁻¹ := by rw [hconj2]
            _ = x ^ 2 := hconj1
        rw [hexp z, inv_one, one_mul, mul_one] at hconj3
        exact hx_sq_ne_x hconj3.symm
      · apply hxz
        have hzx2_eq : z * x ^ 2 = x ^ 2 * z := by
          calc z * x ^ 2 = w * z := by simp [w]
            _ = x ^ 2 * z := by rw [h3]
        calc x * z = (x ^ 2) ^ 2 * z := by
              rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hexp x, one_mul, pow_one]
          _ = x ^ 2 * (x ^ 2 * z) := by simp [sq, mul_assoc]
          _ = x ^ 2 * (z * x ^ 2) := by rw [hzx2_eq]
          _ = (x ^ 2 * z) * x ^ 2 := (mul_assoc _ _ _).symm
          _ = (z * x ^ 2) * x ^ 2 := by rw [hzx2_eq]
          _ = z * (x ^ 2) ^ 2 := by simp [sq, mul_assoc]
          _ = z * x := by
              rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hexp x, one_mul, pow_one]
    let c₁ := x * w
    by_cases hc1_in : c₁ ∈ ({1, x, x ^ 2} : Set G)
    · refine ⟨x, w, hx, hw_not_x, ?_⟩
      have hcomm_xc1 : x * c₁ = c₁ * x := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1_in
        rcases hc1_in with h | h | h <;> rw [h] <;> simp [sq, mul_assoc]
      calc x * w = x⁻¹ * (x * c₁) := by simp [c₁]
        _ = x⁻¹ * (c₁ * x) := by rw [hcomm_xc1]
        _ = w * x := by simp [c₁, mul_assoc]
    · let d₁ := x * c₁ * x⁻¹
      have hc1_ne1 : c₁ ≠ 1 := fun h1 ↦ hc1_in (by simp [h1])
      have hd1_comm : c₁ * d₁ = d₁ * c₁ := by
        have hxz3 : (x * z) * (x * z) * (x * z) = 1 := by
          calc (x * z) * (x * z) * (x * z) = (x * z) ^ 3 := by simp [pow_succ, mul_assoc]
            _ = 1 := hexp (x * z)
        have hxz_id : x * z * x = z⁻¹ * x⁻¹ * z⁻¹ := by
          apply eq_of_mul_inv_eq_one
          calc (x * z * x) * (z⁻¹ * x⁻¹ * z⁻¹)⁻¹ = (x * z * x) * (z * x * z) := by
                simp [mul_inv_rev, mul_assoc]
            _ = (x * z) * (x * z) * (x * z) := by simp [mul_assoc]
            _ = 1 := hxz3
        have hzxz_id : z * x * z = x⁻¹ * z⁻¹ * x⁻¹ := by
          apply eq_of_mul_inv_eq_one
          calc (z * x * z) * (x⁻¹ * z⁻¹ * x⁻¹)⁻¹ = (z * x * z) * (x * z * x) := by
                simp [mul_inv_rev, mul_assoc]
            _ = (z * ((x * z) * (x * z) * (x * z))) * z⁻¹ := by simp [mul_assoc]
            _ = 1 := by rw [hxz3, mul_one, mul_inv_cancel]
        have hinv_sq : ∀ g : G, g⁻¹ * g⁻¹ = g := fun g ↦ by
          calc g⁻¹ * g⁻¹ = (g⁻¹) ^ 2 := (sq g⁻¹).symm
            _ = (g ^ 2) ^ 2 := by rw [hinv_eq_sq]
            _ = g ^ 3 * g := by
                rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, pow_one]
            _ = g := by rw [hexp g, one_mul]
        have hc1_eq : c₁ = x * z * x⁻¹ * z⁻¹ := by simp [c₁, w, hinv_eq_sq, mul_assoc]
        have hd1_eq : d₁ = x⁻¹ * z⁻¹ * x * z := by
          calc d₁ = x * c₁ * x⁻¹ := rfl
            _ = x * (x * z * x⁻¹ * z⁻¹) * x⁻¹ := by rw [hc1_eq]
            _ = (x * x) * z * x⁻¹ * z⁻¹ * x⁻¹ := by simp [mul_assoc]
            _ = x⁻¹ * z * (x⁻¹ * z⁻¹ * x⁻¹) := by
                rw [← sq, ← hinv_eq_sq]; simp [mul_assoc]
            _ = x⁻¹ * z * (z * x * z) := by rw [hzxz_id]
            _ = x⁻¹ * (z * z) * x * z := by simp [mul_assoc]
            _ = x⁻¹ * z⁻¹ * x * z := by rw [← sq, ← hinv_eq_sq]
        have hc1d1 : c₁ * d₁ = x * z⁻¹ * x⁻¹ * z := by
          calc c₁ * d₁ = (x * z * x⁻¹ * z⁻¹) * (x⁻¹ * z⁻¹ * x * z) := by rw [hc1_eq, hd1_eq]
            _ = x * z * (x⁻¹ * z⁻¹ * x⁻¹) * z⁻¹ * x * z := by simp [mul_assoc]
            _ = x * z * (z * x * z) * z⁻¹ * x * z := by rw [hzxz_id]
            _ = x * (z * z) * x * (z * z⁻¹) * x * z := by simp [mul_assoc]
            _ = x * z⁻¹ * (x * x) * z := by
                rw [← sq, ← hinv_eq_sq, mul_inv_cancel, mul_one]; simp [mul_assoc]
            _ = x * z⁻¹ * x⁻¹ * z := by rw [← sq, ← hinv_eq_sq]
        have hd1c1 : d₁ * c₁ = x * z⁻¹ * x⁻¹ * z := by
          calc d₁ * c₁ = (x⁻¹ * z⁻¹ * x * z) * (x * z * x⁻¹ * z⁻¹) := by rw [hd1_eq, hc1_eq]
            _ = x⁻¹ * z⁻¹ * x * (z * x * z) * x⁻¹ * z⁻¹ := by simp [mul_assoc]
            _ = x⁻¹ * z⁻¹ * x * (x⁻¹ * z⁻¹ * x⁻¹) * x⁻¹ * z⁻¹ := by rw [hzxz_id]
            _ = x⁻¹ * z⁻¹ * (x * x⁻¹) * z⁻¹ * (x⁻¹ * x⁻¹) * z⁻¹ := by simp [mul_assoc]
            _ = x⁻¹ * (z⁻¹ * z⁻¹) * x * z⁻¹ := by
                rw [mul_inv_cancel, mul_one, hinv_sq]; simp [mul_assoc]
            _ = x * (x * z * x) * z⁻¹ := by
                rw [hinv_sq, show x⁻¹ = x * x by rw [← sq, hinv_eq_sq]]; simp [mul_assoc]
            _ = x * (z⁻¹ * x⁻¹ * z⁻¹) * z⁻¹ := by rw [hxz_id]
            _ = x * z⁻¹ * x⁻¹ * (z⁻¹ * z⁻¹) := by simp [mul_assoc]
            _ = x * z⁻¹ * x⁻¹ * z := by rw [hinv_sq]
        exact hc1d1.trans hd1c1.symm
      by_cases hd1_eq_c1 : d₁ = c₁
      · refine ⟨x, c₁, hx, hc1_in, ?_⟩
        calc x * c₁ = (x * c₁ * x⁻¹) * x := by rw [inv_mul_cancel_right]
          _ = d₁ * x := rfl
          _ = c₁ * x := by rw [hd1_eq_c1]
      · refine ⟨c₁, d₁, hc1_ne1, ?_, hd1_comm⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h1 | h2 | h3)
        · apply hc1_ne1
          calc c₁ = x⁻¹ * d₁ * x := by simp [d₁, mul_assoc]
            _ = 1 := by rw [h1, mul_one, inv_mul_cancel]
        · exact hd1_eq_c1 h2
        · apply hd1_eq_c1
          have hc1_sq_eq : c₁ ^ 2 = c₁⁻¹ := by rw [hinv_eq_sq]
          have hconj2 : x ^ 2 * c₁ * (x ^ 2)⁻¹ = c₁ := by
            calc x ^ 2 * c₁ * (x ^ 2)⁻¹ = x * (x * c₁ * x⁻¹) * x⁻¹ := by
                  simp [sq, mul_inv_rev, mul_assoc]
              _ = x * c₁⁻¹ * x⁻¹ := by rw [show x * c₁ * x⁻¹ = d₁ from rfl, h3, hc1_sq_eq]
              _ = (x * c₁ * x⁻¹)⁻¹ := by simp [mul_inv_rev, mul_assoc]
              _ = (c₁⁻¹)⁻¹ := by rw [show x * c₁ * x⁻¹ = d₁ from rfl, h3, hc1_sq_eq]
              _ = c₁ := inv_inv c₁
          calc d₁ = x * c₁ * x⁻¹ := rfl
            _ = x * (x ^ 2 * c₁ * (x ^ 2)⁻¹) * x⁻¹ := by rw [hconj2]
            _ = x ^ 3 * c₁ * (x ^ 3)⁻¹ := by simp [pow_succ', mul_inv_rev, mul_assoc]
            _ = c₁ := by rw [hexp x, inv_one, one_mul, mul_one]

end ExponentThreeGroup

end Papers.arxiv_2602_15754
