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

public import Papers.arxiv_2602_15754.FactorizationTheory

/-!
# Divisor-Closed Submonoid Invariance and Factorization Classes

This module continues Section 3 of Salvatore Tringali, *Power monoids and their arithmetic: a
survey* (`arXiv:2602.15754`), formalizing Proposition 3.2 (invariance of factorizations, minimal
factorizations, and systems of [minimal] lengths under divisor-closed submonoids) and the
factorization classes (`UF`, `FF`, `HF`, `BF`, `UmF`, `FmF`, `HmF`, `BmF`, their atomic
counterparts, and `ACCP` on principal two-sided ideals).

## Main declarations

- `Papers.arxiv_2602_15754.IsDivisorClosed.mapFactorization_mem_factorizations_iff`,
  `Papers.arxiv_2602_15754.IsDivisorClosed.mapFactorization_mem_minimalFactorizations_iff`,
  `Papers.arxiv_2602_15754.IsDivisorClosed.lengthSet_eq`,
  `Papers.arxiv_2602_15754.IsDivisorClosed.minimalLengthSet_eq`,
  `Papers.arxiv_2602_15754.IsDivisorClosed.systemOfLengths_subset`,
  `Papers.arxiv_2602_15754.IsDivisorClosed.systemOfMinimalLengths_subset`: Proposition 3.2.
- `Papers.arxiv_2602_15754.IsFactorableMonoid`, `Papers.arxiv_2602_15754.IsAtomicMonoid`,
  `Papers.arxiv_2602_15754.IsUFMonoid`, `Papers.arxiv_2602_15754.IsFFMonoid`,
  `Papers.arxiv_2602_15754.IsHFMonoid`, `Papers.arxiv_2602_15754.IsBFMonoid`,
  `Papers.arxiv_2602_15754.IsUmFMonoid`, `Papers.arxiv_2602_15754.IsFmFMonoid`,
  `Papers.arxiv_2602_15754.IsHmFMonoid`, `Papers.arxiv_2602_15754.IsBmFMonoid`,
  `Papers.arxiv_2602_15754.IsACCPTwoSidedMonoid`,
  `Papers.arxiv_2602_15754.IsFactorableMonoid.of_isDedekindFiniteMonoid_of_accpTwoSided`:
  factorization classes and their implication hierarchy.

## Source correspondence

- `sec_03.tex` (Section 3):
  - Proposition 3.2 (`prop:divisor-closed-submons`).
  - Factorization classes (`UF`, `FF`, `HF`, `BF`, `UmF`, `FmF`, `HmF`, `BmF`, and atomic
    variants), implication hierarchy (`UF → HF → BF → factorable`, `UF → FF → BF`, and minimal
    counterparts), and Dedekind-finite + ACCP implies factorable.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_15754

/-! ### Divisor-Closed Submonoid Invariance (Proposition 3.2) -/

section DivisorClosedTransport

variable {M : Type*} [Monoid M] {N : Submonoid M}

/-- Two-sided divisibility in a divisor-closed submonoid `N ≤ M` coincides with two-sided
divisibility in `M`. -/
lemma IsDivisorClosed.twoSidedDvd_iff (hN : IsDivisorClosed N) {x y : N} :
    TwoSidedDvd N x y ↔ TwoSidedDvd M (x : M) (y : M) := by
  constructor
  · rintro ⟨u, v, huv⟩
    exact ⟨(u : M), (v : M), congrArg Subtype.val huv⟩
  · rintro ⟨u, v, huv⟩
    have hu_dvd : TwoSidedDvd M u (y : M) := ⟨1, (x : M) * v, by simp [huv, mul_assoc]⟩
    have hv_dvd : TwoSidedDvd M v (y : M) := ⟨u * (x : M), 1, by simp [huv, mul_assoc]⟩
    have huN : u ∈ N := hN (y : M) y.2 u hu_dvd
    have hvN : v ∈ N := hN (y : M) y.2 v hv_dvd
    exact ⟨⟨u, huN⟩, ⟨v, hvN⟩, Subtype.ext huv⟩

/-- Two-sided associatedness in a divisor-closed submonoid `N ≤ M` coincides with two-sided
associatedness in `M`. -/
lemma IsDivisorClosed.twoSidedAssoc_iff (hN : IsDivisorClosed N) {x y : N} :
    TwoSidedAssoc N x y ↔ TwoSidedAssoc M (x : M) (y : M) :=
  and_congr hN.twoSidedDvd_iff hN.twoSidedDvd_iff

/-- Unit-divisors in a divisor-closed submonoid `N ≤ M` coincide with unit-divisors in `M`. -/
lemma IsDivisorClosed.isUnitDivisor_iff (hN : IsDivisorClosed N) {x : N} :
    IsUnitDivisor N x ↔ IsUnitDivisor M (x : M) :=
  hN.twoSidedDvd_iff

/-- $\mid_N$-irreducibles in a divisor-closed submonoid `N ≤ M` coincide with $\mid_M$-irreducibles
in `M`. -/
lemma IsDivisorClosed.isPreorderIrreducible_iff (hN : IsDivisorClosed N) {a : N} :
    IsPreorderIrreducible N a ↔ IsPreorderIrreducible M (a : M) := by
  constructor
  · rintro ⟨ha1, ha2⟩
    refine ⟨fun hu ↦ ha1 (hN.isUnitDivisor_iff.mpr hu), fun b c hb hc hba hca hab ↦ ?_⟩
    have hbN : b ∈ N := hN (a : M) a.2 b hba.1
    have hcN : c ∈ N := hN (a : M) a.2 c hca.1
    have hb' : (⟨b, hbN⟩ : N) ∈ nonUnitDivisors N :=
      fun hu ↦ hb (hN.isUnitDivisor_iff.mp hu)
    have hc' : (⟨c, hcN⟩ : N) ∈ nonUnitDivisors N :=
      fun hu ↦ hc (hN.isUnitDivisor_iff.mp hu)
    have hba' : ProperTwoSidedDvd N ⟨b, hbN⟩ a :=
      ⟨hN.twoSidedDvd_iff.mpr hba.1, fun hd ↦ hba.2 (hN.twoSidedDvd_iff.mp hd)⟩
    have hca' : ProperTwoSidedDvd N ⟨c, hcN⟩ a :=
      ⟨hN.twoSidedDvd_iff.mpr hca.1, fun hd ↦ hca.2 (hN.twoSidedDvd_iff.mp hd)⟩
    exact ha2 ⟨b, hbN⟩ ⟨c, hcN⟩ hb' hc' hba' hca' (Subtype.ext hab)
  · rintro ⟨ha1, ha2⟩
    refine ⟨fun hu ↦ ha1 (hN.isUnitDivisor_iff.mp hu), fun b c hb hc hba hca hab ↦ ?_⟩
    have hb' : (b : M) ∈ nonUnitDivisors M := fun hu ↦ hb (hN.isUnitDivisor_iff.mpr hu)
    have hc' : (c : M) ∈ nonUnitDivisors M := fun hu ↦ hc (hN.isUnitDivisor_iff.mpr hu)
    have hba' : ProperTwoSidedDvd M (b : M) (a : M) :=
      ⟨hN.twoSidedDvd_iff.mp hba.1, fun hd ↦ hba.2 (hN.twoSidedDvd_iff.mpr hd)⟩
    have hca' : ProperTwoSidedDvd M (c : M) (a : M) :=
      ⟨hN.twoSidedDvd_iff.mp hca.1, fun hd ↦ hca.2 (hN.twoSidedDvd_iff.mpr hd)⟩
    exact ha2 (b : M) (c : M) hb' hc' hba' hca' (congrArg Subtype.val hab)

/-- Atoms (`Irreducible`) in a divisor-closed submonoid `N ≤ M` coincide with atoms in `M`. -/
lemma IsDivisorClosed.irreducible_iff (hN : IsDivisorClosed N) {a : N} :
    Irreducible a ↔ Irreducible (a : M) := by
  have hunit_iff : ∀ u : N, IsUnit u ↔ IsUnit (u : M) := fun u ↦ by
    constructor
    · rintro ⟨u', rfl⟩
      exact ⟨⟨u'.1, u'.2, congrArg Subtype.val u'.3, congrArg Subtype.val u'.4⟩, rfl⟩
    · rintro ⟨u', hu'⟩
      have hinvN : (u'⁻¹ : Mˣ).1 ∈ N := by
        refine hN (1 : M) N.one_mem (u'⁻¹ : Mˣ).1 ⟨(u : M), 1, ?_⟩
        rw [← hu', Units.mul_inv, mul_one]
      have hmul1 : u * ⟨(u'⁻¹ : Mˣ).1, hinvN⟩ = 1 :=
        Subtype.ext (by change (u : M) * (u'⁻¹ : Mˣ).1 = 1; rw [← hu', Units.mul_inv])
      have hmul2 : ⟨(u'⁻¹ : Mˣ).1, hinvN⟩ * u = 1 :=
        Subtype.ext (by change (u'⁻¹ : Mˣ).1 * (u : M) = 1; rw [← hu', Units.inv_mul])
      exact ⟨⟨u, ⟨(u'⁻¹ : Mˣ).1, hinvN⟩, hmul1, hmul2⟩, rfl⟩
  constructor
  · rintro ⟨ha1, ha2⟩
    refine ⟨fun hu ↦ ha1 ((hunit_iff a).mpr hu), fun {b c} hab ↦ ?_⟩
    have hbN : b ∈ N := hN (a : M) a.2 b (hab ▸ twoSidedDvd_mul_right b c)
    have hcN : c ∈ N := hN (a : M) a.2 c (hab ▸ twoSidedDvd_mul_left b c)
    rcases @ha2 ⟨b, hbN⟩ ⟨c, hcN⟩ (Subtype.ext hab) with hbu | hcu
    · exact Or.inl ((hunit_iff ⟨b, hbN⟩).mp hbu)
    · exact Or.inr ((hunit_iff ⟨c, hcN⟩).mp hcu)
  · rintro ⟨ha1, ha2⟩
    refine ⟨fun hu ↦ ha1 ((hunit_iff a).mp hu), fun {b c} hab ↦ ?_⟩
    rcases ha2 (congrArg Subtype.val hab) with hbu | hcu
    · exact Or.inl ((hunit_iff b).mpr hbu)
    · exact Or.inr ((hunit_iff c).mpr hcu)

/-- Lift a word in `FreeSemigroup N` to `FreeSemigroup M` along `Subtype.val`. -/
def liftSubmonoidWord (N : Submonoid M) (w : FreeSemigroup N) : FreeSemigroup M :=
  ⟨(w.head : M), w.tail.map Subtype.val⟩

/-- `wordLength` is preserved by `liftSubmonoidWord`. -/
@[grind =]
lemma wordLength_liftSubmonoidWord (N : Submonoid M) (w : FreeSemigroup N) :
    wordLength (liftSubmonoidWord N w) = wordLength w := by
  rw [wordLength_def, wordLength_def, liftSubmonoidWord, List.length_map]

/-- `wordLetters` of `liftSubmonoidWord N w` is `(wordLetters w).map Subtype.val`. -/
@[simp, grind =]
lemma wordLetters_liftSubmonoidWord (N : Submonoid M) (w : FreeSemigroup N) :
    wordLetters (liftSubmonoidWord N w) = (wordLetters w).map Subtype.val := rfl

private lemma coe_list_prod_submonoid (N : Submonoid M) (l : List N) :
    ((l.prod : N) : M) = (l.map Subtype.val).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- `wordEval` commutes with `liftSubmonoidWord`. -/
@[simp, grind =]
lemma wordEval_liftSubmonoidWord (N : Submonoid M) (w : FreeSemigroup N) :
    wordEval (liftSubmonoidWord N w) = ((wordEval w : N) : M) := by
  rw [wordEval_eq_prod_wordLetters, wordEval_eq_prod_wordLetters,
    coe_list_prod_submonoid, wordLetters_liftSubmonoidWord]

/-- **Proposition 3.2 (`prop:divisor-closed-submons`), part 1**: If $N$ is a divisor-closed
submonoid of $M$ and $x \in N$, every factorization of $x$ in $N$ lifts to a factorization of $x$
in $M$, and every factorization of $x$ in $M$ arises uniquely in this way. -/
theorem IsDivisorClosed.mapFactorization_mem_factorizations_iff
    (hN : IsDivisorClosed N) (x : N) (w : FreeSemigroup N) :
    w ∈ factorizations N x ↔ liftSubmonoidWord N w ∈ factorizations M (x : M) := by
  constructor
  · rintro ⟨hx, hirr, heval⟩
    refine ⟨fun hu ↦ hx (hN.isUnitDivisor_iff.mpr hu), fun a ha ↦ ?_, ?_⟩
    · rw [wordLetters_liftSubmonoidWord, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact (hN.isPreorderIrreducible_iff).mp (hirr b hb)
    · rw [wordEval_liftSubmonoidWord, heval]
  · rintro ⟨hx, hirr, heval⟩
    refine ⟨fun hu ↦ hx (hN.isUnitDivisor_iff.mp hu), fun b hb ↦ ?_, Subtype.ext ?_⟩
    · exact (hN.isPreorderIrreducible_iff).mpr
        (hirr (b : M) (wordLetters_liftSubmonoidWord N w ▸ List.mem_map_of_mem hb))
    · rw [← wordEval_liftSubmonoidWord]
      exact heval

/-- Every factorization in $M$ of an element $x \in N$ (for $N$ divisor-closed) has all letters
in $N$. -/
lemma IsDivisorClosed.mem_of_mem_wordLetters_factorizations
    (hN : IsDivisorClosed N) {x : N} {w : FreeSemigroup M} (hw : w ∈ factorizations M (x : M))
    {a : M} (ha : a ∈ wordLetters w) : a ∈ N := by
  have heval : (wordLetters w).prod = (x : M) := by
    rw [← wordEval_eq_prod_wordLetters, hw.2.2]
  have hdvd : TwoSidedDvd M a (x : M) := by
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ha
    refine ⟨l₁.prod, l₂.prod, ?_⟩
    rw [← heval, hl, List.prod_append, List.prod_cons, mul_assoc]
  exact hN (x : M) x.2 a hdvd

private def restrictSubmonoidWord (N : Submonoid M) (w : FreeSemigroup M)
    (hw : ∀ a ∈ wordLetters w, a ∈ N) : FreeSemigroup N :=
  ⟨⟨w.head, hw w.head (List.mem_cons_self ..)⟩,
    w.tail.attach.map fun ⟨b, hb⟩ ↦ ⟨b, hw b (List.mem_cons_of_mem _ hb)⟩⟩

private lemma liftSubmonoidWord_restrictSubmonoidWord (N : Submonoid M) (w : FreeSemigroup M)
    (hw : ∀ a ∈ wordLetters w, a ∈ N) :
    liftSubmonoidWord N (restrictSubmonoidWord N w hw) = w := by
  cases w with
  | mk hd tl =>
    simp [liftSubmonoidWord, restrictSubmonoidWord]

private def finCastEmb {m n : ℕ} (h : m = n) : Fin m ↪ Fin n :=
  ⟨fun i ↦ ⟨i.1, h ▸ i.2⟩, fun _ _ hab ↦ Fin.ext (Fin.mk.inj hab)⟩

/-- **Proposition 3.2 (`prop:divisor-closed-submons`), part 2**: Minimal factorizations of $x \in N$
in a divisor-closed submonoid $N \le M$ coincide with minimal factorizations of $x$ in $M$. -/
theorem IsDivisorClosed.mapFactorization_mem_minimalFactorizations_iff
    (hN : IsDivisorClosed N) (x : N) (w : FreeSemigroup N) :
    w ∈ minimalFactorizations N x ↔ liftSubmonoidWord N w ∈ minimalFactorizations M (x : M) := by
  refine ⟨fun ⟨hwN, hmin⟩ ↦ ⟨(hN.mapFactorization_mem_factorizations_iff x w).mp hwN,
      fun w' hw' hsub ↦ ?_⟩,
    fun ⟨hwM, hmin⟩ ↦ ⟨(hN.mapFactorization_mem_factorizations_iff x w).mpr hwM,
      fun w' hw' hsub ↦ ?_⟩⟩
  · have hallN : ∀ b ∈ wordLetters w', b ∈ N :=
      fun b hb ↦ hN.mem_of_mem_wordLetters_factorizations hw' hb
    let w'N := restrictSubmonoidWord N w' hallN
    have hlift : liftSubmonoidWord N w'N = w' :=
      liftSubmonoidWord_restrictSubmonoidWord N w' hallN
    have hw'N_fac : w'N ∈ factorizations N x :=
      (hN.mapFactorization_mem_factorizations_iff x w'N).mpr (hlift ▸ hw')
    obtain ⟨hlt, τ, hτ⟩ := hsub
    have hlen_eq : wordLength w'N = wordLength w' := by
      rw [← hlift, wordLength_liftSubmonoidWord]
    have hlen_w : wordLength (liftSubmonoidWord N w) = wordLength w :=
      wordLength_liftSubmonoidWord N w
    have hltN : wordLength w'N < wordLength w := by omega
    let τN : Fin (wordLength w'N) ↪ Fin (wordLength w) :=
      (finCastEmb hlen_eq).trans (τ.trans (finCastEmb hlen_w))
    refine hmin w'N hw'N_fac ⟨hltN, τN, fun i ↦ ?_⟩
    rw [hN.twoSidedAssoc_iff]
    have h1 : ((wordLetters w'N)[i.1] : M) =
        (wordLetters w')[i.1]'(wordLength_eq_length_wordLetters w' ▸ hlen_eq ▸ i.2) := by
      have h1' : ((wordLetters w'N)[i.1] : M) =
          (wordLetters (liftSubmonoidWord N w'N))[i.1] := by
        simp [wordLetters_liftSubmonoidWord]
      calc ((wordLetters w'N)[i.1] : M)
          = (wordLetters (liftSubmonoidWord N w'N))[i.1] := h1'
        _ = (wordLetters w')[i.1]'(wordLength_eq_length_wordLetters w' ▸ hlen_eq ▸ i.2) :=
            List.getElem_of_eq (congrArg wordLetters hlift) _
    have h2 : ((wordLetters w)[(τN i).1] : M) =
        (wordLetters (liftSubmonoidWord N w))[(τ ⟨i.1, hlen_eq ▸ i.2⟩).1] := by
      simp only [wordLetters_liftSubmonoidWord, List.getElem_map]
      congr 2
    rw [h1, h2]
    exact hτ ⟨i.1, hlen_eq ▸ i.2⟩
  · refine hmin (liftSubmonoidWord N w')
      ((hN.mapFactorization_mem_factorizations_iff x w').mp hw') ?_
    obtain ⟨hlt, τ, hτ⟩ := hsub
    have hlen1 : wordLength (liftSubmonoidWord N w') = wordLength w' :=
      wordLength_liftSubmonoidWord N w'
    have hlen2 : wordLength (liftSubmonoidWord N w) = wordLength w :=
      wordLength_liftSubmonoidWord N w
    refine ⟨by omega, (finCastEmb hlen1).trans (τ.trans (finCastEmb hlen2.symm)), fun i ↦ ?_⟩
    have h1 : (wordLetters (liftSubmonoidWord N w'))[i.1] = ((wordLetters w')[i.1] : M) := by
      simp
    have h2 : (wordLetters (liftSubmonoidWord N w))[((finCastEmb hlen1).trans
        (τ.trans (finCastEmb hlen2.symm)) i).1] =
        ((wordLetters w)[(τ ⟨i.1, hlen1 ▸ i.2⟩).1] : M) := by
      simp only [wordLetters_liftSubmonoidWord, List.getElem_map]
      congr 2
    rw [h1, h2]
    exact hN.twoSidedAssoc_iff.mp (hτ ⟨i.1, hlen1 ▸ i.2⟩)

/-- **Proposition 3.2 (`prop:divisor-closed-submons`), part 3**: Length sets and minimal length
sets in a divisor-closed submonoid $N \le M$ coincide with those in $M$, so
$\mathscr{L}(N) \subseteq \mathscr{L}(M)$ and
$\mathscr{L}^{\mathsf{m}}(N) \subseteq \mathscr{L}^{\mathsf{m}}(M)$. -/
theorem IsDivisorClosed.lengthSet_eq (hN : IsDivisorClosed N) (x : N) :
    lengthSet N x = lengthSet M (x : M) := by
  classical
  by_cases hx : x = 1
  · subst hx
    simp
  · have hxM : (x : M) ≠ 1 := fun h ↦ hx (Subtype.ext h)
    rw [lengthSet_def, lengthSet_def, ite_eq_right hx, ite_eq_right hxM]
    ext n
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨liftSubmonoidWord N w,
        (hN.mapFactorization_mem_factorizations_iff x w).mp hw, wordLength_liftSubmonoidWord N w⟩
    · rintro ⟨w', hw', rfl⟩
      have hallN : ∀ b ∈ wordLetters w', b ∈ N :=
        fun b hb ↦ hN.mem_of_mem_wordLetters_factorizations hw' hb
      let w'N := restrictSubmonoidWord N w' hallN
      have hlift : liftSubmonoidWord N w'N = w' :=
        liftSubmonoidWord_restrictSubmonoidWord N w' hallN
      exact ⟨w'N, (hN.mapFactorization_mem_factorizations_iff x w'N).mpr (hlift ▸ hw'),
        by simp [← hlift]⟩

/-- Minimal length sets in a divisor-closed submonoid coincide with those in `M`. -/
theorem IsDivisorClosed.minimalLengthSet_eq (hN : IsDivisorClosed N) (x : N) :
    minimalLengthSet N x = minimalLengthSet M (x : M) := by
  classical
  by_cases hx : x = 1
  · subst hx
    simp
  · have hxM : (x : M) ≠ 1 := fun h ↦ hx (Subtype.ext h)
    rw [minimalLengthSet_def, minimalLengthSet_def, ite_eq_right hx, ite_eq_right hxM]
    ext n
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨liftSubmonoidWord N w,
        (hN.mapFactorization_mem_minimalFactorizations_iff x w).mp hw,
        wordLength_liftSubmonoidWord N w⟩
    · rintro ⟨w', hw', rfl⟩
      have hallN : ∀ b ∈ wordLetters w', b ∈ N :=
        fun b hb ↦ hN.mem_of_mem_wordLetters_factorizations hw'.1 hb
      let w'N := restrictSubmonoidWord N w' hallN
      have hlift : liftSubmonoidWord N w'N = w' :=
        liftSubmonoidWord_restrictSubmonoidWord N w' hallN
      exact ⟨w'N, (hN.mapFactorization_mem_minimalFactorizations_iff x w'N).mpr (hlift ▸ hw'),
        by simp [← hlift]⟩

/-- System of lengths of a divisor-closed submonoid `N ≤ M` is contained in that of `M`. -/
theorem IsDivisorClosed.systemOfLengths_subset (hN : IsDivisorClosed N) :
    systemOfLengths N ⊆ systemOfLengths M := by
  rintro L ⟨⟨y, rfl⟩, hne⟩
  exact ⟨⟨(y : M), hN.lengthSet_eq y⟩, hne⟩

/-- System of minimal lengths of a divisor-closed submonoid `N ≤ M` is contained in that of `M`. -/
theorem IsDivisorClosed.systemOfMinimalLengths_subset (hN : IsDivisorClosed N) :
    systemOfMinimalLengths N ⊆ systemOfMinimalLengths M := by
  rintro L ⟨⟨y, rfl⟩, hne⟩
  exact ⟨⟨(y : M), hN.minimalLengthSet_eq y⟩, hne⟩

end DivisorClosedTransport

/-! ### Factorization Properties (`UF`, `FF`, `HF`, `BF`, `UmF`, `FmF`, `HmF`, `BmF`, and Atomic) -/

section FactorizationClasses

/-- A monoid $M$ is *factorable* if every $x \in M^\sharp$ admits a factorization into
$\mid_M$-irreducible elements. -/
class IsFactorableMonoid (M : Type*) [Monoid M] : Prop where
  /-- Every non-unit-divisor admits a factorization. -/
  factorizations_nonempty : ∀ x ∈ nonUnitDivisors M, (factorizations M x).Nonempty

/-- A monoid $M$ is *atomic* if every $x \in M^\sharp$ admits a factorization into atoms
(`Irreducible`). -/
class IsAtomicMonoid (M : Type*) [Monoid M] : Prop where
  /-- Every non-unit-divisor admits an atomic factorization. -/
  atomicFactorizations_nonempty : ∀ x ∈ nonUnitDivisors M, (atomicFactorizations M x).Nonempty

/-- A monoid $M$ is *factorial* (`UF`) if it is factorable and any two factorizations of an
element in $M^\sharp$ are equivalent. -/
class IsUFMonoid (M : Type*) [Monoid M] extends IsFactorableMonoid M where
  /-- Any two factorizations of `x ∈ M^\sharp` are equivalent. -/
  factorizationEquiv : ∀ x ∈ nonUnitDivisors M,
    ∀ w₁ ∈ factorizations M x, ∀ w₂ ∈ factorizations M x, FactorizationEquiv M w₁ w₂

/-- A monoid $M$ is *finite-factorial* (`FF`) if it is factorable and for each $x \in M^\sharp$,
the set of factorizations of $x$ up to equivalence is finite. -/
class IsFFMonoid (M : Type*) [Monoid M] extends IsFactorableMonoid M where
  /-- For every `x ∈ M^\sharp`, there is a finite representative set of factorizations. -/
  finite_factorizations_mod_equiv : ∀ x ∈ nonUnitDivisors M,
    ∃ S : Set (FreeSemigroup M), S.Finite ∧
      ∀ w ∈ factorizations M x, ∃ w₀ ∈ S, FactorizationEquiv M w w₀

/-- A monoid $M$ is *half-factorial* (`HF`) if it is factorable and every length set is a
singleton. -/
class IsHFMonoid (M : Type*) [Monoid M] extends IsFactorableMonoid M where
  /-- Every length set is a subsingleton. -/
  subsingleton_lengthSet : ∀ x : M, (lengthSet M x).Subsingleton

/-- A monoid $M$ is *bounded-factorial* (`BF`) if it is factorable and every length set is
finite. -/
class IsBFMonoid (M : Type*) [Monoid M] extends IsFactorableMonoid M where
  /-- Every length set is finite. -/
  finite_lengthSet : ∀ x : M, (lengthSet M x).Finite

/-- A monoid $M$ is `UmF` if it is factorable and any two minimal factorizations of a
non-unit-divisor are equivalent. -/
class IsUmFMonoid (M : Type*) [Monoid M] extends IsFactorableMonoid M where
  /-- Any two minimal factorizations of `x ∈ M^\sharp` are equivalent. -/
  minimalFactorizationEquiv : ∀ x ∈ nonUnitDivisors M,
    ∀ w₁ ∈ minimalFactorizations M x, ∀ w₂ ∈ minimalFactorizations M x,
      FactorizationEquiv M w₁ w₂

/-- A monoid $M$ is `FmF` if it is factorable and for each $x \in M^\sharp$, the set of minimal
factorizations of $x$ up to equivalence is finite. -/
class IsFmFMonoid (M : Type*) [Monoid M] extends IsFactorableMonoid M where
  /-- For every `x ∈ M^\sharp`, there is a finite representative set of minimal factorizations. -/
  finite_minimalFactorizations_mod_equiv : ∀ x ∈ nonUnitDivisors M,
    ∃ S : Set (FreeSemigroup M), S.Finite ∧
      ∀ w ∈ minimalFactorizations M x, ∃ w₀ ∈ S, FactorizationEquiv M w w₀

/-- A monoid $M$ is `HmF` if it is factorable and every minimal length set is a singleton. -/
class IsHmFMonoid (M : Type*) [Monoid M] extends IsFactorableMonoid M where
  /-- Every minimal length set is a subsingleton. -/
  subsingleton_minimalLengthSet : ∀ x : M, (minimalLengthSet M x).Subsingleton

/-- A monoid $M$ is `BmF` if it is factorable and every minimal length set is finite. -/
class IsBmFMonoid (M : Type*) [Monoid M] extends IsFactorableMonoid M where
  /-- Every minimal length set is finite. -/
  finite_minimalLengthSet : ∀ x : M, (minimalLengthSet M x).Finite

/-- A monoid $M$ is `UF-atomic` if it is atomic and any two atomic factorizations of an element
in $M^\sharp$ are equivalent. -/
class IsAtomicUFMonoid (M : Type*) [Monoid M] extends IsAtomicMonoid M where
  /-- Any two atomic factorizations of `x ∈ M^\sharp` are equivalent. -/
  atomicFactorizationEquiv : ∀ x ∈ nonUnitDivisors M,
    ∀ w₁ ∈ atomicFactorizations M x, ∀ w₂ ∈ atomicFactorizations M x, FactorizationEquiv M w₁ w₂

/-- A monoid $M$ is `FF-atomic` if it is atomic and for each $x \in M^\sharp$, the set of atomic
factorizations of $x$ up to equivalence is finite. -/
class IsAtomicFFMonoid (M : Type*) [Monoid M] extends IsAtomicMonoid M where
  /-- Finite representative set of atomic factorizations up to equivalence. -/
  finite_atomicFactorizations_mod_equiv : ∀ x ∈ nonUnitDivisors M,
    ∃ S : Set (FreeSemigroup M), S.Finite ∧
      ∀ w ∈ atomicFactorizations M x, ∃ w₀ ∈ S, FactorizationEquiv M w w₀

/-- A monoid $M$ is `HF-atomic` if it is atomic and every atomic length set is a singleton. -/
class IsAtomicHFMonoid (M : Type*) [Monoid M] extends IsAtomicMonoid M where
  /-- Every atomic length set is a subsingleton. -/
  subsingleton_atomicLengthSet : ∀ x : M, (atomicLengthSet M x).Subsingleton

/-- A monoid $M$ is `BF-atomic` if it is atomic and every atomic length set is finite. -/
class IsAtomicBFMonoid (M : Type*) [Monoid M] extends IsAtomicMonoid M where
  /-- Every atomic length set is finite. -/
  finite_atomicLengthSet : ∀ x : M, (atomicLengthSet M x).Finite

/-- A monoid $M$ is `UmF-atomic` if it is atomic and any two minimal atomic factorizations of
$x \in M^\sharp$ are equivalent. -/
class IsAtomicUmFMonoid (M : Type*) [Monoid M] extends IsAtomicMonoid M where
  /-- Any two minimal atomic factorizations of `x ∈ M^\sharp` are equivalent. -/
  minimalAtomicFactorizationEquiv : ∀ x ∈ nonUnitDivisors M,
    ∀ w₁ ∈ minimalAtomicFactorizations M x, ∀ w₂ ∈ minimalAtomicFactorizations M x,
      FactorizationEquiv M w₁ w₂

/-- A monoid $M$ is `FmF-atomic` if it is atomic and for each $x \in M^\sharp$, minimal atomic
factorizations up to equivalence form a finite set. -/
class IsAtomicFmFMonoid (M : Type*) [Monoid M] extends IsAtomicMonoid M where
  /-- Finite representative set of minimal atomic factorizations up to equivalence. -/
  finite_minimalAtomicFactorizations_mod_equiv : ∀ x ∈ nonUnitDivisors M,
    ∃ S : Set (FreeSemigroup M), S.Finite ∧
      ∀ w ∈ minimalAtomicFactorizations M x, ∃ w₀ ∈ S, FactorizationEquiv M w w₀

/-- A monoid $M$ is `HmF-atomic` if it is atomic and every minimal atomic length set is a
singleton. -/
class IsAtomicHmFMonoid (M : Type*) [Monoid M] extends IsAtomicMonoid M where
  /-- Every minimal atomic length set is a subsingleton. -/
  subsingleton_minimalAtomicLengthSet : ∀ x : M, (minimalAtomicLengthSet M x).Subsingleton

/-- A monoid $M$ is `BmF-atomic` if it is atomic and every minimal atomic length set is finite. -/
class IsAtomicBmFMonoid (M : Type*) [Monoid M] extends IsAtomicMonoid M where
  /-- Every minimal atomic length set is finite. -/
  finite_minimalAtomicLengthSet : ∀ x : M, (minimalAtomicLengthSet M x).Finite

/-- Ascending chain condition on principal two-sided ideals (`ACCP`): there is no sequence
$x_0, x_1, \dots$ in $M$ such that $x_{n+1}$ is a proper divisor of $x_n$ for every $n$. -/
class IsACCPTwoSidedMonoid (M : Type*) [Monoid M] : Prop where
  /-- No infinite strictly descending sequence of proper two-sided divisors exists. -/
  not_exists_strict_chain : ¬∃ f : ℕ → M, ∀ n : ℕ, ProperTwoSidedDvd M (f (n + 1)) (f n)

section SuperclassInstances

variable (M : Type*) [Monoid M]

/-- Every `UF` monoid is `HF`. -/
instance (priority := 100) IsUFMonoid.toIsHFMonoid [IsUFMonoid M] : IsHFMonoid M where
  subsingleton_lengthSet x := by
    classical
    by_cases hx : x = 1
    · subst hx
      simp
    · rw [lengthSet_def, ite_eq_right hx]
      rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
      obtain ⟨h, _, _⟩ := IsUFMonoid.factorizationEquiv x hw₁.1 w₁ hw₁ w₂ hw₂
      exact h

/-- Every `UF` monoid is `FF`. -/
instance (priority := 100) IsUFMonoid.toIsFFMonoid [IsUFMonoid M] : IsFFMonoid M where
  finite_factorizations_mod_equiv x hx := by
    obtain ⟨w₀, hw₀⟩ := IsFactorableMonoid.factorizations_nonempty x hx
    exact ⟨{w₀}, Set.finite_singleton w₀, fun w hw ↦
      ⟨w₀, Set.mem_singleton w₀, IsUFMonoid.factorizationEquiv x hx w hw w₀ hw₀⟩⟩

/-- Every `HF` monoid is `BF`. -/
instance (priority := 100) IsHFMonoid.toIsBFMonoid [IsHFMonoid M] : IsBFMonoid M where
  finite_lengthSet x := (IsHFMonoid.subsingleton_lengthSet x).finite

/-- Every `FF` monoid is `BF`. -/
instance (priority := 100) IsFFMonoid.toIsBFMonoid [IsFFMonoid M] : IsBFMonoid M where
  finite_lengthSet x := by
    classical
    by_cases hx : x = 1
    · subst hx
      simp
    · rw [lengthSet_def, ite_eq_right hx]
      by_cases hxsharp : x ∈ nonUnitDivisors M
      · obtain ⟨S, hSfin, hSrep⟩ := IsFFMonoid.finite_factorizations_mod_equiv x hxsharp
        refine (hSfin.image wordLength).subset ?_
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨w₀, hw₀S, hlen, _, _⟩ := hSrep w hw
        exact ⟨w₀, hw₀S, hlen.symm⟩
      · have hemp : factorizations M x = ∅ := Set.eq_empty_of_forall_notMem fun w hw ↦ hxsharp hw.1
        simp [hemp]

/-- Every `UmF` monoid is `HmF`. -/
instance (priority := 100) IsUmFMonoid.toIsHmFMonoid [IsUmFMonoid M] : IsHmFMonoid M where
  subsingleton_minimalLengthSet x := by
    classical
    by_cases hx : x = 1
    · subst hx
      simp
    · rw [minimalLengthSet_def, ite_eq_right hx]
      rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
      obtain ⟨h, _, _⟩ := IsUmFMonoid.minimalFactorizationEquiv x hw₁.1.1 w₁ hw₁ w₂ hw₂
      exact h

/-- Every `UmF` monoid is `FmF`. -/
instance (priority := 100) IsUmFMonoid.toIsFmFMonoid [IsUmFMonoid M] : IsFmFMonoid M where
  finite_minimalFactorizations_mod_equiv x hx := by
    obtain ⟨w₀, hw₀⟩ :=
      (factorizations_nonempty_iff_minimalFactorizations_nonempty x).mp
        (IsFactorableMonoid.factorizations_nonempty x hx)
    exact ⟨{w₀}, Set.finite_singleton w₀, fun w hw ↦
      ⟨w₀, Set.mem_singleton w₀, IsUmFMonoid.minimalFactorizationEquiv x hx w hw w₀ hw₀⟩⟩

/-- Every `HmF` monoid is `BmF`. -/
instance (priority := 100) IsHmFMonoid.toIsBmFMonoid [IsHmFMonoid M] : IsBmFMonoid M where
  finite_minimalLengthSet x := (IsHmFMonoid.subsingleton_minimalLengthSet x).finite

/-- Every `FmF` monoid is `BmF`. -/
instance (priority := 100) IsFmFMonoid.toIsBmFMonoid [IsFmFMonoid M] : IsBmFMonoid M where
  finite_minimalLengthSet x := by
    classical
    by_cases hx : x = 1
    · subst hx
      simp
    · rw [minimalLengthSet_def, ite_eq_right hx]
      by_cases hxsharp : x ∈ nonUnitDivisors M
      · obtain ⟨S, hSfin, hSrep⟩ := IsFmFMonoid.finite_minimalFactorizations_mod_equiv x hxsharp
        refine (hSfin.image wordLength).subset ?_
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨w₀, hw₀S, hlen, _, _⟩ := hSrep w hw
        exact ⟨w₀, hw₀S, hlen.symm⟩
      · have hemp : minimalFactorizations M x = ∅ :=
          Set.eq_empty_of_forall_notMem fun w hw ↦ hxsharp hw.1.1
        simp [hemp]

/-- Every atomic monoid is factorable (since every atom is a quark, hence irreducible). -/
instance (priority := 100) IsAtomicMonoid.toIsFactorableMonoid [IsAtomicMonoid M] :
    IsFactorableMonoid M where
  factorizations_nonempty x hx := by
    obtain ⟨w, hw⟩ := IsAtomicMonoid.atomicFactorizations_nonempty x hx
    exact ⟨w, hw.1, fun a ha ↦ (isQuark_of_irreducible (hw.2.1 a ha)).isPreorderIrreducible, hw.2.2⟩

end SuperclassInstances

variable {M : Type*} [Monoid M]

/-- Every Dedekind-finite monoid satisfying ACC on principal two-sided ideals is factorable
(Tringali 2022, Theorem 3.10). -/
theorem IsFactorableMonoid.of_isDedekindFiniteMonoid_of_accpTwoSided
    (hACCP : IsACCPTwoSidedMonoid M) : IsFactorableMonoid M where
  factorizations_nonempty x0 hx0 := by
    by_contra hnot0
    have hstep : ∀ p : {y : M // y ∈ nonUnitDivisors M ∧ ¬(factorizations M y).Nonempty},
        {q : {y : M // y ∈ nonUnitDivisors M ∧ ¬(factorizations M y).Nonempty} //
          ProperTwoSidedDvd M q.1 p.1} := by
      intro ⟨y, hy, hny⟩
      have hex : ∃ z : {y : M // y ∈ nonUnitDivisors M ∧ ¬(factorizations M y).Nonempty},
          ProperTwoSidedDvd M z.1 y := by
        have hnot_irr : ¬IsPreorderIrreducible M y := fun hirr ↦
          hny ⟨FreeSemigroup.of y, hy, fun a ha ↦ by
            simp only [wordLetters_of, List.mem_singleton] at ha
            exact ha ▸ hirr, rfl⟩
        simp only [isPreorderIrreducible_iff, hy, true_and, not_forall, not_not] at hnot_irr
        obtain ⟨b, c, hb, hc, hby, hcy, rfl⟩ := hnot_irr
        by_cases hbfac : (factorizations M b).Nonempty
        · by_cases hcfac : (factorizations M c).Nonempty
          · obtain ⟨wb, hwb⟩ := hbfac
            obtain ⟨wc, hwc⟩ := hcfac
            exfalso
            refine hny ⟨wb * wc, hy, fun a ha ↦ ?_, ?_⟩
            · simp only [wordLetters_mul, List.mem_append] at ha
              rcases ha with ha | ha
              · exact hwb.2.1 a ha
              · exact hwc.2.1 a ha
            · rw [wordEval_mul, hwb.2.2, hwc.2.2]
          · exact ⟨⟨c, hc, hcfac⟩, hcy⟩
        · exact ⟨⟨b, hb, hbfac⟩, hby⟩
      exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
    let seq : ℕ → {y : M // y ∈ nonUnitDivisors M ∧ ¬(factorizations M y).Nonempty} :=
      Nat.rec ⟨x0, hx0, hnot0⟩ fun _ p ↦ (hstep p).1
    exact hACCP.not_exists_strict_chain
      ⟨fun n ↦ (seq n).1, fun n ↦ (hstep (seq n)).2⟩

end FactorizationClasses

end Papers.arxiv_2602_15754
