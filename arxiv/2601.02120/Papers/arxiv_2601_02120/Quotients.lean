module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pubali Sengupta, Amartya Goswami, Pronay
   Biswas, Sujit Kumar Sardar, "On the Subtractive Ideal Structure of Commutative Semirings",
   arXiv:2601.02120 (v2), https://arxiv.org/abs/2601.02120. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02120.BasicResults

/-!
# Ideals and `k`-Ideals in Quotient Semirings

This module formalizes Section 4 (`On quotient semirings`, `paper.tex:457-524`) of Sengupta,
Goswami, Biswas, and Sardar, *On the
Subtractive Ideal Structure of Commutative Semirings* (`arXiv:2601.02120 (v2)`), over standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2601_02120.isKPrime_kContract`: stability of `k`-prime ideals under
  `k`-contraction along arbitrary semiring homomorphisms (Proposition 4.1).
* `Papers.arxiv_2601_02120.exists_surjective_hom_isKStronglyIrreducible_not_kContract`:
  witness that `k`-strongly irreducible ideals are not automatically preserved by `k`-contraction
  along a general surjective semiring homomorphism (`paper.tex:471`).
* `Papers.arxiv_2601_02120.ker_le_span_iff_span_eq`,
  `Papers.arxiv_2601_02120.map_inf_span_singleton_of_span_eq`,
  `Papers.arxiv_2601_02120.map_inf_span_singleton_of_ker_le_span`,
  `Papers.arxiv_2601_02120.isKStronglyIrreducible_kContract`: supplementary contraction and
  principal-ideal intersection results from `v1` Proposition 4.2 / Schwartz Proposition 1.4
  (omitted in `v2`).
* `Papers.arxiv_2601_02120.quotientIdeal`,
  `Papers.arxiv_2601_02120.subtractiveIdealQuotientOrderIso`,
  `Papers.arxiv_2601_02120.quotientIdeal_inf_eq_iff`: quotient ideals `J / I` in
  `I.BourneQuotient`, their subtractive correspondence, and intersection compatibility
  (`paper.tex:478`, Lemma 4.2, and Lemma 4.3).
* `Papers.arxiv_2601_02120.IsKStronglyIrreducible.quotientIdeal`,
  `isKStronglyIrreducible_of_quotientIdeal_of_isArithmeticSemiring_isLeftSubtractive`,
  `isKStronglyIrreducible_quotientIdeal_iff_of_isArithmeticSemiring_isLeftSubtractive`,
  `isKStronglyIrreducible_quotientIdeal_iff_of_isStronglyKSemiring`,
  `exists_isArithmeticSemiring_isKStronglyIrreducible_quotientIdeal_not`:
  forward preservation and arithmetic `k`-semiring converse for `k`-strong irreducibility in
  Bourne quotients, together with sharpness of the `k`-semiring hypothesis (Theorem 4.4).
* `Papers.arxiv_2601_02120.isKIrreducible_iff_bot_quotient`: equivalence between
  `k`-irreducibility of `I` and `k`-irreducibility of `⊥` in `I.BourneQuotient` (Theorem 4.5).

## Source correspondence

* `paper.tex:461-463` (Proposition 4.1): `isKPrime_kContract`.
* `paper.tex:471` (Prose remark on non-preservation of `k`-strongly irreducible ideals under
  general surjective `k`-contraction):
  `exists_surjective_hom_isKStronglyIrreducible_not_kContract`.
* Supplementary results from `v1` Proposition 4.2 / Schwartz Proposition 1.4 (omitted in `v2`):
  `ker_le_span_iff_span_eq`, `map_inf_span_singleton_eq_inf_span`,
  `map_inf_span_singleton_of_span_eq`, `map_inf_span_singleton_of_ker_le_span`,
  `isKStronglyIrreducible_kContract`.
* `paper.tex:478` (Quotient semiring construction; formal definition of congruence and Bourne
  congruence moved to Section 2 in `v2`): `Ideal.bourneCon`, `Ideal.BourneQuotient` (from
  `PaperLib.Algebra.Semiring.BourneQuotient`).
* `paper.tex:483-491` (Lemma 4.2): `quotientIdeal`, `mk_eq_zero_of_mem`,
  `mk_eq_zero_iff_of_isSubtractive`, `isSubtractive_quotientIdeal`,
  `quotientIdeal_eq_top_of_one_mem`, `subtractiveIdealQuotientOrderIso`.
* `paper.tex:493-495` (Lemma 4.3): `quotientIdeal_inf_of_isSubtractive`,
  `quotientIdeal_inf_eq_iff`.
* `paper.tex:498-500` (Theorem 4.4):
  `isKStronglyIrreducible_quotientIdeal`, `IsKStronglyIrreducible.quotientIdeal`,
  `exists_isArithmeticSemiring_isKStronglyIrreducible_quotientIdeal_self_not`,
  `exists_isArithmeticSemiring_isKStronglyIrreducible_quotientIdeal_not`,
  `isKStronglyIrreducible_of_quotientIdeal_of_kClosure_dist`,
  `isKStronglyIrreducible_of_quotientIdeal_of_isArithmeticSemiring`,
  `isKStronglyIrreducible_of_quotientIdeal_of_isArithmeticSemiring_isLeftSubtractive`,
  `isKStronglyIrreducible_quotientIdeal_iff_of_isArithmeticSemiring_isLeftSubtractive`,
  `isKStronglyIrreducible_quotientIdeal_iff_of_isStronglyKSemiring`.
* `paper.tex:516-518` (Theorem 4.5): `isKIrreducible_iff_bot_quotient`,
  `isKIrreducible_iff_quotientIdeal_self`.
-/

public section

namespace Papers.arxiv_2601_02120

open scoped Papers.arxiv_2601_02120

/-! ### Section 4.1: `k`-Contractions and Homomorphisms -/

section ContractionStability

/-- Proposition 4.1 (`paper.tex:461-463`): for any homomorphism `φ : S →+* S'` of commutative
semirings, the `k`-contraction `kContract φ J` of a `k`-prime ideal `J` of `S'` is `k`-prime. -/
theorem isKPrime_kContract {S S' : Type*} [CommSemiring S] [CommSemiring S']
    (φ : S →+* S') {J : Ideal S'} (hJ : IsKPrime J) :
    IsKPrime (kContract φ J) := by
  rw [isKPrime_iff] at hJ ⊢
  obtain ⟨hJ_sub, hJ_prime⟩ := hJ
  have := hJ_sub
  refine ⟨inferInstance, Ideal.isPrime_iff.mpr ⟨kContract_ne_top_iff.mpr hJ_prime.ne_top, ?_⟩⟩
  intro x y hxy
  rw [mem_kContract_iff, map_mul] at hxy
  rcases hJ_prime.mem_or_mem hxy with hx | hy
  · exact Or.inl (mem_kContract_iff.mpr hx)
  · exact Or.inr (mem_kContract_iff.mpr hy)

/-- Supplementary ring kernel equivalence (from `v1` Proposition 4.2 / Schwartz Proposition 1.4,
omitted in `v2`): for any ring homomorphism `φ : R →+* R'`, `RingHom.ker φ ≤ Ideal.span {x}` for
all `x ∉ RingHom.ker φ` if and only if `φ a = φ b ≠ 0` implies
`Ideal.span {a} = Ideal.span {b}`. -/
theorem ker_le_span_iff_span_eq {R R' : Type*} [Ring R] [Ring R'] (φ : R →+* R') :
    (∀ x : R, x ∉ RingHom.ker φ → RingHom.ker φ ≤ Ideal.span ({x} : Set R)) ↔
      (∀ a b : R, φ a = φ b → φ a ≠ 0 →
        Ideal.span ({a} : Set R) = Ideal.span ({b} : Set R)) := by
  constructor
  · intro hker a b hab ha0
    have ha_not : a ∉ RingHom.ker φ := fun h ↦ ha0 (RingHom.mem_ker.mp h)
    have hb_not : b ∉ RingHom.ker φ := fun h ↦ ha0 (hab.trans (RingHom.mem_ker.mp h))
    have hab_ker : a - b ∈ RingHom.ker φ := by rw [RingHom.mem_ker, map_sub, hab, sub_self]
    have hba_ker : b - a ∈ RingHom.ker φ := by rw [RingHom.mem_ker, map_sub, hab, sub_self]
    have ha_mem : a ∈ Ideal.span ({b} : Set R) := by
      simpa using Ideal.add_mem _ (hker b hb_not hab_ker) (Ideal.mem_span_singleton_self b)
    have hb_mem : b ∈ Ideal.span ({a} : Set R) := by
      simpa using Ideal.add_mem _ (hker a ha_not hba_ker) (Ideal.mem_span_singleton_self a)
    exact le_antisymm ((Ideal.span_singleton_le_iff_mem (Ideal.span {b})).mpr ha_mem)
      ((Ideal.span_singleton_le_iff_mem (Ideal.span {a})).mpr hb_mem)
  · intro hspan x hx k hk
    have hx0 : φ x ≠ 0 := fun h ↦ hx (RingHom.mem_ker.mpr h)
    have hphi : φ (x + k) = φ x := by rw [map_add, RingHom.mem_ker.mp hk, add_zero]
    have hsp : Ideal.span ({x + k} : Set R) = Ideal.span ({x} : Set R) :=
      hspan (x + k) x hphi (hphi.symm ▸ hx0)
    have hxk : x + k ∈ Ideal.span ({x} : Set R) := hsp ▸ Ideal.mem_span_singleton_self (x + k)
    simpa using Ideal.sub_mem _ hxk (Ideal.mem_span_singleton_self x)

/-- Supplementary principal-ideal intersection image (from `v1` Proposition 4.2 / Schwartz
Proposition 1.4, omitted in `v2`): if `φ : S →+* S'` is surjective and satisfies
`φ a = φ b ≠ 0 → Ideal.span {a} = Ideal.span {b}`, then
`Ideal.map φ (Ideal.span {a} ⊓ Ideal.span {b}) = Ideal.span {φ a} ⊓ Ideal.span {φ b}`. -/
theorem map_inf_span_singleton_eq_inf_span {S S' : Type*} [Semiring S] [Semiring S']
    {φ : S →+* S'} (hsurj : Function.Surjective φ)
    (hφ : ∀ a b : S, φ a = φ b → φ a ≠ 0 → Ideal.span ({a} : Set S) = Ideal.span ({b} : Set S))
    (a b : S) :
    Ideal.map φ (Ideal.span ({a} : Set S) ⊓ Ideal.span ({b} : Set S)) =
      Ideal.span ({φ a} : Set S') ⊓ Ideal.span ({φ b} : Set S') := by
  refine le_antisymm ?_ ?_
  · refine le_inf ?_ ?_
    · simpa [Ideal.map_span] using
        Ideal.map_mono (f := φ) (inf_le_left (a := Ideal.span {a}) (b := Ideal.span {b}))
    · simpa [Ideal.map_span] using
        Ideal.map_mono (f := φ) (inf_le_right (a := Ideal.span {a}) (b := Ideal.span {b}))
  · rintro z ⟨hza, hzb⟩
    obtain ⟨u', hu'⟩ := Ideal.mem_span_singleton'.mp hza
    obtain ⟨v', hv'⟩ := Ideal.mem_span_singleton'.mp hzb
    obtain ⟨u, rfl⟩ := hsurj u'
    obtain ⟨v, rfl⟩ := hsurj v'
    have hua : φ (u * a) = z := by rw [map_mul, hu']
    have hvb : φ (v * b) = z := by rw [map_mul, hv']
    by_cases hz0 : z = 0
    · exact hz0 ▸ Submodule.zero_mem _
    · have hsp : Ideal.span ({u * a} : Set S) = Ideal.span ({v * b} : Set S) :=
        hφ (u * a) (v * b) (hua.trans hvb.symm) (hua.symm ▸ hz0)
      have hua_mem_a : u * a ∈ Ideal.span ({a} : Set S) :=
        Ideal.mem_span_singleton'.mpr ⟨u, rfl⟩
      have hvb_mem_b : v * b ∈ Ideal.span ({b} : Set S) :=
        Ideal.mem_span_singleton'.mpr ⟨v, rfl⟩
      have hua_mem_b : u * a ∈ Ideal.span ({b} : Set S) :=
        ((Ideal.span_singleton_le_iff_mem (Ideal.span {b})).mpr hvb_mem_b)
          (hsp ▸ Ideal.mem_span_singleton_self (u * a))
      exact hua ▸ Ideal.mem_map_of_mem φ ⟨hua_mem_a, hua_mem_b⟩

/-- Supplementary principal-ideal intersection preservation (from `v1` Proposition 4.2 / Schwartz
Proposition 1.4, omitted in `v2`): under the hypotheses of `map_inf_span_singleton_eq_inf_span`,
`Ideal.map φ (Ideal.span {a} ⊓ Ideal.span {b}) =
  Ideal.map φ (Ideal.span {a}) ⊓ Ideal.map φ (Ideal.span {b})`. -/
theorem map_inf_span_singleton_of_span_eq {S S' : Type*} [Semiring S] [Semiring S']
    {φ : S →+* S'} (hsurj : Function.Surjective φ)
    (hφ : ∀ a b : S, φ a = φ b → φ a ≠ 0 → Ideal.span ({a} : Set S) = Ideal.span ({b} : Set S))
    (a b : S) :
    Ideal.map φ (Ideal.span ({a} : Set S) ⊓ Ideal.span ({b} : Set S)) =
      Ideal.map φ (Ideal.span ({a} : Set S)) ⊓ Ideal.map φ (Ideal.span ({b} : Set S)) := by
  rw [map_inf_span_singleton_eq_inf_span hsurj hφ a b, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton]

/-- Supplementary ring principal-ideal intersection preservation (from `v1` Proposition 4.2 /
Schwartz Proposition 1.4, omitted in `v2`): for a surjective ring homomorphism `φ : R →+* R'`
with `RingHom.ker φ ≤ Ideal.span {x}` for every `x ∉ RingHom.ker φ`, `Ideal.map φ` preserves
binary intersections of principal ideals. -/
theorem map_inf_span_singleton_of_ker_le_span {R R' : Type*} [Ring R] [Ring R']
    {φ : R →+* R'} (hsurj : Function.Surjective φ)
    (hker : ∀ x : R, x ∉ RingHom.ker φ → RingHom.ker φ ≤ Ideal.span ({x} : Set R))
    (a b : R) :
    Ideal.map φ (Ideal.span ({a} : Set R) ⊓ Ideal.span ({b} : Set R)) =
      Ideal.map φ (Ideal.span ({a} : Set R)) ⊓ Ideal.map φ (Ideal.span ({b} : Set R)) :=
  map_inf_span_singleton_of_span_eq hsurj ((ker_le_span_iff_span_eq φ).mp hker) a b

private theorem ker_le_of_not_le_kContract {S S' : Type*} [CommSemiring S] [CommSemiring S']
    {φ : S →+* S'}
    (hφ : ∀ a b : S, φ a = φ b → φ a ≠ 0 → Ideal.span ({a} : Set S) = Ideal.span ({b} : Set S))
    {J : Ideal S'} {K : Ideal S} (hK : K.IsSubtractive) (hnot : ¬ K ≤ kContract φ J) :
    RingHom.ker φ ≤ K := by
  obtain ⟨x, hxK, hx_not⟩ := Set.not_subset.mp hnot
  have hx0 : φ x ≠ 0 := fun h0 ↦ hx_not (mem_kContract_iff.mpr (h0.symm ▸ J.zero_mem))
  intro k hk
  have hphi : φ (x + k) = φ x := by rw [map_add, RingHom.mem_ker.mp hk, add_zero]
  have hsp : Ideal.span ({x + k} : Set S) = Ideal.span ({x} : Set S) :=
    hφ (x + k) x hphi (hphi.symm ▸ hx0)
  have hxk : x + k ∈ K :=
    ((Ideal.span_singleton_le_iff_mem K).mpr hxK) (hsp ▸ Ideal.mem_span_singleton_self (x + k))
  have := hK
  exact Ideal.mem_of_add_mem_left hxk hxK

private theorem isSubtractive_map_of_ker_le {S S' : Type*} [CommSemiring S] [CommSemiring S']
    {φ : S →+* S'} (hsurj : Function.Surjective φ)
    (hφ : ∀ a b : S, φ a = φ b → φ a ≠ 0 → Ideal.span ({a} : Set S) = Ideal.span ({b} : Set S))
    {K : Ideal S} (hK : K.IsSubtractive) (hker : RingHom.ker φ ≤ K) :
    (Ideal.map φ K).IsSubtractive := by
  have := hK
  rw [Ideal.isSubtractive_iff]
  intro u v huv hv
  obtain ⟨a, haK, rfl⟩ := (Ideal.mem_map_iff_of_surjective φ hsurj).mp hv
  obtain ⟨a', ha'K, ha'_eq⟩ := (Ideal.mem_map_iff_of_surjective φ hsurj).mp huv
  obtain ⟨s, rfl⟩ := hsurj u
  have hphi : φ (s + a) = φ a' := by rw [map_add, ha'_eq]
  by_cases ha'0 : φ a' = 0
  · exact Ideal.mem_map_of_mem φ
      (Ideal.mem_of_add_mem_right (hker (RingHom.mem_ker.mpr (hphi.trans ha'0))) haK)
  · have hsp : Ideal.span ({s + a} : Set S) = Ideal.span ({a'} : Set S) :=
      hφ (s + a) a' hphi (hphi.symm ▸ ha'0)
    have hsa_K : s + a ∈ K :=
      ((Ideal.span_singleton_le_iff_mem K).mpr ha'K)
        (hsp ▸ Ideal.mem_span_singleton_self (s + a))
    exact Ideal.mem_map_of_mem φ (Ideal.mem_of_add_mem_right hsa_K haK)

/-- Supplementary contraction stability result (from `v1` Proposition 4.2 / Schwartz
Proposition 1.4, omitted in `v2`): for any surjective homomorphism `φ : S →+* S'` of commutative
semirings such that `φ a = φ b ≠ 0` implies `Ideal.span {a} = Ideal.span {b}`, the
`k`-contraction `kContract φ J` of a `k`-strongly irreducible ideal `J` of `S'` is `k`-strongly
irreducible. -/
theorem isKStronglyIrreducible_kContract {S S' : Type*} [CommSemiring S] [CommSemiring S']
    {φ : S →+* S'} (hsurj : Function.Surjective φ)
    (hφ : ∀ a b : S, φ a = φ b → φ a ≠ 0 → Ideal.span ({a} : Set S) = Ideal.span ({b} : Set S))
    {J : Ideal S'} (hJ : IsKStronglyIrreducible J) :
    IsKStronglyIrreducible (kContract φ J) := by
  obtain ⟨hJ_sub, hJ_ne, hJ_si⟩ := isKStronglyIrreducible_iff.mp hJ
  have := hJ_sub
  rw [isKStronglyIrreducible_iff]
  refine ⟨inferInstance, kContract_ne_top_iff.mpr hJ_ne, fun A B hA hB hAB ↦ ?_⟩
  by_contra! hnot
  obtain ⟨hnotA, hnotB⟩ := hnot
  have hmapA := isSubtractive_map_of_ker_le hsurj hφ hA (ker_le_of_not_le_kContract hφ hA hnotA)
  have hmapB := isSubtractive_map_of_ker_le hsurj hφ hB (ker_le_of_not_le_kContract hφ hB hnotB)
  have hmap_inf : Ideal.map φ A ⊓ Ideal.map φ B ≤ J := by
    rintro w ⟨hwA, hwB⟩
    by_cases hw0 : w = 0
    · exact hw0 ▸ J.zero_mem
    · obtain ⟨a, haA, rfl⟩ := (Ideal.mem_map_iff_of_surjective φ hsurj).mp hwA
      obtain ⟨b, hbB, hba⟩ := (Ideal.mem_map_iff_of_surjective φ hsurj).mp hwB
      have hsp : Ideal.span ({a} : Set S) = Ideal.span ({b} : Set S) := hφ a b hba.symm hw0
      have haB : a ∈ B :=
        ((Ideal.span_singleton_le_iff_mem B).mpr hbB) (hsp ▸ Ideal.mem_span_singleton_self a)
      exact mem_kContract_iff.mp (hAB ⟨haA, haB⟩)
  rcases hJ_si hmapA hmapB hmap_inf with hAJ | hBJ
  · exact hnotA (by rwa [kContract_def, ← Ideal.map_le_iff_le_comap])
  · exact hnotB (by rwa [kContract_def, ← Ideal.map_le_iff_le_comap])

end ContractionStability

/-! ### Section 4.2: Bourne Quotient Ideals and Order Correspondence -/

section QuotientCorrespondence

variable {S : Type*} [CommSemiring S]

/-- For ideals `I, J` of a commutative semiring `S`, the image ideal `J / I` of `J` in the Bourne
quotient semiring `I.BourneQuotient` (`paper.tex:488`). -/
def quotientIdeal (I J : Ideal S) : Ideal I.BourneQuotient :=
  Ideal.map (Ideal.BourneQuotient.mk I) J

theorem quotientIdeal_def (I J : Ideal S) :
    quotientIdeal I J = Ideal.map (Ideal.BourneQuotient.mk I) J :=
  (rfl)

@[simp, grind =]
theorem mem_quotientIdeal_iff {I J : Ideal S} {x : I.BourneQuotient} :
    x ∈ quotientIdeal I J ↔ ∃ a ∈ J, Ideal.BourneQuotient.mk I a = x :=
  Ideal.mem_map_iff_of_surjective (Ideal.BourneQuotient.mk I) Ideal.BourneQuotient.mk_surjective

@[gcongr, mono]
theorem quotientIdeal_mono {I J₁ J₂ : Ideal S} (h : J₁ ≤ J₂) :
    quotientIdeal I J₁ ≤ quotientIdeal I J₂ :=
  Ideal.map_mono h

/-- Lemma 4.2(1) (`paper.tex:486`): every element `a ∈ I` maps to `0` (`a + I = I`) in
`I.BourneQuotient`. -/
theorem mk_eq_zero_of_mem {I : Ideal S} {a : S} (ha : a ∈ I) :
    Ideal.BourneQuotient.mk I a = 0 :=
  Ideal.BourneQuotient.mk_eq_zero_iff.mpr (Ideal.le_subtractiveClosure ha)

/-- Lemma 4.2(2) (`paper.tex:487`): when `I` is a subtractive ideal (`k`-ideal), `c + I = I`
holds in `I.BourneQuotient` if and only if `c ∈ I`. -/
theorem mk_eq_zero_iff_of_isSubtractive {I : Ideal S} [I.IsSubtractive] {c : S} :
    Ideal.BourneQuotient.mk I c = 0 ↔ c ∈ I := by
  rw [Ideal.BourneQuotient.mk_eq_zero_iff, Ideal.subtractiveClosure_eq_self]

@[simp]
theorem quotientIdeal_self (I : Ideal S) :
    quotientIdeal I I = ⊥ := by
  ext x
  rw [mem_quotientIdeal_iff, Submodule.mem_bot]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ mk_eq_zero_of_mem ha,
    fun hx ↦ ⟨0, I.zero_mem, by rw [map_zero, hx]⟩⟩

@[simp]
theorem quotientIdeal_top (I : Ideal S) :
    quotientIdeal I ⊤ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨s, rfl⟩ := Ideal.BourneQuotient.mk_surjective x
  exact mem_quotientIdeal_iff.mpr ⟨s, Submodule.mem_top, rfl⟩

theorem le_kContract_mk (I : Ideal S) (K : Ideal I.BourneQuotient) :
    I ≤ kContract (Ideal.BourneQuotient.mk I) K := by
  intro x hx
  rw [mem_kContract_iff, mk_eq_zero_of_mem hx]
  exact K.zero_mem

@[simp]
theorem quotientIdeal_kContract_mk (I : Ideal S) (K : Ideal I.BourneQuotient) :
    quotientIdeal I (kContract (Ideal.BourneQuotient.mk I) K) = K := by
  rw [quotientIdeal_def, kContract_def]
  exact Ideal.map_comap_of_surjective (Ideal.BourneQuotient.mk I)
    Ideal.BourneQuotient.mk_surjective K

/-- Contracting `J / I` back along `Ideal.BourneQuotient.mk I` recovers `J` whenever `I ≤ J` and
`J` is subtractive. -/
theorem kContract_mk_quotientIdeal {I J : Ideal S} (hIJ : I ≤ J) [J.IsSubtractive] :
    kContract (Ideal.BourneQuotient.mk I) (quotientIdeal I J) = J := by
  ext x
  rw [mem_kContract_iff, mem_quotientIdeal_iff]
  refine ⟨fun ⟨a, haJ, hax⟩ ↦ ?_, fun hxJ ↦ ⟨x, hxJ, rfl⟩⟩
  rw [Ideal.BourneQuotient.mk_eq_mk_iff, Ideal.bourneCon_rel_iff] at hax
  obtain ⟨u, huI, v, hvI, hEq⟩ := hax
  exact Ideal.mem_of_add_mem_right (hEq ▸ J.add_mem haJ (hIJ huI)) (hIJ hvI)

theorem quotientIdeal_ne_top_of_ne_top {I J : Ideal S} (hIJ : I ≤ J) [J.IsSubtractive]
    (hJ : J ≠ ⊤) :
    quotientIdeal I J ≠ ⊤ := by
  intro htop
  apply hJ
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : S) ∈ kContract (Ideal.BourneQuotient.mk I) (quotientIdeal I J) := by
    rw [mem_kContract_iff, map_one]
    exact htop ▸ Submodule.mem_top
  rwa [kContract_mk_quotientIdeal hIJ] at h1

/-- Lemma 4.2(3) (`paper.tex:488`): if `I ≤ J` and `J` is a `k`-ideal of `S`, then `J / I` is a
`k`-ideal of `I.BourneQuotient`. -/
theorem isSubtractive_quotientIdeal {I J : Ideal S} (hIJ : I ≤ J) (hJ : J.IsSubtractive) :
    (quotientIdeal I J).IsSubtractive := by
  have := hJ
  rw [Ideal.isSubtractive_iff]
  intro u v huv hv
  obtain ⟨x, rfl⟩ := Ideal.BourneQuotient.mk_surjective u
  obtain ⟨y, rfl⟩ := Ideal.BourneQuotient.mk_surjective v
  rw [← map_add] at huv
  have hxy : x + y ∈ kContract (Ideal.BourneQuotient.mk I) (quotientIdeal I J) :=
    mem_kContract_iff.mpr huv
  have hy : y ∈ kContract (Ideal.BourneQuotient.mk I) (quotientIdeal I J) :=
    mem_kContract_iff.mpr hv
  rw [kContract_mk_quotientIdeal hIJ] at hxy hy
  exact mem_quotientIdeal_iff.mpr ⟨x, Ideal.mem_of_add_mem_right hxy hy, rfl⟩

/-- Lemma 4.2(4) (`paper.tex:489`): if `1 + I ∈ J / I`, then `J / I = ⊤` in
`I.BourneQuotient`. -/
theorem quotientIdeal_eq_top_of_one_mem {I J : Ideal S}
    (h1 : (1 : I.BourneQuotient) ∈ quotientIdeal I J) :
    quotientIdeal I J = ⊤ :=
  (Ideal.eq_top_iff_one (quotientIdeal I J)).mpr h1

variable (S) in
/-- Order isomorphism between subtractive ideals of `I.BourneQuotient` and subtractive ideals
of `S` containing `I`. -/
def subtractiveIdealQuotientOrderIso (I : Ideal S) :
    {K : Ideal I.BourneQuotient // K.IsSubtractive} ≃o
      {J : Ideal S // J.IsSubtractive ∧ I ≤ J} where
  toFun K :=
    have := K.2
    ⟨kContract (Ideal.BourneQuotient.mk I) K.1, inferInstance, le_kContract_mk I K.1⟩
  invFun J := ⟨quotientIdeal I J.1, isSubtractive_quotientIdeal J.2.2 J.2.1⟩
  left_inv K := Subtype.ext (quotientIdeal_kContract_mk I K.1)
  right_inv J :=
    have := J.2.1
    Subtype.ext (kContract_mk_quotientIdeal J.2.2)
  map_rel_iff' {K₁ K₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ kContract_mono h⟩
    have hmap := quotientIdeal_mono (I := I) (Subtype.mk_le_mk.mp h)
    rwa [quotientIdeal_kContract_mk, quotientIdeal_kContract_mk] at hmap

/-- For subtractive ideals `J, K` containing `I`, `(J ⊓ K) / I = (J / I) ⊓ (K / I)`. -/
theorem quotientIdeal_inf_of_isSubtractive {I J K : Ideal S} (hIJ : I ≤ J) (hIK : I ≤ K)
    (hJ : J.IsSubtractive) (hK : K.IsSubtractive) :
    quotientIdeal I (J ⊓ K) = quotientIdeal I J ⊓ quotientIdeal I K := by
  have := hJ
  have := hK
  refine le_antisymm
    (le_inf (quotientIdeal_mono inf_le_left) (quotientIdeal_mono inf_le_right)) ?_
  rintro x ⟨hxJ, hxK⟩
  obtain ⟨s, rfl⟩ := Ideal.BourneQuotient.mk_surjective x
  have hsJ : s ∈ kContract (Ideal.BourneQuotient.mk I) (quotientIdeal I J) :=
    mem_kContract_iff.mpr hxJ
  have hsK : s ∈ kContract (Ideal.BourneQuotient.mk I) (quotientIdeal I K) :=
    mem_kContract_iff.mpr hxK
  rw [kContract_mk_quotientIdeal hIJ] at hsJ
  rw [kContract_mk_quotientIdeal hIK] at hsK
  exact mem_quotientIdeal_iff.mpr ⟨s, ⟨hsJ, hsK⟩, rfl⟩

/-- Lemma 4.3 (`\label{loc13}`, `paper.tex:493-495`): for subtractive ideals `J, K, L` containing
`I`, `(J / I) ⊓ (K / I) = L / I` if and only if `J ⊓ K = L`. -/
theorem quotientIdeal_inf_eq_iff {I J K L : Ideal S} (hIJ : I ≤ J) (hIK : I ≤ K) (hIL : I ≤ L)
    (hJ : J.IsSubtractive) (hK : K.IsSubtractive) (hL : L.IsSubtractive) :
    quotientIdeal I J ⊓ quotientIdeal I K = quotientIdeal I L ↔ J ⊓ K = L := by
  rw [← quotientIdeal_inf_of_isSubtractive hIJ hIK hJ hK]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have := hJ; have := hK; have := hL
  have hcon := congrArg (kContract (Ideal.BourneQuotient.mk I)) h
  rwa [kContract_mk_quotientIdeal (le_inf hIJ hIK), kContract_mk_quotientIdeal hIL] at hcon

/-- Subtractive closure of `A / I` in `I.BourneQuotient` equals
`((I ⊔ A).subtractiveClosure) / I`. -/
theorem subtractiveClosure_quotientIdeal (I A : Ideal S) :
    (quotientIdeal I A).subtractiveClosure = quotientIdeal I ((I ⊔ A).subtractiveClosure) := by
  refine le_antisymm ?_ ?_
  · have hI : I ≤ (I ⊔ A).subtractiveClosure := le_sup_left.trans Ideal.le_subtractiveClosure
    have := isSubtractive_quotientIdeal hI inferInstance
    exact Ideal.subtractiveClosure_minimal
      (quotientIdeal_mono (le_sup_right.trans Ideal.le_subtractiveClosure)) inferInstance
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_quotientIdeal_iff.mp hx
    obtain ⟨y, hy, hsy⟩ := Ideal.mem_subtractiveClosure_iff.mp hs
    obtain ⟨i₁, hi₁, a₁, ha₁, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨i₂, hi₂, a₂, ha₂, heq⟩ := Submodule.mem_sup.mp hsy
    have hmk : Ideal.BourneQuotient.mk I s + Ideal.BourneQuotient.mk I a₁ =
        Ideal.BourneQuotient.mk I a₂ := by
      have h0 := congrArg (Ideal.BourneQuotient.mk I) heq.symm
      simpa only [map_add, mk_eq_zero_of_mem hi₁, mk_eq_zero_of_mem hi₂, zero_add] using h0
    refine Ideal.mem_subtractiveClosure_iff.mpr
      ⟨Ideal.BourneQuotient.mk I a₁, mem_quotientIdeal_iff.mpr ⟨a₁, ha₁, rfl⟩, ?_⟩
    rw [hmk]
    exact mem_quotientIdeal_iff.mpr ⟨a₂, ha₂, rfl⟩

end QuotientCorrespondence

/-! ### Section 4.3: `k`-Strongly Irreducible and `k`-Irreducible Ideals in Quotients -/

section QuotientIrreducibility

variable {S : Type*} [CommSemiring S]

/-- Theorem 4.4, forward direction (`\label{k-strongly irreducible ideals in quotient semirings}`,
`paper.tex:498-500`): if `J` is a `k`-strongly irreducible ideal of `S` containing `I`, then
`J / I` is a `k`-strongly irreducible ideal of `I.BourneQuotient`. -/
theorem isKStronglyIrreducible_quotientIdeal {I J : Ideal S} (hIJ : I ≤ J)
    (hJ : IsKStronglyIrreducible J) :
    IsKStronglyIrreducible (quotientIdeal I J) := by
  obtain ⟨hJ_sub, hJ_ne, hJ_si⟩ := isKStronglyIrreducible_iff.mp hJ
  have := hJ_sub
  rw [isKStronglyIrreducible_iff]
  refine ⟨isSubtractive_quotientIdeal hIJ hJ_sub,
    quotientIdeal_ne_top_of_ne_top hIJ hJ_ne, fun A B hA hB hAB ↦ ?_⟩
  have := hA; have := hB
  have hAB' : kContract (Ideal.BourneQuotient.mk I) A ⊓
      kContract (Ideal.BourneQuotient.mk I) B ≤ J := by
    intro x ⟨hxA, hxB⟩
    have hcon : x ∈ kContract (Ideal.BourneQuotient.mk I) (quotientIdeal I J) :=
      mem_kContract_iff.mpr (hAB ⟨mem_kContract_iff.mp hxA, mem_kContract_iff.mp hxB⟩)
    rwa [kContract_mk_quotientIdeal hIJ] at hcon
  rcases hJ_si inferInstance inferInstance hAB' with hAJ | hBJ
  · exact Or.inl ((quotientIdeal_kContract_mk I A) ▸ quotientIdeal_mono (I := I) hAJ)
  · exact Or.inr ((quotientIdeal_kContract_mk I B) ▸ quotientIdeal_mono (I := I) hBJ)

/-- Dot-notation alias for `isKStronglyIrreducible_quotientIdeal`. -/
theorem IsKStronglyIrreducible.quotientIdeal {I J : Ideal S} (hIJ : I ≤ J)
    (hJ : IsKStronglyIrreducible J) :
    IsKStronglyIrreducible (Papers.arxiv_2601_02120.quotientIdeal I J) :=
  isKStronglyIrreducible_quotientIdeal hIJ hJ

/-- Sharpness of the `k`-semiring hypothesis in Theorem 4.4 (`paper.tex:498-500`): there exist
a finite additively idempotent arithmetic semiring `S` and a subtractive ideal `I` such that
`I / I` is `k`-strongly irreducible in `I.BourneQuotient` while `I` is not `k`-strongly
irreducible in `S`. Thus the `k`-semiring assumption in the converse of Theorem 4.4 cannot be
omitted. -/
theorem exists_isArithmeticSemiring_isKStronglyIrreducible_quotientIdeal_self_not :
    ∃ (S : Type) (_ : CommSemiring S) (I : Ideal S),
      IsArithmeticSemiring S ∧ I.IsSubtractive ∧
        IsKStronglyIrreducible (quotientIdeal I I) ∧ ¬ IsKStronglyIrreducible I := by
  obtain ⟨S, _, I, harith, hI_sub, hI_ne, hchain, hnot⟩ :=
    exists_isArithmeticSemiring_chain_above_not_isKStronglyIrreducible
  have := hI_sub
  refine ⟨S, inferInstance, I, harith, hI_sub, ?_, hnot⟩
  rw [isKStronglyIrreducible_iff]
  refine ⟨isSubtractive_quotientIdeal le_rfl hI_sub,
    quotientIdeal_ne_top_of_ne_top le_rfl hI_ne, fun A B hA hB hAB ↦ ?_⟩
  have := hA; have := hB
  rcases hchain inferInstance inferInstance (le_kContract_mk I A) (le_kContract_mk I B) with
    hAB' | hBA'
  · exact Or.inl <| (inf_eq_left.mpr <|
      quotientIdeal_kContract_mk I A ▸ quotientIdeal_kContract_mk I B ▸
        quotientIdeal_mono (I := I) hAB') ▸ hAB
  · exact Or.inr <| (inf_eq_right.mpr <|
      quotientIdeal_kContract_mk I B ▸ quotientIdeal_kContract_mk I A ▸
        quotientIdeal_mono (I := I) hBA') ▸ hAB

/-- Sharpness of the `k`-semiring hypothesis in Theorem 4.4 (`paper.tex:498-500`) in the exact
two-ideal form `I ≤ J`: there exist an arithmetic semiring `S` and ideals `I ≤ J` with `J`
subtractive such that `J / I` is `k`-strongly irreducible while `J` is not. -/
theorem exists_isArithmeticSemiring_isKStronglyIrreducible_quotientIdeal_not :
    ∃ (S : Type) (_ : CommSemiring S) (I J : Ideal S),
      IsArithmeticSemiring S ∧ I ≤ J ∧ J.IsSubtractive ∧
        IsKStronglyIrreducible (quotientIdeal I J) ∧ ¬ IsKStronglyIrreducible J := by
  obtain ⟨S, hS, I, harith, hI_sub, hQI, hnot⟩ :=
    exists_isArithmeticSemiring_isKStronglyIrreducible_quotientIdeal_self_not
  exact ⟨S, hS, I, I, harith, le_rfl, hI_sub, hQI, hnot⟩

/-- Prose remark (`paper.tex:471`): `k`-strongly irreducible ideals are not automatically preserved
by `k`-contraction along a general surjective semiring homomorphism. Witnessed by the Bourne
quotient projection `Ideal.BourneQuotient.mk I` on the finite arithmetic semiring from
`exists_isArithmeticSemiring_isKStronglyIrreducible_quotientIdeal_self_not`. -/
theorem exists_surjective_hom_isKStronglyIrreducible_not_kContract :
    ∃ (S S' : Type) (_ : CommSemiring S) (_ : CommSemiring S') (φ : S →+* S')
      (J : Ideal S'), Function.Surjective φ ∧ IsKStronglyIrreducible J ∧
        ¬ IsKStronglyIrreducible (kContract φ J) := by
  obtain ⟨S, _, I, _, hI_sub, hQI, hnot⟩ :=
    exists_isArithmeticSemiring_isKStronglyIrreducible_quotientIdeal_self_not
  have := hI_sub
  refine ⟨S, I.BourneQuotient, inferInstance, inferInstance, Ideal.BourneQuotient.mk I,
    quotientIdeal I I, Ideal.BourneQuotient.mk_surjective, hQI, ?_⟩
  rwa [kContract_mk_quotientIdeal le_rfl]

/-- General converse criterion for Theorem 4.4 (`paper.tex:498-500`): if subtractive closure of
sums above `I` distributes over intersections of subtractive ideals
(`(I ⊔ A).subtractiveClosure ⊓ (I ⊔ B).subtractiveClosure = (I ⊔ (A ⊓ B)).subtractiveClosure`),
then `k`-strong irreducibility of `J / I` implies `k`-strong irreducibility of `J`. -/
theorem isKStronglyIrreducible_of_quotientIdeal_of_kClosure_dist {I J : Ideal S}
    (hIJ : I ≤ J) (hJ : J.IsSubtractive)
    (hdist : ∀ ⦃A B : Ideal S⦄, A.IsSubtractive → B.IsSubtractive →
      (I ⊔ A).subtractiveClosure ⊓ (I ⊔ B).subtractiveClosure =
        (I ⊔ (A ⊓ B)).subtractiveClosure)
    (hQIJ : IsKStronglyIrreducible (quotientIdeal I J)) :
    IsKStronglyIrreducible J := by
  obtain ⟨_, hQIJ_ne, hQIJ_si⟩ := isKStronglyIrreducible_iff.mp hQIJ
  have := hJ
  rw [isKStronglyIrreducible_iff]
  refine ⟨hJ, fun htop ↦ hQIJ_ne (htop ▸ quotientIdeal_top I), fun A B hA hB hAB ↦ ?_⟩
  have hI_le_A : I ≤ (I ⊔ A).subtractiveClosure := le_sup_left.trans Ideal.le_subtractiveClosure
  have hI_le_B : I ≤ (I ⊔ B).subtractiveClosure := le_sup_left.trans Ideal.le_subtractiveClosure
  have hAB'_le : (quotientIdeal I A).subtractiveClosure ⊓
      (quotientIdeal I B).subtractiveClosure ≤ quotientIdeal I J := by
    rw [subtractiveClosure_quotientIdeal, subtractiveClosure_quotientIdeal,
      ← quotientIdeal_inf_of_isSubtractive hI_le_A hI_le_B inferInstance inferInstance,
      hdist hA hB]
    exact quotientIdeal_mono (Ideal.subtractiveClosure_minimal (sup_le hIJ hAB) hJ)
  rcases hQIJ_si inferInstance inferInstance hAB'_le with hA'J | hB'J
  · exact Or.inl fun a ha ↦ (kContract_mk_quotientIdeal hIJ ▸
      kContract_mono (φ := Ideal.BourneQuotient.mk I)
        (le_trans Ideal.le_subtractiveClosure hA'J))
      (mem_kContract_iff.mpr (mem_quotientIdeal_iff.mpr ⟨a, ha, rfl⟩))
  · exact Or.inr fun b hb ↦ (kContract_mk_quotientIdeal hIJ ▸
      kContract_mono (φ := Ideal.BourneQuotient.mk I)
        (le_trans Ideal.le_subtractiveClosure hB'J))
      (mem_kContract_iff.mpr (mem_quotientIdeal_iff.mpr ⟨b, hb, rfl⟩))

/-- Arithmetic converse criterion for Theorem 4.4 (`paper.tex:498-500`): in an arithmetic
semiring `S`, if subtractive closure commutes with binary intersections of sums `(I ⊔ A)` and
`(I ⊔ B)` for subtractive ideals `A, B`, then `IsKStronglyIrreducible (quotientIdeal I J)`
implies `IsKStronglyIrreducible J`. -/
theorem isKStronglyIrreducible_of_quotientIdeal_of_isArithmeticSemiring
    (harith : IsArithmeticSemiring S) {I J : Ideal S} (hIJ : I ≤ J) (hJ : J.IsSubtractive)
    (hinter : ∀ ⦃A B : Ideal S⦄, A.IsSubtractive → B.IsSubtractive →
      (I ⊔ A).subtractiveClosure ⊓ (I ⊔ B).subtractiveClosure =
        ((I ⊔ A) ⊓ (I ⊔ B)).subtractiveClosure)
    (hQIJ : IsKStronglyIrreducible (quotientIdeal I J)) :
    IsKStronglyIrreducible J := by
  refine isKStronglyIrreducible_of_quotientIdeal_of_kClosure_dist
    hIJ hJ (fun A B hA hB ↦ ?_) hQIJ
  rw [hinter hA hB, ← isArithmeticSemiring_iff_sup_inf_left.mp harith I A B]

/-- Theorem 4.4, converse direction (`paper.tex:498-500`): in any arithmetic `k`-semiring
(including every arithmetic commutative ring and every strongly `k`-semiring),
`IsKStronglyIrreducible (quotientIdeal I J)` implies `IsKStronglyIrreducible J` for `I ≤ J`. -/
theorem isKStronglyIrreducible_of_quotientIdeal_of_isArithmeticSemiring_isLeftSubtractive
    [Semiring.IsLeftSubtractive S] (harith : IsArithmeticSemiring S) {I J : Ideal S} (hIJ : I ≤ J)
    (hQIJ : IsKStronglyIrreducible (quotientIdeal I J)) :
    IsKStronglyIrreducible J :=
  isKStronglyIrreducible_of_quotientIdeal_of_isArithmeticSemiring harith hIJ inferInstance
    (fun _ _ _ _ ↦ by simp) hQIJ

/-- Full equivalence of Theorem 4.4 (`paper.tex:498-500`) in any arithmetic `k`-semiring: for
`I ≤ J`, `J / I` is `k`-strongly irreducible in `I.BourneQuotient` if and only if `J` is
`k`-strongly irreducible in `S`. -/
theorem isKStronglyIrreducible_quotientIdeal_iff_of_isArithmeticSemiring_isLeftSubtractive
    [Semiring.IsLeftSubtractive S] (harith : IsArithmeticSemiring S) {I J : Ideal S}
    (hIJ : I ≤ J) :
    IsKStronglyIrreducible (quotientIdeal I J) ↔ IsKStronglyIrreducible J :=
  ⟨isKStronglyIrreducible_of_quotientIdeal_of_isArithmeticSemiring_isLeftSubtractive harith hIJ,
    fun hJ ↦ hJ.quotientIdeal hIJ⟩

/-- Full equivalence of Theorem 4.4 (`paper.tex:498-500`) in any strongly `k`-semiring: for
`I ≤ J`, `J / I` is `k`-strongly irreducible in `I.BourneQuotient` if and only if `J` is
`k`-strongly irreducible in `S`. -/
theorem isKStronglyIrreducible_quotientIdeal_iff_of_isStronglyKSemiring
    [IsStronglyKSemiring S] {I J : Ideal S} (hIJ : I ≤ J) :
    IsKStronglyIrreducible (quotientIdeal I J) ↔ IsKStronglyIrreducible J :=
  isKStronglyIrreducible_quotientIdeal_iff_of_isArithmeticSemiring_isLeftSubtractive
    IsStronglyKSemiring.isArithmeticSemiring hIJ

/-- Theorem 4.5 (`paper.tex:516-518`): a `k`-ideal `I` of a commutative semiring `S` is
`k`-irreducible if and only if the zero ideal `⊥` in `I.BourneQuotient` is `k`-irreducible. -/
theorem isKIrreducible_iff_bot_quotient (I : Ideal S) [I.IsSubtractive] :
    IsKIrreducible I ↔ IsKIrreducible (⊥ : Ideal I.BourneQuotient) := by
  rw [isKIrreducible_iff, isKIrreducible_iff]
  constructor
  · rintro ⟨_, hI_ne, hI_irr⟩
    refine ⟨inferInstance, ?_, fun A B hA hB hAB ↦ ?_⟩
    · intro hbot
      exact quotientIdeal_ne_top_of_ne_top (le_refl I) hI_ne (quotientIdeal_self I ▸ hbot)
    · have := hA; have := hB
      let J := kContract (Ideal.BourneQuotient.mk I) A
      let H := kContract (Ideal.BourneQuotient.mk I) B
      have hJH : J ⊓ H = I := by
        rw [← quotientIdeal_inf_eq_iff (le_kContract_mk I A) (le_kContract_mk I B) le_rfl
          inferInstance inferInstance inferInstance,
          quotientIdeal_kContract_mk, quotientIdeal_kContract_mk, quotientIdeal_self, hAB]
      rcases hI_irr inferInstance inferInstance hJH with hJI | hHI
      · exact Or.inl ((quotientIdeal_kContract_mk I A) ▸
          (quotientIdeal_self I ▸ congrArg (quotientIdeal I) hJI))
      · exact Or.inr ((quotientIdeal_kContract_mk I B) ▸
          (quotientIdeal_self I ▸ congrArg (quotientIdeal I) hHI))
  · rintro ⟨_, hbot_ne, hbot_irr⟩
    refine ⟨inferInstance, ?_, fun J H hJ hH hJH ↦ ?_⟩
    · intro htop
      exact hbot_ne (quotientIdeal_self I ▸ htop ▸ quotientIdeal_top I)
    · have hIJ : I ≤ J := hJH ▸ inf_le_left
      have hIH : I ≤ H := hJH ▸ inf_le_right
      have hqJH : quotientIdeal I J ⊓ quotientIdeal I H = ⊥ := by
        rw [← quotientIdeal_inf_of_isSubtractive hIJ hIH hJ hH, hJH, quotientIdeal_self]
      rcases hbot_irr (isSubtractive_quotientIdeal hIJ hJ)
        (isSubtractive_quotientIdeal hIH hH) hqJH with hqJ0 | hqH0
      · have := hJ
        exact Or.inl <| (kContract_mk_quotientIdeal hIJ).symm.trans <|
          (congrArg (kContract (Ideal.BourneQuotient.mk I)) hqJ0).trans <|
            (quotientIdeal_self I ▸ kContract_mk_quotientIdeal le_rfl)
      · have := hH
        exact Or.inr <| (kContract_mk_quotientIdeal hIH).symm.trans <|
          (congrArg (kContract (Ideal.BourneQuotient.mk I)) hqH0).trans <|
            (quotientIdeal_self I ▸ kContract_mk_quotientIdeal le_rfl)

/-- Theorem 4.5 (`paper.tex:516-518`), in `I / I` form: a `k`-ideal `I` of `S` is `k`-irreducible
if and only if `I / I` is `k`-irreducible in `I.BourneQuotient`. -/
theorem isKIrreducible_iff_quotientIdeal_self (I : Ideal S) [I.IsSubtractive] :
    IsKIrreducible I ↔ IsKIrreducible (quotientIdeal I I) := by
  rw [quotientIdeal_self, isKIrreducible_iff_bot_quotient]

end QuotientIrreducibility

end Papers.arxiv_2601_02120
