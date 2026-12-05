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

public import Papers.arxiv_2601_02120.Defs
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Subtractive Ideals under Localization

Formalization of Section 5 (`Under localisation`, `paper.tex:526-690`) and Corollary 6.7(1)
(`paper.tex:854-868`) of Sengupta, Goswami, Biswas, and Sardar, *On the Subtractive Ideal
Structure of Commutative Semirings* (`arXiv:2601.02120` v2), over standard Lean axioms.

## Main declarations

* `locContractedSet`, `kContract_map_eq_self_of_mem_locContractedSet`: contracted `k`-ideal
  set `C` (Eq. `(\star)`, `paper.tex:531-534`) and Lemma 5.1 (`paper.tex:536-538`).
* `isSubtractive_kContract_localization`, `instIsSubtractiveMapLocalization`,
  `kExtend_algebraMap_eq_map`: Lemma 5.2 (`\label{loc5}`, `paper.tex:544-551`).
* `localizationKStronglyIrreducibleOrderIso`: order isomorphism for `k`-strongly irreducible
  ideals under localization (Theorem 5.3, `paper.tex:559-564`).
* `isKPrimary_imp_isKStronglyIrreducible_tfae`: Proposition 5.4 (`paper.tex:573-585`).
* `kContract_kExtend_localization_eq`, `kExtend_localization_eq_top_iff`,
  `exists_kContract_kExtend_ne_iUnion_all`: Lemma 5.5 (`\label{loc8}`, `paper.tex:599-601`).
* `specKMap`, `isKPrime_mem_range_specKMap_iff`,
  `forall_isKContracted_isKPrime_iff_surjective_specKMap`,
  `injective_specKMap_of_forall_isKExtended`: Proposition 5.6
  (`\label{contraction of k-prime ideals}`, `paper.tex:608-621`) with fixed-ideal
  counterexamples.
* `isKPrimary_map_localization`, `kContract_map_eq_of_isKPrimary_disjoint`,
  `colon_map_localization_eq`, `le_of_map_localization_le_of_isKPrimary`,
  `exists_isKPrimary_localization_not_isKPrimary`: Proposition 5.7 (`\label{loc6}`,
  `paper.tex:637-650`).
* `isKStronglyIrreducible_kContract_map_localization`,
  `isKStronglyIrreducible_map_localization_of_isKPrimary`,
  `isKStronglyIrreducible_of_map_localization_of_isKPrimary`: Proposition 5.8 (`\label{loc7}`,
  `paper.tex:662-666`), Theorem 5.9 (`paper.tex:672-676`), and Theorem 5.10
  (`paper.tex:682-686`).
* `isKStronglyIrreducible_and_isKPrimary_map_localization`: Corollary 6.7(1) (`\label{loc4}`,
  `paper.tex:854-868`).

## Formalization notes

* Proposition 5.6(2)–(3) (`paper.tex:616-619`): fixed `P`, `Q` statements refuted by
  `exists_isKContracted_isKPrime_not_surjective_specKMap` and
  `exists_isKExtended_isKPrime_not_injective_specKMap`; universalized versions proved.
* Proposition 5.7(1) (`paper.tex:642`): omits `P ∩ T = ∅`
  (`exists_isKPrimary_localization_not_isKPrimary`); repaired in `isKPrimary_map_localization`.
-/

public section

namespace Papers.arxiv_2601_02120

section LocalizationContractionAndSubtractive

variable {S : Type*} [CommSemiring S]

variable (S) in
/-- Equation `(\star)` (`paper.tex:531-534`): the collection `C` of ideals of `S` arising as
contractions of subtractive (`k`-) ideals of `Localization T`. -/
def locContractedSet (T : Submonoid S) : Set (Ideal S) :=
  {I : Ideal S | ∃ J : Ideal (Localization T),
    J.IsSubtractive ∧ kContract (algebraMap S (Localization T)) J = I}

variable (S) in
theorem locContractedSet_def (T : Submonoid S) :
    locContractedSet S T =
      {I : Ideal S | ∃ J : Ideal (Localization T),
        J.IsSubtractive ∧ kContract (algebraMap S (Localization T)) J = I} :=
  (rfl)

@[simp, grind =]
theorem mem_locContractedSet_iff {T : Submonoid S} {I : Ideal S} :
    I ∈ locContractedSet S T ↔
      ∃ J : Ideal (Localization T),
        J.IsSubtractive ∧ kContract (algebraMap S (Localization T)) J = I :=
  Iff.rfl

/-- Lemma 5.1 (`paper.tex:536-538`): if `I ∈ locContractedSet S T`, then contracting the
extended ideal `I.map (algebraMap S (Localization T))` recovers `I`. -/
theorem kContract_map_eq_self_of_mem_locContractedSet {T : Submonoid S} {I : Ideal S}
    (hI : I ∈ locContractedSet S T) :
    kContract (algebraMap S (Localization T)) (I.map (algebraMap S (Localization T))) = I := by
  obtain ⟨J, _, rfl⟩ := hI
  simp only [kContract_def]
  rw [IsLocalization.map_under T (Localization T) J]

/-- Lemma 5.2(1) (`paper.tex:547`): the `k`-contraction of a subtractive ideal
of `Localization T` is subtractive. -/
theorem isSubtractive_kContract_localization (T : Submonoid S) (J : Ideal (Localization T))
    [J.IsSubtractive] :
    (kContract (algebraMap S (Localization T)) J).IsSubtractive :=
  inferInstance

/-- Lemma 5.2(2) (`paper.tex:548`), general `IsLocalization` form: the extension
`I.map (algebraMap S L)` of a subtractive ideal `I` to a localization `L` is subtractive. -/
theorem isSubtractive_map_of_isLocalization (T : Submonoid S) {L : Type*} [CommSemiring L]
    [Algebra S L] [IsLocalization T L] (I : Ideal S) [I.IsSubtractive] :
    (I.map (algebraMap S L)).IsSubtractive := by
  rw [Ideal.isSubtractive_iff]
  intro x y hxy hy
  obtain ⟨rx, sx, rfl⟩ := IsLocalization.exists_mk'_eq T x
  obtain ⟨ry, sy, rfl⟩ := IsLocalization.exists_mk'_eq T y
  rw [← IsLocalization.mk'_add, IsLocalization.mk'_mem_map_algebraMap_iff] at hxy
  rw [IsLocalization.mk'_mem_map_algebraMap_iff] at hy ⊢
  obtain ⟨s, hs, hsum⟩ := hxy
  obtain ⟨s', hs', hry⟩ := hy
  refine ⟨s * s' * sy, T.mul_mem (T.mul_mem hs hs') sy.2, ?_⟩
  have heq : (s * s' * sy : S) * rx + (s * sx : S) * (s' * ry) =
      s' * (s * (rx * sy + ry * sx)) := by ring
  have hmem_sum : (s * s' * sy : S) * rx + (s * sx : S) * (s' * ry) ∈ I := by
    rw [heq]
    exact I.mul_mem_left s' hsum
  exact Ideal.mem_of_add_mem_right hmem_sum (I.mul_mem_left (s * sx : S) hry)

/-- Lemma 5.2(2) (`paper.tex:548`): for a subtractive ideal `I` of `S`,
`I.map (algebraMap S (Localization T))` is subtractive. -/
scoped instance instIsSubtractiveMapLocalization (T : Submonoid S) (I : Ideal S) [I.IsSubtractive] :
    (I.map (algebraMap S (Localization T))).IsSubtractive :=
  isSubtractive_map_of_isLocalization T I

/-- For a subtractive ideal `I` of `S`, `k`-extension to `Localization T` coincides with
`Ideal.map (algebraMap S (Localization T))` (`paper.tex:604`). -/
@[simp]
theorem kExtend_algebraMap_eq_map (T : Submonoid S) (I : Ideal S) [I.IsSubtractive] :
    kExtend (algebraMap S (Localization T)) I = I.map (algebraMap S (Localization T)) := by
  rw [kExtend_def, Ideal.subtractiveClosure_eq_self]

/-- An ideal `I` of `S` belongs to `locContractedSet S T` iff `I` is `k`-contracted along
`algebraMap S (Localization T)`. -/
theorem mem_locContractedSet_iff_isKContracted {T : Submonoid S} {I : Ideal S} :
    I ∈ locContractedSet S T ↔ IsKContracted (algebraMap S (Localization T)) I := by
  rw [mem_locContractedSet_iff, isKContracted_iff]

end LocalizationContractionAndSubtractive

section StronglyIrreducibleLocalization

variable {S : Type*} [CommSemiring S]

/-- Proposition 5.8 / Theorem 5.3 forward direction (`paper.tex:567, 662-666`): if `J` is a
`k`-strongly irreducible ideal of `Localization T`, then
`kContract (algebraMap S (Localization T)) J` is `k`-strongly irreducible in `S`. -/
theorem isKStronglyIrreducible_kContract_localization (T : Submonoid S)
    {J : Ideal (Localization T)} (hJ : IsKStronglyIrreducible J) :
    IsKStronglyIrreducible (kContract (algebraMap S (Localization T)) J) := by
  rw [isKStronglyIrreducible_iff] at hJ ⊢
  have : J.IsSubtractive := hJ.1
  refine ⟨inferInstance, kContract_ne_top_iff.mpr hJ.2.1, fun A B hA hB hAB ↦ ?_⟩
  let f := algebraMap S (Localization T)
  have hle : A.map f ⊓ B.map f ≤ J := by
    rw [← IsLocalization.map_inf T (Localization T) A B,
      ← IsLocalization.map_under T (Localization T) J]
    rw [kContract_def] at hAB
    exact Ideal.map_mono hAB
  rcases hJ.2.2 inferInstance inferInstance hle with hAJ | hBJ
  · exact Or.inl (by rwa [kContract_def, ← Ideal.map_le_iff_le_comap])
  · exact Or.inr (by rwa [kContract_def, ← Ideal.map_le_iff_le_comap])

/-- Proposition 5.8 (`paper.tex:662-666`): if
`I.map (algebraMap S (Localization T))` is `k`-strongly irreducible, then so is its contraction
`kContract (algebraMap S (Localization T)) (I.map (algebraMap S (Localization T)))`. -/
theorem isKStronglyIrreducible_kContract_map_localization (T : Submonoid S) (I : Ideal S)
    (hI : IsKStronglyIrreducible (I.map (algebraMap S (Localization T)))) :
    IsKStronglyIrreducible
      (kContract (algebraMap S (Localization T)) (I.map (algebraMap S (Localization T)))) :=
  isKStronglyIrreducible_kContract_localization T hI

/-- Backward direction of Theorem 5.3 (`paper.tex:568`): if `I` is `k`-strongly irreducible,
belongs to `locContractedSet S T`, and is disjoint from `T`, then
`I.map (algebraMap S (Localization T))` is `k`-strongly irreducible. -/
theorem isKStronglyIrreducible_map_localization_of_mem_locContractedSet (T : Submonoid S)
    {I : Ideal S} (hI : IsKStronglyIrreducible I) (hC : I ∈ locContractedSet S T)
    (hdisj : Disjoint (I : Set S) (T : Set S)) :
    IsKStronglyIrreducible (I.map (algebraMap S (Localization T))) := by
  let f := algebraMap S (Localization T)
  rw [isKStronglyIrreducible_iff] at hI ⊢
  have : I.IsSubtractive := hI.1
  have hne : I.map f ≠ ⊤ :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint T (Localization T) I).mpr hdisj.symm
  refine ⟨inferInstance, hne, fun A B hA hB hAB ↦ ?_⟩
  have hle : kContract f A ⊓ kContract f B ≤ I := by
    rw [← kContract_inf, ← kContract_map_eq_self_of_mem_locContractedSet hC]
    exact kContract_mono hAB
  rcases hI.2.2 inferInstance inferInstance hle with hAI | hBI
  · left
    rw [← IsLocalization.map_under T (Localization T) A]
    rw [kContract_def] at hAI
    exact Ideal.map_mono hAI
  · right
    rw [← IsLocalization.map_under T (Localization T) B]
    rw [kContract_def] at hBI
    exact Ideal.map_mono hBI

variable (S) in
/-- Theorem 5.3 (`paper.tex:559-564`): order isomorphism between `k`-strongly
irreducible ideals of `Localization T` and `k`-strongly irreducible ideals of `S` belonging to
`locContractedSet S T` and disjoint from `T`. -/
def localizationKStronglyIrreducibleOrderIso (T : Submonoid S) :
    {J : Ideal (Localization T) // IsKStronglyIrreducible J} ≃o
      {I : Ideal S // IsKStronglyIrreducible I ∧ I ∈ locContractedSet S T ∧
        Disjoint (I : Set S) (T : Set S)} where
  toFun J :=
    ⟨kContract (algebraMap S (Localization T)) J.1,
      isKStronglyIrreducible_kContract_localization T J.2,
      ⟨J.1, (isKStronglyIrreducible_iff.mp J.2).1, rfl⟩,
      (by
        rw [kContract_def]
        exact ((IsLocalization.disjoint_under_iff T (Localization T) J.1).mpr
          (isKStronglyIrreducible_iff.mp J.2).2.1).symm)⟩
  invFun I :=
    ⟨I.1.map (algebraMap S (Localization T)),
      isKStronglyIrreducible_map_localization_of_mem_locContractedSet T
        I.2.1 I.2.2.1 I.2.2.2⟩
  left_inv J := Subtype.ext (by
    dsimp only
    rw [kContract_def]
    exact IsLocalization.map_under T (Localization T) J.1)
  right_inv I := Subtype.ext (kContract_map_eq_self_of_mem_locContractedSet I.2.2.1)
  map_rel_iff' {J₁ J₂} := by
    change kContract (algebraMap S (Localization T)) J₁.1 ≤
      kContract (algebraMap S (Localization T)) J₂.1 ↔ J₁ ≤ J₂
    rw [kContract_def, kContract_def]
    exact IsLocalization.under_le_under_iff T (Localization T)

@[simp]
theorem localizationKStronglyIrreducibleOrderIso_apply (T : Submonoid S)
    (J : {J : Ideal (Localization T) // IsKStronglyIrreducible J}) :
    (localizationKStronglyIrreducibleOrderIso S T J).1 =
      kContract (algebraMap S (Localization T)) J.1 :=
  (rfl)

@[simp]
theorem localizationKStronglyIrreducibleOrderIso_symm_apply (T : Submonoid S)
    (I : {I : Ideal S // IsKStronglyIrreducible I ∧ I ∈ locContractedSet S T ∧
      Disjoint (I : Set S) (T : Set S)}) :
    ((localizationKStronglyIrreducibleOrderIso S T).symm I).1 =
      I.1.map (algebraMap S (Localization T)) :=
  (rfl)

end StronglyIrreducibleLocalization

section ColonAndSpecKMap

variable {S : Type*} [CommSemiring S]

private theorem pow_three_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

/-- Sharpness witness for Lemma 5.5 (`paper.tex:599-601`), showing why the union
must be taken over `s ∈ T` rather than all `s ∈ S`: in `ℕ` with `I = Ideal.span {2}` and
`T = Submonoid.powers 3`, taking `s = 0 ∈ ℕ` puts `1` in `⋃ s : ℕ, (I.colon {s})`, whereas
`1 ∉ (I^e)^c`. -/
theorem exists_kContract_kExtend_ne_iUnion_all :
    ∃ (S : Type) (_ : CommSemiring S) (T : Submonoid S) (I : Ideal S),
      I.IsSubtractive ∧
        (kContract (algebraMap S (Localization T))
          (kExtend (algebraMap S (Localization T)) I) : Set S) ≠
          ⋃ s : S, (I.colon ({s} : Set S) : Set S) := by
  refine ⟨ℕ, inferInstance, Submonoid.powers 3, Ideal.span ({2} : Set ℕ), inferInstance, ?_⟩
  intro hEq
  have h1_rhs : (1 : ℕ) ∈ ⋃ s : ℕ, ((Ideal.span ({2} : Set ℕ)).colon ({s} : Set ℕ) : Set ℕ) := by
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    rw [SetLike.mem_coe, Submodule.colon_singleton_zero]
    trivial
  rw [← hEq, SetLike.mem_coe, mem_kContract_iff, kExtend_algebraMap_eq_map,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers 3)
      (Localization (Submonoid.powers 3))] at h1_rhs
  obtain ⟨s, ⟨k, hk⟩, hs⟩ := h1_rhs
  rw [mul_one, ← hk, Ideal.mem_span_singleton] at hs
  have hmod : 3 ^ k % 2 = 0 := Nat.mod_eq_zero_of_dvd hs
  have := pow_three_mod_two k
  omega

/-- Lemma 5.5(1) (`paper.tex:599-601`): for a subtractive ideal `I` of `S`,
`kContract f (kExtend f I)` equals `⋃ s ∈ T, (I.colon {s})`. -/
theorem kContract_kExtend_localization_eq (T : Submonoid S) (I : Ideal S) [I.IsSubtractive] :
    (kContract (algebraMap S (Localization T))
      (kExtend (algebraMap S (Localization T)) I) : Set S) =
      ⋃ s ∈ (T : Set S), (I.colon ({s} : Set S) : Set S) := by
  ext x
  rw [SetLike.mem_coe, mem_kContract_iff, kExtend_algebraMap_eq_map,
    IsLocalization.algebraMap_mem_map_algebraMap_iff T (Localization T), Set.mem_iUnion₂]
  simp only [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm x, exists_prop]

/-- Lemma 5.5(2) (`paper.tex:599-601`): for a subtractive ideal `I` of `S`,
`kExtend (algebraMap S (Localization T)) I = ⊤` if and only if `I` meets `T`. -/
theorem kExtend_localization_eq_top_iff (T : Submonoid S) (I : Ideal S) [I.IsSubtractive] :
    kExtend (algebraMap S (Localization T)) I = ⊤ ↔ ¬ Disjoint (I : Set S) (T : Set S) := by
  rw [kExtend_algebraMap_eq_map, ← not_iff_not, not_not, ← ne_eq,
    IsLocalization.map_algebraMap_ne_top_iff_disjoint T (Localization T) I, disjoint_comm]

/-- Induced contravariant map `φ_! : Spec_k(S') → Spec_k(S)` sending `Q ↦ Q^c = φ⁻¹(Q)`
(`paper.tex:610`). -/
def specKMap {S' : Type*} [CommSemiring S'] (φ : S →+* S') (Q : SpecK S') : SpecK S :=
  ⟨kContract φ Q.1, by
    rw [mem_specK_iff, isKPrime_iff, kContract_def]
    have hQ := isKPrime_iff.mp (mem_specK_iff.mp Q.2)
    have : Q.1.IsSubtractive := hQ.1
    have : Q.1.IsPrime := hQ.2
    exact ⟨inferInstance, Ideal.IsPrime.comap φ⟩⟩

theorem specKMap_def {S' : Type*} [CommSemiring S'] (φ : S →+* S') :
    specKMap φ = fun Q : SpecK S' ↦
      ⟨kContract φ Q.1, by
        rw [mem_specK_iff, isKPrime_iff, kContract_def]
        have hQ := isKPrime_iff.mp (mem_specK_iff.mp Q.2)
        have : Q.1.IsSubtractive := hQ.1
        have : Q.1.IsPrime := hQ.2
        exact ⟨inferInstance, Ideal.IsPrime.comap φ⟩⟩ :=
  (rfl)

@[simp, grind =]
theorem specKMap_coe {S' : Type*} [CommSemiring S'] (φ : S →+* S') (Q : SpecK S') :
    (specKMap φ Q : Ideal S) = kContract φ Q.1 :=
  (rfl)

/-- Proposition 5.6(1) (`paper.tex:613`): a `k`-prime
ideal `P` of `S` is the contraction of a `k`-prime ideal of `S'` if and only if `P^{ec} = P`. -/
theorem isKPrime_mem_range_specKMap_iff {S' : Type*} [CommSemiring S'] (φ : S →+* S')
    {P : Ideal S} (hP : IsKPrime P) :
    (∃ Q : SpecK S', kContract φ Q.1 = P) ↔ kContract φ (kExtend φ P) = P := by
  constructor
  · rintro ⟨Q, rfl⟩
    have : Q.1.IsSubtractive := (isKPrime_iff.mp (mem_specK_iff.mp Q.2)).1
    exact kContract_kExtend_kContract φ Q.1
  · intro hPec
    have : P.IsPrime := (isKPrime_iff.mp hP).2
    let T : Submonoid S' := P.primeCompl.map φ
    have hdisj : Disjoint (kExtend φ P : Set S') (T : Set S') := by
      rw [Set.disjoint_left]
      rintro y hy ⟨x, hxP, rfl⟩
      have hx : x ∈ kContract φ (kExtend φ P) := mem_kContract_iff.mpr hy
      rw [hPec] at hx
      exact hxP hx
    obtain ⟨Q, hPQ, hmax⟩ := exists_maximal_isSubtractive_disjoint hdisj
    have hQ : IsKPrime Q := isKPrime_of_maximal_disjoint hmax
    refine ⟨⟨Q, mem_specK_iff.mpr hQ⟩, le_antisymm ?_ ?_⟩
    · intro x hx
      by_contra hxP
      have hxT : φ x ∈ T := ⟨x, hxP, rfl⟩
      exact Set.disjoint_left.mp hmax.prop.2 (mem_kContract_iff.mp hx) hxT
    · exact hPec ▸ kContract_mono hPQ

/-- Set-range formulation of Proposition 5.6(1) (`paper.tex:613`). -/
theorem mem_range_specKMap_iff {S' : Type*} [CommSemiring S'] (φ : S →+* S') (P : SpecK S) :
    P ∈ Set.range (specKMap φ) ↔ kContract φ (kExtend φ P.1) = P.1 := by
  rw [← isKPrime_mem_range_specKMap_iff φ (mem_specK_iff.mp P.2)]
  constructor
  · rintro ⟨Q, hQ⟩
    exact ⟨Q, congrArg Subtype.val hQ⟩
  · rintro ⟨Q, hQ⟩
    exact ⟨Q, Subtype.ext hQ⟩

/-- Counterexample to the fixed-`P` statement of Proposition 5.6(2) (`paper.tex:616`): along
`ℤ →+* Localization.Away (2 : ℤ)`, `P = Ideal.span {3}` is `k`-prime and `k`-contracted, yet
`specKMap` is not surjective (since `Ideal.span {2}` is not contracted). -/
theorem exists_isKContracted_isKPrime_not_surjective_specKMap :
    ∃ (S S' : Type) (_ : CommSemiring S) (_ : CommSemiring S') (φ : S →+* S') (P : Ideal S),
      IsKPrime P ∧ IsKContracted φ P ∧ ¬ Function.Surjective (specKMap φ) := by
  let φ : ℤ →+* Localization.Away (2 : ℤ) := algebraMap ℤ (Localization.Away (2 : ℤ))
  let P₃ : Ideal ℤ := Ideal.span ({(3 : ℤ)} : Set ℤ)
  let P₂ : Ideal ℤ := Ideal.span ({(2 : ℤ)} : Set ℤ)
  have hP3_prime : P₃.IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr (Int.prime_iff_natAbs_prime.mpr Nat.prime_three)
  have hP2_prime : P₂.IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)
  have hdisj : Disjoint (Submonoid.powers (2 : ℤ) : Set ℤ) (P₃ : Set ℤ) := by
    rw [Set.disjoint_left]
    rintro x ⟨n, rfl⟩ hx
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hx
    have hdvd : (3 : ℕ) ∣ 2 ^ n := by
      simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hx
    have h32 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
    omega
  refine ⟨ℤ, Localization.Away (2 : ℤ), inferInstance, inferInstance, φ, P₃,
    isKPrime_iff.mpr ⟨inferInstance, hP3_prime⟩,
    isKContracted_iff.mpr ⟨P₃.map φ, inferInstance, ?_⟩, fun hsurj ↦ ?_⟩
  · rw [kContract_def]
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (2 : ℤ))
      (Localization.Away (2 : ℤ)) hP3_prime hdisj
  · obtain ⟨Q, hQ⟩ := hsurj ⟨P₂, mem_specK_iff.mpr (isKPrime_iff.mpr ⟨inferInstance, hP2_prime⟩)⟩
    have h2_mem : (2 : ℤ) ∈ kContract φ Q.1 := by
      have := congrArg Subtype.val hQ
      change kContract φ Q.1 = P₂ at this
      rw [this]
      exact Ideal.subset_span rfl
    have hQ_top : Q.1 = ⊤ :=
      Ideal.eq_top_of_isUnit_mem Q.1 (mem_kContract_iff.mp h2_mem)
        (IsLocalization.Away.algebraMap_isUnit 2)
    exact (isKPrime_iff.mp (mem_specK_iff.mp Q.2)).2.ne_top hQ_top

/-- Repaired universalized Proposition 5.6(2) (`paper.tex:616, 627-628`): every `k`-prime ideal of
`S` is `k`-contracted along `φ` if and only if `specKMap φ` is surjective. -/
theorem forall_isKContracted_isKPrime_iff_surjective_specKMap {S' : Type*} [CommSemiring S']
    (φ : S →+* S') :
    (∀ P : Ideal S, IsKPrime P → IsKContracted φ P) ↔ Function.Surjective (specKMap φ) := by
  constructor
  · intro h ⟨P, hP⟩
    have hPk : IsKPrime P := mem_specK_iff.mp hP
    obtain ⟨J, hJsub, hJP⟩ := isKContracted_iff.mp (h P hPk)
    have : J.IsSubtractive := hJsub
    have hPec : kContract φ (kExtend φ P) = P := by
      rw [← hJP, kContract_kExtend_kContract]
    obtain ⟨Q, hQ⟩ := (isKPrime_mem_range_specKMap_iff φ hPk).mpr hPec
    exact ⟨Q, Subtype.ext hQ⟩
  · intro hsurj P hP
    obtain ⟨Q, hQ⟩ := hsurj ⟨P, mem_specK_iff.mpr hP⟩
    exact isKContracted_iff.mpr
      ⟨Q.1, (isKPrime_iff.mp (mem_specK_iff.mp Q.2)).1, congrArg Subtype.val hQ⟩

/-- Counterexample to the fixed-`Q` statement of Proposition 5.6(3) (`paper.tex:619`): along
`Polynomial.C : ℤ →+* Polynomial ℤ`, `Q = ⊥` is `k`-prime and `k`-extended from `⊥ : Ideal ℤ`, yet
`specKMap Polynomial.C` is not injective since `RingHom.ker (Polynomial.evalRingHom 0)` also
contracts to `⊥`. -/
theorem exists_isKExtended_isKPrime_not_injective_specKMap :
    ∃ (S S' : Type) (_ : CommSemiring S) (_ : CommSemiring S') (φ : S →+* S') (Q : Ideal S'),
      IsKPrime Q ∧ IsKExtended φ Q ∧ ¬ Function.Injective (specKMap φ) := by
  let φ : ℤ →+* Polynomial ℤ := Polynomial.C
  let Q₁ : Ideal (Polynomial ℤ) := ⊥
  let Q₂ : Ideal (Polynomial ℤ) := RingHom.ker (Polynomial.evalRingHom (0 : ℤ))
  have hQ₁ : IsKPrime Q₁ := isKPrime_iff.mpr ⟨inferInstance, Ideal.isPrime_bot⟩
  have hQ₂ : IsKPrime Q₂ :=
    isKPrime_iff.mpr ⟨inferInstance, RingHom.ker_isPrime (Polynomial.evalRingHom (0 : ℤ))⟩
  have hQ₁_ext : IsKExtended φ Q₁ := isKExtended_iff.mpr ⟨⊥, inferInstance, by
    rw [kExtend_def, Ideal.map_bot, Ideal.subtractiveClosure_eq_self]⟩
  refine ⟨ℤ, Polynomial ℤ, inferInstance, inferInstance, φ, Q₁, hQ₁, hQ₁_ext, fun hinj ↦ ?_⟩
  have hcon :
      specKMap φ ⟨Q₁, mem_specK_iff.mpr hQ₁⟩ = specKMap φ ⟨Q₂, mem_specK_iff.mpr hQ₂⟩ := by
    apply Subtype.ext
    ext n
    simp only [specKMap_coe, mem_kContract_iff, Q₁, Q₂, φ, Submodule.mem_bot,
      Polynomial.C_eq_zero, RingHom.mem_ker, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  have hne : (⟨Q₁, mem_specK_iff.mpr hQ₁⟩ : SpecK (Polynomial ℤ)) ≠
      ⟨Q₂, mem_specK_iff.mpr hQ₂⟩ := by
    intro hEq
    have hval : Q₁ = Q₂ := congrArg Subtype.val hEq
    have hX : (Polynomial.X : Polynomial ℤ) ∈ Q₂ := by
      change Polynomial.eval 0 (Polynomial.X : Polynomial ℤ) = 0
      exact Polynomial.eval_X
    rw [← hval] at hX
    exact Polynomial.X_ne_zero hX
  exact hne (hinj hcon)

/-- Repaired universalized Proposition 5.6(3) (`paper.tex:619, 630`): if every `k`-prime ideal of
`S'` is `k`-extended along `φ`, then `specKMap φ` is injective. -/
theorem injective_specKMap_of_forall_isKExtended {S' : Type*} [CommSemiring S'] (φ : S →+* S')
    (h : ∀ Q : Ideal S', IsKPrime Q → IsKExtended φ Q) :
    Function.Injective (specKMap φ) := by
  intro Q₁ Q₂ hEq
  obtain ⟨I₁, _, hI₁⟩ := isKExtended_iff.mp (h Q₁.1 (mem_specK_iff.mp Q₁.2))
  obtain ⟨I₂, _, hI₂⟩ := isKExtended_iff.mp (h Q₂.1 (mem_specK_iff.mp Q₂.2))
  have hc : kContract φ Q₁.1 = kContract φ Q₂.1 := congrArg Subtype.val hEq
  apply Subtype.ext
  calc Q₁.1 = kExtend φ I₁ := hI₁.symm
    _ = kExtend φ (kContract φ (kExtend φ I₁)) := (kExtend_kContract_kExtend φ I₁).symm
    _ = kExtend φ (kContract φ Q₁.1) := by rw [hI₁]
    _ = kExtend φ (kContract φ Q₂.1) := by rw [hc]
    _ = kExtend φ (kContract φ (kExtend φ I₂)) := by rw [hI₂]
    _ = kExtend φ I₂ := kExtend_kContract_kExtend φ I₂
    _ = Q₂.1 := hI₂

end ColonAndSpecKMap

section PrimaryAndLocalCriteria

variable {S : Type*} [CommSemiring S]

private theorem isKMaximal_isKPrime_local {M : Ideal S} (hM : IsKMaximal M) : IsKPrime M := by
  rw [isKMaximal_iff] at hM
  have : M.IsSubtractive := hM.1
  rw [isKPrime_iff]
  refine ⟨hM.1, hM.2.1, fun {a b} hab ↦ ?_⟩
  by_contra! hnot
  obtain ⟨ha, hb⟩ := hnot
  let J := (M ⊔ Ideal.span ({a} : Set S)).subtractiveClosure
  have hMJ : M ≤ J := le_sup_left.trans Ideal.le_subtractiveClosure
  have haJ : a ∈ J := Ideal.le_subtractiveClosure (le_sup_right (a := M) (Ideal.subset_span rfl))
  have hJne : J ≠ M := fun hEq ↦ ha (hEq ▸ haJ)
  have hJtop : J = ⊤ := (hM.2.2 inferInstance hMJ).resolve_left hJne
  have h1J : (1 : S) ∈ J := hJtop ▸ Submodule.mem_top
  obtain ⟨y, hy, hsum⟩ := Ideal.mem_subtractiveClosure_iff.mp h1J
  rw [Submodule.mem_sup] at hy hsum
  obtain ⟨m₁, hm₁, r₁, hr₁, rfl⟩ := hy
  obtain ⟨m₂, hm₂, r₂, hr₂, heq⟩ := hsum
  rw [Ideal.mem_span_singleton] at hr₁ hr₂
  obtain ⟨x₁, rfl⟩ := hr₁
  obtain ⟨x₂, rfl⟩ := hr₂
  have hmem_rhs : b + (b * m₁ + x₁ * (a * b)) ∈ M := by
    have hcalc : b + (b * m₁ + x₁ * (a * b)) = b * (1 + (m₁ + a * x₁)) := by ring
    rw [hcalc, ← heq]
    have hcalc2 : b * (m₂ + a * x₂) = b * m₂ + x₂ * (a * b) := by ring
    rw [hcalc2]
    exact M.add_mem (M.mul_mem_left b hm₂) (M.mul_mem_left x₂ hab)
  have hbM : b ∈ M :=
    Ideal.mem_of_add_mem_right hmem_rhs (M.add_mem (M.mul_mem_left b hm₁) (M.mul_mem_left x₁ hab))
  exact hb hbM

/-- For a subtractive ideal `I` of `S` and a submonoid `T`, `kRadical I` is disjoint from `T` if
and only if `I` is disjoint from `T`. -/
theorem disjoint_kRadical_iff_disjoint_of_isSubtractive {T : Submonoid S} {I : Ideal S}
    [I.IsSubtractive] :
    Disjoint (kRadical I : Set S) (T : Set S) ↔ Disjoint (I : Set S) (T : Set S) := by
  refine ⟨fun h ↦ h.mono_left (le_kRadical I), fun h ↦ ?_⟩
  rw [Set.disjoint_left]
  intro x hx hxT
  rw [SetLike.mem_coe, kRadical_eq_radical, Ideal.mem_radical_iff] at hx
  obtain ⟨n, hxn⟩ := hx
  exact Set.disjoint_left.mp h hxn (T.pow_mem hxT n)

/-- Counterexample to unrestricted Proposition 5.7(1) (`paper.tex:642`): in `ℕ`,
`I = Ideal.span {4}` is `k`-primary, yet for `T = Submonoid.powers 2`,
`I.map (algebraMap ℕ (Localization T)) = ⊤` is not `k`-primary. -/
theorem exists_isKPrimary_localization_not_isKPrimary :
    ∃ (S : Type) (_ : CommSemiring S) (T : Submonoid S) (I : Ideal S),
      IsKPrimary I ∧ ¬ IsKPrimary (I.map (algebraMap S (Localization T))) := by
  refine ⟨ℕ, inferInstance, Submonoid.powers 2, Ideal.span ({4} : Set ℕ),
    isKPrimary_and_not_isKPrime_span_four_nat.1, fun h ↦ ?_⟩
  have htop : (Ideal.span ({4} : Set ℕ)).map (algebraMap ℕ (Localization (Submonoid.powers 2))) =
      ⊤ := by
    refine IsLocalization.map_eq_top_of_not_subset (Submonoid.powers 2) _ fun hsub ↦ ?_
    have h4I : (4 : ℕ) ∈ Ideal.span ({4} : Set ℕ) := Ideal.subset_span rfl
    have h4T : (4 : ℕ) ∈ Submonoid.powers (2 : ℕ) := ⟨2, by norm_num⟩
    exact hsub h4I h4T
  exact (isKPrimary_iff.mp h).2.ne_top htop

/-- Repaired Proposition 5.7(1) (`paper.tex:642`): if `I` is `k`-primary and
`kRadical I` is disjoint from `T`, then `I.map (algebraMap S (Localization T))` is `k`-primary. -/
theorem isKPrimary_map_localization (T : Submonoid S) {I : Ideal S} (hI : IsKPrimary I)
    (hdisj : Disjoint (kRadical I : Set S) (T : Set S)) :
    IsKPrimary (I.map (algebraMap S (Localization T))) := by
  have hI' := isKPrimary_iff.mp hI
  have : I.IsSubtractive := hI'.1
  have hIT : Disjoint (I : Set S) (T : Set S) :=
    disjoint_kRadical_iff_disjoint_of_isSubtractive.mp hdisj
  rw [isKPrimary_iff]
  refine ⟨inferInstance, ?_⟩
  rw [Ideal.isPrimary_iff]
  refine ⟨(IsLocalization.map_algebraMap_ne_top_iff_disjoint T (Localization T) I).mpr hIT.symm,
    fun {x y} hxy ↦ ?_⟩
  obtain ⟨rx, sx, rfl⟩ := IsLocalization.exists_mk'_eq T x
  obtain ⟨ry, sy, rfl⟩ := IsLocalization.exists_mk'_eq T y
  rw [← IsLocalization.mk'_mul, IsLocalization.mk'_mem_map_algebraMap_iff] at hxy
  obtain ⟨s, hs, hsxy⟩ := hxy
  have hmul : (s * rx) * ry ∈ I := by rwa [mul_assoc]
  rcases (Ideal.isPrimary_iff.mp hI'.2).2 hmul with hsrx | hry
  · left
    exact (IsLocalization.mk'_mem_map_algebraMap_iff T (Localization T) I rx sx).mpr
      ⟨s, hs, hsrx⟩
  · right
    rw [Ideal.mem_radical_iff] at hry ⊢
    obtain ⟨n, hn⟩ := hry
    refine ⟨n, ?_⟩
    rw [← IsLocalization.mk'_pow, IsLocalization.mk'_mem_map_algebraMap_iff]
    exact ⟨1, T.one_mem, by simpa only [one_mul] using hn⟩

/-- Variant of repaired Proposition 5.7(1) stated with `Disjoint (I : Set S) (T : Set S)`. -/
theorem isKPrimary_map_localization_of_disjoint (T : Submonoid S) {I : Ideal S}
    (hI : IsKPrimary I) (hdisj : Disjoint (I : Set S) (T : Set S)) :
    IsKPrimary (I.map (algebraMap S (Localization T))) := by
  have : I.IsSubtractive := (isKPrimary_iff.mp hI).1
  exact isKPrimary_map_localization T hI
    (disjoint_kRadical_iff_disjoint_of_isSubtractive.mpr hdisj)

/-- Proposition 5.7(2) (`paper.tex:644`): if `I` is `k`-primary and `kRadical I`
is disjoint from `T`, then `kContract f (I.map f) = I`. -/
theorem kContract_map_eq_of_isKPrimary_disjoint (T : Submonoid S) {I : Ideal S}
    (hI : IsKPrimary I) (hdisj : Disjoint (kRadical I : Set S) (T : Set S)) :
    kContract (algebraMap S (Localization T)) (I.map (algebraMap S (Localization T))) = I := by
  have hI' := isKPrimary_iff.mp hI
  have : I.IsSubtractive := hI'.1
  have hIT : Disjoint (I : Set S) (T : Set S) :=
    disjoint_kRadical_iff_disjoint_of_isSubtractive.mp hdisj
  rw [kContract_def]
  exact IsLocalization.under_map_of_isPrimary_disjoint T (Localization T) hI'.2 hIT.symm

/-- Proposition 5.7(3) (`paper.tex:646`): if `I` is `k`-primary with
`P = kRadical I` disjoint from `T`, then `(I S_T : P S_T) = (I : P) S_T`. -/
theorem colon_map_localization_eq (T : Submonoid S) {I : Ideal S} (hI : IsKPrimary I)
    (hdisj : Disjoint (kRadical I : Set S) (T : Set S)) :
    (I.map (algebraMap S (Localization T))).colon
      ((kRadical I).map (algebraMap S (Localization T)) : Set (Localization T)) =
      (I.colon (kRadical I : Set S)).map (algebraMap S (Localization T)) := by
  let f := algebraMap S (Localization T)
  have hI' := isKPrimary_iff.mp hI
  have : I.IsSubtractive := hI'.1
  refine le_antisymm ?_ ?_
  · intro z hz
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq T z
    rw [IsLocalization.mk'_mem_map_algebraMap_iff]
    refine ⟨1, T.one_mem, ?_⟩
    rw [one_mul, Submodule.mem_colon]
    intro y hy
    have hzy : IsLocalization.mk' (Localization T) x s * f y ∈ I.map f :=
      Submodule.mem_colon.mp hz (f y) (Ideal.mem_map_of_mem f hy)
    rw [← IsLocalization.mk'_one (M := T) (Localization T) y, ← IsLocalization.mk'_mul, mul_one,
      IsLocalization.mk'_mem_map_algebraMap_iff T (Localization T)] at hzy
    obtain ⟨b, hbT, hbxy⟩ := hzy
    rw [smul_eq_mul]
    rcases (Ideal.isPrimary_iff.mp hI'.2).2 (mul_comm (b : S) (x * y) ▸ hbxy) with hxy | hb_rad
    · exact hxy
    · rw [← kRadical_eq_radical] at hb_rad
      exact False.elim (Set.disjoint_left.mp hdisj hb_rad hbT)
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Submodule.mem_colon]
    intro z hz
    rw [SetLike.mem_coe] at hz
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq T z
    rw [IsLocalization.mk'_mem_map_algebraMap_iff T (Localization T)] at hz
    obtain ⟨t, htT, htr⟩ := hz
    rw [smul_eq_mul, ← IsLocalization.mk'_one (M := T) (Localization T) x,
      ← IsLocalization.mk'_mul, one_mul,
      IsLocalization.mk'_mem_map_algebraMap_iff T (Localization T)]
    refine ⟨t, htT, ?_⟩
    have hmul : t * (x * r) = x * (t * r) := by ring
    rw [hmul]
    exact Submodule.mem_colon.mp hx (t * r) htr

/-- Proposition 5.7(4) (`paper.tex:648`): if `I` is `k`-primary with `kRadical I`
disjoint from `T`, then
`J.map (algebraMap S (Localization T)) ≤ I.map (algebraMap S (Localization T))` implies
`J ≤ I`. -/
theorem le_of_map_localization_le_of_isKPrimary (T : Submonoid S) {I J : Ideal S}
    (hI : IsKPrimary I) (hdisj : Disjoint (kRadical I : Set S) (T : Set S))
    (hle : J.map (algebraMap S (Localization T)) ≤ I.map (algebraMap S (Localization T))) :
    J ≤ I := by
  have hcon := kContract_mono (φ := algebraMap S (Localization T)) hle
  rw [kContract_map_eq_of_isKPrimary_disjoint T hI hdisj, kContract_def] at hcon
  exact Ideal.le_comap_map.trans hcon

/-- Theorem 5.9 (`paper.tex:672-676`): if `I` is `k`-strongly irreducible and `k`-primary with
`kRadical I` disjoint from `T`, then `I.map (algebraMap S (Localization T))` is `k`-strongly
irreducible. -/
theorem isKStronglyIrreducible_map_localization_of_isKPrimary (T : Submonoid S) {I : Ideal S}
    (hsi : IsKStronglyIrreducible I) (hp : IsKPrimary I)
    (hdisj : Disjoint (kRadical I : Set S) (T : Set S)) :
    IsKStronglyIrreducible (I.map (algebraMap S (Localization T))) := by
  have : I.IsSubtractive := (isKStronglyIrreducible_iff.mp hsi).1
  have hC : I ∈ locContractedSet S T :=
    ⟨I.map (algebraMap S (Localization T)), inferInstance,
      kContract_map_eq_of_isKPrimary_disjoint T hp hdisj⟩
  have hIT : Disjoint (I : Set S) (T : Set S) :=
    disjoint_kRadical_iff_disjoint_of_isSubtractive.mp hdisj
  exact isKStronglyIrreducible_map_localization_of_mem_locContractedSet T hsi hC hIT

/-- Theorem 5.10 (`paper.tex:682-686`): if `I` is `k`-primary with `kRadical I` disjoint from `T`
and `I.map (algebraMap S (Localization T))` is `k`-strongly irreducible, then `I` is `k`-strongly
irreducible. -/
theorem isKStronglyIrreducible_of_map_localization_of_isKPrimary (T : Submonoid S) {I : Ideal S}
    (hp : IsKPrimary I) (hdisj : Disjoint (kRadical I : Set S) (T : Set S))
    (hsi : IsKStronglyIrreducible (I.map (algebraMap S (Localization T)))) :
    IsKStronglyIrreducible I := by
  have h1 := isKStronglyIrreducible_kContract_map_localization T I hsi
  rwa [kContract_map_eq_of_isKPrimary_disjoint T hp hdisj] at h1

variable (S) in
/-- Proposition 5.4 (`paper.tex:573-585`): equivalence between every `k`-primary ideal of `S`
being `k`-strongly irreducible, the same property in every localization `Localization.AtPrime P`
at a `k`-prime ideal `P ∈ SpecK S`, and the same property in every localization
`Localization.AtPrime M` at a `k`-maximal ideal `M`. -/
theorem isKPrimary_imp_isKStronglyIrreducible_tfae :
    List.TFAE
      [∀ I : Ideal S, IsKPrimary I → IsKStronglyIrreducible I,
       ∀ (P : Ideal S) [P.IsPrime], P ∈ SpecK S →
         ∀ J : Ideal (Localization.AtPrime P), IsKPrimary J → IsKStronglyIrreducible J,
       ∀ (M : Ideal S) [M.IsPrime], IsKMaximal M →
         ∀ J : Ideal (Localization.AtPrime M), IsKPrimary J → IsKStronglyIrreducible J] := by
  apply List.tfae_of_cycle
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_⟩
    · intro h1 P _ _ J hJ
      have hJ' := isKPrimary_iff.mp hJ
      have : J.IsSubtractive := hJ'.1
      have hI_prim : IsKPrimary (kContract (algebraMap S (Localization.AtPrime P)) J) := by
        rw [isKPrimary_iff, kContract_def]
        exact ⟨inferInstance, hJ'.2.comap _⟩
      have hI_si : IsKStronglyIrreducible (kContract (algebraMap S (Localization.AtPrime P)) J) :=
        h1 _ hI_prim
      have hdisj : Disjoint (kContract (algebraMap S (Localization.AtPrime P)) J : Set S)
          (P.primeCompl : Set S) := by
        rw [kContract_def]
        exact ((IsLocalization.disjoint_under_iff P.primeCompl
          (Localization.AtPrime P) J).mpr hJ'.2.ne_top).symm
      have hJ_si := isKStronglyIrreducible_map_localization_of_mem_locContractedSet P.primeCompl
        hI_si ⟨J, hJ'.1, rfl⟩ hdisj
      rwa [kContract_def,
        IsLocalization.map_under P.primeCompl (Localization.AtPrime P) J] at hJ_si
    · intro h2 M _ hM J hJ
      exact h2 M (mem_specK_iff.mpr (isKMaximal_isKPrime_local hM)) J hJ
  · intro h3 I hI
    have hI' := isKPrimary_iff.mp hI
    have : I.IsSubtractive := hI'.1
    obtain ⟨M, hIM, hM⟩ := exists_le_isKMaximal hI'.2.ne_top
    have hMp : IsKPrime M := isKMaximal_isKPrime_local hM
    have : M.IsPrime := (isKPrime_iff.mp hMp).2
    have hdisj : Disjoint (I : Set S) (M.primeCompl : Set S) := by
      rw [Set.disjoint_left]
      intro x hxI hxM
      exact hxM (hIM hxI)
    have hrad : Disjoint (kRadical I : Set S) (M.primeCompl : Set S) :=
      disjoint_kRadical_iff_disjoint_of_isSubtractive.mpr hdisj
    have hmap_prim : IsKPrimary (I.map (algebraMap S (Localization.AtPrime M))) :=
      isKPrimary_map_localization M.primeCompl hI hrad
    have hmap_si : IsKStronglyIrreducible (I.map (algebraMap S (Localization.AtPrime M))) :=
      h3 M hM (I.map (algebraMap S (Localization.AtPrime M))) hmap_prim
    exact isKStronglyIrreducible_of_map_localization_of_isKPrimary M.primeCompl hI hrad hmap_si

/-- Corollary 6.7(1) (`paper.tex:854-868`): if `I` is both `k`-strongly
irreducible and `k`-primary in `S` and disjoint from `T`, then
`I.map (algebraMap S (Localization T))` is both `k`-strongly irreducible and `k`-primary in
`Localization T`. -/
theorem isKStronglyIrreducible_and_isKPrimary_map_localization (T : Submonoid S) {I : Ideal S}
    (hsi : IsKStronglyIrreducible I) (hp : IsKPrimary I)
    (hdisj : Disjoint (I : Set S) (T : Set S)) :
    IsKStronglyIrreducible (I.map (algebraMap S (Localization T))) ∧
      IsKPrimary (I.map (algebraMap S (Localization T))) := by
  have : I.IsSubtractive := (isKStronglyIrreducible_iff.mp hsi).1
  have hrad : Disjoint (kRadical I : Set S) (T : Set S) :=
    disjoint_kRadical_iff_disjoint_of_isSubtractive.mpr hdisj
  exact ⟨isKStronglyIrreducible_map_localization_of_isKPrimary T hsi hp hrad,
    isKPrimary_map_localization T hp hrad⟩

end PrimaryAndLocalCriteria

end Papers.arxiv_2601_02120
