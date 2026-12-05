module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Mafi, Rando Rasul Qadir, "On the
   Regularity of Dominant and Almost Complete Intersection Monomial Ideals", arXiv:2606.08009,
   https://arxiv.org/abs/2606.08009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08009.Defs

import PaperLib.RingTheory.GradedResolution.RegularSequencePowers

/-!
# Complete and Almost Complete Intersection Monomial Ideals and Dichotomy

Over `MvPolynomial V k`, this module defines complete intersection and almost complete intersection
(ACI) monomial ideals, establishes the minimal-LCM-divisible normal form and the exclusive
dominant-versus-semidominant dichotomy for ACI monomial ideals, and verifies concrete benchmark
ideals in three and four variables.

## Main declarations

- `Papers.arxiv_2606_08009.IsCompleteIntersectionMonomialIdeal`,
  `Papers.arxiv_2606_08009.IsACIGeneratorTuple`,
  `Papers.arxiv_2606_08009.IsAlmostCompleteIntersectionMonomialIdeal`,
  `Papers.arxiv_2606_08009.IsMinimalLcmDivisibleACITuple`,
  `Papers.arxiv_2606_08009.aci_dichotomy`,
  `Papers.arxiv_2606_08009.aci_dominant_or_semidominant`: complete intersection and almost
  complete intersection monomial ideals, minimal LCM-divisible normal form, and dichotomy.
- `Papers.arxiv_2606_08009.line117IdealI`, `Papers.arxiv_2606_08009.line117IdealJ`,
  `Papers.arxiv_2606_08009.line117IdealL`: benchmark monomial ideals in `Fin 4` and `Fin 3`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2606.08009`, Section 1,
lines 107–163):
- Line 107: `IsCompleteIntersectionMonomialIdeal`, `IsACIGeneratorTuple`,
  `IsAlmostCompleteIntersectionMonomialIdeal`.
- Line 117 examples: `line117IdealI`, `line117IdealJ`, `line117IdealL`,
  `isDominantMonomialIdeal_line117IdealI`, `not_isSemidominantMonomialIdeal_line117IdealI`,
  `isSemidominantMonomialIdeal_line117IdealJ`, `not_isDominantMonomialIdeal_line117IdealJ`,
  `not_isDominantMonomialIdeal_and_not_isSemidominantMonomialIdeal_line117IdealL`.
- Remark 1.4 (`\label{remark1.4}`, lines 153–162): `IsMinimalLcmDivisibleACITuple`,
  `IsACIGeneratorTuple.lt_iff_not_disjoint_support`,
  `IsACIGeneratorTuple.support_last_subset_iUnion`,
  `IsACIGeneratorTuple.one_le_and_last_le_castSucc_of_mem_support`, `aci_dichotomy`,
  `IsAlmostCompleteIntersectionMonomialIdeal.dominant_or_semidominant`,
  `aci_dominant_or_semidominant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08009

/-! ### 1. Complete Intersection and Almost Complete Intersection Monomial Ideals -/

section CompleteAndAlmostCompleteIntersection

private lemma finset_sup_apply_finsupp {ι V : Type*} (s : Finset ι) (f : ι → V →₀ ℕ) (v : V) :
    (s.sup f) v = s.sup fun i ↦ f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih => simp only [Finset.sup_insert, Finsupp.sup_apply, ih]

private lemma nontrivial_of_isRegular {V k : Type*} [CommRing k] {rs : List (MvPolynomial V k)}
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial V k) rs) : Nontrivial k := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  exact hreg.top_ne_smul (Subsingleton.elim _ _)

/-- Extends `π : Equiv.Perm (Fin q)` to `Equiv.Perm (Fin (q + 1))` fixing `Fin.last q`. -/
def permCastSucc {q : ℕ} (π : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (q + 1)) :=
  Equiv.permCongr finSuccEquivLast.symm (Equiv.optionCongr π)
lemma permCastSucc_def {q : ℕ} (π : Equiv.Perm (Fin q)) :
    permCastSucc π = Equiv.permCongr finSuccEquivLast.symm (Equiv.optionCongr π) := by
  unfold permCastSucc; rfl
@[simp, grind =] lemma permCastSucc_castSucc {q : ℕ} (π : Equiv.Perm (Fin q)) (i : Fin q) :
    permCastSucc π i.castSucc = (π i).castSucc := by simp [permCastSucc]
@[simp, grind =] lemma permCastSucc_last {q : ℕ} (π : Equiv.Perm (Fin q)) :
    permCastSucc π (Fin.last q) = Fin.last q := by simp [permCastSucc]

/-- An ACI tuple `u : Fin (q + 1) → V →₀ ℕ` is in minimal-LCM-divisible form of length `s` if
`2 ≤ s ≤ q`, `u (Fin.last q)` divides `monomialLcm` of `{u 0, …, u (s - 1)}`, and `u (Fin.last q)`
does not divide `monomialLcm σ` for any proper subset `σ`. -/
def IsMinimalLcmDivisibleACITuple {V : Type*} {q : ℕ} (u : Fin (q + 1) → V →₀ ℕ) (s : ℕ) : Prop :=
  let _ : DecidableEq (V →₀ ℕ) := Classical.decEq (V →₀ ℕ)
  2 ≤ s ∧ s ≤ q ∧
    u (Fin.last q) ≤
      monomialLcm ((Finset.univ.filter fun i : Fin q ↦ i.1 < s).image (u ∘ Fin.castSucc)) ∧
    ∀ σ ⊂ (Finset.univ.filter fun i : Fin q ↦ i.1 < s).image (u ∘ Fin.castSucc),
      ¬ (u (Fin.last q) ≤ monomialLcm σ)
lemma isMinimalLcmDivisibleACITuple_def {V : Type*} {q : ℕ} (u : Fin (q + 1) → V →₀ ℕ) (s : ℕ) :
    IsMinimalLcmDivisibleACITuple u s =
      (let _ : DecidableEq (V →₀ ℕ) := Classical.decEq (V →₀ ℕ)
       2 ≤ s ∧ s ≤ q ∧
         u (Fin.last q) ≤
           monomialLcm ((Finset.univ.filter fun i : Fin q ↦ i.1 < s).image (u ∘ Fin.castSucc)) ∧
         ∀ σ ⊂ (Finset.univ.filter fun i : Fin q ↦ i.1 < s).image (u ∘ Fin.castSucc),
           ¬ (u (Fin.last q) ≤ monomialLcm σ)) := by
  unfold IsMinimalLcmDivisibleACITuple; rfl

private lemma finset_image_congr_decEq {α β : Type*} (inst1 inst2 : DecidableEq β)
    (f : α → β) (s : Finset α) : @Finset.image α β inst1 f s = @Finset.image α β inst2 f s := by
  ext x; simp only [Finset.mem_image]

@[simp, grind =] lemma isMinimalLcmDivisibleACITuple_iff {V : Type*} [DecidableEq V] {q : ℕ}
    {u : Fin (q + 1) → V →₀ ℕ} {s : ℕ} :
    IsMinimalLcmDivisibleACITuple u s ↔
      2 ≤ s ∧ s ≤ q ∧
        u (Fin.last q) ≤
          monomialLcm ((Finset.univ.filter fun i : Fin q ↦ i.1 < s).image (u ∘ Fin.castSucc)) ∧
        ∀ σ ⊂ (Finset.univ.filter fun i : Fin q ↦ i.1 < s).image (u ∘ Fin.castSucc),
          ¬ (u (Fin.last q) ≤ monomialLcm σ) := by
  let F : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ i.1 < s
  have heq : @Finset.image (Fin q) (V →₀ ℕ) (Classical.decEq (V →₀ ℕ)) (u ∘ Fin.castSucc) F =
      F.image (u ∘ Fin.castSucc) := finset_image_congr_decEq _ _ _ _
  dsimp only [IsMinimalLcmDivisibleACITuple]; exact by rw [heq]

/-- Index-subset `Finset.sup` characterization of `IsMinimalLcmDivisibleACITuple` for injective `u`.
-/
theorem isMinimalLcmDivisibleACITuple_iff_sup {V : Type*} {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ}
    (hinj : Function.Injective u) {s : ℕ} :
    IsMinimalLcmDivisibleACITuple u s ↔
      2 ≤ s ∧ s ≤ q ∧
        u (Fin.last q) ≤ (Finset.univ.filter fun i : Fin q ↦ i.1 < s).sup (u ∘ Fin.castSucc) ∧
        ∀ T ⊂ (Finset.univ.filter fun i : Fin q ↦ i.1 < s),
          ¬ (u (Fin.last q) ≤ T.sup (u ∘ Fin.castSucc)) := by
  classical
  let F : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ i.1 < s
  have hf_inj : Function.Injective (u ∘ Fin.castSucc) := hinj.comp (Fin.castSucc_injective q)
  rw [isMinimalLcmDivisibleACITuple_iff, monomialLcm_image]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hmin T hTF hle; obtain ⟨j, hjF, hjT⟩ := Finset.exists_of_ssubset hTF
    have himg : T.image (u ∘ Fin.castSucc) ⊂ F.image (u ∘ Fin.castSucc) :=
      Finset.ssubset_iff_of_subset (Finset.image_subset_image hTF.subset) |>.mpr
        ⟨(u ∘ Fin.castSucc) j, Finset.mem_image_of_mem _ hjF, fun hmem ↦ by
          obtain ⟨i, hiT, hij⟩ := Finset.mem_image.mp hmem; exact hjT (hf_inj hij ▸ hiT)⟩
    exact hmin (T.image (u ∘ Fin.castSucc)) himg (by rwa [monomialLcm_image])
  · intro hmin σ hσ hle
    let T : Finset (Fin q) := F.filter fun i ↦ (u ∘ Fin.castSucc) i ∈ σ
    have hT_img : T.image (u ∘ Fin.castSucc) = σ := by
      ext α; simp only [Finset.mem_image, Finset.mem_filter, T]
      refine ⟨fun ⟨i, ⟨_, hiσ⟩, hiα⟩ ↦ hiα ▸ hiσ, fun hασ ↦ ?_⟩
      obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.mp (hσ.subset hασ); exact ⟨i, ⟨hiF, hασ⟩, rfl⟩
    have hTF : T ⊂ F := by
      obtain ⟨α, hαF, hασ⟩ := Finset.exists_of_ssubset hσ
      obtain ⟨j, hjF, rfl⟩ := Finset.mem_image.mp hαF
      exact Finset.ssubset_iff_of_subset (Finset.filter_subset _ F) |>.mpr
        ⟨j, hjF, fun hmem ↦ hασ (Finset.mem_filter.mp hmem).2⟩
    rw [← hT_img, monomialLcm_image] at hle; exact hmin T hTF hle

section OverCommRing
variable (k : Type*) [CommRing k] {V : Type*}

/-- Complete intersection monomial ideal: `I` is a monomial ideal whose minimal monomial generators
form a regular sequence. -/
@[expose] def IsCompleteIntersectionMonomialIdeal (I : Ideal (MvPolynomial V k)) : Prop :=
  MvPolynomial.IsMonomialIdeal I ∧
    ∃ (m : ℕ) (u : Fin m → V →₀ ℕ), Function.Injective u ∧
      Set.range u = MvPolynomial.minimalMonomialExponents I ∧
      RingTheory.Sequence.IsRegular (MvPolynomial V k)
        (List.ofFn fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k))
lemma isCompleteIntersectionMonomialIdeal_def (I : Ideal (MvPolynomial V k)) :
    IsCompleteIntersectionMonomialIdeal k I = (MvPolynomial.IsMonomialIdeal I ∧
      ∃ (m : ℕ) (u : Fin m → V →₀ ℕ), Function.Injective u ∧
        Set.range u = MvPolynomial.minimalMonomialExponents I ∧
        RingTheory.Sequence.IsRegular (MvPolynomial V k)
          (List.ofFn fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k))) := rfl

/-- Almost complete intersection (ACI) generator tuple: `I` is a proper monomial ideal with minimal
monomial exponent set `Set.range u` whose first `q` monic monomials form a regular sequence. -/
@[expose] def IsACIGeneratorTuple (I : Ideal (MvPolynomial V k)) {q : ℕ}
    (u : Fin (q + 1) → V →₀ ℕ) : Prop :=
  MvPolynomial.IsMonomialIdeal I ∧ I ≠ ⊤ ∧ Function.Injective u ∧
    Set.range u = MvPolynomial.minimalMonomialExponents I ∧
    RingTheory.Sequence.IsRegular (MvPolynomial V k)
      (List.ofFn fun i : Fin q ↦ MvPolynomial.monomial (u i.castSucc) (1 : k))
lemma isACIGeneratorTuple_def (I : Ideal (MvPolynomial V k)) {q : ℕ} (u : Fin (q + 1) → V →₀ ℕ) :
    IsACIGeneratorTuple k I u = (MvPolynomial.IsMonomialIdeal I ∧ I ≠ ⊤ ∧ Function.Injective u ∧
      Set.range u = MvPolynomial.minimalMonomialExponents I ∧
      RingTheory.Sequence.IsRegular (MvPolynomial V k)
        (List.ofFn fun i : Fin q ↦ MvPolynomial.monomial (u i.castSucc) (1 : k))) := rfl

/-- Almost complete intersection monomial ideal: `I` admits an `IsACIGeneratorTuple`. -/
@[expose] def IsAlmostCompleteIntersectionMonomialIdeal (I : Ideal (MvPolynomial V k)) : Prop :=
  ∃ (q : ℕ) (u : Fin (q + 1) → V →₀ ℕ), IsACIGeneratorTuple k I u
lemma isAlmostCompleteIntersectionMonomialIdeal_def (I : Ideal (MvPolynomial V k)) :
    IsAlmostCompleteIntersectionMonomialIdeal k I =
      (∃ (q : ℕ) (u : Fin (q + 1) → V →₀ ℕ), IsACIGeneratorTuple k I u) := rfl

variable {k} {I : Ideal (MvPolynomial V k)}

@[simp, grind =] lemma isCompleteIntersectionMonomialIdeal_iff :
    IsCompleteIntersectionMonomialIdeal k I ↔ MvPolynomial.IsMonomialIdeal I ∧
      ∃ (m : ℕ) (u : Fin m → V →₀ ℕ), Function.Injective u ∧
        Set.range u = MvPolynomial.minimalMonomialExponents I ∧
        RingTheory.Sequence.IsRegular (MvPolynomial V k)
          (List.ofFn fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k)) := Iff.rfl
/-- Every complete intersection monomial ideal is a dominant monomial ideal. -/
theorem IsCompleteIntersectionMonomialIdeal.isDominantMonomialIdeal
    (h : IsCompleteIntersectionMonomialIdeal k I) : IsDominantMonomialIdeal I := by
  obtain ⟨hI, m, u, _, hrange, hreg⟩ := h
  have : Nontrivial k := nontrivial_of_isRegular hreg
  obtain ⟨hu0, hdisj⟩ := isRegular_monomial_ofFn_iff.mp hreg
  refine ⟨hI, ?_⟩; rw [← hrange]; rintro _ ⟨i, rfl⟩
  obtain ⟨v, hvi⟩ := Finsupp.support_nonempty_iff.mpr (hu0 i)
  refine ⟨v, hvi, fun _ ⟨j, hj⟩ hne ↦ ?_⟩; subst hj
  rw [Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp
    (hdisj fun heq ↦ hne (congrArg u heq.symm)) hvi)]
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvi)
/-- Every complete intersection monomial ideal is proper (`I ≠ ⊤`). -/
theorem IsCompleteIntersectionMonomialIdeal.ne_top
    (h : IsCompleteIntersectionMonomialIdeal k I) : I ≠ ⊤ := h.isDominantMonomialIdeal.ne_top
/-- The ideal spanned by any monic monomial regular sequence is a complete intersection monomial
ideal. -/
theorem isCompleteIntersectionMonomialIdeal_span_of_isRegular {m : ℕ} {u : Fin m → V →₀ ℕ}
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial V k)
      (List.ofFn fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k))) :
    IsCompleteIntersectionMonomialIdeal k
      (Ideal.span (Set.range fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k))) := by
  have hrange : (Set.range fun i : Fin m ↦ MvPolynomial.monomial (u i) (1 : k)) =
      (fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) '' Set.range u := by ext p; simp
  exact ⟨hrange ▸ MvPolynomial.isMonomialIdeal_span_monomial_image (Set.range u),
    m, u, injective_of_isRegular_monomial_ofFn hreg,
    (minimalMonomialExponents_span_of_isRegular_monomial_ofFn hreg).symm, hreg⟩

section ACITupleProps
variable {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ}

@[simp, grind =] lemma isACIGeneratorTuple_iff :
    IsACIGeneratorTuple k I u ↔ MvPolynomial.IsMonomialIdeal I ∧ I ≠ ⊤ ∧ Function.Injective u ∧
      Set.range u = MvPolynomial.minimalMonomialExponents I ∧
      RingTheory.Sequence.IsRegular (MvPolynomial V k)
        (List.ofFn fun i : Fin q ↦ MvPolynomial.monomial (u i.castSucc) (1 : k)) := Iff.rfl
/-- When `1 ≤ q`, properness `I ≠ ⊤` in `IsACIGeneratorTuple` follows automatically. -/
theorem IsACIGeneratorTuple.of_pos (hq : 1 ≤ q) (hI : MvPolynomial.IsMonomialIdeal I)
    (hinj : Function.Injective u) (hrange : Set.range u = MvPolynomial.minimalMonomialExponents I)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial V k)
      (List.ofFn fun i : Fin q ↦ MvPolynomial.monomial (u i.castSucc) (1 : k))) :
    IsACIGeneratorTuple k I u := by
  refine ⟨hI, ?_, hinj, hrange, hreg⟩; rintro rfl
  have hmin_zero : ∀ α ∈ MvPolynomial.minimalMonomialExponents (⊤ : Ideal (MvPolynomial V k)),
      α = 0 := fun α hα ↦
    le_antisymm (hα.2 (MvPolynomial.mem_monomialUpperSet_iff.mpr Submodule.mem_top) zero_le) zero_le
  have hu0 : u 0 = 0 := hmin_zero (u 0) (hrange ▸ Set.mem_range_self 0)
  have hulast : u (Fin.last q) = 0 :=
    hmin_zero (u (Fin.last q)) (hrange ▸ Set.mem_range_self (Fin.last q))
  have h0_val : (0 : ℕ) = q := congrArg Fin.val (hinj (hu0.trans hulast.symm)); omega
lemma IsACIGeneratorTuple.isMonomialIdeal (h : IsACIGeneratorTuple k I u) :
    MvPolynomial.IsMonomialIdeal I := h.1
lemma IsACIGeneratorTuple.ne_top (h : IsACIGeneratorTuple k I u) : I ≠ ⊤ := h.2.1
lemma IsACIGeneratorTuple.injective (h : IsACIGeneratorTuple k I u) : Function.Injective u :=
  h.2.2.1
lemma IsACIGeneratorTuple.range_eq (h : IsACIGeneratorTuple k I u) :
    Set.range u = MvPolynomial.minimalMonomialExponents I := h.2.2.2.1
lemma IsACIGeneratorTuple.isRegular (h : IsACIGeneratorTuple k I u) :
    RingTheory.Sequence.IsRegular (MvPolynomial V k)
      (List.ofFn fun i : Fin q ↦ MvPolynomial.monomial (u i.castSucc) (1 : k)) := h.2.2.2.2
/-- Every entry `u i` of an ACI generator tuple is nonzero. -/
theorem IsACIGeneratorTuple.entry_ne_zero (h : IsACIGeneratorTuple k I u) (i : Fin (q + 1)) :
    u i ≠ 0 := fun hi0 ↦ h.ne_top <| Ideal.eq_top_iff_one _ |>.mpr <| by
  have hm := MvPolynomial.mem_monomialUpperSet_iff.mp (h.range_eq ▸ Set.mem_range_self i).prop
  rwa [hi0, MvPolynomial.monomial_zero'] at hm
/-- Every ideal admitting an ACI generator tuple is nonzero (`I ≠ ⊥`). -/
theorem IsACIGeneratorTuple.ne_bot (h : IsACIGeneratorTuple k I u) : I ≠ ⊥ := by
  have : Nontrivial k := nontrivial_of_isRegular h.isRegular
  rintro rfl
  have hm : u 0 ∈ MvPolynomial.monomialUpperSet (⊥ : Ideal (MvPolynomial V k)) :=
    (h.range_eq ▸ Set.mem_range_self 0).prop
  rw [MvPolynomial.monomialUpperSet_bot] at hm; exact UpperSet.notMem_top hm
/-- `I` equals the ideal spanned by `{monomial (u i) 1 | i : Fin (q + 1)}`. -/
theorem IsACIGeneratorTuple.span_eq (h : IsACIGeneratorTuple k I u) :
    I = Ideal.span (Set.range fun i : Fin (q + 1) ↦ MvPolynomial.monomial (u i) (1 : k)) := by
  conv_lhs => rw [h.isMonomialIdeal.eq_span_minimalMonomialExponents, ← h.range_eq]
  congr 1; ext p; simp
/-- Supports of the first `q` generators `u i.castSucc` in an ACI tuple are pairwise disjoint. -/
theorem IsACIGeneratorTuple.pairwise_disjoint_support (h : IsACIGeneratorTuple k I u) :
    Pairwise fun i j : Fin q ↦ Disjoint (u i.castSucc).support (u j.castSucc).support := by
  have : Nontrivial k := nontrivial_of_isRegular h.isRegular
  exact (isRegular_monomial_ofFn_iff.mp h.isRegular).2
/-- `Set.range u` is a coordinatewise antichain for every ACI generator tuple `u`. -/
theorem IsACIGeneratorTuple.isAntichain_range (h : IsACIGeneratorTuple k I u) :
    IsAntichain (· ≤ ·) (Set.range u) :=
  h.range_eq.symm ▸ MvPolynomial.isAntichain_minimalMonomialExponents I
/-- Every regular-sequence entry `u i.castSucc` (`i : Fin q`) is dominant in `Set.range u`. -/
theorem IsACIGeneratorTuple.isDominantIn_castSucc (h : IsACIGeneratorTuple k I u) (i : Fin q) :
    IsDominantIn (Set.range u) (u i.castSucc) := by
  have hnot_le := h.isAntichain_range (Set.mem_range_self _) (Set.mem_range_self _)
    (fun heq ↦ Fin.castSucc_ne_last i (h.injective heq))
  have hex : ∃ v : V, u (Fin.last q) v < u i.castSucc v := by by_contra! hall; exact hnot_le hall
  obtain ⟨v, hvlt⟩ := hex; have hvpos : 0 < u i.castSucc v := Nat.zero_lt_of_lt hvlt
  refine ⟨v, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hvpos), fun _ ⟨m, hm⟩ hne ↦ ?_⟩; subst hm
  rcases Fin.eq_castSucc_or_eq_last m with ⟨j, rfl⟩ | rfl
  · rw [Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp
      (h.pairwise_disjoint_support fun heq ↦ hne (congrArg (u ∘ Fin.castSucc) heq.symm))
      (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hvpos)))]; exact hvpos
  · exact hvlt
/-- `IsACIGeneratorTuple` is invariant under permuting the first `q` indices by `π`. -/
theorem IsACIGeneratorTuple.comp_permCastSucc (h : IsACIGeneratorTuple k I u)
    (π : Equiv.Perm (Fin q)) : IsACIGeneratorTuple k I (u ∘ permCastSucc π) := by
  refine ⟨h.isMonomialIdeal, h.ne_top, h.injective.comp (permCastSucc π).injective, ?_, ?_⟩
  · rw [Set.range_comp, (permCastSucc π).surjective.range_eq, Set.image_univ, h.range_eq]
  · have hd_pos : ∀ i : Fin q, 1 ≤ (u i.castSucc).degree := fun i ↦ Nat.one_le_iff_ne_zero.mpr
      ((Finsupp.degree_eq_zero_iff _).not.mpr (h.entry_ne_zero i.castSucc))
    have hgrade : ∀ i : Fin q,
        MvPolynomial.monomial (u i.castSucc) (1 : k) ∈
          TauCeti.mvPolynomialGrade V k ((u i.castSucc).degree : ℤ) :=
      fun i ↦ TauCeti.monomial_mem_mvPolynomialGrade V k (u i.castSucc) 1
    convert TauCeti.isRegular_ofFn_comp_perm hd_pos hgrade h.isRegular π using 2
    ext i; simp [Function.comp_apply]

/-- Support of `u (Fin.last q)` lies in `⋃ (i : Fin q) (_ : i.1 < s), (u i.castSucc).support`
under `IsMinimalLcmDivisibleACITuple u s`. -/
theorem IsACIGeneratorTuple.support_last_subset_iUnion {s : ℕ} (h : IsACIGeneratorTuple k I u)
    (hm : IsMinimalLcmDivisibleACITuple u s) :
    ((u (Fin.last q)).support : Set V) ⊆
      ⋃ (i : Fin q) (_ : i.1 < s), ((u i.castSucc).support : Set V) := by
  obtain ⟨_, _, hle, _⟩ := (isMinimalLcmDivisibleACITuple_iff_sup h.injective).mp hm
  intro x hx; rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx
  have hle_x := hle x; rw [finset_sup_apply_finsupp] at hle_x
  obtain ⟨i, hi, hix⟩ := Finset.lt_sup_iff.mp (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hx) hle_x)
  exact Set.mem_iUnion₂.mpr
    ⟨i, (Finset.mem_filter.mp hi).2, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hix)⟩
/-- On any shared support variable `x`, `1 ≤ u (Fin.last q) x ≤ u i.castSucc x`. -/
theorem IsACIGeneratorTuple.one_le_and_last_le_castSucc_of_mem_support {s : ℕ}
    (h : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s) {i : Fin q} {x : V}
    (hxi : x ∈ (u i.castSucc).support) (hxlast : x ∈ (u (Fin.last q)).support) :
    1 ≤ u (Fin.last q) x ∧ u (Fin.last q) x ≤ u i.castSucc x := by
  obtain ⟨_, _, hle, _⟩ := (isMinimalLcmDivisibleACITuple_iff_sup h.injective).mp hm
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hxlast), ?_⟩
  have hle_x := hle x; rw [finset_sup_apply_finsupp] at hle_x
  refine hle_x.trans (Finset.sup_le fun j _ ↦ ?_); dsimp only [Function.comp_apply]
  by_cases hji : j = i
  · subst hji; exact le_rfl
  · rw [Finsupp.notMem_support_iff.mp
      (Finset.disjoint_left.mp (h.pairwise_disjoint_support (Ne.symm hji)) hxi)]
    exact Nat.zero_le _
/-- Over `[DecidableEq V]`, `x ∈ (u i.castSucc).support ∩ (u (Fin.last q)).support` implies
`1 ≤ u (Fin.last q) x ∧ u (Fin.last q) x ≤ u i.castSucc x`. -/
theorem IsACIGeneratorTuple.one_le_and_last_le_castSucc_of_mem_inter [DecidableEq V] {s : ℕ}
    (h : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s) {i : Fin q} {x : V}
    (hx : x ∈ (u i.castSucc).support ∩ (u (Fin.last q)).support) :
    1 ≤ u (Fin.last q) x ∧ u (Fin.last q) x ≤ u i.castSucc x :=
  h.one_le_and_last_le_castSucc_of_mem_support hm
    (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
/-- Under `IsMinimalLcmDivisibleACITuple u s`, `i.1 < s` iff `(u i.castSucc).support` meets
`(u (Fin.last q)).support`. -/
theorem IsACIGeneratorTuple.lt_iff_not_disjoint_support {s : ℕ} (h : IsACIGeneratorTuple k I u)
    (hm : IsMinimalLcmDivisibleACITuple u s) (i : Fin q) :
    i.1 < s ↔ ¬ Disjoint (u i.castSucc).support (u (Fin.last q)).support := by
  obtain ⟨_, _, hle, hmin⟩ := (isMinimalLcmDivisibleACITuple_iff_sup h.injective).mp hm
  let F : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦ j.1 < s
  refine ⟨fun hi hdisj ↦ ?_, fun hnot_disj ↦ ?_⟩
  · have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    refine hmin (F.erase i) (Finset.erase_ssubset hiF) fun x ↦ ?_; rw [finset_sup_apply_finsupp]
    by_cases hx : x ∈ (u (Fin.last q)).support
    · have hxi0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hx)
      have hle_x : u (Fin.last q) x ≤ (F.sup (u ∘ Fin.castSucc)) x := hle x
      rw [finset_sup_apply_finsupp, ← Finset.insert_erase hiF, Finset.sup_insert] at hle_x
      dsimp only [Function.comp_apply] at hle_x ⊢; rwa [hxi0, Nat.zero_max] at hle_x
    · rw [Finsupp.notMem_support_iff.mp hx]; exact Nat.zero_le _
  · obtain ⟨x, hxi, hxlast⟩ := Finset.not_disjoint_iff.mp hnot_disj
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (h.support_last_subset_iUnion hm hxlast)
    exact (by_contra fun hne ↦ Finset.disjoint_left.mp (h.pairwise_disjoint_support hne) hxi hxj :
      i = j) ▸ hj
/-- Under `IsMinimalLcmDivisibleACITuple u s`, `u (Fin.last q)` is not dominant in `Set.range u`. -/
theorem IsACIGeneratorTuple.not_isDominantIn_last_of_minimalLcm {s : ℕ}
    (h : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s) :
    ¬ IsDominantIn (Set.range u) (u (Fin.last q)) := by
  rintro ⟨x, hxlast, hall⟩
  obtain ⟨i, _, hxi⟩ := Set.mem_iUnion₂.mp (h.support_last_subset_iUnion hm hxlast)
  have hle := (h.one_le_and_last_le_castSucc_of_mem_support hm hxi hxlast).2
  exact Nat.not_le_of_gt (hall _ (Set.mem_range_self _)
    fun heq ↦ Fin.castSucc_ne_last i (h.injective heq)) hle
/-- Every ACI monomial ideal admitting a tuple in `IsMinimalLcmDivisibleACITuple` form is
semidominant. -/
theorem IsACIGeneratorTuple.isSemidominantMonomialIdeal_of_minimalLcm {s : ℕ}
    (h : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s) :
    IsSemidominantMonomialIdeal I := by
  refine ⟨h.isMonomialIdeal, ?_⟩; rw [← h.range_eq]
  refine ⟨u (Fin.last q), Set.mem_range_self _, h.entry_ne_zero (Fin.last q),
    h.not_isDominantIn_last_of_minimalLcm hm, fun _ ⟨m, hm'⟩ hne ↦ ?_⟩; subst hm'
  rcases Fin.eq_castSucc_or_eq_last m with ⟨i, rfl⟩ | rfl
  · exact h.isDominantIn_castSucc i
  · exact False.elim (hne rfl)
/-- If `u (Fin.last q)` does not divide `Finset.univ.sup (u ∘ Fin.castSucc)`, then `I` is dominant.
-/
theorem IsACIGeneratorTuple.isDominantMonomialIdeal_of_not_le_sup (h : IsACIGeneratorTuple k I u)
    (hnot : ¬ (u (Fin.last q) ≤ Finset.univ.sup (u ∘ Fin.castSucc))) :
    IsDominantMonomialIdeal I := by
  refine ⟨h.isMonomialIdeal, ?_⟩; rw [← h.range_eq]; rintro _ ⟨m, rfl⟩
  rcases Fin.eq_castSucc_or_eq_last m with ⟨i, rfl⟩ | rfl
  · exact h.isDominantIn_castSucc i
  · have hex : ∃ x : V, (Finset.univ.sup (u ∘ Fin.castSucc)) x < u (Fin.last q) x := by
      by_contra! hall; exact hnot hall
    obtain ⟨x, hxlt⟩ := hex; rw [finset_sup_apply_finsupp] at hxlt
    dsimp only [Function.comp_apply] at hxlt
    refine ⟨x, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hxlt)), ?_⟩
    rintro _ ⟨r, rfl⟩ hne; rcases Fin.eq_castSucc_or_eq_last r with ⟨i, rfl⟩ | rfl
    · have hle_i := Finset.le_sup (f := fun j : Fin q ↦ u j.castSucc x) (Finset.mem_univ i); omega
    · exact False.elim (hne rfl)
/-- Over `[DecidableEq V]`, if `u (Fin.last q)` does not divide
`monomialLcm (Finset.univ.image (u ∘ Fin.castSucc))`, then `I` is dominant. -/
theorem IsACIGeneratorTuple.isDominantMonomialIdeal_of_not_le_monomialLcm [DecidableEq V]
    (h : IsACIGeneratorTuple k I u)
    (hnot : ¬ (u (Fin.last q) ≤ monomialLcm (Finset.univ.image (u ∘ Fin.castSucc)))) :
    IsDominantMonomialIdeal I := by
  rw [monomialLcm_image] at hnot; exact h.isDominantMonomialIdeal_of_not_le_sup hnot

private lemma exists_perm_map_filter_lt_eq (F : Finset (Fin q)) :
    ∃ π : Equiv.Perm (Fin q),
      (Finset.univ.filter fun i : Fin q ↦ i.1 < F.card).map π.toEmbedding = F := by
  let s := F.card; have hs : s ≤ q := by simpa [s] using Finset.card_le_univ F
  let A : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ i.1 < s
  have hA_card : A.card = s := by
    simpa using Finset.card_bij (s := A) (t := Finset.range s) (fun i _ ↦ i.1)
      (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, Nat.lt_of_lt_of_le (Finset.mem_range.mp hm) hs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  have hcard_eq : Fintype.card A = Fintype.card F := by
    rw [Fintype.card_coe, Fintype.card_coe, hA_card]
  have hcompl_eq : Fintype.card {x : Fin q // x ∉ A} = Fintype.card {x : Fin q // x ∉ F} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
      hA_card]
  let e₁ : A ≃ F := Fintype.equivOfCardEq hcard_eq
  let eA : (A ⊕ {x : Fin q // x ∉ A}) ≃ Fin q := Equiv.sumCompl (· ∈ A)
  let eF : (F ⊕ {x : Fin q // x ∉ F}) ≃ Fin q := Equiv.sumCompl (· ∈ F)
  let π : Equiv.Perm (Fin q) :=
    eA.symm.trans ((e₁.sumCongr (Fintype.equivOfCardEq hcompl_eq)).trans eF)
  refine ⟨π, Finset.ext fun y ↦ ?_⟩; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun ⟨i, hiA, hiy⟩ ↦ ?_, fun hyF ↦ ?_⟩
  · subst hiy; have hsum : eA.symm i = Sum.inl ⟨i, hiA⟩ := eA.symm_apply_eq.mpr rfl
    simp [π, hsum, eF]
  · let iSub : A := e₁.symm ⟨y, hyF⟩
    have hsum : eA.symm iSub.1 = Sum.inl iSub := eA.symm_apply_eq.mpr rfl
    exact ⟨iSub.1, iSub.2, by simp [π, hsum, iSub, eF]⟩

/-- If `u (Fin.last q) ≤ Finset.univ.sup (u ∘ Fin.castSucc)` in an ACI generator tuple `u`, there
exist `s : ℕ` and `π : Equiv.Perm (Fin q)` placing `u ∘ permCastSucc π` in
`IsMinimalLcmDivisibleACITuple` form, and `I` is semidominant. -/
theorem IsACIGeneratorTuple.exists_perm_isMinimalLcmDivisibleACITuple_of_le_sup
    (h : IsACIGeneratorTuple k I u)
    (hle : u (Fin.last q) ≤ Finset.univ.sup (u ∘ Fin.castSucc)) :
    ∃ (s : ℕ) (π : Equiv.Perm (Fin q)),
      IsACIGeneratorTuple k I (u ∘ permCastSucc π) ∧
        IsMinimalLcmDivisibleACITuple (u ∘ permCastSucc π) s ∧ IsSemidominantMonomialIdeal I := by
  obtain ⟨F, _, hF_min⟩ := exists_minimal_le_of_wellFoundedLT
    (fun S : Finset (Fin q) ↦ u (Fin.last q) ≤ S.sup (u ∘ Fin.castSucc)) Finset.univ hle
  have hF_le : u (Fin.last q) ≤ F.sup (u ∘ Fin.castSucc) := hF_min.prop
  have hs_le : F.card ≤ q := (Finset.card_le_univ F).trans_eq (Fintype.card_fin q)
  have hs_ge2 : 2 ≤ F.card := by
    by_contra hlt2; rcases (by omega : F.card = 0 ∨ F.card = 1) with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, Finset.sup_empty, le_bot_iff] at hF_le
      exact h.entry_ne_zero (Fin.last q) hF_le
    · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hc1; rw [Finset.sup_singleton] at hF_le
      exact h.isAntichain_range (Set.mem_range_self _) (Set.mem_range_self _)
        (fun heq ↦ (Fin.castSucc_ne_last i₀).symm (h.injective heq)) hF_le
  obtain ⟨π, hπ_map⟩ := exists_perm_map_filter_lt_eq F
  have hu' : IsACIGeneratorTuple k I (u ∘ permCastSucc π) := h.comp_permCastSucc π
  have hsup_eq (T : Finset (Fin q)) :
      T.sup ((u ∘ permCastSucc π) ∘ Fin.castSucc) = (T.map π.toEmbedding).sup (u ∘ Fin.castSucc) :=
    by rw [Finset.sup_map]; exact Finset.sup_congr rfl fun i _ ↦ by simp [Function.comp_apply]
  have hm' : IsMinimalLcmDivisibleACITuple (u ∘ permCastSucc π) F.card := by
    rw [isMinimalLcmDivisibleACITuple_iff_sup hu'.injective]; refine ⟨hs_ge2, hs_le, ?_, ?_⟩
    · simp only [Function.comp_apply, permCastSucc_last]; rw [hsup_eq, hπ_map]; exact hF_le
    · intro T hTF' hT_le; simp only [Function.comp_apply, permCastSucc_last] at hT_le
      rw [hsup_eq] at hT_le
      have hT_ssub : T.map π.toEmbedding ⊂ F := hπ_map ▸ Finset.map_ssubset_map.mpr hTF'
      exact hT_ssub.ne (hF_min.eq_of_le hT_le hT_ssub.subset)
  exact ⟨F.card, π, hu', hm', hu'.isSemidominantMonomialIdeal_of_minimalLcm hm'⟩
/-- Over `[DecidableEq V]`, if
`u (Fin.last q) ≤ monomialLcm (Finset.univ.image (u ∘ Fin.castSucc))`, some `π : Equiv.Perm (Fin q)`
places `u ∘ permCastSucc π` in `IsMinimalLcmDivisibleACITuple` form. -/
theorem IsACIGeneratorTuple.exists_perm_isMinimalLcmDivisibleACITuple_of_le_monomialLcm
    [DecidableEq V] (h : IsACIGeneratorTuple k I u)
    (hle : u (Fin.last q) ≤ monomialLcm (Finset.univ.image (u ∘ Fin.castSucc))) :
    ∃ (s : ℕ) (π : Equiv.Perm (Fin q)),
      IsACIGeneratorTuple k I (u ∘ permCastSucc π) ∧
        IsMinimalLcmDivisibleACITuple (u ∘ permCastSucc π) s ∧ IsSemidominantMonomialIdeal I := by
  rw [monomialLcm_image] at hle; exact h.exists_perm_isMinimalLcmDivisibleACITuple_of_le_sup hle

/-- **Almost Complete Intersection Dichotomy.** Given any ACI generator tuple `u` for `I`, either
`u (Fin.last q)` does not divide the least common multiple of the first `q` generators and `I` is
dominant, or it divides their least common multiple and a permutation places `u ∘ permCastSucc π`
into `IsMinimalLcmDivisibleACITuple` form so that `I` is semidominant. -/
theorem aci_dichotomy (h : IsACIGeneratorTuple k I u) :
    (¬ (u (Fin.last q) ≤ Finset.univ.sup (u ∘ Fin.castSucc)) ∧ IsDominantMonomialIdeal I) ∨
      (u (Fin.last q) ≤ Finset.univ.sup (u ∘ Fin.castSucc) ∧ IsSemidominantMonomialIdeal I ∧
        ∃ (s : ℕ) (π : Equiv.Perm (Fin q)),
          IsACIGeneratorTuple k I (u ∘ permCastSucc π) ∧
            IsMinimalLcmDivisibleACITuple (u ∘ permCastSucc π) s) := by
  by_cases hle : u (Fin.last q) ≤ Finset.univ.sup (u ∘ Fin.castSucc)
  · obtain ⟨s, π, hu', hm', hsemi⟩ := h.exists_perm_isMinimalLcmDivisibleACITuple_of_le_sup hle
    exact Or.inr ⟨hle, hsemi, s, π, hu', hm'⟩
  · exact Or.inl ⟨hle, h.isDominantMonomialIdeal_of_not_le_sup hle⟩
end ACITupleProps

@[simp, grind =] lemma isAlmostCompleteIntersectionMonomialIdeal_iff :
    IsAlmostCompleteIntersectionMonomialIdeal k I ↔
      ∃ (q : ℕ) (u : Fin (q + 1) → V →₀ ℕ), IsACIGeneratorTuple k I u := Iff.rfl
lemma IsAlmostCompleteIntersectionMonomialIdeal.isMonomialIdeal
    (h : IsAlmostCompleteIntersectionMonomialIdeal k I) : MvPolynomial.IsMonomialIdeal I :=
  let ⟨_, _, hu⟩ := h; hu.isMonomialIdeal
/-- Every almost complete intersection monomial ideal is proper (`I ≠ ⊤`). -/
theorem IsAlmostCompleteIntersectionMonomialIdeal.ne_top
    (h : IsAlmostCompleteIntersectionMonomialIdeal k I) : I ≠ ⊤ :=
  let ⟨_, _, hu⟩ := h; hu.ne_top
/-- Every almost complete intersection monomial ideal is nonzero (`I ≠ ⊥`). -/
theorem IsAlmostCompleteIntersectionMonomialIdeal.ne_bot
    (h : IsAlmostCompleteIntersectionMonomialIdeal k I) : I ≠ ⊥ :=
  let ⟨_, _, hu⟩ := h; hu.ne_bot
/-- Every almost complete intersection monomial ideal is exclusively dominant or semidominant. -/
theorem IsAlmostCompleteIntersectionMonomialIdeal.dominant_or_semidominant
    (h : IsAlmostCompleteIntersectionMonomialIdeal k I) :
    (IsDominantMonomialIdeal I ∧ ¬ IsSemidominantMonomialIdeal I) ∨
      (IsSemidominantMonomialIdeal I ∧ ¬ IsDominantMonomialIdeal I) := by
  obtain ⟨q, u, hu⟩ := h; rcases aci_dichotomy hu with ⟨_, hdom⟩ | ⟨_, hsemi, _⟩
  · exact Or.inl ⟨hdom, fun hsemi ↦
      not_isDominantMonomialIdeal_and_isSemidominantMonomialIdeal I ⟨hdom, hsemi⟩⟩
  · exact Or.inr ⟨hsemi, fun hdom ↦
      not_isDominantMonomialIdeal_and_isSemidominantMonomialIdeal I ⟨hdom, hsemi⟩⟩
/-- Every almost complete intersection monomial ideal is dominant or semidominant. -/
theorem aci_dominant_or_semidominant (h : IsAlmostCompleteIntersectionMonomialIdeal k I) :
    IsDominantMonomialIdeal I ∨ IsSemidominantMonomialIdeal I :=
  h.dominant_or_semidominant.imp And.left And.left
end OverCommRing
end CompleteAndAlmostCompleteIntersection

/-! ### 2. Benchmark Monomial Ideals in Three and Four Variables -/

section BenchmarkIdeals

/-- Benchmark monomial ideal `(X 0 ^ 3 * X 1, X 1 ^ 2 * X 2, X 2 * X 3)` in
`MvPolynomial (Fin 4) k`. -/
noncomputable def line117IdealI (k : Type*) [CommSemiring k] : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span {MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2,
    MvPolynomial.X 2 * MvPolynomial.X 3}
lemma line117IdealI_def (k : Type*) [CommSemiring k] :
    line117IdealI k = Ideal.span {MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1,
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2, MvPolynomial.X 2 * MvPolynomial.X 3} := by
  unfold line117IdealI; rfl

/-- Benchmark monomial ideal `(X 0 ^ 2 * X 1 ^ 2, X 1 ^ 2 * X 2 ^ 2, X 0 * X 2)` in
`MvPolynomial (Fin 3) k`. -/
noncomputable def line117IdealJ (k : Type*) [CommSemiring k] : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span {MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2,
    MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 2}
lemma line117IdealJ_def (k : Type*) [CommSemiring k] :
    line117IdealJ k = Ideal.span {MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2,
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 2} := by
  unfold line117IdealJ; rfl

/-- Benchmark monomial ideal `(X 0 ^ 2 * X 1 ^ 2, X 0 ^ 2 * X 2 ^ 2, X 1 ^ 2 * X 2 ^ 2)` in
`MvPolynomial (Fin 3) k`. -/
noncomputable def line117IdealL (k : Type*) [CommSemiring k] : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span {MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2,
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2, MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2}
lemma line117IdealL_def (k : Type*) [CommSemiring k] :
    line117IdealL k = Ideal.span {MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2,
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2,
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2} := by
  unfold line117IdealL; rfl

private lemma vec_ne {n : ℕ} {a b : Fin n →₀ ℕ} (i : Fin n) (h : a i ≠ b i) : a ≠ b :=
  fun heq ↦ h (congrArg (fun f : Fin n →₀ ℕ ↦ f i) heq)

private lemma X_pow_mul_X_pow_eq_monomial {n : ℕ} {k : Type*} [CommSemiring k] (i j : Fin n)
    (a b : ℕ) (v : Fin n → ℕ)
    (hv : ∀ x : Fin n, v x = (Finsupp.single i a + Finsupp.single j b) x :=
      by intro x; fin_cases x <;> simp) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ a * MvPolynomial.X j ^ b =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm v) (1 : k) := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]
  exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k)) (Finsupp.ext fun x ↦ (hv x).symm)

private lemma X_pow_mul_X_eq_monomial {n : ℕ} {k : Type*} [CommSemiring k] (i j : Fin n) (a : ℕ)
    (v : Fin n → ℕ)
    (hv : ∀ x : Fin n, v x = (Finsupp.single i a + Finsupp.single j (1 : ℕ)) x :=
      by intro x; fin_cases x <;> simp) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ a * MvPolynomial.X j =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm v) (1 : k) := by
  rw [← pow_one (MvPolynomial.X j : MvPolynomial (Fin n) k)]
  exact X_pow_mul_X_pow_eq_monomial i j a 1 v hv

private lemma X_mul_X_eq_monomial {n : ℕ} {k : Type*} [CommSemiring k] (i j : Fin n)
    (v : Fin n → ℕ)
    (hv : ∀ x : Fin n, v x = (Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) x :=
      by intro x; fin_cases x <;> simp) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) * MvPolynomial.X j =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm v) (1 : k) := by
  rw [← pow_one (MvPolynomial.X i : MvPolynomial (Fin n) k)]
  exact X_pow_mul_X_eq_monomial i j 1 v hv

private lemma minimalMonomialExponents_span_three {V k : Type*} [CommSemiring k] [Nontrivial k]
    {α₀ α₁ α₂ : V →₀ ℕ} (hanti : IsAntichain (· ≤ ·) ({α₀, α₁, α₂} : Set (V →₀ ℕ))) :
    MvPolynomial.IsMonomialIdeal
        (Ideal.span {MvPolynomial.monomial α₀ (1 : k), MvPolynomial.monomial α₁ (1 : k),
          MvPolynomial.monomial α₂ (1 : k)}) ∧
      MvPolynomial.minimalMonomialExponents
          (Ideal.span {MvPolynomial.monomial α₀ (1 : k), MvPolynomial.monomial α₁ (1 : k),
            MvPolynomial.monomial α₂ (1 : k)}) = {α₀, α₁, α₂} := by
  have himg : ({MvPolynomial.monomial α₀ (1 : k), MvPolynomial.monomial α₁ (1 : k),
      MvPolynomial.monomial α₂ (1 : k)} : Set (MvPolynomial V k)) =
      (fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) '' {α₀, α₁, α₂} := by ext p; simp
  have hmon := himg ▸ MvPolynomial.isMonomialIdeal_span_monomial_image (R := k) {α₀, α₁, α₂}
  exact ⟨hmon, ((MvPolynomial.IsMonomialIdeal.eq_minimalMonomialExponents_iff hmon).mpr
    ⟨hanti, congrArg Ideal.span himg⟩).symm⟩

private lemma isAntichain_triple {V : Type*} {α₀ α₁ α₂ : V →₀ ℕ}
    (h01 : ∃ x, α₁ x < α₀ x) (h10 : ∃ x, α₀ x < α₁ x)
    (h02 : ∃ x, α₂ x < α₀ x) (h20 : ∃ x, α₀ x < α₂ x)
    (h12 : ∃ x, α₂ x < α₁ x) (h21 : ∃ x, α₁ x < α₂ x) :
    IsAntichain (· ≤ ·) ({α₀, α₁, α₂} : Set (V →₀ ℕ)) := by
  have nle {a b : V →₀ ℕ} (h : ∃ x, b x < a x) : ¬ (a ≤ b) :=
    fun hab ↦ let ⟨x, hx⟩ := h; Nat.not_le_of_gt hx (hab x)
  rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hne hle <;>
    [exact hne rfl; exact nle h01 hle; exact nle h02 hle;
     exact nle h10 hle; exact hne rfl; exact nle h12 hle;
     exact nle h20 hle; exact nle h21 hle; exact hne rfl]

private lemma isDominantIn_triple {V : Type*} {S : Set (V →₀ ℕ)} (a b c : V →₀ ℕ)
    (hmem : ∀ w ∈ S, w = a ∨ w = b ∨ w = c) (v : V) (hvb : b v < a v) (hvc : c v < a v) :
    IsDominantIn S a :=
  ⟨v, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hvb)), fun w hw hne ↦ by
    rcases hmem w hw with rfl | rfl | rfl <;> [exact False.elim (hne rfl); exact hvb; exact hvc]⟩

private lemma not_isDominantIn_triple_fin3 {S : Set (Fin 3 →₀ ℕ)} {u b c : Fin 3 →₀ ℕ}
    (hb : b ∈ S) (hc : c ∈ S) (hub : u ≠ b) (huc : u ≠ c)
    (h0 : u 0 ≤ max (b 0) (c 0)) (h1 : u 1 ≤ max (b 1) (c 1)) (h2 : u 2 ≤ max (b 2) (c 2)) :
    ¬ IsDominantIn S u := by
  rintro ⟨x, _, hall⟩
  have hltb := hall b hb hub.symm; have hltc := hall c hc huc.symm
  fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hltb hltc <;> omega

private lemma line117IdealI_eq_span {k : Type*} [CommSemiring k] :
    line117IdealI k = Ideal.span
      {MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![3, 1, 0, 0]) (1 : k),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 2, 1, 0]) (1 : k),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 0, 1, 1]) (1 : k)} := by
  rw [line117IdealI_def, X_pow_mul_X_eq_monomial 0 1 3 ![3, 1, 0, 0],
    X_pow_mul_X_eq_monomial 1 2 2 ![0, 2, 1, 0], X_mul_X_eq_monomial 2 3 ![0, 0, 1, 1]]

/-- Over any nontrivial commutative semiring `k`, `line117IdealI k` is a dominant monomial ideal. -/
theorem isDominantMonomialIdeal_line117IdealI (k : Type*) [CommSemiring k] [Nontrivial k] :
    IsDominantMonomialIdeal (line117IdealI k) := by
  let α₀ : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![3, 1, 0, 0]
  let α₁ : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 2, 1, 0]
  let α₂ : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 0, 1, 1]
  have hdom : IsDominantExponentSet ({α₀, α₁, α₂} : Set (Fin 4 →₀ ℕ)) := by
    rintro u (rfl | rfl | rfl)
    · exact isDominantIn_triple α₀ α₁ α₂ (by intro w hw; simpa using hw) 0 (by decide) (by decide)
    · exact isDominantIn_triple α₁ α₀ α₂
        (by rintro w (rfl | rfl | rfl) <;> simp) 1 (by decide) (by decide)
    · exact isDominantIn_triple α₂ α₀ α₁
        (by rintro w (rfl | rfl | rfl) <;> simp) 3 (by decide) (by decide)
  obtain ⟨hmon, hmin⟩ := minimalMonomialExponents_span_three (k := k) hdom.isAntichain
  rw [line117IdealI_eq_span]; exact ⟨hmon, hmin ▸ hdom⟩

/-- Over any nontrivial commutative semiring `k`, `line117IdealI k` is not semidominant. -/
theorem not_isSemidominantMonomialIdeal_line117IdealI (k : Type*) [CommSemiring k] [Nontrivial k] :
    ¬ IsSemidominantMonomialIdeal (line117IdealI k) :=
  fun hsemi ↦ not_isDominantMonomialIdeal_and_isSemidominantMonomialIdeal (line117IdealI k)
    ⟨isDominantMonomialIdeal_line117IdealI k, hsemi⟩

/-- Over any nontrivial commutative ring `k`, `line117IdealI k` is an almost complete intersection
monomial ideal. -/
theorem isAlmostCompleteIntersectionMonomialIdeal_line117IdealI (k : Type*) [CommRing k]
    [Nontrivial k] : IsAlmostCompleteIntersectionMonomialIdeal k (line117IdealI k) := by
  let α₀ : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![3, 1, 0, 0]
  let α₁ : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 2, 1, 0]
  let α₂ : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 0, 1, 1]
  let u : Fin 3 → Fin 4 →₀ ℕ := ![α₀, α₂, α₁]
  have hdomI := isDominantMonomialIdeal_line117IdealI k
  have hanti : IsAntichain (· ≤ ·) ({α₀, α₁, α₂} : Set (Fin 4 →₀ ℕ)) :=
    isAntichain_triple ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
      ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
  obtain ⟨_, hmin⟩ := minimalMonomialExponents_span_three (k := k) hanti
  refine ⟨2, u, hdomI.isMonomialIdeal, hdomI.ne_top, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;>
      first | rfl | exact False.elim (vec_ne 0 (by decide) hij)
            | exact False.elim (vec_ne 3 (by decide) hij)
  · rw [line117IdealI_eq_span, hmin]; ext β
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [u] at hi <;> simp [hi], ?_⟩
    rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨1, rfl⟩]
  · rw [isRegular_monomial_ofFn_iff]
    refine ⟨fun i ↦ by fin_cases i <;> [exact vec_ne 0 (by decide); exact vec_ne 2 (by decide)],
      fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · rw [Finset.disjoint_left]; intro x hx0 hx2; fin_cases x <;> simp [u, α₀, α₂] at hx0 hx2
    · rw [Finset.disjoint_left]; intro x hx2 hx0; fin_cases x <;> simp [u, α₀, α₂] at hx2 hx0
    · exact False.elim (hij rfl)

/-- Over any nontrivial commutative semiring `k`, `line117IdealJ k` is a semidominant monomial
ideal. -/
theorem isSemidominantMonomialIdeal_line117IdealJ (k : Type*) [CommSemiring k] [Nontrivial k] :
    IsSemidominantMonomialIdeal (line117IdealJ k) := by
  let β₀ : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 2, 0]
  let β₁ : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 2, 2]
  let β₂ : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 0, 1]
  have hanti : IsAntichain (· ≤ ·) ({β₀, β₁, β₂} : Set (Fin 3 →₀ ℕ)) :=
    isAntichain_triple ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
      ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
  have hspan : line117IdealJ k = Ideal.span {MvPolynomial.monomial β₀ (1 : k),
      MvPolynomial.monomial β₁ (1 : k), MvPolynomial.monomial β₂ (1 : k)} := by
    rw [line117IdealJ_def, X_pow_mul_X_pow_eq_monomial 0 1 2 2 ![2, 2, 0],
      X_pow_mul_X_pow_eq_monomial 1 2 2 2 ![0, 2, 2], X_mul_X_eq_monomial 0 2 ![1, 0, 1]]
  obtain ⟨hmon, hmin⟩ := minimalMonomialExponents_span_three (k := k) hanti
  rw [hspan]; refine ⟨hmon, ?_⟩; rw [hmin]
  refine ⟨β₂, by simp, vec_ne 0 (by decide),
    not_isDominantIn_triple_fin3 (b := β₀) (c := β₁) (by simp) (by simp)
      (vec_ne 0 (by decide)) (vec_ne 2 (by decide)) (by decide) (by decide) (by decide), ?_⟩
  rintro u (rfl | rfl | rfl) hne
  · exact isDominantIn_triple β₀ β₁ β₂ (by intro w hw; simpa using hw) 0 (by decide) (by decide)
  · exact isDominantIn_triple β₁ β₀ β₂
      (by rintro w (rfl | rfl | rfl) <;> simp) 2 (by decide) (by decide)
  · exact False.elim (hne rfl)

/-- Over any nontrivial commutative semiring `k`, `line117IdealJ k` is not dominant. -/
theorem not_isDominantMonomialIdeal_line117IdealJ (k : Type*) [CommSemiring k] [Nontrivial k] :
    ¬ IsDominantMonomialIdeal (line117IdealJ k) :=
  fun hdom ↦ not_isDominantMonomialIdeal_and_isSemidominantMonomialIdeal (line117IdealJ k)
    ⟨hdom, isSemidominantMonomialIdeal_line117IdealJ k⟩

/-- Over any nontrivial commutative semiring `k`, `line117IdealL k` is neither dominant nor
semidominant. -/
theorem not_isDominantMonomialIdeal_and_not_isSemidominantMonomialIdeal_line117IdealL (k : Type*)
    [CommSemiring k] [Nontrivial k] :
    ¬ IsDominantMonomialIdeal (line117IdealL k) ∧
      ¬ IsSemidominantMonomialIdeal (line117IdealL k) := by
  let γ₀ : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 2, 0]
  let γ₁ : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 0, 2]
  let γ₂ : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 2, 2]
  have hanti : IsAntichain (· ≤ ·) ({γ₀, γ₁, γ₂} : Set (Fin 3 →₀ ℕ)) :=
    isAntichain_triple ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
      ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
  have hspan : line117IdealL k = Ideal.span {MvPolynomial.monomial γ₀ (1 : k),
      MvPolynomial.monomial γ₁ (1 : k), MvPolynomial.monomial γ₂ (1 : k)} := by
    rw [line117IdealL_def, X_pow_mul_X_pow_eq_monomial 0 1 2 2 ![2, 2, 0],
      X_pow_mul_X_pow_eq_monomial 0 2 2 2 ![2, 0, 2],
      X_pow_mul_X_pow_eq_monomial 1 2 2 2 ![0, 2, 2]]
  obtain ⟨_, hmin⟩ := minimalMonomialExponents_span_three (k := k) hanti
  have hnone : ∀ u ∈ ({γ₀, γ₁, γ₂} : Set (Fin 3 →₀ ℕ)),
      ¬ IsDominantIn ({γ₀, γ₁, γ₂} : Set (Fin 3 →₀ ℕ)) u := by
    rintro u (rfl | rfl | rfl)
    · exact not_isDominantIn_triple_fin3 (b := γ₁) (c := γ₂) (by simp) (by simp)
        (vec_ne 1 (by decide)) (vec_ne 0 (by decide)) (by decide) (by decide) (by decide)
    · exact not_isDominantIn_triple_fin3 (b := γ₀) (c := γ₂) (by simp) (by simp)
        (vec_ne 2 (by decide)) (vec_ne 0 (by decide)) (by decide) (by decide) (by decide)
    · exact not_isDominantIn_triple_fin3 (b := γ₀) (c := γ₁) (by simp) (by simp)
        (vec_ne 2 (by decide)) (vec_ne 1 (by decide)) (by decide) (by decide) (by decide)
  refine ⟨fun hdom ↦ ?_, fun hsemi ↦ ?_⟩
  · have hdomS : IsDominantExponentSet ({γ₀, γ₁, γ₂} : Set (Fin 3 →₀ ℕ)) := by
      have hd := hdom.2; rwa [hspan, hmin] at hd
    exact hnone γ₀ (by simp) (hdomS γ₀ (by simp))
  · have hsemiS : IsSemidominantExponentSet ({γ₀, γ₁, γ₂} : Set (Fin 3 →₀ ℕ)) := by
      have hs := hsemi.2; rwa [hspan, hmin] at hs
    obtain ⟨v, rfl | rfl | rfl, _, _, hall⟩ := hsemiS
    · exact hnone γ₁ (by simp) (hall γ₁ (by simp) (vec_ne 2 (by decide)))
    · exact hnone γ₀ (by simp) (hall γ₀ (by simp) (vec_ne 1 (by decide)))
    · exact hnone γ₀ (by simp) (hall γ₀ (by simp) (vec_ne 0 (by decide)))
end BenchmarkIdeals

end Papers.arxiv_2606_08009
