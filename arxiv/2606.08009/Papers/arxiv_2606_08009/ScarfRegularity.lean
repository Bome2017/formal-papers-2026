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

public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import Papers.arxiv_2606_08009.ScarfResolutions

/-!
# Castelnuovo–Mumford Regularity of Dominant and Semidominant Monomial Ideals

Over a field `k` and a finite variable index type `V`, this module establishes the Scarf regularity
formulas for dominant and semidominant monomial ideals (`\label{regularity dominant}` and
`\label{eq3}`).

## Main declarations

- `Papers.arxiv_2606_08009.degree_monomialLcm_eq_sum_sup`,
  `Papers.arxiv_2606_08009.polyReg_quotient_of_isDominantMonomialIdeal`,
  `Papers.arxiv_2606_08009.polyReg_ofIdeal_of_isDominantMonomialIdeal`,
  `Papers.arxiv_2606_08009.polyReg_ofIdeal_of_isDominantMonomialIdeal_sum`:
  Castelnuovo–Mumford regularity of dominant monomial ideals.
- `Papers.arxiv_2606_08009.semidominantDominantSubsets`,
  `Papers.arxiv_2606_08009.semidominantDominantSubsets_nonempty`,
  `Papers.arxiv_2606_08009.polyReg_quotient_of_isSemidominantMonomialIdeal`,
  `Papers.arxiv_2606_08009.polyReg_ofIdeal_of_isSemidominantMonomialIdeal`:
  Castelnuovo–Mumford regularity of semidominant monomial ideals.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2606.08009`, Section 1,
lines 137–151):
- Lines 137–146:
  `polyReg_quotient_of_isDominantMonomialIdeal`, `degree_monomialLcm_eq_sum_sup`,
  `polyReg_ofIdeal_of_isDominantMonomialIdeal`, `polyReg_ofIdeal_of_isDominantMonomialIdeal_sum`.
- Lines 147–151:
  `semidominantDominantSubsets`, `semidominantDominantSubsets_nonempty`,
  `polyReg_quotient_of_isSemidominantMonomialIdeal`,
  `polyReg_ofIdeal_of_isSemidominantMonomialIdeal`.

## Formalization Notes

In `Manuscript.tex` (`arXiv:2606.08009`, line 145), eq.
`\label{regularity dominant}` writes `\sum_{i=1}^q a_i` where `a_i` is the maximum `x_i`-exponent
across generators (`n` variables, rather than `q` generators), matching line 139 (`\sum a_i`).
`polyReg_ofIdeal_of_isDominantMonomialIdeal_sum` states the exact sum over all `v : V`.
-/

public section

namespace Papers.arxiv_2606_08009

open scoped BigOperators

/-! ### 1. Scarf Regularity of Dominant and Semidominant Monomial Ideals -/

section DominantAndSemidominantRegularity
universe u
variable {V k : Type u}

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private lemma finset_sup_apply_finsupp {ι : Type*} (s : Finset ι) (f : ι → V →₀ ℕ) (v : V) :
    (s.sup f) v = s.sup fun i ↦ f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih => simp only [Finset.sup_insert, Finsupp.sup_apply, ih]

private lemma span_range_eq_of_minimalMonomialFinset [CommSemiring k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (e : Fin (MvPolynomial.minimalMonomialFinset I).card ≃ ↥(MvPolynomial.minimalMonomialFinset I))
    (u : Fin (MvPolynomial.minimalMonomialFinset I).card → V →₀ ℕ) (hu : ∀ r, u r = (e r).1) :
    I = Ideal.span (Set.range fun r ↦ MvPolynomial.monomial (u r) (1 : k)) := by
  conv_lhs => rw [hI.eq_span_minimalMonomialFinset]
  congr 1; ext p
  simp only [Set.mem_image, Finset.mem_coe, Set.mem_range]
  exact ⟨fun ⟨α, hα, hp⟩ ↦ ⟨e.symm ⟨α, hα⟩, by simpa [hu] using hp⟩,
    fun ⟨r, hp⟩ ↦ ⟨u r, (hu r).symm ▸ (e r).2, hp⟩⟩

private lemma degree_le_add_card_of_forall_succ_le [Finite V] {α β : V →₀ ℕ} (hle : α ≤ β)
    {S : Finset V} (hS : ∀ v ∈ S, α v + 1 ≤ β v) : α.degree + S.card ≤ β.degree := by
  classical
  let _ := Fintype.ofFinite V
  simp only [Finsupp.degree_eq_sum]
  rw [← Finset.sum_add_sum_compl S α, ← Finset.sum_add_sum_compl S β]
  have h1 : (∑ v ∈ S, α v) + S.card ≤ ∑ v ∈ S, β v := by
    rw [show S.card = ∑ _ ∈ S, 1 from by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v hv ↦ hS v hv
  have h2 : ∑ v ∈ Sᶜ, α v ≤ ∑ v ∈ Sᶜ, β v := Finset.sum_le_sum fun v _ ↦ hle v
  omega

private lemma sup_degree_sub_card_le_of_subset_dominant [Finite V] {m : ℕ}
    {u : Fin m → V →₀ ℕ} (hinj : Function.Injective u) {τ σ : Finset (Fin m)} (hτσ : τ ⊆ σ)
    (hdom : ∀ a ∈ σ \ τ, IsDominantIn (Set.range u) (u a)) :
    ((τ.sup u).degree : ℤ) - (τ.card : ℤ) ≤ ((σ.sup u).degree : ℤ) - (σ.card : ℤ) := by
  classical
  choose xDom hxDom_supp hxDom_lt using fun a (ha : a ∈ σ \ τ) ↦ hdom a ha
  have hx_inj : ∀ a ∈ σ \ τ, ∀ b ∈ σ \ τ, ∀ ha hb, xDom a ha = xDom b hb → a = b := by
    intro a _ b _ ha hb heq
    by_contra hab
    have h1 := hxDom_lt a ha (u b) ⟨b, rfl⟩ (hinj.ne (Ne.symm hab))
    have h2 := hxDom_lt b hb (u a) ⟨a, rfl⟩ (hinj.ne hab)
    rw [← heq] at h2
    omega
  have hx_sub : ∀ a (ha : a ∈ σ \ τ), (τ.sup u) (xDom a ha) + 1 ≤ (σ.sup u) (xDom a ha) := by
    intro a ha
    have haσ : a ∈ σ := (Finset.mem_sdiff.mp ha).1
    have haτ : a ∉ τ := (Finset.mem_sdiff.mp ha).2
    have hpos : 0 < u a (xDom a ha) :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hxDom_supp a ha))
    have hlt : (τ.sup u) (xDom a ha) < u a (xDom a ha) := by
      rw [finset_sup_apply_finsupp]
      exact (Finset.sup_lt_iff hpos).mpr fun b hb ↦
        hxDom_lt a ha (u b) ⟨b, rfl⟩ (hinj.ne fun hba ↦ haτ (hba ▸ hb))
    have hle_σ : u a (xDom a ha) ≤ (σ.sup u) (xDom a ha) := by
      rw [finset_sup_apply_finsupp]
      exact Finset.le_sup (f := fun r ↦ u r (xDom a ha)) haσ
    omega
  let S : Finset V := (σ \ τ).attach.image fun a ↦ xDom a.1 a.2
  have hS_card : S.card = (σ \ τ).card := by
    calc S.card = (σ \ τ).attach.card := Finset.card_image_of_injOn fun a _ b _ heq ↦
            Subtype.ext (hx_inj a.1 a.2 b.1 b.2 a.2 b.2 heq)
      _ = (σ \ τ).card := Finset.card_attach
  have hdeg := degree_le_add_card_of_forall_succ_le (Finset.sup_mono hτσ) (S := S) fun v hv ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact hx_sub a.1 a.2
  have hcard : σ.card = τ.card + (σ \ τ).card := by
    have := Finset.card_sdiff_add_card_eq_card hτσ
    omega
  rw [hS_card] at hdeg
  omega

/-- Coordinate-sum formula for `(monomialLcm G).degree`. -/
theorem degree_monomialLcm_eq_sum_sup (G : Finset (V →₀ ℕ)) [Fintype V] :
    (monomialLcm G).degree = ∑ v : V, G.sup fun α ↦ α v := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.sum_congr rfl fun v _ ↦ monomialLcm_apply G v

/-- **Dominant monomial ideal quotient regularity:**
for any dominant monomial ideal `I`, `polyReg (R / I) = deg (lcm G(I)) - |G(I)|`. -/
theorem polyReg_quotient_of_isDominantMonomialIdeal [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hdom : IsDominantMonomialIdeal I) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k I
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hdom.isMonomialIdeal)) =
      (((monomialLcm (MvPolynomial.minimalMonomialFinset I)).degree : ℤ) -
        ((MvPolynomial.minimalMonomialFinset I).card : ℤ)) := by
  classical
  let G := MvPolynomial.minimalMonomialFinset I
  let m := G.card
  let e : Fin m ≃ ↥G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  let u : Fin m → V →₀ ℕ := fun r ↦ (e r).1
  have hu_inj : Function.Injective u := Subtype.val_injective.comp e.injective
  have hu_range : Set.range u = (G : Set (V →₀ ℕ)) := by
    ext α
    simp only [Set.mem_range, Finset.mem_coe, u]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (e r).2, fun hα ↦ ⟨e.symm ⟨α, hα⟩, by simp⟩⟩
  have hdom_u : IsDominantExponentSet (Set.range u) := by
    rw [hu_range, MvPolynomial.coe_minimalMonomialFinset]
    exact hdom.isDominantExponentSet
  have hu0 : ∀ r : Fin m, u r ≠ 0 := fun r hr0 ↦ hdom_u.zero_notMem ⟨r, hr0⟩
  have hI_hom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hdom.isMonomialIdeal
  have hspan := span_range_eq_of_minimalMonomialFinset hdom.isMonomialIdeal e u (fun _ ↦ rfl)
  have hlcm_univ : monomialLcm G = Finset.univ.sup u := by
    rw [monomialLcm_def]
    refine le_antisymm (Finset.sup_le fun α hα ↦ ?_) (Finset.sup_le fun r _ ↦ ?_)
    · exact le_of_eq_of_le (by simp [u])
        (Finset.le_sup (f := u) (Finset.mem_univ (e.symm ⟨α, hα⟩)))
    · exact Finset.le_sup (f := id) (e r).2
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.quotientIdealObj V k I hI_hom) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ I))
  rw [hlcm_univ]
  refine le_antisymm ?_ ?_
  · rw [TauCeti.polyReg_le_iff]
    intro i j hij
    by_contra hne
    obtain ⟨τ, _, rfl, rfl⟩ := exists_scarfFace_of_polyBetti_quotient_ne_zero u hu_inj hu0
      (Or.inl hdom_u) hI_hom hspan hne
    have hle := sup_degree_sub_card_le_of_subset_dominant hu_inj (Finset.subset_univ τ)
      fun a _ ↦ hdom_u (u a) ⟨a, rfl⟩
    rw [Finset.card_univ, Fintype.card_fin] at hle
    dsimp only [m, G] at hle
    omega
  · have hpos := polyBetti_quotient_pos_of_isScarfFace u hu_inj hu0 (Or.inl hdom_u) hI_hom hspan
      (isScarfFace_of_isDominantExponentSet hu_inj hdom_u Finset.univ)
    simpa [Finset.card_univ, Fintype.card_fin] using
      TauCeti.le_polyReg_of_polyBetti_ne_zero hpos.ne'

/-- **Dominant monomial ideal regularity:**
for any nonzero dominant monomial ideal `I`,
`polyReg I = deg (lcm G(I)) - |G(I)| + 1`. -/
theorem polyReg_ofIdeal_of_isDominantMonomialIdeal [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hdom : IsDominantMonomialIdeal I) (hbot : I ≠ ⊥) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hdom.isMonomialIdeal)) =
      ((((monomialLcm (MvPolynomial.minimalMonomialFinset I)).degree : ℤ) -
        ((MvPolynomial.minimalMonomialFinset I).card : ℤ) + 1 : ℤ) : WithBot ℤ) := by
  have hI_hom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hdom.isMonomialIdeal
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.quotientIdealObj V k I hI_hom) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ I))
  rw [← TauCeti.polyReg_quotientIdealObj_add_one hI_hom hbot hdom.ne_top,
    polyReg_quotient_of_isDominantMonomialIdeal hdom]
  rfl

/-- **Dominant monomial ideal regularity in coordinate-max form:**
`polyReg I = ∑ v : V, max_{u ∈ G(I)} deg_{x_v}(u) - |G(I)| + 1`. -/
theorem polyReg_ofIdeal_of_isDominantMonomialIdeal_sum [Field k] [Fintype V]
    {I : Ideal (MvPolynomial V k)} (hdom : IsDominantMonomialIdeal I) (hbot : I ≠ ⊥) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hdom.isMonomialIdeal)) =
      ((((∑ v : V, (MvPolynomial.minimalMonomialFinset I).sup fun α ↦ α v : ℕ) : ℤ) -
        ((MvPolynomial.minimalMonomialFinset I).card : ℤ) + 1 : ℤ) : WithBot ℤ) := by
  rw [polyReg_ofIdeal_of_isDominantMonomialIdeal hdom hbot, degree_monomialLcm_eq_sum_sup]

/-- Finset of proper dominant subsets `σ ⊂ G(I)` containing `v` for a semidominant monomial ideal
`I` with nondominant generator `v`. -/
noncomputable def semidominantDominantSubsets {k : Type*} [CommSemiring k] [Finite V]
    (I : Ideal (MvPolynomial V k)) (v : V →₀ ℕ) : Finset (Finset (V →₀ ℕ)) :=
  let _ : DecidablePred (fun σ : Finset (V →₀ ℕ) ↦
    σ ⊂ MvPolynomial.minimalMonomialFinset I ∧ v ∈ σ ∧ IsDominantExponentSet (σ : Set (V →₀ ℕ))) :=
    Classical.decPred _
  (MvPolynomial.minimalMonomialFinset I).powerset.filter fun σ ↦
    σ ⊂ MvPolynomial.minimalMonomialFinset I ∧ v ∈ σ ∧ IsDominantExponentSet (σ : Set (V →₀ ℕ))

lemma semidominantDominantSubsets_def {k : Type*} [CommSemiring k] [Finite V]
    (I : Ideal (MvPolynomial V k)) (v : V →₀ ℕ) :
    semidominantDominantSubsets I v =
      @Finset.filter (Finset (V →₀ ℕ)) (fun σ ↦
        σ ⊂ MvPolynomial.minimalMonomialFinset I ∧ v ∈ σ ∧
          IsDominantExponentSet (σ : Set (V →₀ ℕ)))
        (Classical.decPred _) (MvPolynomial.minimalMonomialFinset I).powerset := by
  unfold semidominantDominantSubsets
  rfl

@[simp, grind =] lemma mem_semidominantDominantSubsets_iff {k : Type*} [CommSemiring k] [Finite V]
    {I : Ideal (MvPolynomial V k)} {v : V →₀ ℕ} {σ : Finset (V →₀ ℕ)} :
    σ ∈ semidominantDominantSubsets I v ↔
      σ ⊂ MvPolynomial.minimalMonomialFinset I ∧ v ∈ σ ∧
        IsDominantExponentSet (σ : Set (V →₀ ℕ)) := by
  classical
  rw [semidominantDominantSubsets_def,
    @Finset.mem_filter (Finset (V →₀ ℕ)) _ (Classical.decPred _), Finset.mem_powerset]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.1.subset, h⟩⟩

/-- When `I` is semidominant with nondominant minimal generator `v`, `{v}` belongs to
`semidominantDominantSubsets I v`, so the collection is nonempty. -/
theorem semidominantDominantSubsets_nonempty {k : Type*} [CommSemiring k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hsemi : IsSemidominantMonomialIdeal I)
    {v : V →₀ ℕ} (hv : v ∈ MvPolynomial.minimalMonomialFinset I)
    (hv_not : ¬ IsDominantIn (MvPolynomial.minimalMonomialFinset I : Set (V →₀ ℕ)) v) :
    (semidominantDominantSubsets I v).Nonempty := by
  refine ⟨{v}, mem_semidominantDominantSubsets_iff.mpr ⟨?_, Finset.mem_singleton_self v, ?_⟩⟩
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hv, fun heq ↦ ?_⟩
    have hv_ne0 : v ≠ 0 := fun h0 ↦ hsemi.isSemidominantExponentSet.zero_notMem
      (h0 ▸ MvPolynomial.mem_minimalMonomialFinset_iff.mp hv)
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hv_ne0
    refine hv_not ⟨x, hx, fun w hw hne ↦ ?_⟩
    rw [← heq, Finset.coe_singleton, Set.mem_singleton_iff] at hw
    exact absurd hw hne
  · intro w hw
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hw
    rcases hw with rfl
    have hw_ne0 : w ≠ 0 := fun h0 ↦ hsemi.isSemidominantExponentSet.zero_notMem
      (h0 ▸ MvPolynomial.mem_minimalMonomialFinset_iff.mp hv)
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hw_ne0
    exact ⟨x, hx, fun z hz hne ↦ by
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz
      exact absurd hz hne⟩

/-- **Semidominant monomial ideal quotient regularity:**
for a semidominant monomial ideal `I` with nondominant generator `v ∈ G(I)`,
`polyReg (R / I) = max { deg (lcm σ) - |σ| : σ ⊂ G(I), v ∈ σ, σ dominant }`. -/
theorem polyReg_quotient_of_isSemidominantMonomialIdeal [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hsemi : IsSemidominantMonomialIdeal I)
    {v : V →₀ ℕ} (hv : v ∈ MvPolynomial.minimalMonomialFinset I)
    (hv_not : ¬ IsDominantIn (MvPolynomial.minimalMonomialFinset I : Set (V →₀ ℕ)) v) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k I
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hsemi.isMonomialIdeal)) =
      (((semidominantDominantSubsets I v).sup'
        (semidominantDominantSubsets_nonempty hsemi hv hv_not)
        fun σ ↦ ((monomialLcm σ).degree : ℤ) - (σ.card : ℤ) : ℤ) : WithBot ℤ) := by
  classical
  let G := MvPolynomial.minimalMonomialFinset I
  let m := G.card
  let e : Fin m ≃ ↥G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  let u : Fin m → V →₀ ℕ := fun r ↦ (e r).1
  let r₀ : Fin m := e.symm ⟨v, hv⟩
  have hu_inj : Function.Injective u := Subtype.val_injective.comp e.injective
  have hu_r₀ : u r₀ = v := by simp [u, r₀]
  have hu_range : Set.range u = (G : Set (V →₀ ℕ)) := by
    ext α
    simp only [Set.mem_range, Finset.mem_coe, u]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (e r).2, fun hα ↦ ⟨e.symm ⟨α, hα⟩, by simp⟩⟩
  have hsemi_u : IsSemidominantExponentSet (Set.range u) := by
    rw [hu_range, MvPolynomial.coe_minimalMonomialFinset]
    exact hsemi.isSemidominantExponentSet
  have hdom_other : ∀ a : Fin m, a ≠ r₀ → IsDominantIn (Set.range u) (u a) := by
    intro a ha
    obtain ⟨v', _, _, _, hv'all⟩ := hsemi_u
    have hv'eq : v' = v := by
      by_contra hne
      refine hv_not ?_
      rw [← hu_range]
      exact hv'all v (hu_range ▸ Finset.mem_coe.mpr hv) (Ne.symm hne)
    rw [hv'eq, ← hu_r₀] at hv'all
    exact hv'all (u a) ⟨a, rfl⟩ (hu_inj.ne ha)
  have hu0 : ∀ r : Fin m, u r ≠ 0 := fun r hr0 ↦ hsemi_u.zero_notMem ⟨r, hr0⟩
  have hI_hom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hsemi.isMonomialIdeal
  have hspan := span_range_eq_of_minimalMonomialFinset hsemi.isMonomialIdeal e u (fun _ ↦ rfl)
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.quotientIdealObj V k I hI_hom) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ I))
  have mem_dom_of_scarf : ∀ τ : Finset (Fin m), IsScarfFace u τ → r₀ ∈ τ →
      τ.image u ∈ semidominantDominantSubsets I v := by
    intro τ hτ hr₀τ
    have hsubG : τ.image u ⊆ G := fun _ hα ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hα; exact (e a).2
    have hdom_img : IsDominantExponentSet ((τ.image u : Finset (V →₀ ℕ)) : Set (V →₀ ℕ)) := by
      rintro _ hα
      obtain ⟨a, haτ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hα)
      by_cases ha : a = r₀
      · subst ha
        rw [isDominantIn_coe_finset_iff_not_le_monomialLcm_erase]
        have hnot := (isScarfFace_iff_not_le_sup_erase_of_isSemidominant hu_inj r₀ hdom_other τ).mp
          hτ
        have her_eq : (τ.erase r₀).sup u = monomialLcm ((τ.image u).erase (u r₀)) := by
          rw [monomialLcm_def]
          refine le_antisymm (Finset.sup_le fun b hb ↦ Finset.le_sup (f := id) ?_)
            (Finset.sup_le fun α hα ↦ ?_)
          · obtain ⟨hbr₀, hbτ⟩ := Finset.mem_erase.mp hb
            exact Finset.mem_erase.mpr ⟨hu_inj.ne hbr₀, Finset.mem_image_of_mem u hbτ⟩
          · obtain ⟨hαne, hαimg⟩ := Finset.mem_erase.mp hα
            obtain ⟨b, hbτ, rfl⟩ := Finset.mem_image.mp hαimg
            exact Finset.le_sup (f := u) (Finset.mem_erase.mpr ⟨fun h ↦ hαne (h ▸ rfl), hbτ⟩)
        rwa [← her_eq]
      · refine (hdom_other a ha).mono ?_
        rw [Finset.coe_image]
        exact Set.image_subset_range u (τ : Set (Fin m))
    have hssub : τ.image u ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hsubG, fun heq ↦ by
      rw [heq, MvPolynomial.coe_minimalMonomialFinset] at hdom_img
      exact not_isDominantExponentSet_and_isSemidominantExponentSet _
        ⟨hdom_img, hsemi.isSemidominantExponentSet⟩⟩
    exact mem_semidominantDominantSubsets_iff.mpr
      ⟨hssub, hu_r₀ ▸ Finset.mem_image_of_mem u hr₀τ, hdom_img⟩
  refine le_antisymm ?_ ?_
  · rw [TauCeti.polyReg_le_iff]
    intro i j hij
    by_contra hne
    obtain ⟨τ, hτ_scarf, rfl, rfl⟩ := exists_scarfFace_of_polyBetti_quotient_ne_zero u hu_inj hu0
      (Or.inr hsemi_u) hI_hom hspan hne
    by_cases hr₀τ : r₀ ∈ τ
    · have hmem := mem_dom_of_scarf τ hτ_scarf hr₀τ
      have hcard : (τ.image u).card = τ.card := Finset.card_image_of_injective τ hu_inj
      have hlcm : monomialLcm (τ.image u) = τ.sup u := monomialLcm_image τ u
      have hle := Finset.le_sup' (f := fun σ ↦ ((monomialLcm σ).degree : ℤ) - (σ.card : ℤ)) hmem
      rw [hlcm, hcard] at hle
      omega
    · let τ' := insert r₀ τ
      have hτ'_scarf : IsScarfFace u τ' := by
        rw [isScarfFace_iff_not_le_sup_erase_of_isSemidominant hu_inj r₀ hdom_other]
        have h := (isScarfFace_iff_not_le_sup_erase_of_isSemidominant hu_inj r₀ hdom_other τ).mp
          hτ_scarf
        simpa [τ', Finset.erase_insert hr₀τ, Finset.erase_eq_of_notMem hr₀τ] using h
      have hnot_le : ¬ (u r₀ ≤ τ.sup u) := by
        have h := hτ_scarf.not_le_sup_erase r₀
        rwa [Finset.erase_eq_of_notMem hr₀τ] at h
      have hex : ∃ x : V, (τ.sup u) x < u r₀ x := by by_contra! hall; exact hnot_le hall
      obtain ⟨x, hxlt⟩ := hex
      have hdeg_succ : (τ.sup u).degree + 1 ≤ (τ'.sup u).degree :=
        degree_le_add_card_of_forall_succ_le (Finset.sup_mono (Finset.subset_insert r₀ τ))
          (S := {x}) fun y hy ↦ by
            rw [Finset.mem_singleton.mp hy]
            have hle_y : u r₀ x ≤ (τ'.sup u) x :=
              (finset_sup_apply_finsupp τ' u x).symm ▸
                Finset.le_sup (f := fun r ↦ u r x) (Finset.mem_insert_self r₀ τ : r₀ ∈ τ')
            exact Nat.lt_of_lt_of_le hxlt hle_y
      have hcard_τ' : τ'.card = τ.card + 1 := Finset.card_insert_of_notMem hr₀τ
      have hmem := mem_dom_of_scarf τ' hτ'_scarf (Finset.mem_insert_self r₀ τ)
      have hcard : (τ'.image u).card = τ'.card := Finset.card_image_of_injective τ' hu_inj
      have hlcm : monomialLcm (τ'.image u) = τ'.sup u := monomialLcm_image τ' u
      have hle := Finset.le_sup' (f := fun σ ↦ ((monomialLcm σ).degree : ℤ) - (σ.card : ℤ)) hmem
      rw [hlcm, hcard] at hle
      omega
  · obtain ⟨σ, hσ, hσ_max⟩ := Finset.exists_mem_eq_sup'
      (semidominantDominantSubsets_nonempty hsemi hv hv_not)
      fun σ ↦ ((monomialLcm σ).degree : ℤ) - (σ.card : ℤ)
    rw [hσ_max]
    obtain ⟨hσ_sub, _, hσ_dom⟩ := mem_semidominantDominantSubsets_iff.mp hσ
    let τ : Finset (Fin m) := Finset.univ.filter fun a : Fin m ↦ u a ∈ σ
    have hτ_img : τ.image u = σ := by
      ext α; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, τ]
      refine ⟨fun ⟨a, ha, haα⟩ ↦ haα ▸ ha, fun hασ ↦ ?_⟩
      have hαG : α ∈ (G : Set (V →₀ ℕ)) := hσ_sub.subset hασ
      rw [← hu_range] at hαG
      obtain ⟨a, rfl⟩ := hαG
      exact ⟨a, hασ, rfl⟩
    have hτ_card : τ.card = σ.card := by rw [← hτ_img, Finset.card_image_of_injective τ hu_inj]
    have hτ_sup : τ.sup u = monomialLcm σ := by rw [← hτ_img, monomialLcm_image]
    have hτ_scarf : IsScarfFace u τ := by
      rw [isScarfFace_iff_not_le_sup_erase_of_isSemidominant hu_inj r₀ hdom_other]
      have hvdom : IsDominantIn (σ : Set (V →₀ ℕ)) v :=
        hσ_dom v (mem_semidominantDominantSubsets_iff.mp hσ).2.1
      rw [isDominantIn_coe_finset_iff_not_le_monomialLcm_erase] at hvdom
      have her : (τ.erase r₀).sup u = monomialLcm (σ.erase v) := by
        rw [monomialLcm_def]
        refine le_antisymm (Finset.sup_le fun a ha ↦ Finset.le_sup (f := id) ?_)
          (Finset.sup_le fun α hα ↦ ?_)
        · obtain ⟨har₀, haτ⟩ := Finset.mem_erase.mp ha
          exact Finset.mem_erase.mpr
            ⟨hu_r₀ ▸ hu_inj.ne har₀, (Finset.mem_filter.mp haτ).2⟩
        · obtain ⟨hαv, hασ⟩ := Finset.mem_erase.mp hα
          have hαG : α ∈ (G : Set (V →₀ ℕ)) := hσ_sub.subset hασ
          rw [← hu_range] at hαG
          obtain ⟨a, rfl⟩ := hαG
          exact Finset.le_sup (f := u) (Finset.mem_erase.mpr
            ⟨fun h ↦ hαv (h ▸ hu_r₀), Finset.mem_filter.mpr ⟨Finset.mem_univ a, hασ⟩⟩)
      rwa [hu_r₀, her]
    have hpos := polyBetti_quotient_pos_of_isScarfFace u hu_inj hu0 (Or.inr hsemi_u) hI_hom hspan
      hτ_scarf
    have hreg := TauCeti.le_polyReg_of_polyBetti_ne_zero hpos.ne'
    simpa [hτ_card, hτ_sup] using hreg

/-- **Semidominant monomial ideal regularity:**
for a semidominant monomial ideal `I` with nondominant generator `v ∈ G(I)`,
`polyReg I = max { deg (lcm σ) - |σ| : σ ⊂ G(I), v ∈ σ, σ dominant } + 1`. -/
theorem polyReg_ofIdeal_of_isSemidominantMonomialIdeal [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hsemi : IsSemidominantMonomialIdeal I)
    {v : V →₀ ℕ} (hv : v ∈ MvPolynomial.minimalMonomialFinset I)
    (hv_not : ¬ IsDominantIn (MvPolynomial.minimalMonomialFinset I : Set (V →₀ ℕ)) v) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hsemi.isMonomialIdeal)) =
      ((((semidominantDominantSubsets I v).sup'
        (semidominantDominantSubsets_nonempty hsemi hv hv_not)
        fun σ ↦ ((monomialLcm σ).degree : ℤ) - (σ.card : ℤ)) + 1 : ℤ) : WithBot ℤ) := by
  have hI_hom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hsemi.isMonomialIdeal
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.quotientIdealObj V k I hI_hom) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ I))
  rw [← TauCeti.polyReg_quotientIdealObj_add_one hI_hom hsemi.ne_bot hsemi.ne_top,
    polyReg_quotient_of_isSemidominantMonomialIdeal hsemi hv hv_not]
  rfl

end DominantAndSemidominantRegularity

end Papers.arxiv_2606_08009
