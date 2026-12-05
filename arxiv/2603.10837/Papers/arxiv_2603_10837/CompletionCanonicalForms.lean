module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliann Geraci, Alexander B. Kunin,
   Alexandra Seceleanu, "Adjoints of Morphisms of Neural Codes", arXiv:2603.10837,
   https://arxiv.org/abs/2603.10837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10837.CanonicalForms

/-!
# Canonical Forms of Intersection and Union Completions

Formalization of Theorems 3.4 and 3.5 of `arXiv:2603.10837v1`: explicit formulas for the
canonical forms of the intersection completion and union completion of a combinatorial neural code
via filtering `CF(I_C)`, proved under standard Lean axioms.

## Main declarations

* `canonicalForm_intersectionCompletion`: Theorem 3.4 (`thm:intersectioncompletionviaCF`),
  characterizing `CF(I_{\hat{C}})` as the elements of `CF(I_C)` with at most one `(1 - xᵢ)`
  factor.
* `canonicalForm_unionCompletion`: Theorem 3.5, characterizing `CF(I_{C'})` for the union
  completion `C'` as the elements of `CF(I_C)` with at most one `xᵢ` factor.

## Source correspondence

Corresponds to the completion results at the end of Section 3.2 (`thm:intersectioncompletionviaCF`
and the subsequent union-completion theorem) of `arXiv:2603.10837v1`.
-/

public section

namespace Papers.arxiv_2603_10837

/-! ### Canonical forms of intersection and union completions (Theorems 3.4 and 3.5) -/

/-- The canonical form of the intersection completion of `C` consists of the elements of
`canonicalForm C` with at most one `(1 - xᵢ)` factor. -/
theorem canonicalForm_intersectionCompletion {n : ℕ} (C : NeuralCode n) :
    canonicalForm (intersectionCompletion C) =
      (canonicalForm C).filter (fun p ↦
        ∃ σ τ, Disjoint σ τ ∧ p = pseudoMonomial σ τ ∧ τ.card ≤ 1) := by
  classical
  let Γ := canonicalForm C
  let Γhat := Γ.filter (fun p ↦ ∃ σ τ, Disjoint σ τ ∧ p = pseudoMonomial σ τ ∧ τ.card ≤ 1)
  have hsubΓ : Γhat ⊆ Γ := Finset.filter_subset _ Γ
  have hsq : ∀ p ∈ Γhat, IsSquarefreePseudoMonomial p := fun p hp ↦
    isSquarefreePseudoMonomial_of_mem_canonicalForm (hsubΓ hp)
  have hmin : ∀ p ∈ Γhat, ∀ q ∈ Γhat, p ≠ q → ¬ (p ∣ q) := fun p hp q hq hne ↦
    not_dvd_of_ne_of_mem_canonicalForm (hsubΓ hp) (hsubΓ hq) hne
  have hCF_hat : IsCanonicalFormSet Γhat := by
    rw [whencanonical_set Γhat hsq hmin]
    intro σ₁ τ₁ σ₂ τ₂ hd₁ hd₂ h₁ h₂ hne i hsep
    have h₁Γ : pseudoMonomial σ₁ τ₁ ∈ Γ := hsubΓ h₁
    have h₂Γ : pseudoMonomial σ₂ τ₂ ∈ Γ := hsubΓ h₂
    obtain ⟨σ₁', τ₁', hd₁', heq₁, hτ₁card⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨σ₂', τ₂', hd₂', heq₂, hτ₂card⟩ := (Finset.mem_filter.mp h₂).2
    obtain ⟨rfl, rfl⟩ := (pseudoMonomial_eq_pseudoMonomial_iff hd₁ hd₁').mp heq₁
    obtain ⟨rfl, rfl⟩ := (pseudoMonomial_eq_pseudoMonomial_iff hd₂ hd₂').mp heq₂
    have hCF_C : IsCanonicalFormSet Γ := isCanonicalFormSet_iff.mpr ⟨C, rfl⟩
    rw [whencanonical_set Γ (fun p hp ↦ isSquarefreePseudoMonomial_of_mem_canonicalForm hp)
      (fun p hp q hq ↦ not_dvd_of_ne_of_mem_canonicalForm hp hq)] at hCF_C
    obtain ⟨r, hrΓ, hrdvd⟩ := hCF_C σ₁ τ₁ σ₂ τ₂ hd₁ hd₂ h₁Γ h₂Γ hne i hsep
    obtain ⟨α, β, hdαβ, rfl⟩ := isSquarefreePseudoMonomial_iff.mp
      (isSquarefreePseudoMonomial_of_mem_canonicalForm hrΓ)
    have hdisj := disjoint_union_erase_of_separator_eq_singleton hd₁ hd₂ hsep
    have hβsub : β ⊆ (τ₁ ∪ τ₂).erase i := ((pseudoMonomial_dvd_iff hdisj).mp hrdvd).2
    have hisep : i ∈ separator (pseudoMonomial σ₁ τ₁) (pseudoMonomial σ₂ τ₂) := by
      simp [hsep]
    have hτcard : ((τ₁ ∪ τ₂).erase i).card ≤ 1 := by
      rcases (mem_separator_pseudoMonomial_iff hd₁ hd₂ i).mp hisep with
        ⟨hiσ₁, hiτ₂⟩ | ⟨hiσ₂, hiτ₁⟩
      · have hiτ₁ : i ∉ τ₁ := Finset.disjoint_left.mp hd₁ hiσ₁
        have hτ₂e : τ₂.erase i = ∅ := by
          ext j; simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
          intro hji hj₂; exact hji (Finset.card_le_one.mp hτ₂card j hj₂ i hiτ₂)
        have herase : (τ₁ ∪ τ₂).erase i = τ₁ := by
          rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hiτ₁, hτ₂e, Finset.union_empty]
        rw [herase]; exact hτ₁card
      · have hiτ₂ : i ∉ τ₂ := Finset.disjoint_left.mp hd₂ hiσ₂
        have hτ₁e : τ₁.erase i = ∅ := by
          ext j; simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
          intro hji hj₁; exact hji (Finset.card_le_one.mp hτ₁card j hj₁ i hiτ₁)
        have herase : (τ₁ ∪ τ₂).erase i = τ₂ := by
          rw [Finset.erase_union_distrib, hτ₁e, Finset.erase_eq_of_notMem hiτ₂, Finset.empty_union]
        rw [herase]; exact hτ₂card
    have hβcard : β.card ≤ 1 := (Finset.card_le_card hβsub).trans hτcard
    exact ⟨pseudoMonomial α β, Finset.mem_filter.mpr ⟨hrΓ, α, β, hdαβ, rfl, hβcard⟩, hrdvd⟩
  let Chat := zeroLocusCode (Γhat : Set (MvPolynomial (Fin n) (ZMod 2)))
  have hCF_Chat : canonicalForm Chat = Γhat :=
    isCanonicalFormSet_iff_canonicalForm_zeroLocusCode.mp hCF_hat
  have hChat_int : IsIntersectionComplete Chat := by
    rw [isIntersectionComplete_iff_canonicalForm_neg_card_le_one, hCF_Chat]
    intro p hp; exact (Finset.mem_filter.mp hp).2
  have hC_sub_Chat : C ⊆ Chat := by
    intro c hc
    rw [mem_zeroLocusCode_iff]
    intro p hp
    exact (mem_vanishingIdeal_iff.mp (mem_vanishingIdeal_of_mem_canonicalForm (hsubΓ hp))) c hc
  have hChat_eq : Chat = intersectionCompletion C := by
    refine Finset.Subset.antisymm ?_ (intersectionCompletion_subset hC_sub_Chat hChat_int)
    intro σ hσChat
    have hne_tk : (trunk C σ).Nonempty := by
      by_contra hnone
      rw [Finset.not_nonempty_iff_eq_empty] at hnone
      have hvan : pseudoMonomial σ ∅ ∈ vanishingIdeal C := by
        rw [mem_vanishingIdeal_iff]
        intro c hc
        rw [eval_pseudoMonomial]
        have hnc : ¬ (σ ⊆ c) := fun hsub ↦ by
          have hmem : c ∈ trunk C σ := mem_trunk_iff.mpr ⟨hc, hsub⟩
          rw [hnone] at hmem; simp at hmem
        simp [hnc]
      obtain ⟨r, hrΓ, hrdvd⟩ := exists_mem_canonicalForm_dvd_of_mem_vanishingIdeal
        (isSquarefreePseudoMonomial_pseudoMonomial (Finset.disjoint_empty_right σ)) hvan
      obtain ⟨α, β, hdαβ, rfl⟩ := isSquarefreePseudoMonomial_iff.mp
        (isSquarefreePseudoMonomial_of_mem_canonicalForm hrΓ)
      obtain ⟨hασ, hβ0⟩ := (pseudoMonomial_dvd_iff (Finset.disjoint_empty_right σ)).mp hrdvd
      have hβempty : β = ∅ := Finset.subset_empty.mp hβ0
      have hrhat : pseudoMonomial α β ∈ Γhat :=
        Finset.mem_filter.mpr ⟨hrΓ, α, β, hdαβ, rfl, by simp [hβempty]⟩
      have hev := (mem_zeroLocusCode_iff.mp hσChat) (pseudoMonomial α β) hrhat
      simp [eval_pseudoMonomial, hασ, hβempty] at hev
    let bigSigma := codeRoot (trunk C σ)
    have hbigSigmaMem : bigSigma ∈ intersectionCompletion C :=
      mem_intersectionCompletion_iff.mpr ⟨trunk C σ, trunk_subset C σ, hne_tk, rfl⟩
    have hσ_sub_bigSigma : σ ⊆ bigSigma := by
      simpa [relRoot_def] using subset_relRoot C σ
    have hbigSigma_sub_σ : bigSigma ⊆ σ := by
      intro i hiBigSigma
      by_contra hiσ
      have hdisj : Disjoint σ ({i} : Finset (Fin n)) := Finset.disjoint_singleton_right.mpr hiσ
      have hvan : pseudoMonomial σ {i} ∈ vanishingIdeal C := by
        rw [mem_vanishingIdeal_iff]
        intro c hc
        rw [eval_pseudoMonomial]
        by_cases hσc : σ ⊆ c
        · have hbigSigmaC : bigSigma ⊆ c := fun j hj ↦
            (mem_codeRoot_iff.mp hj) c (mem_trunk_iff.mpr ⟨hc, hσc⟩)
          have hic : i ∈ c := hbigSigmaC hiBigSigma
          simp [Finset.disjoint_singleton_right, hic]
        · simp [hσc]
      obtain ⟨r, hrΓ, hrdvd⟩ := exists_mem_canonicalForm_dvd_of_mem_vanishingIdeal
        (isSquarefreePseudoMonomial_pseudoMonomial hdisj) hvan
      obtain ⟨α, β, hdαβ, rfl⟩ := isSquarefreePseudoMonomial_iff.mp
        (isSquarefreePseudoMonomial_of_mem_canonicalForm hrΓ)
      obtain ⟨hασ, hβi⟩ := (pseudoMonomial_dvd_iff hdisj).mp hrdvd
      have hβcard : β.card ≤ 1 := (Finset.card_le_card hβi).trans (by simp)
      have hrhat : pseudoMonomial α β ∈ Γhat :=
        Finset.mem_filter.mpr ⟨hrΓ, α, β, hdαβ, rfl, hβcard⟩
      have hev := (mem_zeroLocusCode_iff.mp hσChat) (pseudoMonomial α β) hrhat
      have hdisjσβ : Disjoint σ β := Finset.disjoint_left.mpr fun j hjσ hjβ ↦
        hiσ ((Finset.mem_singleton.mp (hβi hjβ)) ▸ hjσ)
      simp [eval_pseudoMonomial, hασ, hdisjσβ] at hev
    rw [Finset.Subset.antisymm hσ_sub_bigSigma hbigSigma_sub_σ]
    exact hbigSigmaMem
  rw [← hChat_eq, hCF_Chat]

/-- Concrete witness instantiating Theorem 3.4 on `exampleCode1`: the code is not
intersection-complete, and passing to `intersectionCompletion exampleCode1` filters out the two
degree-3 generators `pseudoMonomial {1} {0, 2}` and `pseudoMonomial {2} {1, 3}`. -/
theorem canonicalForm_intersectionCompletion_exampleCode1 :
    ¬ IsIntersectionComplete exampleCode1 ∧
      canonicalForm (intersectionCompletion exampleCode1) =
        {pseudoMonomial {3} {2}, pseudoMonomial {0} {1}} := by
  refine ⟨?_, ?_⟩
  · intro hInt
    have h01 : ({0, 1} : Finset (Fin 4)) ∈ exampleCode1 :=
      mem_exampleCode1_iff.mpr (Or.inr (Or.inl rfl))
    have h12 : ({1, 2} : Finset (Fin 4)) ∈ exampleCode1 :=
      mem_exampleCode1_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hinter := (isIntersectionComplete_iff.mp hInt) h01 h12
    rw [mem_exampleCode1_iff] at hinter
    revert hinter
    decide
  · rw [canonicalForm_intersectionCompletion, canonicalForm_exampleCode1, exampleCode1CFSet_def]
    let P : MvPolynomial (Fin 4) (ZMod 2) → Prop :=
      fun p ↦ ∃ σ τ, Disjoint σ τ ∧ p = pseudoMonomial σ τ ∧ τ.card ≤ 1
    have h1 : P (pseudoMonomial {3} {2}) := ⟨{3}, {2}, by decide, rfl, by decide⟩
    have h2 : P (pseudoMonomial {0} {1}) := ⟨{0}, {1}, by decide, rfl, by decide⟩
    have h3 : ¬ P (pseudoMonomial {1} {0, 2}) := by
      rintro ⟨σ, τ, hd, heq, hcard⟩
      obtain ⟨_, rfl⟩ := (pseudoMonomial_eq_pseudoMonomial_iff (by decide) hd).mp heq
      exact absurd hcard (by decide)
    have h4 : ¬ P (pseudoMonomial {2} {1, 3}) := by
      rintro ⟨σ, τ, hd, heq, hcard⟩
      obtain ⟨_, rfl⟩ := (pseudoMonomial_eq_pseudoMonomial_iff (by decide) hd).mp heq
      exact absurd hcard (by decide)
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hp⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hp h3
      · exact absurd hp h4
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, h1⟩
      · exact ⟨Or.inr (Or.inl rfl), h2⟩

/-- The canonical form of the union completion of `C` consists of the elements of
`canonicalForm C` with at most one `xᵢ` factor. -/
theorem canonicalForm_unionCompletion {n : ℕ} (C : NeuralCode n) :
    canonicalForm (unionCompletion C) =
      (canonicalForm C).filter (fun p ↦
        ∃ σ τ, Disjoint σ τ ∧ p = pseudoMonomial σ τ ∧ σ.card ≤ 1) := by
  classical
  let Γ := canonicalForm C
  let Γ' := Γ.filter (fun p ↦ ∃ σ τ, Disjoint σ τ ∧ p = pseudoMonomial σ τ ∧ σ.card ≤ 1)
  have hsubΓ : Γ' ⊆ Γ := Finset.filter_subset _ Γ
  have hsq : ∀ p ∈ Γ', IsSquarefreePseudoMonomial p := fun p hp ↦
    isSquarefreePseudoMonomial_of_mem_canonicalForm (hsubΓ hp)
  have hmin : ∀ p ∈ Γ', ∀ q ∈ Γ', p ≠ q → ¬ (p ∣ q) := fun p hp q hq hne ↦
    not_dvd_of_ne_of_mem_canonicalForm (hsubΓ hp) (hsubΓ hq) hne
  have hCF' : IsCanonicalFormSet Γ' := by
    rw [whencanonical_set Γ' hsq hmin]
    intro σ₁ τ₁ σ₂ τ₂ hd₁ hd₂ h₁ h₂ hne i hsep
    have h₁Γ : pseudoMonomial σ₁ τ₁ ∈ Γ := hsubΓ h₁
    have h₂Γ : pseudoMonomial σ₂ τ₂ ∈ Γ := hsubΓ h₂
    obtain ⟨σ₁', τ₁', hd₁', heq₁, hσ₁card⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨σ₂', τ₂', hd₂', heq₂, hσ₂card⟩ := (Finset.mem_filter.mp h₂).2
    obtain ⟨rfl, rfl⟩ := (pseudoMonomial_eq_pseudoMonomial_iff hd₁ hd₁').mp heq₁
    obtain ⟨rfl, rfl⟩ := (pseudoMonomial_eq_pseudoMonomial_iff hd₂ hd₂').mp heq₂
    have hCF_C : IsCanonicalFormSet Γ := isCanonicalFormSet_iff.mpr ⟨C, rfl⟩
    rw [whencanonical_set Γ (fun p hp ↦ isSquarefreePseudoMonomial_of_mem_canonicalForm hp)
      (fun p hp q hq ↦ not_dvd_of_ne_of_mem_canonicalForm hp hq)] at hCF_C
    obtain ⟨r, hrΓ, hrdvd⟩ := hCF_C σ₁ τ₁ σ₂ τ₂ hd₁ hd₂ h₁Γ h₂Γ hne i hsep
    obtain ⟨α, β, hdαβ, rfl⟩ := isSquarefreePseudoMonomial_iff.mp
      (isSquarefreePseudoMonomial_of_mem_canonicalForm hrΓ)
    have hdisj := disjoint_union_erase_of_separator_eq_singleton hd₁ hd₂ hsep
    have hαsub : α ⊆ (σ₁ ∪ σ₂).erase i := ((pseudoMonomial_dvd_iff hdisj).mp hrdvd).1
    have hisep : i ∈ separator (pseudoMonomial σ₁ τ₁) (pseudoMonomial σ₂ τ₂) := by
      simp [hsep]
    have hσcard : ((σ₁ ∪ σ₂).erase i).card ≤ 1 := by
      rcases (mem_separator_pseudoMonomial_iff hd₁ hd₂ i).mp hisep with
        ⟨hiσ₁, hiτ₂⟩ | ⟨hiσ₂, hiτ₁⟩
      · have hiσ₂ : i ∉ σ₂ := Finset.disjoint_right.mp hd₂ hiτ₂
        have hσ₁e : σ₁.erase i = ∅ := by
          ext j; simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
          intro hji hj₁; exact hji (Finset.card_le_one.mp hσ₁card j hj₁ i hiσ₁)
        have herase : (σ₁ ∪ σ₂).erase i = σ₂ := by
          rw [Finset.erase_union_distrib, hσ₁e, Finset.erase_eq_of_notMem hiσ₂, Finset.empty_union]
        rw [herase]; exact hσ₂card
      · have hiσ₁ : i ∉ σ₁ := Finset.disjoint_right.mp hd₁ hiτ₁
        have hσ₂e : σ₂.erase i = ∅ := by
          ext j; simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
          intro hji hj₂; exact hji (Finset.card_le_one.mp hσ₂card j hj₂ i hiσ₂)
        have herase : (σ₁ ∪ σ₂).erase i = σ₁ := by
          rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hiσ₁, hσ₂e, Finset.union_empty]
        rw [herase]; exact hσ₁card
    have hαcard : α.card ≤ 1 := (Finset.card_le_card hαsub).trans hσcard
    exact ⟨pseudoMonomial α β, Finset.mem_filter.mpr ⟨hrΓ, α, β, hdαβ, rfl, hαcard⟩, hrdvd⟩
  let C' := zeroLocusCode (Γ' : Set (MvPolynomial (Fin n) (ZMod 2)))
  have hCF_C' : canonicalForm C' = Γ' :=
    isCanonicalFormSet_iff_canonicalForm_zeroLocusCode.mp hCF'
  have hC'_union : IsUnionComplete C' := by
    rw [isUnionComplete_iff_canonicalForm_pos_card_le_one, hCF_C']
    intro p hp; exact (Finset.mem_filter.mp hp).2
  have hC_sub_C' : C ⊆ C' := by
    intro c hc
    rw [mem_zeroLocusCode_iff]
    intro p hp
    exact (mem_vanishingIdeal_iff.mp (mem_vanishingIdeal_of_mem_canonicalForm (hsubΓ hp))) c hc
  have hC'_eq : C' = unionCompletion C := by
    refine Finset.Subset.antisymm ?_ (unionCompletion_subset hC_sub_C' hC'_union)
    intro c hcC'
    let S := C.filter (fun w ↦ w ⊆ c)
    have hne_S : S.Nonempty := by
      by_contra hnone
      rw [Finset.not_nonempty_iff_eq_empty] at hnone
      have hvan : pseudoMonomial ∅ (Finset.univ \ c) ∈ vanishingIdeal C := by
        rw [mem_vanishingIdeal_iff]
        intro w hw
        rw [eval_pseudoMonomial]
        have hndisj : ¬ Disjoint w (Finset.univ \ c) := fun hdisj ↦ by
          have hwsub : w ⊆ c := fun x hxw ↦ by_contra fun hxc ↦
            Finset.disjoint_left.mp hdisj hxw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxc⟩)
          have hmem : w ∈ S := Finset.mem_filter.mpr ⟨hw, hwsub⟩
          rw [hnone] at hmem; simp at hmem
        simp [hndisj]
      obtain ⟨r, hrΓ, hrdvd⟩ := exists_mem_canonicalForm_dvd_of_mem_vanishingIdeal
        (isSquarefreePseudoMonomial_pseudoMonomial (Finset.disjoint_empty_left _)) hvan
      obtain ⟨α, β, hdαβ, rfl⟩ := isSquarefreePseudoMonomial_iff.mp
        (isSquarefreePseudoMonomial_of_mem_canonicalForm hrΓ)
      obtain ⟨hα0, hβc⟩ := (pseudoMonomial_dvd_iff (Finset.disjoint_empty_left _)).mp hrdvd
      have hαempty : α = ∅ := Finset.subset_empty.mp hα0
      have hr' : pseudoMonomial α β ∈ Γ' :=
        Finset.mem_filter.mpr ⟨hrΓ, α, β, hdαβ, rfl, by simp [hαempty]⟩
      have hev := (mem_zeroLocusCode_iff.mp hcC') (pseudoMonomial α β) hr'
      have hdisjcβ : Disjoint c β := Finset.disjoint_left.mpr fun j hjc hjβ ↦
        (Finset.mem_sdiff.mp (hβc hjβ)).2 hjc
      simp [eval_pseudoMonomial, hαempty, hdisjcβ] at hev
    let u := S.biUnion id
    have humem : u ∈ unionCompletion C :=
      mem_unionCompletion_iff.mpr ⟨S, Finset.filter_subset _ C, hne_S, rfl⟩
    have hu_sub_c : u ⊆ c := by
      intro i hiu
      obtain ⟨w, hwS, hiw⟩ := Finset.mem_biUnion.mp hiu
      exact (Finset.mem_filter.mp hwS).2 hiw
    have hc_sub_u : c ⊆ u := by
      intro i hic
      by_contra hiu
      have hdisj : Disjoint ({i} : Finset (Fin n)) (Finset.univ \ c) :=
        Finset.disjoint_singleton_left.mpr (by simp [hic])
      have hvan : pseudoMonomial {i} (Finset.univ \ c) ∈ vanishingIdeal C := by
        rw [mem_vanishingIdeal_iff]
        intro w hw
        rw [eval_pseudoMonomial]
        by_cases hwc : Disjoint w (Finset.univ \ c)
        · have hwsub : w ⊆ c := fun x hxw ↦ by_contra fun hxc ↦
            Finset.disjoint_left.mp hwc hxw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxc⟩)
          have hwS : w ∈ S := Finset.mem_filter.mpr ⟨hw, hwsub⟩
          have hwu : w ⊆ u := Finset.subset_biUnion_of_mem id hwS
          have hiw : i ∉ w := fun hmem ↦ hiu (hwu hmem)
          simp [hiw]
        · simp [hwc]
      obtain ⟨r, hrΓ, hrdvd⟩ := exists_mem_canonicalForm_dvd_of_mem_vanishingIdeal
        (isSquarefreePseudoMonomial_pseudoMonomial hdisj) hvan
      obtain ⟨α, β, hdαβ, rfl⟩ := isSquarefreePseudoMonomial_iff.mp
        (isSquarefreePseudoMonomial_of_mem_canonicalForm hrΓ)
      obtain ⟨hαi, hβc⟩ := (pseudoMonomial_dvd_iff hdisj).mp hrdvd
      have hαcard : α.card ≤ 1 := (Finset.card_le_card hαi).trans (by simp)
      have hr' : pseudoMonomial α β ∈ Γ' :=
        Finset.mem_filter.mpr ⟨hrΓ, α, β, hdαβ, rfl, hαcard⟩
      have hev := (mem_zeroLocusCode_iff.mp hcC') (pseudoMonomial α β) hr'
      have hαsubc : α ⊆ c := fun j hjα ↦ (Finset.mem_singleton.mp (hαi hjα)) ▸ hic
      have hdisjcβ : Disjoint c β := Finset.disjoint_left.mpr fun j hjc hjβ ↦
        (Finset.mem_sdiff.mp (hβc hjβ)).2 hjc
      simp [eval_pseudoMonomial, hαsubc, hdisjcβ] at hev
    rw [Finset.Subset.antisymm hc_sub_u hu_sub_c]
    exact humem
  rw [← hC'_eq, hCF_C']

end Papers.arxiv_2603_10837
