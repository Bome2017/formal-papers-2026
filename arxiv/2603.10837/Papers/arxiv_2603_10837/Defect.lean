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

public import Papers.arxiv_2603_10837.CoveringMaps

/-!
# Code Defect, Bigrading, and the Trunk-Root Galois Connection

Formalization of Sections 5.4 and 5.5 of `arXiv:2603.10837v1` under standard Lean axioms:
the trunk injection `|C| ≤ t(C)` (`lem:trunkinjection`), characterization of zero defect via
intersection-completeness (`lem:intcompletetrunks`, Jeffs–Trang 2025 Proposition 33), isomorphism
invariance of defect, the covering-map defect bigrading (`thm:bigrading`), monotonicity of defect
on `PCode`, strict defect drop for non-isomorphism BMFs (`cor:BMFdefect`), the Galois connection
between trunks and roots on `(Finset C)ᵒᵈ`, and Erratum #5 on `galoisErratumCode = {{0}, {0, 1}}`.

## Main declarations

* `trunk_mem_nonemptyTrunks`, `trunk_injOn`, `card_le_trunkNum`,
  `defect_add_card_eq_trunkNum`: Lemma 5.20 (`lem:trunkinjection`).
* `trunk_bijOn_nonemptyTrunks_iff_isIntersectionComplete`,
  `defect_eq_zero_iff_isIntersectionComplete`: Proposition 5.22 (`lem:intcompletetrunks`).
* `defect_eq_of_codesIso`, `defect_coveredCode_of_isTrivial`, `defect_coveredCode_bounds`,
  `defect_le_of_surjective`, `defect_le_of_codeLE`, `isIso_or_defect_lt_of_isBMF`:
  Lemma 5.23, Theorem 5.24 (`thm:bigrading`), Corollary 5.25, and Corollary 5.26 (`cor:BMFdefect`).
* `subset_trunk_iff_subset_codeRoot`, `galoisConnection_trunk_codeRoot`, `galoisErratumCode`,
  `not_galoisConnection_trunk_subset`: Section 5.5 (Lemma 5.27) and Erratum #5 witness.

## Source correspondence

Corresponds to Sections 5.4 and 5.5 (Lemma 5.20 through Lemma 5.27) of `arXiv:2603.10837v1`.
-/

public section

namespace Papers.arxiv_2603_10837

open scoped Papers.arxiv_2603_10837

/-! ### Section 5.4: Trunk injection, defect, and intersection completeness -/

/-- Every codeword `σ ∈ C` defines a nonempty trunk `Tk_C(σ) ∈ T(C)`. -/
theorem trunk_mem_nonemptyTrunks {n : ℕ} {C : NeuralCode n} {σ : Finset (Fin n)} (hσ : σ ∈ C) :
    trunk C σ ∈ nonemptyTrunks C :=
  mem_nonemptyTrunks_iff.mpr ⟨IsTrunk.trunk C σ, ⟨σ, mem_trunk_iff.mpr ⟨hσ, Finset.Subset.rfl⟩⟩⟩

/-- Restricted to `C`, `trunk C` is injective. -/
theorem trunk_injOn {n : ℕ} (C : NeuralCode n) :
    Set.InjOn (trunk C) (C : Set (Finset (Fin n))) := fun σ hσ τ hτ hEq ↦ by
  have hστ : τ ⊆ σ := (mem_trunk_iff.mp (hEq ▸ mem_trunk_iff.mpr ⟨hσ, Finset.Subset.rfl⟩)).2
  have hτσ : σ ⊆ τ := (mem_trunk_iff.mp (hEq.symm ▸ mem_trunk_iff.mpr ⟨hτ, Finset.Subset.rfl⟩)).2
  exact Finset.Subset.antisymm hτσ hστ

/-- Trunk injection inequality: for any code `C`, `|C| ≤ t(C)`. -/
theorem card_le_trunkNum {n : ℕ} (C : NeuralCode n) : C.card ≤ trunkNum C := by
  rw [trunkNum_def]
  exact Finset.card_le_card_of_injOn (trunk C)
    (fun _ hσ ↦ Finset.mem_coe.mpr (trunk_mem_nonemptyTrunks hσ)) (trunk_injOn C)

theorem defect_add_card_eq_trunkNum {n : ℕ} (C : NeuralCode n) :
    defect C + C.card = trunkNum C := by
  rw [defect_def]; exact Nat.sub_add_cancel (card_le_trunkNum C)

theorem trunkNum_eq_card_iff_defect_eq_zero {n : ℕ} (C : NeuralCode n) :
    trunkNum C = C.card ↔ defect C = 0 := by
  have hle := card_le_trunkNum C
  rw [defect_def]; omega

/-- Simple trunk evaluation maps `C` bijectively onto `nonemptyTrunks C` iff `C` is
intersection-complete (Jeffs–Trang, 2025). -/
theorem trunk_bijOn_nonemptyTrunks_iff_isIntersectionComplete {n : ℕ} (C : NeuralCode n) :
    Set.BijOn (trunk C) (C : Set (Finset (Fin n))) (nonemptyTrunks C : Set (NeuralCode n)) ↔
      IsIntersectionComplete C := by
  constructor
  · intro hbij; rw [isIntersectionComplete_iff]; intro σ hσ τ hτ
    have hne : trunk C (σ ∩ τ) ∈ nonemptyTrunks C := mem_nonemptyTrunks_iff.mpr
      ⟨IsTrunk.trunk C (σ ∩ τ), ⟨σ, mem_trunk_iff.mpr ⟨hσ, Finset.inter_subset_left⟩⟩⟩
    obtain ⟨c, hc, hc_eq⟩ := hbij.surjOn hne
    have hsub1 : σ ∩ τ ⊆ c := by
      have := subset_relRoot C (σ ∩ τ)
      rwa [relRoot_def, ← hc_eq, ← relRoot_def, ← eq_relRoot_of_mem hc] at this
    have hsub2 : c ⊆ σ ∩ τ := Finset.subset_inter
      (mem_trunk_iff.mp (hc_eq ▸ mem_trunk_iff.mpr ⟨hσ, Finset.inter_subset_left⟩)).2
      (mem_trunk_iff.mp (hc_eq ▸ mem_trunk_iff.mpr ⟨hτ, Finset.inter_subset_right⟩)).2
    exact Finset.Subset.antisymm hsub1 hsub2 ▸ hc
  · intro hC
    refine ⟨fun _ hσ ↦ Finset.mem_coe.mpr (trunk_mem_nonemptyTrunks hσ), trunk_injOn C, ?_⟩
    intro T hT; obtain ⟨hTD, hne⟩ := mem_nonemptyTrunks_iff.mp hT
    have hmem : codeRoot T ∈ C :=
      intersectionCompletion_subset Finset.Subset.rfl hC
        (mem_intersectionCompletion_iff.mpr ⟨T, hTD.subset, hne, rfl⟩)
    exact ⟨codeRoot T, hmem, (trunk_codeRoot_eq_of_nonempty hTD hne).symm⟩

/-- Zero defect characterizes intersection-completeness: `d(C) = 0 ↔ IsIntersectionComplete C`. -/
theorem defect_eq_zero_iff_isIntersectionComplete {n : ℕ} (C : NeuralCode n) :
    defect C = 0 ↔ IsIntersectionComplete C := by
  classical
  rw [← trunkNum_eq_card_iff_defect_eq_zero,
    ← trunk_bijOn_nonemptyTrunks_iff_isIntersectionComplete C]
  have himg_sub : C.image (trunk C) ⊆ nonemptyTrunks C := fun T hT ↦ by
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hT
    exact trunk_mem_nonemptyTrunks hσ
  have himg_card : (C.image (trunk C)).card = C.card := Finset.card_image_of_injOn (trunk_injOn C)
  constructor
  · intro hcard
    have himg_eq : C.image (trunk C) = nonemptyTrunks C :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, ← hcard, trunkNum_def])
    refine ⟨fun _ hσ ↦ Finset.mem_coe.mpr (trunk_mem_nonemptyTrunks hσ), trunk_injOn C, ?_⟩
    intro T hT; rw [Finset.mem_coe, ← himg_eq, Finset.mem_image] at hT; exact hT
  · intro hbij
    have hsub : nonemptyTrunks C ⊆ C.image (trunk C) := fun T hT ↦ by
      obtain ⟨σ, hσ, rfl⟩ := hbij.surjOn hT; exact Finset.mem_image_of_mem _ hσ
    have hcard_le : trunkNum C ≤ C.card := by
      rw [trunkNum_def, ← himg_card]; exact Finset.card_le_card hsub
    exact le_antisymm hcard_le (card_le_trunkNum C)

/-! ### Invariance, covering-map bigrading, and monotonicity of defect -/

/-- Defect is an isomorphism invariant of neural codes. -/
theorem defect_eq_of_codesIso {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (h : CodesIso C D) : defect C = defect D := by
  obtain ⟨e⟩ := codesIso_iff.mp h
  rw [defect_def, defect_def, trunkNum_eq_of_codeIso e, e.card_eq]

/-- When `i` is trivial in `C`, the `i`-th covered code has the same defect as `C`. -/
theorem defect_coveredCode_of_isTrivial {n : ℕ} (C : NeuralCode n) (i : Fin n)
    (hi : IsTrivialNeuron C i) : defect (coveredCode C i) = defect C := by
  obtain ⟨htr, hcard⟩ := trunkNum_coveredCode_of_isTrivial C i hi
  rw [defect_def, defect_def, htr, hcard]

/-- Exact coordinate change `(d(C^(i)), t(C^(i)))` relative to `(d(C), t(C))` when `i` is neither
trivial nor redundant in `C`: `(0, -1)` when `|{√[C]{i}, √[C]{i} \ {i}} ∩ C| = 2` and `(-1, -1)`
when `coveringMap C i` is injective. -/
theorem bigrading_coveredCode {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnt : ¬ IsTrivialNeuron C i) (hnr : ¬ IsRedundantNeuron C i) :
    trunkNum (coveredCode C i) = trunkNum C - 1 ∧
      ((defect (coveredCode C i) = defect C ∧ (coveredCode C i).card = C.card - 1) ∨
        (defect (coveredCode C i) = defect C - 1 ∧ (coveredCode C i).card = C.card)) := by
  have hdrop := trunkNum_coveredCode hnt hnr
  have hcard := card_coveredCode_of_not_redundant hnr
  have hleC := card_le_trunkNum C
  have hleD := card_le_trunkNum (coveredCode C i)
  have htr_pos : 1 ≤ trunkNum C := by
    rw [trunkNum_def, Finset.one_le_card]
    exact ⟨simpleTrunk C i, mem_nonemptyTrunks_iff.mpr ⟨IsTrunk.simpleTrunk C i,
      Finset.nonempty_iff_ne_empty.mpr (mt isTrivialNeuron_iff.mpr hnt)⟩⟩
  refine ⟨hdrop, ?_⟩
  rw [defect_def, defect_def, hdrop]
  split_ifs at hcard with hpair
  · left; have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨neuronRoot C i, hpair.1⟩
    rw [hcard]; exact ⟨by omega, rfl⟩
  · right; rw [hcard] at hleD ⊢; exact ⟨by omega, rfl⟩

/-- If `i` is not redundant in `C`, then `d(C) - 1 ≤ d(C^(i)) ≤ d(C)`. -/
theorem defect_coveredCode_bounds {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnr : ¬ IsRedundantNeuron C i) :
    defect C - 1 ≤ defect (coveredCode C i) ∧ defect (coveredCode C i) ≤ defect C := by
  by_cases hi : IsTrivialNeuron C i
  · rw [defect_coveredCode_of_isTrivial C i hi]; omega
  · rcases (bigrading_coveredCode hi hnr).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- Signed-integer form of Theorem 5.24 avoiding `ℕ` subtraction truncation at `0`: if `i` is not
redundant in `C`, then `(d(C) : ℤ) - 1 ≤ (d(C^(i)) : ℤ) ≤ (d(C) : ℤ)`. -/
theorem int_defect_coveredCode_bounds {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnr : ¬ IsRedundantNeuron C i) :
    (defect C : ℤ) - 1 ≤ (defect (coveredCode C i) : ℤ) ∧
      (defect (coveredCode C i) : ℤ) ≤ (defect C : ℤ) := by
  have ⟨h1, h2⟩ := defect_coveredCode_bounds hnr
  omega

/-- Any surjective code morphism `C → D` satisfies `d(D) ≤ d(C)`. -/
theorem defect_le_of_surjective {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) (hf : Function.Surjective f) : defect D ≤ defect C := by
  classical
  let img : Finset (NeuralCode n) := (nonemptyTrunks D).image f.preimage
  have himg_sub : img ⊆ nonemptyTrunks C := fun S hS ↦ by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hDT, d, hdT⟩ := mem_nonemptyTrunks_iff.mp hT
    obtain ⟨c, hc⟩ := hf ⟨d, hDT.subset hdT⟩
    exact mem_nonemptyTrunks_iff.mpr ⟨f.preimage_isTrunk' hDT,
      ⟨c.1, CodeMorphism.coe_mem_preimage_iff.mpr (by rw [hc]; exact hdT)⟩⟩
  have himg_inj : Set.InjOn f.preimage (nonemptyTrunks D : Set (NeuralCode r)) := fun _ hS _ hT ↦
    f.preimage_surjective_injective hf
      (mem_nonemptyTrunks_iff.mp hS).1.subset (mem_nonemptyTrunks_iff.mp hT).1.subset
  have himg_card : img.card = trunkNum D := by
    rw [trunkNum_def]; exact Finset.card_image_of_injOn himg_inj
  let A : Finset C := Finset.univ.filter (fun c : C ↦ trunk C c.1 ∈ img)
  let B : Finset C := Finset.univ.filter (fun c : C ↦ trunk C c.1 ∉ img)
  have hAB : A.card + B.card = C.card := by
    simpa only [Finset.card_univ, Fintype.card_coe] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset C))
        (p := fun c : C ↦ trunk C c.1 ∈ img)
  have hA_inj : Set.InjOn (fun c : C ↦ (f c).1) (A : Set C) := fun a ha b hb hfab ↦ by
    have hsub : ∀ x ∈ A, ∀ y : C, (f x).1 = (f y).1 → x.1 ⊆ y.1 := fun x hx y hxy ↦ by
      obtain ⟨T, _, hT⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2
      have hmx : x.1 ∈ f.preimage T := hT ▸ mem_trunk_iff.mpr ⟨x.2, Finset.Subset.rfl⟩
      have hmy : y.1 ∈ f.preimage T := CodeMorphism.coe_mem_preimage_iff.mpr
        (hxy ▸ CodeMorphism.coe_mem_preimage_iff.mp hmx)
      exact (mem_trunk_iff.mp (hT ▸ hmy)).2
    exact Subtype.ext (Finset.Subset.antisymm (hsub a ha b hfab) (hsub b hb a hfab.symm))
  have hA_card : A.card ≤ D.card :=
    Finset.card_le_card_of_injOn (fun c : C ↦ (f c).1) (fun c _ ↦ Finset.mem_coe.mpr (f c).2) hA_inj
  have hB_inj : Set.InjOn (fun c : C ↦ trunk C c.1) (B : Set C) := fun a _ b _ hab ↦
    Subtype.ext (trunk_injOn C a.2 b.2 hab)
  have hB_card : B.card ≤ (nonemptyTrunks C \ img).card :=
    Finset.card_le_card_of_injOn (fun c : C ↦ trunk C c.1) (fun c hc ↦
      Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
        ⟨trunk_mem_nonemptyTrunks c.2, (Finset.mem_filter.mp hc).2⟩)) hB_inj
  have hsdiff_card : (nonemptyTrunks C \ img).card + img.card = trunkNum C := by
    rw [trunkNum_def]; exact Finset.card_sdiff_add_card_eq_card himg_sub
  have htr_le := trunkNum_le_of_surjective f hf
  rw [defect_def, defect_def]; omega

/-- Defect is order-preserving on `PCode`: `D ≤ C → d(D) ≤ d(C)`. -/
theorem defect_le_of_codeLE {r n : ℕ} {D : NeuralCode r} {C : NeuralCode n} (h : CodeLE D C) :
    defect D ≤ defect C := by
  obtain ⟨f, hf⟩ := codeLE_iff.mp h
  exact defect_le_of_surjective f hf

/-- Any bijective code morphism is either an isomorphism or strictly decreases defect. -/
theorem isIso_or_defect_lt_of_bijective {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {f : CodeMorphism C D} (hf : Function.Bijective f) : f.IsIso ∨ defect D < defect C := by
  have hcard : C.card = D.card := by
    simpa only [Fintype.card_coe] using Fintype.card_of_bijective hf
  have htr_le := trunkNum_le_of_surjective f hf.2
  by_cases htr_eq : trunkNum C = trunkNum D
  · exact Or.inl (isIso_of_surjective_of_trunkNum_eq f hf.2 htr_eq)
  · right; have hleD := card_le_trunkNum D
    rw [defect_def, defect_def]; omega

/-- Every BMF is either an isomorphism or strictly decreases defect. -/
theorem isIso_or_defect_lt_of_isBMF {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {f : CodeMorphism C D} (hf : IsBMF f) : f.IsIso ∨ defect D < defect C := by
  obtain ⟨hf_surj, hf_adj⟩ := isBMF_iff.mp hf
  refine isIso_or_defect_lt_of_bijective ⟨fun c₁ c₂ hEq ↦ ?_, hf_surj⟩
  have h1 := hf_adj c₁; have h2 := hf_adj c₂
  rw [hEq] at h1; exact Subtype.ext (h1.symm.trans h2)

/-! ### Section 5.5: Galois connection between trunks and roots, and Erratum #5 -/

/-- Corrected trunk–root adjunction equivalence for `S ⊆ C`: `S ⊆ Tk_C(σ) ↔ σ ⊆ √S`. -/
theorem subset_trunk_iff_subset_codeRoot {n : ℕ} (C : NeuralCode n) (σ : Finset (Fin n))
    {S : NeuralCode n} (hS : S ⊆ C) : S ⊆ trunk C σ ↔ σ ⊆ codeRoot S := by
  simp only [Finset.subset_iff, mem_trunk_iff, mem_codeRoot_iff]
  exact ⟨fun h x hx c hc ↦ (h hc).2 hx, fun h c hc ↦ ⟨hS hc, fun x hx ↦ h hx c hc⟩⟩

/-- `σ ↦ Tk_C(σ)` and `S ↦ √S` form a Galois connection between `Finset (Fin n)` and the order
dual `(Finset C)ᵒᵈ`. -/
theorem galoisConnection_trunk_codeRoot {n : ℕ} (C : NeuralCode n) :
    GaloisConnection
      (fun σ : Finset (Fin n) ↦ OrderDual.toDual ((trunk C σ).subtype (· ∈ C)))
      (fun s : (Finset C)ᵒᵈ ↦ codeRoot ((OrderDual.ofDual s).image Subtype.val)) := by
  intro σ s
  change OrderDual.ofDual s ⊆ (trunk C σ).subtype (· ∈ C) ↔
    σ ⊆ codeRoot ((OrderDual.ofDual s).image Subtype.val)
  simp only [Finset.subset_iff, Finset.mem_subtype, mem_trunk_iff, mem_codeRoot_iff,
    Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h x hx c hc ↦ (h hc).2 hx, fun h c hc ↦ ⟨c.2, fun x hx ↦ h hx c hc⟩⟩

/-- When `d(C) = 0` (i.e. `C` is intersection-complete), `σ ↦ Tk_C(σ)` and `T ↦ √T` restrict to
mutual inverses between `C` and `T(C)`. -/
theorem codeRoot_trunk_invOn_of_defect_eq_zero {n : ℕ} {C : NeuralCode n} (hd : defect C = 0) :
    (∀ σ ∈ C, codeRoot (trunk C σ) = σ) ∧
      (∀ T ∈ nonemptyTrunks C, codeRoot T ∈ C ∧ trunk C (codeRoot T) = T) := by
  have hC := (defect_eq_zero_iff_isIntersectionComplete C).mp hd
  refine ⟨fun σ hσ ↦ (relRoot_def C σ).symm.trans (eq_relRoot_of_mem hσ).symm, fun T hT ↦ ?_⟩
  obtain ⟨hTD, hne⟩ := mem_nonemptyTrunks_iff.mp hT
  exact ⟨intersectionCompletion_subset Finset.Subset.rfl hC
      (mem_intersectionCompletion_iff.mpr ⟨T, hTD.subset, hne, rfl⟩),
    (trunk_codeRoot_eq_of_nonempty hTD hne).symm⟩

/-- Erratum #5 witness code `{{0}, {0, 1}} ⊆ 2^[2]`. -/
def galoisErratumCode : NeuralCode 2 := {{0}, {0, 1}}

theorem galoisErratumCode_def : galoisErratumCode = {{0}, {0, 1}} := by rw [galoisErratumCode]

@[simp] theorem mem_galoisErratumCode_iff {c : Finset (Fin 2)} :
    c ∈ galoisErratumCode ↔ c = {0} ∨ c = {0, 1} := by simp [galoisErratumCode]

/-- Erratum #5 witness: without dualizing `2^C` (and reversing the stated inclusion `Tk_C(σ) ⊆ S`),
both directions of `Tk_C(σ) ⊆ S ↔ σ ⊆ √S` and the un-dualized `GaloisConnection` fail on
`galoisErratumCode = {{0}, {0, 1}}`. -/
theorem not_galoisConnection_trunk_subset :
    (∃ S₁ ⊆ galoisErratumCode, ∃ σ₁ : Finset (Fin 2),
      trunk galoisErratumCode σ₁ ⊆ S₁ ∧ ¬ σ₁ ⊆ codeRoot S₁) ∧
    (∃ S₂ ⊆ galoisErratumCode, ∃ σ₂ : Finset (Fin 2),
      σ₂ ⊆ codeRoot S₂ ∧ ¬ trunk galoisErratumCode σ₂ ⊆ S₂) ∧
    ¬ GaloisConnection
      (fun σ : Finset (Fin 2) ↦ (trunk galoisErratumCode σ).subtype (· ∈ galoisErratumCode))
      (fun s : Finset galoisErratumCode ↦ codeRoot (s.image Subtype.val)) := by
  refine ⟨⟨galoisErratumCode, Finset.Subset.rfl, {1}, trunk_subset _ _, ?_⟩,
    ⟨{{0, 1}}, ?_, {0}, ?_, ?_⟩, ?_⟩
  · intro h
    have h1 := (mem_codeRoot_iff.mp (h (Finset.mem_singleton_self 1))) {0}
      (mem_galoisErratumCode_iff.mpr (Or.inl rfl))
    revert h1; decide
  · simp [galoisErratumCode]
  · intro x hx
    rw [Finset.mem_singleton] at hx; subst hx
    rw [mem_codeRoot_iff]; intro s hs
    rw [Finset.mem_singleton.mp hs]; decide
  · intro hsub
    have hmem : ({0} : Finset (Fin 2)) ∈ trunk galoisErratumCode {0} :=
      mem_trunk_iff.mpr ⟨mem_galoisErratumCode_iff.mpr (Or.inl rfl), Finset.Subset.rfl⟩
    have h0 := hsub hmem
    revert h0; decide
  · intro hgc
    have hle : (trunk galoisErratumCode {1}).subtype (· ∈ galoisErratumCode) ≤ Finset.univ :=
      Finset.subset_univ _
    have hsub := (hgc {1} Finset.univ).mp hle
    have h0 : ({0} : Finset (Fin 2)) ∈
        (Finset.univ : Finset galoisErratumCode).image Subtype.val :=
      Finset.mem_image.mpr ⟨⟨{0}, mem_galoisErratumCode_iff.mpr (Or.inl rfl)⟩,
        Finset.mem_univ _, rfl⟩
    have h1 := (mem_codeRoot_iff.mp (hsub (Finset.mem_singleton_self 1))) {0} h0
    revert h1; decide

end Papers.arxiv_2603_10837
