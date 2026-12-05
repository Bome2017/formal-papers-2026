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

public import Papers.arxiv_2603_10837.Defs

/-!
# Trunks, Roots, Morphisms, PCode, and Completions

API for trunks, generators, roots, Appendix A trunk lemmas, morphisms and isomorphisms of neural
codes, the trunk-number isomorphism criterion, the poset `PCode`, and intersection/union
completions, proved under standard Lean axioms.

## Main declarations

* `IsTrunk.empty`, `IsTrunk.self`, `IsTrunk.inter`, `isTrunk_iff_exists_trunkNat`: trunk closure.
* `codeRoot_isGreatest_trunkGens`, `rootsofintersections`,
  `simpleTrunk_inter_ne_iff_neuronRoot_ssubset`: maximal trunk generator and Appendix A
  root-intersection lemmas.
* `CodeMorphism.ofTrunks`, `CodeIso.symm`, `CodeIso.trans`, `trunk_insert_empty_codeLE`: morphism
  construction from trunks, isomorphism algebra, and `T ∪ {∅} ≤ C`.
* `trunkNum_le_of_surjective`, `isIso_of_surjective_of_trunkNum_eq`, `PCode`,
  `instPartialOrderPCode`: trunk monotonicity, trunk-number isomorphism theorem, and the partial
  order `PCode`.
* `isIntersectionComplete_intersectionCompletion`, `isUnionComplete_unionCompletion`: closure
  and minimality of intersection and union completions.

## Source correspondence

Corresponds to Section 2.2, Remark 2.2 (`rmk:pcode`), Section 4.1 (`lem:root`), and Appendix A
(`lem:rootsofintersections`, `lem:trunkrootcontainment`, `lem:misctrunks`) of `arXiv:2603.10837v1`.

## Formalization notes

Remark 2.2 (`rmk:pcode`) omits the boundary guard `T ≠ C ∨ ∅ ∈ C` needed for `T ∪ {∅} ≤ C`
(`trunk_insert_empty_codeLE` includes the exact sharp guard).
-/

public section

namespace Papers.arxiv_2603_10837

/-! ### Trunks, roots, and Appendix A trunk lemmas -/

@[simp] theorem trunk_empty {n : ℕ} (C : NeuralCode n) : trunk C ∅ = C := by ext; simp

theorem trunk_subset {n : ℕ} (C : NeuralCode n) (τ : Finset (Fin n)) : trunk C τ ⊆ C := by
  intro σ hσ; exact (mem_trunk_iff.mp hσ).1

theorem trunk_union {n : ℕ} (C : NeuralCode n) (σ τ : Finset (Fin n)) :
    trunk C (σ ∪ τ) = trunk C σ ∩ trunk C τ := by
  ext c; simp only [mem_trunk_iff, Finset.mem_inter, Finset.union_subset_iff]; tauto

theorem trunk_antitone {n : ℕ} (C : NeuralCode n) {σ τ : Finset (Fin n)} (h : σ ⊆ τ) :
    trunk C τ ⊆ trunk C σ :=
  fun _ hc ↦ mem_trunk_iff.mpr ⟨(mem_trunk_iff.mp hc).1, h.trans (mem_trunk_iff.mp hc).2⟩

theorem mem_trunk_iff_vecProd_bool {n : ℕ} {C : NeuralCode n} {τ σ : Finset (Fin n)} :
    σ ∈ trunk C τ ↔ σ ∈ C ∧ vecProd (codewordBoolVec σ) τ = 1 := by simp [mem_trunk_iff]

theorem mem_trunk_iff_vecProd_f2 {n : ℕ} {C : NeuralCode n} {τ σ : Finset (Fin n)} :
    σ ∈ trunk C τ ↔ σ ∈ C ∧ vecProd (codewordVec σ) τ = 1 := by
  rw [mem_trunk_iff, vecProd_codewordVec]; by_cases h : τ ⊆ σ <;> simp [h]

namespace IsTrunk

theorem empty {n : ℕ} (C : NeuralCode n) : IsTrunk C ∅ := isTrunk_iff.mpr (Or.inl rfl)

theorem self {n : ℕ} (C : NeuralCode n) : IsTrunk C C :=
  isTrunk_iff.mpr (Or.inr ⟨∅, (trunk_empty C).symm⟩)

theorem trunk {n : ℕ} (C : NeuralCode n) (τ : Finset (Fin n)) :
    IsTrunk C (Papers.arxiv_2603_10837.trunk C τ) := isTrunk_iff.mpr (Or.inr ⟨τ, rfl⟩)

theorem simpleTrunk {n : ℕ} (C : NeuralCode n) (i : Fin n) :
    IsTrunk C (Papers.arxiv_2603_10837.simpleTrunk C i) := by
  rw [simpleTrunk_def]; exact isTrunk_iff.mpr (Or.inr ⟨{i}, rfl⟩)

theorem subset {n : ℕ} {C T : NeuralCode n} (hT : IsTrunk C T) : T ⊆ C := by
  rcases isTrunk_iff.mp hT with rfl | ⟨τ, rfl⟩
  · exact Finset.empty_subset C
  · exact trunk_subset C τ

theorem inter {n : ℕ} {C S T : NeuralCode n} (hS : IsTrunk C S) (hT : IsTrunk C T) :
    IsTrunk C (S ∩ T) := by
  rcases isTrunk_iff.mp hS with rfl | ⟨σ, rfl⟩
  · simpa using empty C
  rcases isTrunk_iff.mp hT with rfl | ⟨τ, rfl⟩
  · simpa using empty C
  exact isTrunk_iff.mpr (Or.inr ⟨σ ∪ τ, (trunk_union C σ τ).symm⟩)

theorem exists_eq_trunk_of_nonempty {n : ℕ} {C T : NeuralCode n} (hT : IsTrunk C T)
    (hne : T.Nonempty) : ∃ τ : Finset (Fin n), T = Papers.arxiv_2603_10837.trunk C τ := by
  rcases isTrunk_iff.mp hT with rfl | h
  · exact absurd hne (by simp)
  · exact h

end IsTrunk

theorem isTrunk_iff_exists_trunkNat {n : ℕ} {C T : NeuralCode n} :
    IsTrunk C T ↔ ∃ τ : Finset ℕ, T = trunkNat C τ := by
  classical
  rw [isTrunk_iff]
  constructor
  · rintro (rfl | ⟨τ, rfl⟩)
    · refine ⟨{n}, ?_⟩; ext σ; simp [mem_trunkNat_iff]
    · refine ⟨τ.image Fin.val, ?_⟩
      ext σ; simp [mem_trunkNat_iff, mem_trunk_iff, Finset.subset_iff]
  · rintro ⟨τ, rfl⟩
    by_cases hbound : ∀ i ∈ τ, i < n
    · refine Or.inr ⟨Finset.univ.filter (fun i : Fin n ↦ i.1 ∈ τ), ?_⟩
      ext σ; simp only [mem_trunkNat_iff, mem_trunk_iff, Finset.mem_filter, Finset.subset_iff,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hσ, h⟩ ↦ ⟨hσ, fun x hx ↦ by obtain ⟨_, hm⟩ := h x.1 hx; exact hm⟩,
        fun ⟨hσ, h⟩ ↦ ⟨hσ, fun i hi ↦ ⟨hbound i hi, @h ⟨i, hbound i hi⟩ hi⟩⟩⟩
    · push Not at hbound; obtain ⟨i, hi, hge⟩ := hbound; refine Or.inl ?_
      ext σ; simp only [mem_trunkNat_iff, Finset.notMem_empty, iff_false, not_and]
      intro _ h; obtain ⟨hlt, _⟩ := h i hi; omega

@[simp] theorem codeRoot_empty {n : ℕ} :
    codeRoot (∅ : Finset (Finset (Fin n))) = Finset.univ := by ext; simp

@[simp] theorem codeRoot_singleton {n : ℕ} (σ : Finset (Fin n)) : codeRoot {σ} = σ := by ext; simp

theorem codeRoot_union {n : ℕ} (S T : Finset (Finset (Fin n))) :
    codeRoot (S ∪ T) = codeRoot S ∩ codeRoot T := by
  ext i; simp only [mem_codeRoot_iff, Finset.mem_union, Finset.mem_inter]
  exact ⟨fun h ↦ ⟨fun σ hσ ↦ h σ (Or.inl hσ), fun σ hσ ↦ h σ (Or.inr hσ)⟩,
    fun ⟨hS, hT⟩ σ hσ ↦ hσ.elim (hS σ) (hT σ)⟩

theorem codeRoot_antitone {n : ℕ} {S T : Finset (Finset (Fin n))} (h : S ⊆ T) :
    codeRoot T ⊆ codeRoot S :=
  fun _ hi ↦ mem_codeRoot_iff.mpr fun σ hσ ↦ (mem_codeRoot_iff.mp hi) σ (h hσ)

/-- Every set `σ` is contained in its relative root `relRoot C σ`. -/
theorem subset_relRoot {n : ℕ} (C : NeuralCode n) (σ : Finset (Fin n)) : σ ⊆ relRoot C σ :=
  fun _ hi ↦ (relRoot_def C σ).symm ▸ mem_codeRoot_iff.mpr fun _ hτ ↦ (mem_trunk_iff.mp hτ).2 hi

/-- Any nonempty trunk `T` of `C` is generated by its root `codeRoot T`. -/
theorem trunk_codeRoot_eq_of_nonempty {n : ℕ} {C T : NeuralCode n} (hT : IsTrunk C T)
    (hne : T.Nonempty) : T = trunk C (codeRoot T) := by
  obtain ⟨σ, rfl⟩ := hT.exists_eq_trunk_of_nonempty hne
  ext c; exact ⟨fun hc ↦ mem_trunk_iff.mpr ⟨(mem_trunk_iff.mp hc).1,
      fun _ hi ↦ (mem_codeRoot_iff.mp hi) c hc⟩,
    fun hc ↦ mem_trunk_iff.mpr ⟨(mem_trunk_iff.mp hc).1,
      ((relRoot_def C σ) ▸ subset_relRoot C σ).trans (mem_trunk_iff.mp hc).2⟩⟩

/-- Any codeword `σ ∈ C` equals its own relative root `relRoot C σ`. -/
theorem eq_relRoot_of_mem {n : ℕ} {C : NeuralCode n} {σ : Finset (Fin n)} (hσ : σ ∈ C) :
    σ = relRoot C σ :=
  Finset.Subset.antisymm (subset_relRoot C σ)
    (fun _ hi ↦ (mem_codeRoot_iff.mp (relRoot_def C σ ▸ hi)) σ
      (mem_trunk_iff.mpr ⟨hσ, Finset.Subset.rfl⟩))

theorem codeRoot_mem_trunkGens {n : ℕ} {C T : NeuralCode n} (hT : IsTrunk C T)
    (hne : T.Nonempty) : codeRoot T ∈ trunkGens C T :=
  (mem_trunkGens_iff hne).mpr (trunk_codeRoot_eq_of_nonempty hT hne)

theorem subset_codeRoot_of_mem_trunkGens {n : ℕ} {C T : NeuralCode n} {τ' : Finset (Fin n)}
    (hτ' : τ' ∈ trunkGens C T) : τ' ⊆ codeRoot T := by
  by_cases hne : T.Nonempty
  · rw [mem_trunkGens_iff hne] at hτ'
    exact fun _ hi ↦ mem_codeRoot_iff.mpr fun _ hα ↦ (mem_trunk_iff.mp (hτ' ▸ hα)).2 hi
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hτ'; simp at hτ'

/-- For a nonempty trunk `T` of `C`, `codeRoot T` is the greatest element of `trunkGens C T`. -/
theorem codeRoot_isGreatest_trunkGens {n : ℕ} {C T : NeuralCode n} (hT : IsTrunk C T)
    (hne : T.Nonempty) : IsGreatest (trunkGens C T : Set (Finset (Fin n))) (codeRoot T) :=
  ⟨codeRoot_mem_trunkGens hT hne, fun _ hτ' ↦ subset_codeRoot_of_mem_trunkGens hτ'⟩

theorem codeRoot_inter_subset_union {n : ℕ} (S T : Finset (Finset (Fin n))) :
    codeRoot S ∩ codeRoot T ⊆ codeRoot S ∪ codeRoot T :=
  Finset.inter_subset_left.trans Finset.subset_union_left

theorem codeRoot_union_subset_codeRoot_inter {n : ℕ} (S T : Finset (Finset (Fin n))) :
    codeRoot S ∪ codeRoot T ⊆ codeRoot (S ∩ T) := fun _ hi ↦ mem_codeRoot_iff.mpr fun σ hσ ↦
  (Finset.mem_union.mp hi).elim (fun hS ↦ (mem_codeRoot_iff.mp hS) σ (Finset.mem_inter.mp hσ).1)
    (fun hT ↦ (mem_codeRoot_iff.mp hT) σ (Finset.mem_inter.mp hσ).2)

/-- Inclusion chain `√S ∩ √T ⊆ √S ∪ √T ⊆ √(S ∩ T)` for roots of trunks. -/
theorem rootsofintersections {n : ℕ} (S T : Finset (Finset (Fin n))) :
    codeRoot S ∩ codeRoot T ⊆ codeRoot S ∪ codeRoot T ∧
      codeRoot S ∪ codeRoot T ⊆ codeRoot (S ∩ T) :=
  ⟨codeRoot_inter_subset_union S T, codeRoot_union_subset_codeRoot_inter S T⟩

theorem simpleTrunk_inter_eq_iff_neuronRoot_eq {n : ℕ} (C : NeuralCode n) (i j : Fin n) :
    simpleTrunk C i ∩ simpleTrunk C j = simpleTrunk C i ↔ neuronRoot C i = relRoot C {i, j} := by
  have hinter : simpleTrunk C i ∩ simpleTrunk C j = trunk C {i, j} := by
    rw [simpleTrunk_def, simpleTrunk_def, ← trunk_union]; congr 1
  rw [hinter]
  refine ⟨fun heq ↦ by rw [neuronRoot_def, relRoot_def, ← heq], fun hroot ↦ ?_⟩
  by_cases hne : (trunk C {i, j}).Nonempty
  · have hne_i : (simpleTrunk C i).Nonempty := hne.mono (hinter ▸ Finset.inter_subset_left)
    rw [trunk_codeRoot_eq_of_nonempty (IsTrunk.trunk C {i, j}) hne,
      trunk_codeRoot_eq_of_nonempty (IsTrunk.simpleTrunk C i) hne_i]
    rw [← relRoot_def, ← neuronRoot_def, hroot]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    by_cases hne_i : (simpleTrunk C i).Nonempty
    · obtain ⟨c, hc⟩ := hne_i
      have h1 : relRoot C {i, j} = Finset.univ := by simp [relRoot_def, hne]
      have hcu : c = Finset.univ := by
        rw [← Finset.univ_subset_iff, ← h1, ← hroot, neuronRoot_def]
        exact fun _ hx ↦ (mem_codeRoot_iff.mp hx) c hc
      have hmem : c ∈ trunk C {i, j} :=
        mem_trunk_iff.mpr ⟨(mem_simpleTrunk_iff.mp hc).1, hcu ▸ Finset.subset_univ _⟩
      rw [hne] at hmem; simp at hmem
    · rw [Finset.not_nonempty_iff_eq_empty] at hne_i; rw [hne, hne_i]

/-- Strict containment of intersections of simple trunks equals strict root inclusion. -/
theorem simpleTrunk_inter_ne_iff_neuronRoot_ssubset {n : ℕ} (C : NeuralCode n) (i j : Fin n) :
    simpleTrunk C i ∩ simpleTrunk C j ≠ simpleTrunk C i ↔ neuronRoot C i ⊂ relRoot C {i, j} := by
  have hinter : simpleTrunk C i ∩ simpleTrunk C j = trunk C {i, j} := by
    rw [simpleTrunk_def, simpleTrunk_def, ← trunk_union]; congr 1
  have hsub : neuronRoot C i ⊆ relRoot C {i, j} := by
    rw [neuronRoot_def, relRoot_def, ← hinter]
    exact codeRoot_antitone Finset.inter_subset_left
  rw [ssubset_iff_subset_ne, and_iff_right hsub, ne_eq, ne_eq,
    simpleTrunk_inter_eq_iff_neuronRoot_eq]

/-! ### Morphisms, isomorphisms, trunk number, and PCode -/

namespace CodeMorphism

@[ext] theorem ext {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {f g : CodeMorphism C D} (h : ∀ c : C, f c = g c) : f = g := by
  rcases f with ⟨f, hf⟩; rcases g with ⟨g, hg⟩
  have hfun : f = g := funext h; subst hfun; rfl

theorem coe_mem_preimage_iff {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {f : CodeMorphism C D} {S : NeuralCode r} {c : C} :
    c.1 ∈ f.preimage S ↔ (f c).1 ∈ S := by simp [mem_preimage_iff, c.2]

theorem preimage_subset {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) (S : NeuralCode r) : f.preimage S ⊆ C := by
  intro c hc; exact (mem_preimage_iff.mp hc).1

@[simp] theorem preimage_empty {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) : f.preimage ∅ = ∅ := by ext; simp

@[simp] theorem preimage_self {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) : f.preimage D = C := by
  ext c; simp only [mem_preimage_iff]; exact ⟨fun ⟨hc, _⟩ ↦ hc, fun hc ↦ ⟨hc, (f ⟨c, hc⟩).2⟩⟩

theorem preimage_inter {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) (S T : NeuralCode r) :
    f.preimage (S ∩ T) = f.preimage S ∩ f.preimage T := by
  ext c; simp only [mem_preimage_iff, Finset.mem_inter]
  exact ⟨fun ⟨hc, hS, hT⟩ ↦ ⟨⟨hc, hS⟩, ⟨hc, hT⟩⟩, fun ⟨⟨hc, hS⟩, ⟨_, hT⟩⟩ ↦ ⟨hc, hS, hT⟩⟩

theorem preimage_mono {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) {S T : NeuralCode r} (h : S ⊆ T) : f.preimage S ⊆ f.preimage T :=
  fun _ hc ↦ mem_preimage_iff.mpr ⟨(mem_preimage_iff.mp hc).1, h (mem_preimage_iff.mp hc).2⟩

theorem preimage_isTrunk' {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) {T : NeuralCode r} (hT : IsTrunk D T) : IsTrunk C (f.preimage T) := by
  rw [show f.preimage T = C.filter (fun c ↦ ∃ hc : c ∈ C, (f.toFun ⟨c, hc⟩).1 ∈ T) from by
    ext c; simp [mem_preimage_iff]]
  exact f.preimage_isTrunk T hT

theorem preimage_simpleTrunk_isTrunk {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) (j : Fin r) : IsTrunk C (f.preimage (simpleTrunk D j)) :=
  f.preimage_isTrunk' (IsTrunk.simpleTrunk D j)

theorem preimage_surjective_injective {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {f : CodeMorphism C D} (hf : Function.Surjective f) {S T : NeuralCode r}
    (hS : S ⊆ D) (hT : T ⊆ D) (h : f.preimage S = f.preimage T) : S = T := by
  ext d; constructor
  · intro hd; obtain ⟨c, hc⟩ := hf ⟨d, hS hd⟩
    have hcS : c.1 ∈ f.preimage T := h ▸ coe_mem_preimage_iff.mpr (by rw [hc]; exact hd)
    rwa [coe_mem_preimage_iff, hc] at hcS
  · intro hd; obtain ⟨c, hc⟩ := hf ⟨d, hT hd⟩
    have hcT : c.1 ∈ f.preimage S := h.symm ▸ coe_mem_preimage_iff.mpr (by rw [hc]; exact hd)
    rwa [coe_mem_preimage_iff, hc] at hcT

theorem apply_eq_filter {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) (c : C) :
    (f c).1 = Finset.univ.filter (fun j ↦ c.1 ∈ f.preimage (simpleTrunk D j)) := by
  ext j; simp [(f c).2]

/-- Identity morphism on a neural code. -/
def id {n : ℕ} (C : NeuralCode n) : CodeMorphism C C where
  toFun c := c
  preimage_isTrunk T hT := by
    have heq : C.filter (fun c ↦ ∃ hc : c ∈ C, (⟨c, hc⟩ : C).1 ∈ T) = T := by
      ext c; simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hT.subset h, hT.subset h, h⟩⟩
    dsimp only; rw [heq]; exact hT

@[simp] theorem id_apply {n : ℕ} (C : NeuralCode n) (c : C) : id C c = c := by rw [id]

@[simp] theorem preimage_id {n : ℕ} (C : NeuralCode n) {S : NeuralCode n} (hS : S ⊆ C) :
    (id C).preimage S = S := by
  ext c; simp only [mem_preimage_iff, id_apply]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hS h, h⟩⟩

/-- Composition of morphisms of neural codes. -/
def comp {n r k : ℕ} {C : NeuralCode n} {D : NeuralCode r} {E : NeuralCode k}
    (g : CodeMorphism D E) (f : CodeMorphism C D) : CodeMorphism C E where
  toFun c := g (f c)
  preimage_isTrunk T hT := by
    have heq : C.filter (fun c ↦ ∃ hc : c ∈ C, (g (f ⟨c, hc⟩)).1 ∈ T) =
        f.preimage (g.preimage T) := by
      ext c; simp only [Finset.mem_filter, mem_preimage_iff]
      exact ⟨fun ⟨hc, _, hg⟩ ↦ ⟨hc, (f ⟨c, hc⟩).2, hg⟩, fun ⟨hc, _, hg⟩ ↦ ⟨hc, hc, hg⟩⟩
    rw [heq]; exact f.preimage_isTrunk' (g.preimage_isTrunk' hT)

@[simp] theorem comp_apply {n r k : ℕ} {C : NeuralCode n} {D : NeuralCode r} {E : NeuralCode k}
    (g : CodeMorphism D E) (f : CodeMorphism C D) (c : C) : comp g f c = g (f c) := by rw [comp]

@[simp] theorem preimage_comp {n r k : ℕ} {C : NeuralCode n} {D : NeuralCode r} {E : NeuralCode k}
    (g : CodeMorphism D E) (f : CodeMorphism C D) (S : NeuralCode k) :
    (comp g f).preimage S = f.preimage (g.preimage S) := by
  ext c; simp only [mem_preimage_iff, comp_apply]
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, (f ⟨c, hc⟩).2, h⟩, fun ⟨hc, _, h⟩ ↦ ⟨hc, h⟩⟩

theorem isTrunk_preimage_iff_simpleTrunk {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (g : C → D) :
    (∀ T : NeuralCode r, IsTrunk D T →
      IsTrunk C (C.filter (fun c ↦ ∃ hc : c ∈ C, (g ⟨c, hc⟩).1 ∈ T))) ↔
    (∀ j : Fin r, IsTrunk C (C.filter (fun c ↦ ∃ hc : c ∈ C,
      (g ⟨c, hc⟩).1 ∈ simpleTrunk D j))) := by
  classical
  refine ⟨fun h j ↦ h _ (IsTrunk.simpleTrunk D j), fun hj T hT ↦ ?_⟩
  rcases isTrunk_iff.mp hT with rfl | ⟨τ, rfl⟩
  · have : C.filter (fun c ↦ ∃ hc : c ∈ C, (g ⟨c, hc⟩).1 ∈ (∅ : NeuralCode r)) = ∅ := by
      ext c; simp
    rw [this]; exact IsTrunk.empty C
  induction τ using Finset.induction_on with
  | empty =>
    have heq : C.filter (fun c ↦ ∃ hc : c ∈ C, (g ⟨c, hc⟩).1 ∈ trunk D ∅) = C := by
      ext c; simp only [Finset.mem_filter, trunk_empty]
      exact ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, hc, (g ⟨c, hc⟩).2⟩⟩
    rw [heq]; exact IsTrunk.self C
  | @insert a s _ ih =>
    have heq : C.filter (fun c ↦ ∃ hc : c ∈ C, (g ⟨c, hc⟩).1 ∈ trunk D (insert a s)) =
        C.filter (fun c ↦ ∃ hc : c ∈ C, (g ⟨c, hc⟩).1 ∈ simpleTrunk D a) ∩
        C.filter (fun c ↦ ∃ hc : c ∈ C, (g ⟨c, hc⟩).1 ∈ trunk D s) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_inter, mem_trunk_iff, mem_simpleTrunk_iff,
        Finset.insert_subset_iff]
      exact ⟨fun ⟨hc, _, hD, ha, hs⟩ ↦ ⟨⟨hc, hc, hD, ha⟩, ⟨hc, hc, hD, hs⟩⟩,
        fun ⟨⟨hc, _, hD, ha⟩, ⟨_, _, _, hs⟩⟩ ↦ ⟨hc, hc, hD, ha, hs⟩⟩
    rw [heq]; exact (hj a).inter (ih (IsTrunk.trunk D s))

/-- Construct a morphism `C → D` from a tuple of trunks `(T₁, …, Tᵣ)` of `C`. -/
def ofTrunks {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (T : Fin r → NeuralCode n) (hT : ∀ j, IsTrunk C (T j))
    (hmem : ∀ c ∈ C, Finset.univ.filter (fun j ↦ c ∈ T j) ∈ D) : CodeMorphism C D :=
  let g : C → D := fun c ↦ ⟨Finset.univ.filter (fun j ↦ c.1 ∈ T j), hmem c.1 c.2⟩
  have hg : ∀ T' : NeuralCode r, IsTrunk D T' →
      IsTrunk C (C.filter (fun c ↦ ∃ hc : c ∈ C, (g ⟨c, hc⟩).1 ∈ T')) := by
    rw [isTrunk_preimage_iff_simpleTrunk g]; intro j
    have heq : C.filter (fun c ↦ ∃ hc : c ∈ C, (g ⟨c, hc⟩).1 ∈ simpleTrunk D j) = T j := by
      ext c; simp only [Finset.mem_filter, mem_simpleTrunk_iff, g, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, _, _, h⟩ ↦ h,
        fun h ↦ ⟨(hT j).subset h, (hT j).subset h, hmem c ((hT j).subset h), h⟩⟩
    rw [heq]; exact hT j
  ⟨g, hg⟩

@[simp] theorem ofTrunks_apply {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (T : Fin r → NeuralCode n) (hT : ∀ j, IsTrunk C (T j))
    (hmem : ∀ c ∈ C, Finset.univ.filter (fun j ↦ c ∈ T j) ∈ D) (c : C) :
    (ofTrunks T hT hmem c).1 = Finset.univ.filter (fun j ↦ c.1 ∈ T j) := by rw [ofTrunks]

@[simp] theorem ofTrunks_preimage_simpleTrunk {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (T : Fin r → NeuralCode n) (hT : ∀ j, IsTrunk C (T j))
    (hmem : ∀ c ∈ C, Finset.univ.filter (fun j ↦ c ∈ T j) ∈ D) (j : Fin r) :
    (ofTrunks T hT hmem).preimage (simpleTrunk D j) = T j := by
  ext c
  simp only [mem_preimage_iff, mem_simpleTrunk_iff, ofTrunks_apply, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨(hT j).subset h, hmem c ((hT j).subset h), h⟩⟩

/-- Equivalence between code morphisms `C → D` and tuples of trunks `(T₁, …, Tᵣ)` of `C`
whose membership vectors belong to `D`. -/
def codeMorphismEquivTrunkTuple {n r : ℕ} (C : NeuralCode n) (D : NeuralCode r) :
    CodeMorphism C D ≃
      {T : Fin r → NeuralCode n // (∀ j, IsTrunk C (T j)) ∧
        ∀ c ∈ C, Finset.univ.filter (fun j ↦ c ∈ T j) ∈ D} where
  toFun f := ⟨fun j ↦ f.preimage (simpleTrunk D j),
    fun j ↦ f.preimage_simpleTrunk_isTrunk j,
    fun c hc ↦ by
      have h := apply_eq_filter f ⟨c, hc⟩
      rw [← h]
      exact (f ⟨c, hc⟩).2⟩
  invFun T := ofTrunks T.1 T.2.1 T.2.2
  left_inv f := CodeMorphism.ext fun c ↦ Subtype.ext (by
    dsimp only
    rw [ofTrunks_apply, apply_eq_filter])
  right_inv T := by
    ext j c
    simp [ofTrunks_preimage_simpleTrunk]

@[simp] theorem codeMorphismEquivTrunkTuple_apply {n r : ℕ} (C : NeuralCode n) (D : NeuralCode r)
    (f : CodeMorphism C D) (j : Fin r) :
    (codeMorphismEquivTrunkTuple C D f).1 j = f.preimage (simpleTrunk D j) := by
  rw [codeMorphismEquivTrunkTuple]; rfl

@[simp] theorem codeMorphismEquivTrunkTuple_symm_apply {n r : ℕ} (C : NeuralCode n)
    (D : NeuralCode r)
    (T : {T : Fin r → NeuralCode n // (∀ j, IsTrunk C (T j)) ∧
      ∀ c ∈ C, Finset.univ.filter (fun j ↦ c ∈ T j) ∈ D}) :
    (codeMorphismEquivTrunkTuple C D).symm T = ofTrunks T.1 T.2.1 T.2.2 := by
  rw [codeMorphismEquivTrunkTuple]; rfl

/-- Predicate asserting that `f : CodeMorphism C D` has a morphism inverse. -/
def IsIso {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r} (f : CodeMorphism C D) : Prop :=
  ∃ g : CodeMorphism D C, (∀ c : C, g (f c) = c) ∧ (∀ d : D, f (g d) = d)

/-- A morphism of codes is an isomorphism if and only if it is bijective and admits a morphism
inverse. -/
theorem isIso_iff_bijective_and_inv {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) :
    f.IsIso ↔ Function.Bijective f ∧ ∃ g : CodeMorphism D C, ∀ c : C, g (f c) = c := by
  refine ⟨fun ⟨g, hleft, hright⟩ ↦ ⟨⟨fun c₁ c₂ h ↦ by
      simpa [hleft] using congrArg g h, fun d ↦ ⟨g d, hright d⟩⟩, ⟨g, hleft⟩⟩,
    fun ⟨hf, g, hleft⟩ ↦ ⟨g, hleft, fun d ↦ ?_⟩⟩
  obtain ⟨c, rfl⟩ := hf.2 d
  rw [hleft c]

/-- The image code `f(C) ⊆ D` of a code morphism `f : C → D`. -/
def imageCode {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r} (f : CodeMorphism C D) :
    NeuralCode r :=
  Finset.univ.image (fun c : C ↦ (f c).1)

@[simp] theorem mem_imageCode_iff {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {f : CodeMorphism C D} {d : Finset (Fin r)} :
    d ∈ f.imageCode ↔ ∃ c : C, (f c).1 = d := by
  simp [imageCode]

theorem imageCode_subset {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) : f.imageCode ⊆ D := by
  intro d hd
  obtain ⟨c, rfl⟩ := mem_imageCode_iff.mp hd
  exact (f c).2

theorem preimage_simpleTrunk_nonempty_iff_not_isTrivialNeuron {n r : ℕ}
    {C : NeuralCode n} {D : NeuralCode r} (f : CodeMorphism C D) (j : Fin r) :
    (f.preimage (simpleTrunk D j)).Nonempty ↔ ¬ IsTrivialNeuron f.imageCode j := by
  rw [isTrivialNeuron_iff, Finset.nonempty_iff_ne_empty, not_iff_not]
  constructor
  · intro he
    ext d
    simp only [mem_simpleTrunk_iff, mem_imageCode_iff, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨c, rfl⟩ hj
    have hmem : c.1 ∈ f.preimage (simpleTrunk D j) :=
      coe_mem_preimage_iff.mpr (mem_simpleTrunk_iff.mpr ⟨(f c).2, hj⟩)
    rw [he] at hmem
    exact Finset.notMem_empty _ hmem
  · intro he
    ext c
    simp only [mem_preimage_iff, mem_simpleTrunk_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hc, _, hj⟩
    have hmem : (f ⟨c, hc⟩).1 ∈ simpleTrunk f.imageCode j :=
      mem_simpleTrunk_iff.mpr ⟨mem_imageCode_iff.mpr ⟨⟨c, hc⟩, rfl⟩, hj⟩
    rw [he] at hmem
    exact Finset.notMem_empty _ hmem

end CodeMorphism

namespace CodeIso

/-- Identity isomorphism on a neural code. -/
def refl {n : ℕ} (C : NeuralCode n) : CodeIso C C :=
  ⟨CodeMorphism.id C, CodeMorphism.id C, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem refl_apply {n : ℕ} (C : NeuralCode n) (c : C) : refl C c = c := by
  rw [refl]; exact CodeMorphism.id_apply C c

/-- Symmetry of code isomorphism. -/
def symm {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r} (e : CodeIso C D) : CodeIso D C :=
  ⟨e.invMorphism, e.toMorphism, e.right_inv, e.left_inv⟩

@[simp] theorem symm_toMorphism {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (e : CodeIso C D) : e.symm.toMorphism = e.invMorphism := by rw [symm]

@[simp] theorem symm_invMorphism {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (e : CodeIso C D) : e.symm.invMorphism = e.toMorphism := by rw [symm]

/-- Transitivity (composition) of code isomorphisms. -/
def trans {n r k : ℕ} {C : NeuralCode n} {D : NeuralCode r} {E : NeuralCode k}
    (e₁ : CodeIso C D) (e₂ : CodeIso D E) : CodeIso C E :=
  ⟨e₂.toMorphism.comp e₁.toMorphism, e₁.invMorphism.comp e₂.invMorphism,
   fun c ↦ by simp [e₂.left_inv, e₁.left_inv], fun d ↦ by simp [e₁.right_inv, e₂.right_inv]⟩

@[simp] theorem trans_toMorphism {n r k : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {E : NeuralCode k} (e₁ : CodeIso C D) (e₂ : CodeIso D E) :
    (e₁.trans e₂).toMorphism = e₂.toMorphism.comp e₁.toMorphism := by rw [trans]

@[simp] theorem trans_invMorphism {n r k : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {E : NeuralCode k} (e₁ : CodeIso C D) (e₂ : CodeIso D E) :
    (e₁.trans e₂).invMorphism = e₁.invMorphism.comp e₂.invMorphism := by rw [trans]

theorem trans_apply {n r k : ℕ} {C : NeuralCode n} {D : NeuralCode r} {E : NeuralCode k}
    (e₁ : CodeIso C D) (e₂ : CodeIso D E) (c : C) : (e₁.trans e₂) c = e₂ (e₁ c) := by
  rw [trans]; exact CodeMorphism.comp_apply e₂.toMorphism e₁.toMorphism c

theorem bijective {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r} (e : CodeIso C D) :
    Function.Bijective e :=
  ⟨fun _ _ h ↦ by simpa [e.left_inv] using congrArg e.invMorphism h,
   fun d ↦ ⟨e.invMorphism d, e.right_inv d⟩⟩

theorem card_eq {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r} (e : CodeIso C D) :
    C.card = D.card := by simpa using Fintype.card_of_bijective e.bijective

theorem preimage_inv_preimage {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r} (e : CodeIso C D)
    {S : NeuralCode r} (hS : S ⊆ D) : e.invMorphism.preimage (e.toMorphism.preimage S) = S := by
  ext d; simp only [CodeMorphism.mem_preimage_iff]; constructor
  · rintro ⟨hd, _, hmem⟩
    have h := congrArg Subtype.val (e.right_inv ⟨d, hd⟩)
    change (e.toMorphism (e.invMorphism ⟨d, hd⟩)).1 = d at h; rwa [h] at hmem
  · intro hdS; refine ⟨hS hdS, (e.invMorphism ⟨d, hS hdS⟩).2, ?_⟩
    have h := congrArg Subtype.val (e.right_inv ⟨d, hS hdS⟩)
    change (e.toMorphism (e.invMorphism ⟨d, hS hdS⟩)).1 = d at h; simpa [h] using hdS

theorem inv_preimage_preimage {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r} (e : CodeIso C D)
    {S : NeuralCode n} (hS : S ⊆ C) : e.toMorphism.preimage (e.invMorphism.preimage S) = S :=
  e.symm.preimage_inv_preimage hS

end CodeIso

theorem CodesIso.refl {n : ℕ} (C : NeuralCode n) : CodesIso C C :=
  codesIso_iff.mpr ⟨CodeIso.refl C⟩

theorem CodesIso.symm {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r} (h : CodesIso C D) :
    CodesIso D C := codesIso_iff.mpr ⟨(codesIso_iff.mp h).some.symm⟩

theorem CodesIso.trans {n r k : ℕ} {C : NeuralCode n} {D : NeuralCode r} {E : NeuralCode k}
    (h₁ : CodesIso C D) (h₂ : CodesIso D E) : CodesIso C E :=
  codesIso_iff.mpr ⟨(codesIso_iff.mp h₁).some.trans (codesIso_iff.mp h₂).some⟩

theorem CodeLE.refl {n : ℕ} (C : NeuralCode n) : CodeLE C C :=
  codeLE_iff.mpr ⟨CodeMorphism.id C, fun c ↦ ⟨c, rfl⟩⟩

theorem CodeLE.trans {k r n : ℕ} {E : NeuralCode k} {D : NeuralCode r} {C : NeuralCode n}
    (h₁ : CodeLE E D) (h₂ : CodeLE D C) : CodeLE E C := by
  obtain ⟨g, hg⟩ := codeLE_iff.mp h₁; obtain ⟨f, hf⟩ := codeLE_iff.mp h₂
  exact codeLE_iff.mpr ⟨g.comp f, hg.comp hf⟩

/-- For any trunk `T` of `C` with `T ≠ C ∨ ∅ ∈ C`, `insert ∅ T ≤ C` in the code preorder. -/
theorem trunk_insert_empty_codeLE {n : ℕ} (C T : NeuralCode n) (hT : IsTrunk C T)
    (hne : T ≠ C ∨ (∅ : Finset (Fin n)) ∈ C) : CodeLE (insert ∅ T) C := by
  classical
  let D : NeuralCode n := insert ∅ T
  let g : C → D := fun c ↦
    if hc : c.1 ∈ T then ⟨c.1, Finset.mem_insert_of_mem hc⟩ else ⟨∅, Finset.mem_insert_self _ _⟩
  have hm : ∀ j : Fin n, IsTrunk C (C.filter (fun c ↦ ∃ hc : c ∈ C,
      (g ⟨c, hc⟩).1 ∈ simpleTrunk D j)) := fun j ↦ by
    have heq : C.filter (fun c ↦ ∃ hc : c ∈ C, (g ⟨c, hc⟩).1 ∈ simpleTrunk D j) =
        T ∩ simpleTrunk C j := by
      ext c; simp only [Finset.mem_filter, Finset.mem_inter, mem_simpleTrunk_iff]; constructor
      · rintro ⟨hc, _, _, hj⟩; dsimp [g] at hj; split_ifs at hj with hcT
        · exact ⟨hcT, hc, hj⟩
        · simp at hj
      · rintro ⟨hcT, hcC, hj⟩; exact ⟨hcC, hcC, by simp [D, g, hcT, hj]⟩
    rw [heq]; exact hT.inter (IsTrunk.simpleTrunk C j)
  refine codeLE_iff.mpr ⟨⟨g, (CodeMorphism.isTrunk_preimage_iff_simpleTrunk g).mpr hm⟩, ?_⟩
  rintro ⟨d, hd⟩; rcases Finset.mem_insert.mp hd with rfl | hdT
  · by_cases h0 : (∅ : Finset (Fin n)) ∈ T
    · exact ⟨⟨∅, hT.subset h0⟩, Subtype.ext (by simp [g, h0])⟩
    · rcases hne with hTC | hC0
      · have hdiff : (C \ T).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
          exact fun hsub ↦ hTC (Finset.Subset.antisymm hT.subset hsub)
        obtain ⟨c, hc⟩ := hdiff; rw [Finset.mem_sdiff] at hc
        exact ⟨⟨c, hc.1⟩, Subtype.ext (by simp [g, hc.2])⟩
      · exact ⟨⟨∅, hC0⟩, Subtype.ext (by simp [g, h0])⟩
  · exact ⟨⟨d, hT.subset hdT⟩, Subtype.ext (by simp [g, hdT])⟩

/-- Counterexample when `T = C` and `∅ ∉ C`: `insert ∅ C` has one more codeword than `C`,
so `¬ CodeLE (insert ∅ C) C`. -/
theorem not_codeLE_insert_empty_self :
    let C : NeuralCode 1 := {{0}}
    IsTrunk C C ∧ (∅ : Finset (Fin 1)) ∉ C ∧ ¬ CodeLE (insert ∅ C) C := by
  refine ⟨IsTrunk.self _, by decide, ?_⟩
  intro hle
  obtain ⟨f, hf⟩ := codeLE_iff.mp hle
  have hcard := Fintype.card_le_of_surjective f hf
  simp only [Fintype.card_coe] at hcard
  exact absurd hcard (by decide)

/-- Sharp characterization of when `insert ∅ T ≤ C` for a trunk `T` of `C`. -/
theorem codeLE_insert_empty_iff {n : ℕ} {C T : NeuralCode n} (hT : IsTrunk C T) :
    CodeLE (insert ∅ T) C ↔ T ≠ C ∨ (∅ : Finset (Fin n)) ∈ C := by
  refine ⟨fun hle ↦ ?_, trunk_insert_empty_codeLE C T hT⟩
  by_cases hTC : T = C
  · right
    subst hTC
    by_contra h0
    obtain ⟨f, hf⟩ := codeLE_iff.mp hle
    have hcard := Fintype.card_le_of_surjective f hf
    simp only [Fintype.card_coe, Finset.card_insert_of_notMem h0] at hcard
    omega
  · exact Or.inl hTC

/-- Non-degenerate joint-hypothesis witness on `Fin 2` for `trunk_insert_empty_codeLE` where
`T ≠ C` and `∅ ∉ C`. -/
theorem trunk_insert_empty_codeLE_witness :
    let C : NeuralCode 2 := {{0}, {0, 1}}
    let T : NeuralCode 2 := {{0, 1}}
    IsTrunk C T ∧ T ≠ C ∧ (∅ : Finset (Fin 2)) ∉ C ∧ CodeLE (insert ∅ T) C := by
  intro C T
  have hT : IsTrunk C T := by
    refine isTrunk_iff.mpr (Or.inr ⟨{1}, ?_⟩)
    ext σ
    simp only [T, C, Finset.mem_singleton, mem_trunk_iff, Finset.mem_insert]
    constructor
    · rintro rfl; exact ⟨Or.inr rfl, by decide⟩
    · rintro ⟨rfl | rfl, h1⟩
      · exact absurd h1 (by decide)
      · rfl
  have hne : T ≠ C := by decide
  have h0 : (∅ : Finset (Fin 2)) ∉ C := by decide
  exact ⟨hT, hne, h0, trunk_insert_empty_codeLE C T hT (Or.inl hne)⟩

@[simp] theorem mem_nonemptyTrunks_iff {n : ℕ} {C T : NeuralCode n} :
    T ∈ nonemptyTrunks C ↔ IsTrunk C T ∧ T.Nonempty := by
  simp only [nonemptyTrunks_def, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.nonempty_iff_ne_empty]
  refine ⟨fun ⟨hne, τ, hτ⟩ ↦ ⟨hτ ▸ IsTrunk.trunk C τ, hne⟩, fun ⟨hT, hne⟩ ↦ ⟨hne, ?_⟩⟩
  obtain ⟨τ, rfl⟩ := hT.exists_eq_trunk_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne)
  exact ⟨τ, rfl⟩

theorem trunkNum_le_of_surjective {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) (hf : Function.Surjective f) : trunkNum D ≤ trunkNum C := by
  rw [trunkNum_def, trunkNum_def]
  refine Finset.card_le_card_of_injOn f.preimage ?_ ?_
  · intro T hT; obtain ⟨hDT, d, hdT⟩ := mem_nonemptyTrunks_iff.mp hT
    obtain ⟨c, hc⟩ := hf ⟨d, hDT.subset hdT⟩
    exact Finset.mem_coe.mpr (mem_nonemptyTrunks_iff.mpr ⟨f.preimage_isTrunk' hDT,
      ⟨c.1, CodeMorphism.coe_mem_preimage_iff.mpr (by rw [hc]; exact hdT)⟩⟩)
  · exact fun _ hS _ hT ↦ f.preimage_surjective_injective hf
      (mem_nonemptyTrunks_iff.mp hS).1.subset (mem_nonemptyTrunks_iff.mp hT).1.subset

theorem isIso_of_surjective_of_trunkNum_eq {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) (hf : Function.Surjective f) (hcard : trunkNum C = trunkNum D) :
    f.IsIso := by
  classical
  rw [trunkNum_def, trunkNum_def] at hcard
  have himg_sub : (nonemptyTrunks D).image f.preimage ⊆ nonemptyTrunks C := fun S hS ↦ by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hDT, d, hdT⟩ := mem_nonemptyTrunks_iff.mp hT
    obtain ⟨c, hc⟩ := hf ⟨d, hDT.subset hdT⟩
    exact mem_nonemptyTrunks_iff.mpr ⟨f.preimage_isTrunk' hDT,
      ⟨c.1, CodeMorphism.coe_mem_preimage_iff.mpr (by rw [hc]; exact hdT)⟩⟩
  have hinjOn : Set.InjOn f.preimage (nonemptyTrunks D : Set (NeuralCode r)) := fun _ hS _ hT ↦
    f.preimage_surjective_injective hf
      (mem_nonemptyTrunks_iff.mp hS).1.subset (mem_nonemptyTrunks_iff.mp hT).1.subset
  have himg_eq : (nonemptyTrunks D).image f.preimage = nonemptyTrunks C :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injOn hinjOn]; exact le_of_eq hcard)
  have hinj : Function.Injective f := fun c₁ c₂ hfc ↦ by
    have hsub : ∀ a b : C, f a = f b → a.1 ⊆ b.1 := fun a b hab ↦ by
      have hsa : trunk C a.1 ∈ nonemptyTrunks C := mem_nonemptyTrunks_iff.mpr
        ⟨IsTrunk.trunk C a.1, ⟨a.1, mem_trunk_iff.mpr ⟨a.2, Finset.Subset.rfl⟩⟩⟩
      rw [← himg_eq, Finset.mem_image] at hsa; obtain ⟨T, _, hT⟩ := hsa
      have hm : b.1 ∈ f.preimage T := by
        rw [CodeMorphism.coe_mem_preimage_iff, ← hab, ← CodeMorphism.coe_mem_preimage_iff, hT]
        exact mem_trunk_iff.mpr ⟨a.2, Finset.Subset.rfl⟩
      rw [hT, mem_trunk_iff] at hm; exact hm.2
    exact Subtype.ext (Finset.Subset.antisymm (hsub c₁ c₂ hfc) (hsub c₂ c₁ hfc.symm))
  let e : C ≃ D := Equiv.ofBijective f ⟨hinj, hf⟩
  have hg_trunk : ∀ S : NeuralCode n, IsTrunk C S →
      IsTrunk D (D.filter (fun d ↦ ∃ hd : d ∈ D, (e.symm ⟨d, hd⟩).1 ∈ S)) := fun S hS ↦ by
    by_cases hne : S.Nonempty
    · have hSmem : S ∈ nonemptyTrunks C := mem_nonemptyTrunks_iff.mpr ⟨hS, hne⟩
      rw [← himg_eq, Finset.mem_image] at hSmem; obtain ⟨T, hT, hTS⟩ := hSmem
      have hTD : IsTrunk D T := (mem_nonemptyTrunks_iff.mp hT).1
      have heq : D.filter (fun d ↦ ∃ hd : d ∈ D, (e.symm ⟨d, hd⟩).1 ∈ S) = T := by
        ext d; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hd, _, hmem⟩; rw [← hTS, CodeMorphism.coe_mem_preimage_iff] at hmem
          have he : f (e.symm ⟨d, hd⟩) = ⟨d, hd⟩ := e.apply_symm_apply ⟨d, hd⟩
          change (e (e.symm ⟨d, hd⟩)).1 ∈ T at hmem; simpa [he] using hmem
        · intro hdT; refine ⟨hTD.subset hdT, hTD.subset hdT, ?_⟩
          rw [← hTS, CodeMorphism.coe_mem_preimage_iff]
          have he : f (e.symm ⟨d, hTD.subset hdT⟩) = ⟨d, hTD.subset hdT⟩ :=
            e.apply_symm_apply ⟨d, hTD.subset hdT⟩
          change (e (e.symm ⟨d, hTD.subset hdT⟩)).1 ∈ T; simpa [he] using hdT
      exact heq ▸ hTD
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp [IsTrunk.empty]
  exact ⟨⟨e.symm, hg_trunk⟩, e.symm_apply_apply, e.apply_symm_apply⟩

theorem trunkNum_eq_of_codeIso {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (e : CodeIso C D) : trunkNum C = trunkNum D :=
  le_antisymm (trunkNum_le_of_surjective e.invMorphism e.symm.bijective.2)
    (trunkNum_le_of_surjective e.toMorphism e.bijective.2)

/-- Setoid on `Σ n : ℕ, NeuralCode n` given by code isomorphism. -/
@[expose] def pcodeSetoid : Setoid (Σ n : ℕ, NeuralCode n) where
  r a b := CodesIso a.2 b.2
  iseqv := ⟨fun a ↦ CodesIso.refl a.2, fun h ↦ CodesIso.symm h, fun h₁ h₂ ↦ CodesIso.trans h₁ h₂⟩

/-- The poset `P_Code` of isomorphism classes of combinatorial neural codes. -/
abbrev PCode := Quotient pcodeSetoid

theorem codeLE_respects_pcodeSetoid {a₁ b₁ a₂ b₂ : Σ n : ℕ, NeuralCode n}
    (h₁ : pcodeSetoid.r a₁ a₂) (h₂ : pcodeSetoid.r b₁ b₂) :
    CodeLE a₁.2 b₁.2 = CodeLE a₂.2 b₂.2 := by
  have h₁' := codesIso_iff.mp h₁
  have h₂' := codesIso_iff.mp h₂
  ext; exact ⟨fun hle ↦ CodeLE.trans (codeLE_iff.mpr ⟨h₁'.some.toMorphism, h₁'.some.bijective.2⟩)
      (CodeLE.trans hle (codeLE_iff.mpr ⟨h₂'.some.invMorphism, h₂'.some.symm.bijective.2⟩)),
    fun hle ↦ CodeLE.trans (codeLE_iff.mpr ⟨h₁'.some.invMorphism, h₁'.some.symm.bijective.2⟩)
      (CodeLE.trans hle (codeLE_iff.mpr ⟨h₂'.some.toMorphism, h₂'.some.bijective.2⟩))⟩

instance instPartialOrderPCode : PartialOrder PCode where
  le := Quotient.lift₂ (fun a b ↦ CodeLE a.2 b.2) (fun _ _ _ _ ↦ codeLE_respects_pcodeSetoid)
  le_refl := Quotient.ind (fun a ↦ CodeLE.refl a.2)
  le_trans := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦
    CodeLE.trans h₁ h₂
  le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦ by
    obtain ⟨f, hf⟩ := codeLE_iff.mp h₁; obtain ⟨g, hg⟩ := codeLE_iff.mp h₂
    have hcard := le_antisymm (trunkNum_le_of_surjective g hg) (trunkNum_le_of_surjective f hf)
    obtain ⟨finv, hleft, hright⟩ := isIso_of_surjective_of_trunkNum_eq f hf hcard
    exact Quotient.sound (codesIso_iff.mpr ⟨(CodeIso.mk f finv hleft hright).symm⟩)

@[simp] theorem pcode_le_iff {r n : ℕ} {D : NeuralCode r} {C : NeuralCode n} :
    (⟦⟨r, D⟩⟧ : PCode) ≤ ⟦⟨n, C⟩⟧ ↔ CodeLE D C := Iff.rfl

theorem pcode_mk_eq_iff {r n : ℕ} {D : NeuralCode r} {C : NeuralCode n} :
    (⟦⟨r, D⟩⟧ : PCode) = ⟦⟨n, C⟩⟧ ↔ CodesIso D C := Quotient.eq (r := pcodeSetoid)

/-! ### Intersection and union completions -/

theorem subset_intersectionCompletion {n : ℕ} (C : NeuralCode n) : C ⊆ intersectionCompletion C :=
  fun σ hσ ↦ mem_intersectionCompletion_iff.mpr
    ⟨{σ}, Finset.singleton_subset_iff.mpr hσ, Finset.singleton_nonempty σ, codeRoot_singleton σ⟩

theorem isIntersectionComplete_intersectionCompletion {n : ℕ} (C : NeuralCode n) :
    IsIntersectionComplete (intersectionCompletion C) := by
  rw [isIntersectionComplete_iff]; intro σ hσ τ hτ
  obtain ⟨S₁, hS₁, hne₁, rfl⟩ := mem_intersectionCompletion_iff.mp hσ
  obtain ⟨S₂, hS₂, _, rfl⟩ := mem_intersectionCompletion_iff.mp hτ
  exact mem_intersectionCompletion_iff.mpr ⟨S₁ ∪ S₂, Finset.union_subset hS₁ hS₂,
    hne₁.mono Finset.subset_union_left, codeRoot_union S₁ S₂⟩

private theorem codeRoot_mem_of_isIntersectionComplete {n : ℕ} {D : NeuralCode n}
    (hD : IsIntersectionComplete D) {S : Finset (Finset (Fin n))} (hne : S.Nonempty) :
    S ⊆ D → codeRoot S ∈ D := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a => intro hS; simpa using hS (Finset.mem_singleton_self a)
  | cons a s ha _ ih =>
    intro hS; have has : Finset.cons a s ha = {a} ∪ s := Finset.cons_eq_insert a s ha ▸ rfl
    rw [has, codeRoot_union, codeRoot_singleton]
    exact (isIntersectionComplete_iff.mp hD) (hS (Finset.mem_cons_self a s))
      (ih (fun _ hx ↦ hS (Finset.mem_cons_of_mem hx)))

theorem intersectionCompletion_subset {n : ℕ} {C D : NeuralCode n} (hCD : C ⊆ D)
    (hD : IsIntersectionComplete D) : intersectionCompletion C ⊆ D := by
  intro σ hσ; obtain ⟨S, hS, hne, rfl⟩ := mem_intersectionCompletion_iff.mp hσ
  exact codeRoot_mem_of_isIntersectionComplete hD hne (hS.trans hCD)

theorem subset_unionCompletion {n : ℕ} (C : NeuralCode n) : C ⊆ unionCompletion C :=
  fun σ hσ ↦ mem_unionCompletion_iff.mpr
    ⟨{σ}, Finset.singleton_subset_iff.mpr hσ, Finset.singleton_nonempty σ, by simp⟩

theorem isUnionComplete_unionCompletion {n : ℕ} (C : NeuralCode n) :
    IsUnionComplete (unionCompletion C) := by
  rw [isUnionComplete_iff]; intro σ hσ τ hτ
  obtain ⟨S₁, hS₁, hne₁, rfl⟩ := mem_unionCompletion_iff.mp hσ
  obtain ⟨S₂, hS₂, _, rfl⟩ := mem_unionCompletion_iff.mp hτ
  refine mem_unionCompletion_iff.mpr ⟨S₁ ∪ S₂, Finset.union_subset hS₁ hS₂,
    hne₁.mono Finset.subset_union_left, ?_⟩
  ext x; simp only [Finset.mem_biUnion, Finset.mem_union, id_eq]
  exact ⟨fun ⟨a, ha, hx⟩ ↦ ha.elim (fun h ↦ Or.inl ⟨a, h, hx⟩) (fun h ↦ Or.inr ⟨a, h, hx⟩),
    fun h ↦ h.elim (fun ⟨a, h, hx⟩ ↦ ⟨a, Or.inl h, hx⟩) (fun ⟨a, h, hx⟩ ↦ ⟨a, Or.inr h, hx⟩)⟩

private theorem biUnion_id_mem_of_isUnionComplete {n : ℕ} {D : NeuralCode n}
    (hD : IsUnionComplete D) {S : Finset (Finset (Fin n))} (hne : S.Nonempty) :
    S ⊆ D → S.biUnion id ∈ D := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a => intro hS; simpa using hS (Finset.mem_singleton_self a)
  | cons a s ha _ ih =>
    intro hS; rw [Finset.cons_eq_insert, Finset.biUnion_insert]
    exact (isUnionComplete_iff.mp hD) (hS (Finset.mem_cons_self a s))
      (ih (fun _ hx ↦ hS (Finset.mem_cons_of_mem hx)))

theorem unionCompletion_subset {n : ℕ} {C D : NeuralCode n} (hCD : C ⊆ D)
    (hD : IsUnionComplete D) : unionCompletion C ⊆ D := by
  intro σ hσ; obtain ⟨S, hS, hne, rfl⟩ := mem_unionCompletion_iff.mp hσ
  exact biUnion_id_mem_of_isUnionComplete hD hne (hS.trans hCD)

end Papers.arxiv_2603_10837
