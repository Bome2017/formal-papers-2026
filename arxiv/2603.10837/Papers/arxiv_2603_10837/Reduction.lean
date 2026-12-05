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

public import Papers.arxiv_2603_10837.TrunkMorphisms

/-!
# Reduction of Trivial and Redundant Neurons

Isomorphisms obtained by deleting trivial or redundant neurons, iterated reduction `ρ(C)`,
uniqueness of reduced codes up to neuron permutation, and projection matrix factorizations
representing `ρ(C)`, proved under standard Lean axioms.

## Main declarations

* `deleteNeuronIso_of_trivial`, `deleteNeuronIso_of_redundant`, `deleteNeuronIso`: deletion of
  trivial or redundant neurons gives an isomorphic code.
* `reduceCode`, `reduceDim`, `reducedCode`, `reduceEmb`, `reductionIso`, `reductionMorphism`:
  canonical reduced representative `ρ(C)` obtained by deleting trivial then redundant neurons.
* `isReduced_codeIso_exists_equiv`, `isReduced_iso_iff_perm`, `reducedCode_unique_up_to_perm`:
  uniqueness of reduced representatives up to neuron permutation.
* `reductionProjMatrix`, `representsCode_mul_reductionProjMatrix`,
  `f2MatrixRepresentsCode_mul_reductionProjMatrix`: projection matrices for `ρ(C)`.

## Source correspondence

Corresponds to Section 2.3, Remark 2.6 (`rmk:reductionmorphism`), and Lemma 2.7
(`lem:rhoisprojection`) of `arXiv:2603.10837v1`.
-/

public section

namespace Papers.arxiv_2603_10837

theorem deleteNeuronWord_image_succAbove {n : ℕ} {i : Fin (n + 1)}
    {c : Finset (Fin (n + 1))} (hi : i ∉ c) : (deleteNeuronWord i c).image i.succAbove = c := by
  ext a; simp only [Finset.mem_image, mem_deleteNeuronWord_iff]
  refine ⟨fun ⟨_, hj, h⟩ ↦ h ▸ hj, fun ha ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (fun h : a = i ↦ hi (h ▸ ha)); exact ⟨j, ha, rfl⟩

theorem deleteNeuronWord_insert_image_succAbove {n : ℕ} {i : Fin (n + 1)}
    {c : Finset (Fin (n + 1))} (hi : i ∈ c) :
    insert i ((deleteNeuronWord i c).image i.succAbove) = c := by
  ext a; simp only [Finset.mem_insert, Finset.mem_image, mem_deleteNeuronWord_iff]
  refine ⟨fun h ↦ h.elim (fun h ↦ h ▸ hi) (fun ⟨_, hj, h⟩ ↦ h ▸ hj), fun ha ↦ ?_⟩
  by_cases h : a = i
  · exact Or.inl h
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h; exact Or.inr ⟨j, ha, rfl⟩

/-- Deleting a trivial neuron produces an isomorphic code. -/
def deleteNeuronIso_of_trivial {n : ℕ} (C : NeuralCode (n + 1)) (i : Fin (n + 1))
    (hi : IsTrivialNeuron C i) : CodeIso C (deleteNeuron C i) := by
  have hnot : ∀ c ∈ C, i ∉ c := by
    rw [isTrivialNeuron_iff] at hi
    simpa [Finset.eq_empty_iff_forall_notMem, mem_simpleTrunk_iff] using hi
  have himg : ∀ d ∈ deleteNeuron C i, d.image i.succAbove ∈ C := fun d hd ↦ by
    obtain ⟨c, hc, rfl⟩ := mem_deleteNeuron_iff.mp hd
    rwa [deleteNeuronWord_image_succAbove (hnot c hc)]
  let g : deleteNeuron C i → C := fun d ↦ ⟨d.1.image i.succAbove, himg d.1 d.2⟩
  have hg_trunk : ∀ T, IsTrunk C T → IsTrunk (deleteNeuron C i)
      ((deleteNeuron C i).filter (fun d ↦ ∃ hd, (g ⟨d, hd⟩).1 ∈ T)) := by
    rw [CodeMorphism.isTrunk_preimage_iff_simpleTrunk g]; intro j
    rcases eq_or_ne j i with rfl | hj
    · have heq : (deleteNeuron C j).filter (fun d ↦ ∃ hd, (g ⟨d, hd⟩).1 ∈ simpleTrunk C j) =
          ∅ := by
        ext d; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_exists,
          mem_simpleTrunk_iff, Finset.mem_image, g]
        rintro _ _ _ k _ hk; exact absurd hk (Fin.succAbove_ne j k)
      rw [heq]; exact IsTrunk.empty (deleteNeuron C j)
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      have heq : (deleteNeuron C i).filter (fun d ↦ ∃ hd,
          (g ⟨d, hd⟩).1 ∈ simpleTrunk C (i.succAbove k)) = simpleTrunk (deleteNeuron C i) k := by
        ext d; simp only [Finset.mem_filter, mem_simpleTrunk_iff, g, Finset.mem_image]
        exact ⟨fun ⟨hd, _, _, j', hj', hjj⟩ ↦ ⟨hd, Fin.succAbove_right_injective hjj ▸ hj'⟩,
          fun ⟨hd, hkd⟩ ↦ ⟨hd, hd, himg d hd, k, hkd, rfl⟩⟩
      rw [heq]; exact IsTrunk.simpleTrunk (deleteNeuron C i) k
  exact ⟨deleteNeuronMorphism C i, ⟨g, hg_trunk⟩,
    fun c ↦ Subtype.ext (by simp [g, deleteNeuronWord_image_succAbove (hnot c.1 c.2)]),
    fun d ↦ Subtype.ext (by ext j; simp [g, Fin.succAbove_right_injective.eq_iff])⟩

/-- Deleting a redundant neuron produces an isomorphic code. -/
noncomputable def deleteNeuronIso_of_redundant {n : ℕ} (C : NeuralCode (n + 1)) (i : Fin (n + 1))
    (hi : IsRedundantNeuron C i) : CodeIso C (deleteNeuron C i) := by
  classical
  have hi' := isRedundantNeuron_iff.mp hi
  let σ : Finset (Fin (n + 1)) := Classical.choose hi'
  have hσ : i ∉ σ ∧ simpleTrunk C i = trunk C σ :=
    isRedundantTo_iff.mp (Classical.choose_spec hi')
  let σ' : Finset (Fin n) := deleteNeuronWord i σ
  have hsub_iff : ∀ c, σ' ⊆ deleteNeuronWord i c ↔ σ ⊆ c := fun c ↦ by
    simp only [σ', Finset.subset_iff, mem_deleteNeuronWord_iff]
    refine ⟨fun h a ha ↦ ?_, fun h x hx ↦ h hx⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (fun heq : a = i ↦ hσ.1 (heq ▸ ha)); exact h ha
  have hrec : ∀ c ∈ C, (if σ' ⊆ deleteNeuronWord i c
      then insert i ((deleteNeuronWord i c).image i.succAbove)
      else (deleteNeuronWord i c).image i.succAbove) = c := fun c hc ↦ by
    have hiff : i ∈ c ↔ σ ⊆ c := by
      have h' := hσ.2
      simp only [Finset.ext_iff, mem_simpleTrunk_iff, mem_trunk_iff] at h'
      simpa [hc] using h' c
    split_ifs with hsc
    · exact deleteNeuronWord_insert_image_succAbove (hiff.mpr ((hsub_iff c).mp hsc))
    · exact deleteNeuronWord_image_succAbove (fun hic ↦ hsc ((hsub_iff c).mpr (hiff.mp hic)))
  have hmem : ∀ d ∈ deleteNeuron C i,
      (if σ' ⊆ d then insert i (d.image i.succAbove) else d.image i.succAbove) ∈ C := by
    intro d hd; obtain ⟨c, hc, rfl⟩ := mem_deleteNeuron_iff.mp hd; rwa [hrec c hc]
  let g : deleteNeuron C i → C := fun d ↦
    ⟨if σ' ⊆ d.1 then insert i (d.1.image i.succAbove) else d.1.image i.succAbove, hmem d.1 d.2⟩
  have hg_trunk : ∀ T, IsTrunk C T → IsTrunk (deleteNeuron C i)
      ((deleteNeuron C i).filter (fun d ↦ ∃ hd, (g ⟨d, hd⟩).1 ∈ T)) := by
    rw [CodeMorphism.isTrunk_preimage_iff_simpleTrunk g]; intro j
    rcases eq_or_ne j i with rfl | hj
    · have heq : (deleteNeuron C j).filter (fun d ↦ ∃ hd, (g ⟨d, hd⟩).1 ∈ simpleTrunk C j) =
          trunk (deleteNeuron C j) σ' := by
        ext d; simp only [Finset.mem_filter, mem_simpleTrunk_iff, mem_trunk_iff, g]; constructor
        · rintro ⟨hd, _, _, hmem⟩; split_ifs at hmem with hs
          · exact ⟨hd, hs⟩
          · obtain ⟨k, _, hcon⟩ := Finset.mem_image.mp hmem; exact (Fin.succAbove_ne j k hcon).elim
        · rintro ⟨hd, hs⟩; exact ⟨hd, hd, hmem d hd, by simp [hs]⟩
      rw [heq]; exact IsTrunk.trunk (deleteNeuron C j) σ'
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      have heq : (deleteNeuron C i).filter (fun d ↦ ∃ hd,
          (g ⟨d, hd⟩).1 ∈ simpleTrunk C (i.succAbove k)) = simpleTrunk (deleteNeuron C i) k := by
        ext d; simp only [Finset.mem_filter, mem_simpleTrunk_iff, g]; constructor
        · rintro ⟨hd, _, _, hmem⟩; split_ifs at hmem with hs
          · rcases Finset.mem_insert.mp hmem with hcon | hmem'
            · exact (Fin.succAbove_ne i k hcon).elim
            · obtain ⟨j', hj', hjj⟩ := Finset.mem_image.mp hmem'
              exact ⟨hd, Fin.succAbove_right_injective hjj ▸ hj'⟩
          · obtain ⟨j', hj', hjj⟩ := Finset.mem_image.mp hmem
            exact ⟨hd, Fin.succAbove_right_injective hjj ▸ hj'⟩
        · rintro ⟨hd, hkd⟩; refine ⟨hd, hd, hmem d hd, ?_⟩
          split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hkd)
          · exact Finset.mem_image_of_mem _ hkd
      rw [heq]; exact IsTrunk.simpleTrunk (deleteNeuron C i) k
  refine ⟨deleteNeuronMorphism C i, ⟨g, hg_trunk⟩,
    fun c ↦ Subtype.ext (by simp only [deleteNeuronMorphism_apply, g]; exact hrec c.1 c.2),
    fun d ↦ Subtype.ext (by
      ext j; simp only [deleteNeuronMorphism_apply, mem_deleteNeuronWord_iff, g]
      split_ifs <;> simp [Fin.succAbove_right_injective.eq_iff])⟩

/-- Deleting a trivial or redundant neuron produces an isomorphic code. -/
noncomputable def deleteNeuronIso {n : ℕ} (C : NeuralCode (n + 1)) (i : Fin (n + 1))
    (hi : IsTrivialNeuron C i ∨ IsRedundantNeuron C i) : CodeIso C (deleteNeuron C i) := by
  classical
  exact if h : IsTrivialNeuron C i then deleteNeuronIso_of_trivial C i h
    else deleteNeuronIso_of_redundant C i (hi.resolve_left h)

@[simp] theorem deleteNeuronIso_of_trivial_toMorphism {n : ℕ} (C : NeuralCode (n + 1))
    (i : Fin (n + 1)) (hi : IsTrivialNeuron C i) :
    (deleteNeuronIso_of_trivial C i hi).toMorphism = deleteNeuronMorphism C i := by
  rw [deleteNeuronIso_of_trivial]

@[simp] theorem deleteNeuronIso_of_redundant_toMorphism {n : ℕ} (C : NeuralCode (n + 1))
    (i : Fin (n + 1)) (hi : IsRedundantNeuron C i) :
    (deleteNeuronIso_of_redundant C i hi).toMorphism = deleteNeuronMorphism C i := by
  rw [deleteNeuronIso_of_redundant]

@[simp] theorem deleteNeuronIso_toMorphism {n : ℕ} (C : NeuralCode (n + 1))
    (i : Fin (n + 1)) (hi : IsTrivialNeuron C i ∨ IsRedundantNeuron C i) :
    (deleteNeuronIso C i hi).toMorphism = deleteNeuronMorphism C i := by
  rw [deleteNeuronIso]
  split_ifs <;> rfl

private def succAboveOrderEmb {n : ℕ} (i : Fin (n + 1)) : Fin n ↪o Fin (n + 1) :=
  ⟨⟨i.succAbove, Fin.succAbove_right_injective⟩, Fin.succAbove_le_succAbove_iff⟩

private structure ReduceData {n : ℕ} (C : NeuralCode n) (P : ∀ {k}, NeuralCode k → Prop) where
  dim : ℕ
  code : NeuralCode dim
  prop : P code
  emb : Fin dim ↪o Fin n
  code_eq : code = C.image (fun σ ↦ Finset.univ.filter (fun a ↦ emb a ∈ σ))
  iso : CodeIso C code
  iso_apply : ∀ c : C, (iso c).1 = Finset.univ.filter (fun a ↦ emb a ∈ c.1)

private theorem code_eq_filter_zero {C : NeuralCode 0} :
    C = C.image (fun σ ↦ Finset.univ.filter (fun a : Fin 0 ↦
      (RelEmbedding.refl (· ≤ ·)) a ∈ σ)) := by
  ext σ; refine ⟨fun h ↦ Finset.mem_image.mpr ⟨σ, h, by ext a; exact Fin.elim0 a⟩, fun h ↦ ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp h
  have : Finset.univ.filter (fun a : Fin 0 ↦ (RelEmbedding.refl (· ≤ ·)) a ∈ τ) = τ := by
    ext a; exact Fin.elim0 a
  rwa [this]

private theorem image_deleteNeuron_eq {n k : ℕ} (C : NeuralCode (n + 1)) (i : Fin (n + 1))
    (emb : Fin k ↪o Fin n) :
    (deleteNeuron C i).image (fun σ ↦ Finset.univ.filter (fun a ↦ emb a ∈ σ)) =
      C.image (fun σ ↦ Finset.univ.filter (fun a ↦ (emb.trans (succAboveOrderEmb i)) a ∈ σ)) := by
  rw [deleteNeuron_def]
  rw [Finset.image_image]; congr 1; funext σ
  apply Finset.filter_congr; intro a _; simp [succAboveOrderEmb]

private noncomputable def removeNeuronsWhile (P : ∀ {k}, NeuralCode k → Fin k → Prop)
    (Q : ∀ {k}, NeuralCode k → Prop)
    (isoFn : ∀ {k} (C : NeuralCode (k + 1)) (i : Fin (k + 1)), P C i → CodeIso C (deleteNeuron C i))
    (hiso_to : ∀ {k} (C : NeuralCode (k + 1)) (i : Fin (k + 1)) (h : P C i),
      (isoFn C i h).toMorphism = deleteNeuronMorphism C i)
    (hQ : ∀ {k} (C : NeuralCode (k + 1)) (i : Fin (k + 1)), P C i → Q C → Q (deleteNeuron C i)) :
    ∀ {n : ℕ} (C : NeuralCode n), Q C → ReduceData C (fun C' ↦ Q C' ∧ ∀ i, ¬ P C' i)
  | 0, C, hq => ⟨0, C, ⟨hq, fun i ↦ Fin.elim0 i⟩, RelEmbedding.refl (· ≤ ·), code_eq_filter_zero,
      CodeIso.refl C, fun _ ↦ by ext a; exact Fin.elim0 a⟩
  | n + 1, C, hq => by
    have : Decidable (∃ i : Fin (n + 1), P C i) := Classical.propDecidable _
    by_cases h : ∃ i : Fin (n + 1), P C i
    · let i := Classical.choose h; have hi : P C i := Classical.choose_spec h
      let recData := removeNeuronsWhile P Q isoFn hiso_to hQ (deleteNeuron C i) (hQ C i hi hq)
      refine ⟨recData.dim, recData.code, recData.prop, recData.emb.trans (succAboveOrderEmb i),
        recData.code_eq.trans (image_deleteNeuron_eq C i recData.emb),
        (isoFn C i hi).trans recData.iso, fun c ↦ ?_⟩
      have hto : ((isoFn C i hi) c).1 = (deleteNeuronMorphism C i c).1 :=
        congrArg (fun m : CodeMorphism C (deleteNeuron C i) ↦ (m c).1) (hiso_to C i hi)
      rw [CodeIso.trans_apply, recData.iso_apply, hto, deleteNeuronMorphism_apply]
      apply Finset.filter_congr; intro a _; simp [succAboveOrderEmb]
    · exact ⟨n + 1, C, ⟨hq, fun i hi ↦ h ⟨i, hi⟩⟩, RelEmbedding.refl (· ≤ ·), by ext σ; simp,
        CodeIso.refl C, fun c ↦ by ext a; simp⟩

private theorem not_isTrivialNeuron_deleteNeuron {n : ℕ} (C : NeuralCode (n + 1))
    (i : Fin (n + 1)) (hnt : ∀ a, ¬ IsTrivialNeuron C a) (j : Fin n) :
    ¬ IsTrivialNeuron (deleteNeuron C i) j := fun hj ↦ by
  rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem] at hj
  apply hnt (i.succAbove j)
  rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem]
  intro c hc; rw [mem_simpleTrunk_iff] at hc
  exact hj _ (mem_simpleTrunk_iff.mpr ⟨mem_deleteNeuron_iff.mpr ⟨c, hc.1, rfl⟩,
    (mem_deleteNeuronWord_iff i c j).mpr hc.2⟩)

private noncomputable def buildReduceData {n : ℕ} (C : NeuralCode n) : ReduceData C IsReduced :=
  let d1 := removeNeuronsWhile IsTrivialNeuron (fun _ ↦ True) deleteNeuronIso_of_trivial
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ trivial) C trivial
  let d2 := removeNeuronsWhile IsRedundantNeuron (fun C' ↦ ∀ i, ¬ IsTrivialNeuron C' i)
    deleteNeuronIso_of_redundant (fun _ _ _ ↦ rfl) (fun C' i _ hnt ↦
      not_isTrivialNeuron_deleteNeuron C' i hnt) d1.code d1.prop.2
  ⟨d2.dim, d2.code, isReduced_iff.mpr d2.prop, d2.emb.trans d1.emb, by
    ext τ; rw [d2.code_eq, Finset.mem_image, Finset.mem_image]; constructor
    · rintro ⟨σ, hσ, rfl⟩; rw [d1.code_eq, Finset.mem_image] at hσ
      obtain ⟨c, hc, rfl⟩ := hσ; refine ⟨c, hc, ?_⟩; apply Finset.filter_congr; intro a _; simp
    · rintro ⟨c, hc, rfl⟩; refine ⟨Finset.univ.filter (fun x ↦ d1.emb x ∈ c), ?_, ?_⟩
      · rw [d1.code_eq]; exact Finset.mem_image_of_mem _ hc
      · apply Finset.filter_congr; intro a _; simp,
    d1.iso.trans d2.iso,
    fun c ↦ by rw [CodeIso.trans_apply, d2.iso_apply, d1.iso_apply]
               apply Finset.filter_congr; intro a _; simp⟩

/-- Reduction of a code `C` obtained by deleting trivial then redundant neurons. -/
noncomputable def reduceCode {n : ℕ} (C : NeuralCode n) :
    Σ k : ℕ, { R : NeuralCode k // IsReduced R ∧
      ∃ ι : Fin k ↪o Fin n, R = C.image (fun σ ↦ Finset.univ.filter (fun a ↦ ι a ∈ σ)) } :=
  let d := buildReduceData C; ⟨d.dim, ⟨d.code, d.prop, d.emb, d.code_eq⟩⟩

/-- Dimension (number of neurons) of the reduced code of `C`. -/
noncomputable def reduceDim {n : ℕ} (C : NeuralCode n) : ℕ := (reduceCode C).1

/-- The canonical reduced representative `ρ(C)` of `C`. -/
noncomputable def reducedCode {n : ℕ} (C : NeuralCode n) : NeuralCode (reduceDim C) :=
  (reduceCode C).2.1

/-- The order-embedding identifying the surviving neurons of `ρ(C)` inside `Fin n`. -/
noncomputable def reduceEmb {n : ℕ} (C : NeuralCode n) : Fin (reduceDim C) ↪o Fin n :=
  (buildReduceData C).emb

/-- The canonical isomorphism `C ≅ ρ(C)`. -/
noncomputable def reductionIso {n : ℕ} (C : NeuralCode n) : CodeIso C (reducedCode C) :=
  (buildReduceData C).iso

/-- The reduction morphism `ρ : C → ρ(C)`. -/
noncomputable def reductionMorphism {n : ℕ} (C : NeuralCode n) : CodeMorphism C (reducedCode C) :=
  (reductionIso C).toMorphism

theorem isReduced_reducedCode {n : ℕ} (C : NeuralCode n) : IsReduced (reducedCode C) :=
  (buildReduceData C).prop

theorem reducedCode_eq_image_reduceEmb {n : ℕ} (C : NeuralCode n) :
    reducedCode C = C.image (fun σ ↦ Finset.univ.filter (fun a ↦ reduceEmb C a ∈ σ)) :=
  (buildReduceData C).code_eq

theorem reductionIso_apply {n : ℕ} (C : NeuralCode n) (c : C) :
    (reductionIso C c).1 = Finset.univ.filter (fun a ↦ reduceEmb C a ∈ c.1) :=
  (buildReduceData C).iso_apply c

theorem reductionMorphism_apply {n : ℕ} (C : NeuralCode n) (c : C) :
    (reductionMorphism C c).1 = Finset.univ.filter (fun a ↦ reduceEmb C a ∈ c.1) :=
  (buildReduceData C).iso_apply c

private theorem biUnion_codeRoot_eq_of_nonempty {n : ℕ} {C : NeuralCode n}
    (hC : IsReduced C) {r : ℕ} {D : NeuralCode r} (hD : IsReduced D)
    (e : CodeIso C D) (j : Fin r) :
    ∃ i : Fin n, e.toMorphism.preimage (simpleTrunk D j) = simpleTrunk C i ∧
      e.invMorphism.preimage (simpleTrunk C i) = simpleTrunk D j := by
  have hCr := isReduced_iff.mp hC
  have hDr := isReduced_iff.mp hD
  let S := e.toMorphism.preimage (simpleTrunk D j)
  have hS_trunk : IsTrunk C S := e.toMorphism.preimage_simpleTrunk_isTrunk j
  have hS_ne : S.Nonempty := by
    obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr (mt isTrivialNeuron_iff.mpr (hDr.1 j))
    obtain ⟨c, hc⟩ := e.bijective.2 ⟨d, (IsTrunk.simpleTrunk D j).subset hd⟩
    exact ⟨c.1, CodeMorphism.coe_mem_preimage_iff.mpr (by change (e c).1 ∈ _; rw [hc]; exact hd)⟩
  have hS_eq : S = trunk C (codeRoot S) := trunk_codeRoot_eq_of_nonempty hS_trunk hS_ne
  have hTi_root : ∀ i ∈ codeRoot S, e.invMorphism.preimage (simpleTrunk C i) =
      trunk D (codeRoot (e.invMorphism.preimage (simpleTrunk C i))) := fun i _ ↦ by
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr (mt isTrivialNeuron_iff.mpr (hCr.1 i))
    obtain ⟨d, hd⟩ := e.symm.bijective.2 ⟨c, (IsTrunk.simpleTrunk C i).subset hc⟩
    rw [CodeIso.symm_toMorphism] at hd; dsimp only at hd
    exact trunk_codeRoot_eq_of_nonempty (e.invMorphism.preimage_simpleTrunk_isTrunk i)
      ⟨d.1, CodeMorphism.coe_mem_preimage_iff.mpr (by rw [hd]; exact hc)⟩
  let τ : Finset (Fin r) := (codeRoot S).biUnion
    (fun i ↦ codeRoot (e.invMorphism.preimage (simpleTrunk C i)))
  have hDj_eq : simpleTrunk D j = trunk D τ := by
    ext d; constructor
    · intro hd; have hdD : d ∈ D := (IsTrunk.simpleTrunk D j).subset hd
      refine mem_trunk_iff.mpr ⟨hdD, fun b hb ↦ ?_⟩
      obtain ⟨i, hiS, hbi⟩ := Finset.mem_biUnion.mp hb
      have hcS : (e.invMorphism ⟨d, hdD⟩).1 ∈ S := by
        rw [← CodeMorphism.coe_mem_preimage_iff,
          e.preimage_inv_preimage (IsTrunk.simpleTrunk D j).subset]; exact hd
      exact (mem_codeRoot_iff.mp hbi) d (CodeMorphism.mem_preimage_iff.mpr ⟨hdD,
        mem_simpleTrunk_iff.mpr ⟨(e.invMorphism ⟨d, hdD⟩).2, (mem_codeRoot_iff.mp hiS) _ hcS⟩⟩)
    · intro hd; obtain ⟨hdD, hτd⟩ := mem_trunk_iff.mp hd
      have hcS : (e.invMorphism ⟨d, hdD⟩).1 ∈ S := by
        rw [hS_eq, mem_trunk_iff]; refine ⟨(e.invMorphism ⟨d, hdD⟩).2, fun i hiS ↦ ?_⟩
        have hdTi : d ∈ e.invMorphism.preimage (simpleTrunk C i) := by
          rw [hTi_root i hiS]
          exact mem_trunk_iff.mpr ⟨hdD, fun b hb ↦ hτd (Finset.mem_biUnion.mpr ⟨i, hiS, hb⟩)⟩
        exact (mem_simpleTrunk_iff.mp (CodeMorphism.mem_preimage_iff.mp hdTi).2).2
      have hds := CodeMorphism.mem_preimage_iff.mpr ⟨hdD, hcS⟩
      rwa [e.preimage_inv_preimage (IsTrunk.simpleTrunk D j).subset] at hds
  have hjτ : j ∈ τ := by
    by_contra hnj
    exact hDr.2 j (isRedundantNeuron_iff.mpr ⟨τ, isRedundantTo_iff.mpr ⟨hnj, hDj_eq⟩⟩)
  obtain ⟨i, hiS, hji⟩ := Finset.mem_biUnion.mp hjτ
  have hS_sub : S ⊆ simpleTrunk C i := fun c hc ↦
    mem_simpleTrunk_iff.mpr ⟨hS_trunk.subset hc, (mem_codeRoot_iff.mp hiS) c hc⟩
  have hDj_sub := (e.preimage_inv_preimage (IsTrunk.simpleTrunk D j).subset).symm ▸
    e.invMorphism.preimage_mono hS_sub
  have hTi_sub : e.invMorphism.preimage (simpleTrunk C i) ⊆ simpleTrunk D j := fun d hd ↦
    mem_simpleTrunk_iff.mpr ⟨(e.invMorphism.preimage_simpleTrunk_isTrunk i).subset hd,
      (mem_codeRoot_iff.mp hji) d hd⟩
  have hTi_eq := Finset.Subset.antisymm hTi_sub hDj_sub
  exact ⟨i, by rw [← hTi_eq, e.inv_preimage_preimage (IsTrunk.simpleTrunk C i).subset], hTi_eq⟩

/-- Any isomorphism between reduced codes is induced by a bijection of neurons. -/
theorem isReduced_codeIso_exists_equiv {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (hC : IsReduced C) (hD : IsReduced D) (e : CodeIso C D) :
    ∃ π : Fin n ≃ Fin r,
      (∀ c : C, (e c).1 = c.1.map π.toEmbedding) ∧ D = C.image (Finset.map π.toEmbedding) := by
  classical
  have hCr := isReduced_iff.mp hC
  have hDr := isReduced_iff.mp hD
  let πFun : Fin n → Fin r := fun i ↦
    Classical.choose (biUnion_codeRoot_eq_of_nonempty hD hC e.symm i)
  let πInv : Fin r → Fin n := fun j ↦
    Classical.choose (biUnion_codeRoot_eq_of_nonempty hC hD e j)
  have hFun : ∀ i, e.invMorphism.preimage (simpleTrunk C i) = simpleTrunk D (πFun i) ∧
      e.toMorphism.preimage (simpleTrunk D (πFun i)) = simpleTrunk C i := fun i ↦ by
    simpa [πFun, CodeIso.symm_toMorphism, CodeIso.symm_invMorphism] using
      Classical.choose_spec (biUnion_codeRoot_eq_of_nonempty hD hC e.symm i)
  have hInv : ∀ j, e.toMorphism.preimage (simpleTrunk D j) = simpleTrunk C (πInv j) ∧
      e.invMorphism.preimage (simpleTrunk C (πInv j)) = simpleTrunk D j :=
    fun j ↦ Classical.choose_spec (biUnion_codeRoot_eq_of_nonempty hC hD e j)
  have hleft : Function.LeftInverse πInv πFun := fun i ↦ by_contra fun hne ↦
    hCr.2 i (isRedundantNeuron_iff.mpr ⟨{πInv (πFun i)}, isRedundantTo_iff.mpr
      ⟨by simp [Ne.symm hne], by rw [← (hFun i).2, (hInv (πFun i)).1, simpleTrunk_def]⟩⟩)
  have hright : Function.RightInverse πInv πFun := fun j ↦ by_contra fun hne ↦
    hDr.2 j (isRedundantNeuron_iff.mpr ⟨{πFun (πInv j)}, isRedundantTo_iff.mpr
      ⟨by simp [Ne.symm hne], by rw [← (hInv j).2, (hFun (πInv j)).1, simpleTrunk_def]⟩⟩)
  let π : Fin n ≃ Fin r := ⟨πFun, πInv, hleft, hright⟩
  have hmap : ∀ c : C, (e c).1 = c.1.map π.toEmbedding := fun c ↦ by
    ext j; simp only [Finset.mem_map, Equiv.coe_toEmbedding]; constructor
    · intro hj
      have hc := CodeMorphism.coe_mem_preimage_iff.mpr (mem_simpleTrunk_iff.mpr ⟨(e c).2, hj⟩)
      rw [(hInv j).1, mem_simpleTrunk_iff] at hc; exact ⟨πInv j, hc.2, hright j⟩
    · rintro ⟨i, hi, rfl⟩; have hc : c.1 ∈ simpleTrunk C i := mem_simpleTrunk_iff.mpr ⟨c.2, hi⟩
      rw [← (hFun i).2] at hc
      exact (mem_simpleTrunk_iff.mp (CodeMorphism.coe_mem_preimage_iff.mp hc)).2
  refine ⟨π, hmap, ?_⟩; ext d; simp only [Finset.mem_image]; constructor
  · intro hd; obtain ⟨c, hc⟩ := e.bijective.2 ⟨d, hd⟩
    exact ⟨c.1, c.2, (hmap c).symm.trans (congrArg Subtype.val hc)⟩
  · rintro ⟨c, hc, rfl⟩; rw [← hmap ⟨c, hc⟩]; exact (e ⟨c, hc⟩).2

theorem isReduced_iso_dim_eq {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (hC : IsReduced C) (hD : IsReduced D) (h : CodesIso C D) : n = r := by
  obtain ⟨π, _⟩ := isReduced_codeIso_exists_equiv hC hD (codesIso_iff.mp h).some
  simpa using Fintype.card_congr π

private def permCodeIso {n : ℕ} (C : NeuralCode n) (π : Equiv.Perm (Fin n)) :
    CodeIso C (C.image (Finset.map π.toEmbedding)) := by
  let D := C.image (Finset.map π.toEmbedding)
  let f : C → D := fun c ↦ ⟨c.1.map π.toEmbedding, Finset.mem_image_of_mem _ c.2⟩
  let g : D → C := fun d ↦ ⟨d.1.map π.symm.toEmbedding, by
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp d.2
    have heq : (c.map π.toEmbedding).map π.symm.toEmbedding = c := by ext i; simp
    rwa [← hce, heq]⟩
  have hf_trunk : ∀ T, IsTrunk D T → IsTrunk C (C.filter (fun c ↦ ∃ hc, (f ⟨c, hc⟩).1 ∈ T)) := by
    rw [CodeMorphism.isTrunk_preimage_iff_simpleTrunk f]; intro j
    have heq : C.filter (fun c ↦ ∃ hc, (f ⟨c, hc⟩).1 ∈ simpleTrunk D j) =
        simpleTrunk C (π.symm j) := by
      ext c; simp only [Finset.mem_filter, mem_simpleTrunk_iff, f, Finset.mem_map,
        Equiv.coe_toEmbedding]
      exact ⟨fun ⟨hc, _, _, a, ha, hae⟩ ↦ ⟨hc, hae ▸ (Equiv.symm_apply_apply π a).symm ▸ ha⟩,
        fun ⟨hc, ha⟩ ↦ ⟨hc, hc, Finset.mem_image_of_mem _ hc, π.symm j, ha, π.apply_symm_apply j⟩⟩
    rw [heq]; exact IsTrunk.simpleTrunk C (π.symm j)
  have hg_trunk : ∀ T, IsTrunk C T → IsTrunk D (D.filter (fun d ↦ ∃ hd, (g ⟨d, hd⟩).1 ∈ T)) := by
    rw [CodeMorphism.isTrunk_preimage_iff_simpleTrunk g]; intro i
    have heq : D.filter (fun d ↦ ∃ hd, (g ⟨d, hd⟩).1 ∈ simpleTrunk C i) = simpleTrunk D (π i) := by
      ext d; simp only [Finset.mem_filter, mem_simpleTrunk_iff, g, Finset.mem_map,
        Equiv.coe_toEmbedding]
      refine ⟨fun ⟨hd, _, _, b, hb, hbe⟩ ↦ ⟨hd, hbe ▸ (Equiv.apply_symm_apply π b).symm ▸ hb⟩,
        fun ⟨hd, hpi⟩ ↦ ⟨hd, hd, ?_, π i, hpi, π.symm_apply_apply i⟩⟩
      obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hd
      have heq' : (c.map π.toEmbedding).map π.symm.toEmbedding = c := by ext x; simp
      rwa [← hce, heq']
    rw [heq]; exact IsTrunk.simpleTrunk D (π i)
  exact ⟨⟨f, hf_trunk⟩, ⟨g, hg_trunk⟩, fun c ↦ by ext i; simp [f, g], fun d ↦ by ext j; simp [f, g]⟩

theorem isReduced_iso_iff_perm {n : ℕ} {C D : NeuralCode n}
    (hC : IsReduced C) (hD : IsReduced D) :
    CodesIso C D ↔ ∃ π : Equiv.Perm (Fin n), D = C.image (Finset.map π.toEmbedding) :=
  ⟨fun h ↦ let ⟨π, _, hD⟩ := isReduced_codeIso_exists_equiv hC hD (codesIso_iff.mp h).some; ⟨π, hD⟩,
   fun ⟨π, hD⟩ ↦ hD ▸ codesIso_iff.mpr ⟨permCodeIso C π⟩⟩

theorem reducedCode_unique_up_to_perm {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (h : CodesIso C D) :
    reduceDim C = reduceDim D ∧
      ∃ π : Fin (reduceDim C) ≃ Fin (reduceDim D),
        reducedCode D = (reducedCode C).image (Finset.map π.toEmbedding) := by
  have hiso : CodesIso (reducedCode C) (reducedCode D) :=
    (CodesIso.symm (codesIso_iff.mpr ⟨reductionIso C⟩)).trans
      (h.trans (codesIso_iff.mpr ⟨reductionIso D⟩))
  exact ⟨isReduced_iso_dim_eq (isReduced_reducedCode C) (isReduced_reducedCode D) hiso,
    let ⟨π, _, hD⟩ := isReduced_codeIso_exists_equiv
      (isReduced_reducedCode C) (isReduced_reducedCode D) (codesIso_iff.mp hiso).some
    ⟨π, hD⟩⟩

/-- If `D` is reduced and isomorphic to `C`, then `D` equals `ρ(C)` up to a neuron bijection. -/
theorem reducedCode_eq_perm_of_isReduced {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (h : CodesIso C D) (hD : IsReduced D) :
    ∃ π : Fin (reduceDim C) ≃ Fin r,
      D = (reducedCode C).image (Finset.map π.toEmbedding) := by
  have hiso : CodesIso (reducedCode C) D :=
    (CodesIso.symm (codesIso_iff.mpr ⟨reductionIso C⟩)).trans h
  obtain ⟨π, _, hperm⟩ := isReduced_codeIso_exists_equiv
    (isReduced_reducedCode C) hD (codesIso_iff.mp hiso).some
  exact ⟨π, hperm⟩

/-- The `n × reduceDim C` coordinate-projection matrix `P` selecting the reduced coordinates
`reduceEmb C`. -/
noncomputable def reductionProjMatrix (R : Type*) [Zero R] [One R] {n : ℕ} (C : NeuralCode n) :
    Matrix (Fin n) (Fin (reduceDim C)) R := fun a b ↦ if a = reduceEmb C b then 1 else 0

theorem transpose_reductionProjMatrix_mul_self (R : Type*) [Semiring R] {n : ℕ}
    (C : NeuralCode n) :
    Matrix.transpose (reductionProjMatrix R C) * reductionProjMatrix R C = 1 := by
  ext b₁ b₂; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (reduceEmb C b₁)]
  · by_cases h : b₁ = b₂
    · subst h; simp [reductionProjMatrix]
    · have hne : reduceEmb C b₁ ≠ reduceEmb C b₂ := fun heq ↦ h ((reduceEmb C).injective heq)
      simp [reductionProjMatrix, h, hne]
  · intro a _ hne; simp [reductionProjMatrix, hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

theorem reductionProjMatrix_mul_transpose_idempotent (R : Type*) [Semiring R] {n : ℕ}
    (C : NeuralCode n) :
    let P := reductionProjMatrix R C
    (P * Matrix.transpose P) * (P * Matrix.transpose P) = P * Matrix.transpose P := by
  intro P
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.transpose P) P,
    transpose_reductionProjMatrix_mul_self, Matrix.one_mul]

theorem mul_reductionProjMatrix_apply (R : Type*) [Semiring R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (C : NeuralCode n) (row : Fin m) (b : Fin (reduceDim C)) :
    (M * reductionProjMatrix R C) row b = M row (reduceEmb C b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (reduceEmb C b)]
  · simp [reductionProjMatrix]
  · intro a _ hne; simp [reductionProjMatrix, hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private theorem binary_mul_reductionProjMatrix (R : Type*) [Semiring R] {m n : ℕ}
    {C : NeuralCode n} (M : Matrix (Fin m) (Fin n) R)
    (supp : ∀ {k}, (Fin k → R) → Finset (Fin k))
    (hsupp : ∀ {k} (v : Fin k → R) i, i ∈ supp v ↔ v i = 1)
    (hM : Finset.univ.image (fun r ↦ supp (M r)) = C) :
    Finset.univ.image (fun r ↦ supp ((M * reductionProjMatrix R C) r)) = reducedCode C := by
  rw [reducedCode_eq_image_reduceEmb C, ← hM, Finset.image_image]
  ext σ; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨row, h⟩ ↦ ⟨row, by rw [← h]; ext b; simp [hsupp, mul_reductionProjMatrix_apply]⟩,
    fun ⟨row, h⟩ ↦ ⟨row, by rw [← h]; ext b; simp [hsupp, mul_reductionProjMatrix_apply]⟩⟩

/-- Over `BoolSemifield`, right multiplication by `reductionProjMatrix` represents `ρ(C)`. -/
theorem representsCode_mul_reductionProjMatrix {m n : ℕ} {C : NeuralCode n}
    {M : Matrix (Fin m) (Fin n) BoolSemifield} (hM : RepresentsCode M C) :
    RepresentsCode (M * reductionProjMatrix BoolSemifield C) (reducedCode C) := by
  rw [representsCode_def, matrixCode_def] at hM ⊢
  exact binary_mul_reductionProjMatrix BoolSemifield M
    (@boolVecSupport) (@mem_boolVecSupport_iff) hM

/-- Over `ZMod 2`, right multiplication by `reductionProjMatrix` represents `ρ(C)`. -/
theorem f2MatrixRepresentsCode_mul_reductionProjMatrix {m n : ℕ} {C : NeuralCode n}
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} (hM : f2MatrixRepresentsCode M C) :
    f2MatrixRepresentsCode (M * reductionProjMatrix (ZMod 2) C) (reducedCode C) := by
  rw [f2MatrixRepresentsCode_iff] at hM ⊢
  exact binary_mul_reductionProjMatrix (ZMod 2) M (@vecSupport) (@mem_vecSupport_iff) hM

/-- The `n × n` idempotent coordinate-projection matrix `P Pᵀ` onto the reduced coordinates
`reduceEmb C`. -/
noncomputable def reductionSquareProjMatrix (R : Type*) [Semiring R] {n : ℕ} (C : NeuralCode n) :
    Matrix (Fin n) (Fin n) R :=
  reductionProjMatrix R C * Matrix.transpose (reductionProjMatrix R C)

theorem reductionSquareProjMatrix_def (R : Type*) [Semiring R] {n : ℕ} (C : NeuralCode n) :
    reductionSquareProjMatrix R C =
      reductionProjMatrix R C * Matrix.transpose (reductionProjMatrix R C) := by
  rw [reductionSquareProjMatrix]

theorem reductionSquareProjMatrix_apply (R : Type*) [Semiring R] {n : ℕ} (C : NeuralCode n)
    (a₁ a₂ : Fin n) :
    reductionSquareProjMatrix R C a₁ a₂ =
      if a₁ = a₂ then ∑ b : Fin (reduceDim C), if a₁ = reduceEmb C b then (1 : R) else 0
      else 0 := by
  rw [reductionSquareProjMatrix_def, Matrix.mul_apply]
  split_ifs with h
  · subst h
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.transpose_apply, reductionProjMatrix]
    by_cases hb : a₁ = reduceEmb C b <;> simp [hb]
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp only [Matrix.transpose_apply, reductionProjMatrix]
    by_cases hb : a₁ = reduceEmb C b
    · have hb2 : a₂ ≠ reduceEmb C b := fun h2 ↦ h (hb.trans h2.symm)
      simp [hb, hb2]
    · simp [hb]

/-- The square reduction projection matrix `reductionSquareProjMatrix R C` is idempotent. -/
theorem reductionSquareProjMatrix_mul_self (R : Type*) [Semiring R] {n : ℕ} (C : NeuralCode n) :
    reductionSquareProjMatrix R C * reductionSquareProjMatrix R C =
      reductionSquareProjMatrix R C := by
  rw [reductionSquareProjMatrix_def]
  exact reductionProjMatrix_mul_transpose_idempotent R C

private theorem mul_reductionSquareProjMatrix_apply_reduceEmb (R : Type*) [Semiring R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (C : NeuralCode n) (row : Fin m) (b : Fin (reduceDim C)) :
    (M * reductionSquareProjMatrix R C) row (reduceEmb C b) = M row (reduceEmb C b) := by
  rw [reductionSquareProjMatrix_def, ← Matrix.mul_assoc, Matrix.mul_apply,
    Finset.sum_eq_single b]
  · simp [mul_reductionProjMatrix_apply, reductionProjMatrix]
  · intro b' _ hne
    have hne' : reduceEmb C b ≠ reduceEmb C b' := fun heq ↦ hne ((reduceEmb C).injective heq).symm
    simp [reductionProjMatrix, hne']
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private theorem mul_reductionSquareProjMatrix_apply_of_forall_ne (R : Type*) [Semiring R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (C : NeuralCode n) (row : Fin m) {a : Fin n}
    (ha : ∀ b : Fin (reduceDim C), reduceEmb C b ≠ a) :
    (M * reductionSquareProjMatrix R C) row a = 0 := by
  rw [reductionSquareProjMatrix_def, ← Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  simp [reductionProjMatrix, (ha b).symm]

private theorem binary_mul_reductionSquareProjMatrix (R : Type*) [Semiring R] {m n : ℕ}
    (h01 : (0 : R) ≠ 1) {C : NeuralCode n} (M : Matrix (Fin m) (Fin n) R)
    (supp : ∀ {k}, (Fin k → R) → Finset (Fin k))
    (hsupp : ∀ {k} (v : Fin k → R) i, i ∈ supp v ↔ v i = 1)
    (hM : Finset.univ.image (fun r ↦ supp (M r)) = C) :
    Finset.univ.image (fun r ↦ supp ((M * reductionSquareProjMatrix R C) r)) =
      (reducedCode C).image (Finset.map (reduceEmb C).toEmbedding) := by
  have hrow : ∀ r : Fin m, supp ((M * reductionSquareProjMatrix R C) r) =
      (supp ((M * reductionProjMatrix R C) r)).map (reduceEmb C).toEmbedding := fun r ↦ by
    ext a
    simp only [hsupp, Finset.mem_map, RelEmbedding.coe_toEmbedding, mul_reductionProjMatrix_apply]
    constructor
    · intro ha
      by_cases hex : ∃ b : Fin (reduceDim C), reduceEmb C b = a
      · obtain ⟨b, rfl⟩ := hex
        rw [mul_reductionSquareProjMatrix_apply_reduceEmb] at ha
        exact ⟨b, ha, rfl⟩
      · push Not at hex
        rw [mul_reductionSquareProjMatrix_apply_of_forall_ne R M C r hex] at ha
        exact absurd ha h01
    · rintro ⟨b, hb, rfl⟩
      rwa [mul_reductionSquareProjMatrix_apply_reduceEmb]
  simp_rw [hrow]
  rw [← binary_mul_reductionProjMatrix R M (@supp) hsupp hM, Finset.image_image]
  rfl

/-- Over `BoolSemifield`, right multiplication by `reductionSquareProjMatrix` represents the
image of `ρ(C)` embedded in `Fin n`. -/
theorem representsCode_mul_reductionSquareProjMatrix {m n : ℕ} {C : NeuralCode n}
    {M : Matrix (Fin m) (Fin n) BoolSemifield} (hM : RepresentsCode M C) :
    RepresentsCode (M * reductionSquareProjMatrix BoolSemifield C)
      ((reducedCode C).image (Finset.map (reduceEmb C).toEmbedding)) := by
  rw [representsCode_def, matrixCode_def] at hM ⊢
  exact binary_mul_reductionSquareProjMatrix BoolSemifield boolSemifield_zero_ne_one M
    (@boolVecSupport) (@mem_boolVecSupport_iff) hM

/-- Over `ZMod 2`, right multiplication by `reductionSquareProjMatrix` represents the image of
`ρ(C)` embedded in `Fin n`. -/
theorem f2MatrixRepresentsCode_mul_reductionSquareProjMatrix {m n : ℕ} {C : NeuralCode n}
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} (hM : f2MatrixRepresentsCode M C) :
    f2MatrixRepresentsCode (M * reductionSquareProjMatrix (ZMod 2) C)
      ((reducedCode C).image (Finset.map (reduceEmb C).toEmbedding)) := by
  rw [f2MatrixRepresentsCode_iff] at hM ⊢
  exact binary_mul_reductionSquareProjMatrix (ZMod 2) (by decide) M
    (@vecSupport) (@mem_vecSupport_iff) hM

private def embCodeIso {k n : ℕ} (R : NeuralCode k) (ι : Fin k ↪ Fin n) :
    CodeIso R (R.image (Finset.map ι)) := by
  classical
  let D := R.image (Finset.map ι)
  let f : R → D := fun c ↦ ⟨c.1.map ι, Finset.mem_image_of_mem _ c.2⟩
  have hfilt : ∀ c : Finset (Fin k), Finset.univ.filter (fun i : Fin k ↦ ι i ∈ c.map ι) = c :=
    fun c ↦ by ext i; simp
  have hg_mem : ∀ d ∈ D, Finset.univ.filter (fun i : Fin k ↦ ι i ∈ d) ∈ R := fun d hd ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    rwa [hfilt c]
  let g : D → R := fun d ↦ ⟨Finset.univ.filter (fun i : Fin k ↦ ι i ∈ d.1), hg_mem d.1 d.2⟩
  have hf_trunk : ∀ T, IsTrunk D T →
      IsTrunk R (R.filter (fun c ↦ ∃ hc, (f ⟨c, hc⟩).1 ∈ T)) := by
    rw [CodeMorphism.isTrunk_preimage_iff_simpleTrunk f]; intro j
    by_cases hex : ∃ i : Fin k, ι i = j
    · obtain ⟨i, rfl⟩ := hex
      have heq : R.filter (fun c ↦ ∃ hc, (f ⟨c, hc⟩).1 ∈ simpleTrunk D (ι i)) =
          simpleTrunk R i := by
        ext c; simp only [Finset.mem_filter, mem_simpleTrunk_iff, f, Finset.mem_map]
        exact ⟨fun ⟨hc, _, _, a, ha, hae⟩ ↦ ⟨hc, ι.injective hae ▸ ha⟩,
          fun ⟨hc, hi⟩ ↦ ⟨hc, hc, Finset.mem_image_of_mem _ hc, i, hi, rfl⟩⟩
      rw [heq]; exact IsTrunk.simpleTrunk R i
    · push Not at hex
      have heq : R.filter (fun c ↦ ∃ hc, (f ⟨c, hc⟩).1 ∈ simpleTrunk D j) = ∅ := by
        ext c; simp only [Finset.mem_filter, mem_simpleTrunk_iff, f, Finset.mem_map,
          Finset.notMem_empty, iff_false, not_and, not_exists]
        rintro _ _ _ i _ hij
        exact hex i hij
      rw [heq]; exact IsTrunk.empty R
  have hg_trunk : ∀ T, IsTrunk R T →
      IsTrunk D (D.filter (fun d ↦ ∃ hd, (g ⟨d, hd⟩).1 ∈ T)) := by
    rw [CodeMorphism.isTrunk_preimage_iff_simpleTrunk g]; intro i
    have heq : D.filter (fun d ↦ ∃ hd, (g ⟨d, hd⟩).1 ∈ simpleTrunk R i) =
        simpleTrunk D (ι i) := by
      ext d; simp only [Finset.mem_filter, mem_simpleTrunk_iff, g, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hd, _, _, hi⟩ ↦ ⟨hd, hi⟩, fun ⟨hd, hi⟩ ↦ ⟨hd, hd, hg_mem d hd, hi⟩⟩
    rw [heq]; exact IsTrunk.simpleTrunk D (ι i)
  refine ⟨⟨f, hf_trunk⟩, ⟨g, hg_trunk⟩,
    fun c ↦ Subtype.ext (by simp [f, g]),
    fun d ↦ Subtype.ext ?_⟩
  obtain ⟨c, hc, hcd⟩ := Finset.mem_image.mp d.2
  simp [f, g, ← hcd]

/-- The code represented by `M * reductionSquareProjMatrix BoolSemifield C` is isomorphic to
`ρ(C)`. -/
theorem codesIso_matrixCode_mul_reductionSquareProjMatrix {m n : ℕ} {C : NeuralCode n}
    {M : Matrix (Fin m) (Fin n) BoolSemifield} (hM : RepresentsCode M C) :
    CodesIso (matrixCode (M * reductionSquareProjMatrix BoolSemifield C)) (reducedCode C) := by
  have hrep := representsCode_iff.mp (representsCode_mul_reductionSquareProjMatrix hM)
  rw [hrep]
  exact codesIso_iff.mpr ⟨(embCodeIso (reducedCode C) (reduceEmb C).toEmbedding).symm⟩

/-- Non-degenerate witness on `Fin 2` of two distinct reduced codes that are isomorphic via a
neuron permutation (containing `∅` so neither neuron is redundant to `∅`). -/
theorem isReduced_iso_perm_witness :
    let C : NeuralCode 2 := {∅, {0}, {0, 1}}
    let D : NeuralCode 2 := {∅, {1}, {0, 1}}
    IsReduced C ∧ IsReduced D ∧ CodesIso C D ∧
      ∃ π : Equiv.Perm (Fin 2), D = C.image (Finset.map π.toEmbedding) := by
  intro C D
  have hC : IsReduced C := by
    rw [isReduced_iff]
    refine ⟨fun i htriv ↦ ?_, fun i hred ↦ ?_⟩
    · rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem] at htriv
      exact htriv {0, 1} (mem_simpleTrunk_iff.mpr (by fin_cases i <;> decide))
    · obtain ⟨σ, hr⟩ := isRedundantNeuron_iff.mp hred
      obtain ⟨hiσ, htr⟩ := isRedundantTo_iff.mp hr
      have hmem : ∀ c ∈ C, i ∈ c ↔ σ ⊆ c := fun c hc ↦ by
        have hext := Finset.ext_iff.mp htr c
        simpa [mem_simpleTrunk_iff, mem_trunk_iff, hc] using hext
      have hdec : ∀ (a : Fin 2) (τ : Finset (Fin 2)),
          ¬ (a ∉ τ ∧ ∀ c ∈ ({∅, {0}, {0, 1}} : Finset (Finset (Fin 2))), a ∈ c ↔ τ ⊆ c) := by
        decide
      exact hdec i σ ⟨hiσ, hmem⟩
  have hD : IsReduced D := by
    rw [isReduced_iff]
    refine ⟨fun i htriv ↦ ?_, fun i hred ↦ ?_⟩
    · rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem] at htriv
      exact htriv {0, 1} (mem_simpleTrunk_iff.mpr (by fin_cases i <;> decide))
    · obtain ⟨σ, hr⟩ := isRedundantNeuron_iff.mp hred
      obtain ⟨hiσ, htr⟩ := isRedundantTo_iff.mp hr
      have hmem : ∀ c ∈ D, i ∈ c ↔ σ ⊆ c := fun c hc ↦ by
        have hext := Finset.ext_iff.mp htr c
        simpa [mem_simpleTrunk_iff, mem_trunk_iff, hc] using hext
      have hdec : ∀ (a : Fin 2) (τ : Finset (Fin 2)),
          ¬ (a ∉ τ ∧ ∀ c ∈ ({∅, {1}, {0, 1}} : Finset (Finset (Fin 2))), a ∈ c ↔ τ ⊆ c) := by
        decide
      exact hdec i σ ⟨hiσ, hmem⟩
  have hperm : D = C.image (Finset.map (Equiv.swap (0 : Fin 2) 1).toEmbedding) := by decide
  exact ⟨hC, hD, (isReduced_iso_iff_perm hC hD).mpr ⟨Equiv.swap 0 1, hperm⟩,
    ⟨Equiv.swap 0 1, hperm⟩⟩

end Papers.arxiv_2603_10837
