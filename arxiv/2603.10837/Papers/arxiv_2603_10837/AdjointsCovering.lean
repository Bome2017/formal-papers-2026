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

public import Papers.arxiv_2603_10837.Reduction
public import Mathlib.Order.GaloisConnection.Basic

/-!
# Adjoints of Morphisms and Reduction in BMFs

Formalization of Section 5.2 of `arXiv:2603.10837v1`: lifts and representatives of morphisms,
canonical lifts and completion extensions, the canonical adjoint Galois adjunction, and BMF
preservation under reduction of source and target (including the sufficient root-union condition,
simply redundant preservation, and the Erratum #3 counterexample for `|σ| = 2`), all proved under
standard Lean axioms.

## Main declarations

* `IsLift`, `liftOfTuple`, `representative_equiv_lift`: bijection between morphism
  representatives and Boolean-lattice lifts (`Lem 5.5`).
* `canonicalRep`, `canonicalLift`, `canonicalLift_isLift_of_guard`, `canonicalLift_isLift`,
  `canonicalLift_maps_intersectionCompletion`, `not_isLift_canonicalLift_of_univ_mem`,
  `completionLift`, `completionLift_restrict`, `completionLift_eq_canonicalLift`,
  `existsUnique_codeMorphism_intersectionCompletion_ext`, `canonicalAdjointUniv`,
  `galoisConnection_canonicalAdjoint_canonicalLift`: canonical lift, unconditional completion
  extension (`rmk:hatlift` / Jeffs–Trang Lemma 13), and Galois adjunction
  (`lem:adjointiscanonical`).
* `isBMF_deleteNeuron_of_trivial`, `isBMF_deleteNeuron_of_redundant`,
  `isBMF_comp_reductionIso_inv`, `isFactor_reducedCode_of_isFactor`, `redundancy_in_image`,
  `isBMF_comp_deleteNeuron_of_root_eq`, `isBMF_comp_deleteNeuron_of_trivial`,
  `isBMF_comp_deleteNeuron_of_singleton_redundant`, `isBMF_comp_deleteNeuron_of_simplyRedundant`:
  reduction of source and target in BMFs (`lem:BMFreducesource`, `lem:redundancyinimage`,
  `lem:bmfredundancy`).
* `bmfRedundancyErratumCodeC`, `bmfRedundancyErratumCodeD`,
  `isReduced_bmfRedundancyErratumCodeC`, `isRedundantTo_bmfRedundancyErratumCodeD`,
  `isFactor_bmfRedundancyErratumCodeD_codeC`, `deleteNeuron_bmfRedundancyErratumCodeD`,
  `not_isFactor_deleteNeuron_bmfRedundancyErratumCodeD`: verified 4-neuron Erratum #3
  counterexample for Theorem 5.12.

## Source correspondence

Corresponds to Section 5.2 (Lemma 5.5 through Theorem 5.12, including Remark 5.7 / Jeffs–Trang
Lemma 13) of `arXiv:2603.10837v1`.
-/

public section

namespace Papers.arxiv_2603_10837

open scoped Papers.arxiv_2603_10837

/-! ### Section 5.2: Adjoints of morphisms -/

/-- A morphism `gTilde : 2^[n] → 2^[r]` is a lift of `g : C → D` if it restricts to `g` on
`C`. -/
def IsLift {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r} (g : CodeMorphism C D)
    (gTilde : CodeMorphism (Finset.univ : NeuralCode n) (Finset.univ : NeuralCode r)) : Prop :=
  ∀ c : C, (gTilde ⟨c.1, Finset.mem_univ _⟩).1 = (g c).1

theorem isLift_iff {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r} {g : CodeMorphism C D}
    {gTilde : CodeMorphism (Finset.univ : NeuralCode n) (Finset.univ : NeuralCode r)} :
    IsLift g gTilde ↔ ∀ c : C, (gTilde ⟨c.1, Finset.mem_univ _⟩).1 = (g c).1 := by
  rw [IsLift]

/-- The Boolean-lattice morphism `2^[n] → 2^[r]` represented by a tuple `t : Fin r → 2^[n]`. -/
def liftOfTuple {n r : ℕ} (t : Fin r → Finset (Fin n)) :
    CodeMorphism (Finset.univ : NeuralCode n) (Finset.univ : NeuralCode r) :=
  CodeMorphism.ofTrunks (fun j ↦ trunk Finset.univ (t j))
    (fun j ↦ IsTrunk.trunk Finset.univ (t j)) (fun _ _ ↦ Finset.mem_univ _)

@[simp] theorem liftOfTuple_apply {n r : ℕ} (t : Fin r → Finset (Fin n))
    (σ : (Finset.univ : NeuralCode n)) :
    (liftOfTuple t σ).1 = Finset.univ.filter (fun j ↦ t j ⊆ σ.1) := by
  rw [liftOfTuple, CodeMorphism.ofTrunks_apply]
  ext j; simp

@[simp] theorem liftOfTuple_preimage_simpleTrunk {n r : ℕ} (t : Fin r → Finset (Fin n))
    (j : Fin r) :
    (liftOfTuple t).preimage (simpleTrunk Finset.univ j) = trunk Finset.univ (t j) := by
  ext σ; simp [CodeMorphism.mem_preimage_iff, mem_simpleTrunk_iff, mem_trunk_iff]

/-- When `g` has no trivial neurons in its image, representatives of `g` are in bijection with
lifts of `g` to `2^[n] → 2^[r]`. -/
noncomputable def representative_equiv_lift {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (g : CodeMorphism C D) (hnt : ∀ j : Fin r, (g.preimage (simpleTrunk D j)).Nonempty) :
    {t : Fin r → Finset (Fin n) // ∀ j, t j ∈ trunkGens C (g.preimage (simpleTrunk D j))} ≃
      {gTilde : CodeMorphism (Finset.univ : NeuralCode n) (Finset.univ : NeuralCode r) //
        IsLift g gTilde} where
  toFun t :=
    ⟨liftOfTuple t.1, isLift_iff.mpr fun c ↦ by
      ext j
      have ht := (mem_trunkGens_iff (hnt j)).mp (t.2 j)
      have hmem : c.1 ∈ g.preimage (simpleTrunk D j) ↔ t.1 j ⊆ c.1 := by
        rw [ht, mem_trunk_iff, and_iff_right c.2]
      rw [liftOfTuple_apply, Finset.mem_filter, and_iff_right (Finset.mem_univ _), ← hmem,
        CodeMorphism.coe_mem_preimage_iff, mem_simpleTrunk_iff, and_iff_right (g c).2]⟩
  invFun gTilde :=
    ⟨fun j ↦ codeRoot (gTilde.1.preimage (simpleTrunk Finset.univ j)), fun j ↦ by
      refine (mem_trunkGens_iff (hnt j)).mpr ?_
      have hgt := isLift_iff.mp gTilde.2
      have hmem_gt : ∀ c ∈ g.preimage (simpleTrunk D j),
          c ∈ gTilde.1.preimage (simpleTrunk Finset.univ j) := fun c hc ↦ by
        have hcD := CodeMorphism.mem_preimage_iff.mp hc
        refine CodeMorphism.mem_preimage_iff.mpr ⟨Finset.mem_univ _, mem_simpleTrunk_iff.mpr
          ⟨Finset.mem_univ _, ?_⟩⟩
        rw [hgt ⟨c, hcD.1⟩]; exact (mem_simpleTrunk_iff.mp hcD.2).2
      obtain ⟨c, hc⟩ := hnt j
      have htrunk := trunk_codeRoot_eq_of_nonempty
        (gTilde.1.preimage_simpleTrunk_isTrunk j) ⟨c, hmem_gt c hc⟩
      ext σ; constructor
      · intro hσ
        have hσg := hmem_gt σ hσ
        rw [htrunk, mem_trunk_iff] at hσg
        exact mem_trunk_iff.mpr ⟨(CodeMorphism.mem_preimage_iff.mp hσ).1, hσg.2⟩
      · intro hσ
        obtain ⟨hσC, hsub⟩ := mem_trunk_iff.mp hσ
        have hσg : σ ∈ gTilde.1.preimage (simpleTrunk Finset.univ j) :=
          htrunk ▸ mem_trunk_iff.mpr ⟨Finset.mem_univ _, hsub⟩
        have hj : j ∈ (gTilde.1 ⟨σ, Finset.mem_univ _⟩).1 :=
          (mem_simpleTrunk_iff.mp (CodeMorphism.mem_preimage_iff.mp hσg).2).2
        rw [hgt ⟨σ, hσC⟩] at hj
        exact CodeMorphism.mem_preimage_iff.mpr
          ⟨hσC, mem_simpleTrunk_iff.mpr ⟨(g ⟨σ, hσC⟩).2, hj⟩⟩⟩
  left_inv t := by
    ext j x
    simp only [liftOfTuple_preimage_simpleTrunk, ← relRoot_def]
    exact iff_of_eq (congrArg (x ∈ ·) (eq_relRoot_of_mem (Finset.mem_univ (t.1 j))).symm)
  right_inv gTilde := by
    ext σ j
    simp only [liftOfTuple_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨c, hc⟩ := hnt j
    have hcD := CodeMorphism.mem_preimage_iff.mp hc
    have hgt := isLift_iff.mp gTilde.2
    have hne : (gTilde.1.preimage (simpleTrunk Finset.univ j)).Nonempty := by
      refine ⟨c, CodeMorphism.mem_preimage_iff.mpr ⟨Finset.mem_univ _, mem_simpleTrunk_iff.mpr
        ⟨Finset.mem_univ _, ?_⟩⟩⟩
      rw [hgt ⟨c, hcD.1⟩]; exact (mem_simpleTrunk_iff.mp hcD.2).2
    have htrunk := trunk_codeRoot_eq_of_nonempty (gTilde.1.preimage_simpleTrunk_isTrunk j) hne
    constructor
    · intro hsub
      have hmem : σ.1 ∈ gTilde.1.preimage (simpleTrunk Finset.univ j) :=
        htrunk ▸ mem_trunk_iff.mpr ⟨Finset.mem_univ _, hsub⟩
      exact (mem_simpleTrunk_iff.mp (CodeMorphism.mem_preimage_iff.mp hmem).2).2
    · intro hj
      have hmem : σ.1 ∈ gTilde.1.preimage (simpleTrunk Finset.univ j) :=
        CodeMorphism.coe_mem_preimage_iff.mpr (mem_simpleTrunk_iff.mpr ⟨Finset.mem_univ _, hj⟩)
      rw [htrunk, mem_trunk_iff] at hmem; exact hmem.2

@[simp] theorem representative_equiv_lift_apply {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (g : CodeMorphism C D) (hnt : ∀ j : Fin r, (g.preimage (simpleTrunk D j)).Nonempty)
    (t : {t : Fin r → Finset (Fin n) //
      ∀ j, t j ∈ trunkGens C (g.preimage (simpleTrunk D j))}) :
    (representative_equiv_lift g hnt t).1 = liftOfTuple t.1 := by
  rw [representative_equiv_lift]; rfl

@[simp] theorem representative_equiv_lift_symm_apply {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode r} (g : CodeMorphism C D)
    (hnt : ∀ j : Fin r, (g.preimage (simpleTrunk D j)).Nonempty)
    (gTilde : {gTilde : CodeMorphism (Finset.univ : NeuralCode n)
      (Finset.univ : NeuralCode r) // IsLift g gTilde}) (j : Fin r) :
    ((representative_equiv_lift g hnt).symm gTilde).1 j =
      codeRoot (gTilde.1.preimage (simpleTrunk Finset.univ j)) := by
  rw [representative_equiv_lift]; rfl

/-- Lemma 5.5 phrased in terms of non-trivial neurons of `g.imageCode`: when `g.imageCode` has
no trivial neurons, representatives of `g` are in bijection with lifts of `g` to `2^[n] → 2^[r]`.
-/
noncomputable def representative_equiv_lift_of_not_isTrivialNeuron {n r : ℕ}
    {C : NeuralCode n} {D : NeuralCode r} (g : CodeMorphism C D)
    (hnt : ∀ j : Fin r, ¬ IsTrivialNeuron g.imageCode j) :
    {t : Fin r → Finset (Fin n) // ∀ j, t j ∈ trunkGens C (g.preimage (simpleTrunk D j))} ≃
      {gTilde : CodeMorphism (Finset.univ : NeuralCode n) (Finset.univ : NeuralCode r) //
        IsLift g gTilde} :=
  representative_equiv_lift g
    (fun j ↦ (g.preimage_simpleTrunk_nonempty_iff_not_isTrivialNeuron j).mpr (hnt j))

@[simp] theorem representative_equiv_lift_of_not_isTrivialNeuron_apply {n r : ℕ}
    {C : NeuralCode n} {D : NeuralCode r} (g : CodeMorphism C D)
    (hnt : ∀ j : Fin r, ¬ IsTrivialNeuron g.imageCode j)
    (t : {t : Fin r → Finset (Fin n) //
      ∀ j, t j ∈ trunkGens C (g.preimage (simpleTrunk D j))}) :
    (representative_equiv_lift_of_not_isTrivialNeuron g hnt t).1 = liftOfTuple t.1 := by
  rw [representative_equiv_lift_of_not_isTrivialNeuron, representative_equiv_lift_apply]

/-- The canonical representative `(√f⁻¹(Tk_D(j)))_j` of a morphism `f : C → D`. -/
def canonicalRep {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D) : Fin k → Finset (Fin n) :=
  fun j ↦ codeRoot (f.preimage (simpleTrunk D j))

theorem canonicalRep_def {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D) (j : Fin k) :
    canonicalRep f j = codeRoot (f.preimage (simpleTrunk D j)) := by
  rw [canonicalRep]

/-- The canonical lift `f̂ : 2^[n] → 2^[k]` of `f : C → D`, represented by `canonicalRep f`. -/
def canonicalLift {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D) :
    CodeMorphism (Finset.univ : NeuralCode n) (Finset.univ : NeuralCode k) :=
  liftOfTuple (canonicalRep f)

theorem canonicalLift_def {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D) : canonicalLift f = liftOfTuple (canonicalRep f) := by
  rw [canonicalLift]

@[simp] theorem canonicalLift_apply {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D) (σ : (Finset.univ : NeuralCode n)) :
    (canonicalLift f σ).1 = Finset.univ.filter (fun j ↦ canonicalRep f j ⊆ σ.1) := by
  rw [canonicalLift, liftOfTuple_apply]

/-- The canonical lift restricts to `f` on `C` whenever `f` has no trivial neurons in its
image (or whenever `Finset.univ ∉ C`). -/
theorem canonicalLift_isLift_of_guard {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D)
    (hguard : ∀ j : Fin k, (f.preimage (simpleTrunk D j)).Nonempty ∨ Finset.univ ∉ C) :
    IsLift f (canonicalLift f) := by
  rw [isLift_iff]
  intro c
  ext j
  rw [canonicalLift_apply, Finset.mem_filter, and_iff_right (Finset.mem_univ _), canonicalRep_def]
  constructor
  · intro hsub
    by_cases hne : (f.preimage (simpleTrunk D j)).Nonempty
    · have htr := trunk_codeRoot_eq_of_nonempty (f.preimage_simpleTrunk_isTrunk j) hne
      have hc : c.1 ∈ f.preimage (simpleTrunk D j) := by
        rw [htr]; exact mem_trunk_iff.mpr ⟨c.2, hsub⟩
      exact (mem_simpleTrunk_iff.mp (CodeMorphism.coe_mem_preimage_iff.mp hc)).2
    · have hnu := (hguard j).resolve_left hne
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, codeRoot_empty, Finset.univ_subset_iff] at hsub
      exact absurd (hsub ▸ c.2) hnu
  · intro hj
    have hc : c.1 ∈ f.preimage (simpleTrunk D j) :=
      CodeMorphism.coe_mem_preimage_iff.mpr (mem_simpleTrunk_iff.mpr ⟨(f c).2, hj⟩)
    exact fun x hx ↦ (mem_codeRoot_iff.mp hx) c.1 hc

/-- When `f` has no trivial neurons in its image, `canonicalLift f` is a lift of `f`. -/
theorem canonicalLift_isLift {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D) (hnt : ∀ j : Fin k, (f.preimage (simpleTrunk D j)).Nonempty) :
    IsLift f (canonicalLift f) :=
  canonicalLift_isLift_of_guard f (fun j ↦ Or.inl (hnt j))

private theorem canonicalLift_codeRoot_eq {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D)
    (hguard : ∀ j : Fin k, (f.preimage (simpleTrunk D j)).Nonempty ∨ Finset.univ ∉ C)
    {S : Finset (Finset (Fin n))} (hS : S ⊆ C) (hne : S.Nonempty) :
    (canonicalLift f ⟨codeRoot S, Finset.mem_univ _⟩).1 =
      codeRoot (S.attach.image (fun c ↦ (f ⟨c.1, hS c.2⟩).1)) := by
  ext j
  rw [canonicalLift_apply, Finset.mem_filter, and_iff_right (Finset.mem_univ _), canonicalRep_def,
    mem_codeRoot_iff]
  constructor
  · intro hsub d hd
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hd
    by_cases hne_j : (f.preimage (simpleTrunk D j)).Nonempty
    · have htr := trunk_codeRoot_eq_of_nonempty (f.preimage_simpleTrunk_isTrunk j) hne_j
      have hc : c.1 ∈ f.preimage (simpleTrunk D j) := by
        rw [htr]; refine mem_trunk_iff.mpr ⟨hS c.2, hsub.trans fun x hx ↦ ?_⟩
        exact (mem_codeRoot_iff.mp hx) c.1 c.2
      obtain ⟨_, hmem⟩ := CodeMorphism.mem_preimage_iff.mp hc
      exact (mem_simpleTrunk_iff.mp hmem).2
    · have hnu := (hguard j).resolve_left hne_j
      have hsub' : codeRoot S = Finset.univ := by
        simpa [Finset.not_nonempty_iff_eq_empty.mp hne_j, codeRoot_empty] using hsub
      obtain ⟨c₀, hc₀⟩ := hne
      have huc : c₀ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦
        (mem_codeRoot_iff.mp (hsub' ▸ Finset.mem_univ x)) c₀ hc₀
      exact absurd (huc ▸ hS hc₀) hnu
  · intro h x hx
    refine mem_codeRoot_iff.mpr fun c hcS ↦ ?_
    have hj : j ∈ (f ⟨c, hS hcS⟩).1 :=
      h _ (Finset.mem_image_of_mem _ (Finset.mem_attach S ⟨c, hcS⟩))
    have hc_pre : c ∈ f.preimage (simpleTrunk D j) :=
      CodeMorphism.mem_preimage_iff.mpr ⟨hS hcS, mem_simpleTrunk_iff.mpr ⟨(f ⟨c, hS hcS⟩).2, hj⟩⟩
    exact (mem_codeRoot_iff.mp hx) c hc_pre

/-- `canonicalLift f` maps `intersectionCompletion C` into `intersectionCompletion D` and agrees
with every morphism `Ĉ → D̂` extending `f` on `C`. -/
theorem canonicalLift_maps_intersectionCompletion {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D)
    (hguard : ∀ j : Fin k, (f.preimage (simpleTrunk D j)).Nonempty ∨ Finset.univ ∉ C) :
    (∀ σ ∈ intersectionCompletion C,
      (canonicalLift f ⟨σ, Finset.mem_univ _⟩).1 ∈ intersectionCompletion D) ∧
    (∀ (h : CodeMorphism (intersectionCompletion C) (intersectionCompletion D)),
      (∀ c : C, (h ⟨c.1, subset_intersectionCompletion C c.2⟩).1 = (f c).1) →
      ∀ σ : intersectionCompletion C,
        (h σ).1 = (canonicalLift f ⟨σ.1, Finset.mem_univ _⟩).1) := by
  refine ⟨fun σ hσ ↦ ?_, fun h hext σ ↦ ?_⟩
  · obtain ⟨S, hS, hne, rfl⟩ := mem_intersectionCompletion_iff.mp hσ
    rw [canonicalLift_codeRoot_eq f hguard hS hne]
    refine mem_intersectionCompletion_iff.mpr
      ⟨S.attach.image (fun c ↦ (f ⟨c.1, hS c.2⟩).1), ?_, ?_, rfl⟩
    · intro d hd
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hd
      exact (f ⟨c.1, hS c.2⟩).2
    · obtain ⟨c, hc⟩ := hne
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach S ⟨c, hc⟩)⟩
  · obtain ⟨S, hS, hne, hroot⟩ := mem_intersectionCompletion_iff.mp σ.2
    have heq_root : (canonicalLift f ⟨σ.1, Finset.mem_univ _⟩).1 =
        codeRoot (S.attach.image (fun c ↦ (f ⟨c.1, hS c.2⟩).1)) := by
      rw [← hroot]; exact canonicalLift_codeRoot_eq f hguard hS hne
    rw [heq_root]
    ext j
    rw [mem_codeRoot_iff]
    have htr := h.preimage_simpleTrunk_isTrunk j
    rcases isTrunk_iff.mp htr with hemp | ⟨τ, hτ⟩
    · constructor
      · intro hj
        have hmem : σ.1 ∈ h.preimage (simpleTrunk (intersectionCompletion D) j) :=
          CodeMorphism.coe_mem_preimage_iff.mpr (mem_simpleTrunk_iff.mpr ⟨(h σ).2, hj⟩)
        rw [hemp] at hmem; simp at hmem
      · intro hforall
        obtain ⟨c₀, hc₀⟩ := hne
        have hj := hforall _ (Finset.mem_image_of_mem _ (Finset.mem_attach S ⟨c₀, hc₀⟩))
        rw [← hext ⟨c₀, hS hc₀⟩] at hj
        have hmem : c₀ ∈ h.preimage (simpleTrunk (intersectionCompletion D) j) :=
          CodeMorphism.mem_preimage_iff.mpr ⟨subset_intersectionCompletion C (hS hc₀),
            mem_simpleTrunk_iff.mpr ⟨(h ⟨c₀, subset_intersectionCompletion C (hS hc₀)⟩).2, hj⟩⟩
        rw [hemp] at hmem; simp at hmem
    · have himm : ∀ (x : Finset (Fin n)) (hx : x ∈ intersectionCompletion C),
          j ∈ (h ⟨x, hx⟩).1 ↔ τ ⊆ x := fun x hx ↦ by
        have hmem : x ∈ h.preimage (simpleTrunk (intersectionCompletion D) j) ↔
            j ∈ (h ⟨x, hx⟩).1 := by
          simp [CodeMorphism.mem_preimage_iff, mem_simpleTrunk_iff, hx]
        rw [← hmem, hτ, mem_trunk_iff, and_iff_right hx]
      rw [himm σ.1 σ.2, ← hroot]
      constructor
      · intro hsub d hd
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hd
        rw [← hext ⟨c.1, hS c.2⟩, himm c.1 (subset_intersectionCompletion C (hS c.2))]
        exact hsub.trans fun a ha ↦ (mem_codeRoot_iff.mp ha) c.1 c.2
      · intro hforall a haτ
        refine mem_codeRoot_iff.mpr fun c hcS ↦ ?_
        have hj : j ∈ (f ⟨c, hS hcS⟩).1 :=
          hforall _ (Finset.mem_image_of_mem _ (Finset.mem_attach S ⟨c, hcS⟩))
        rw [← hext ⟨c, hS hcS⟩, himm c (subset_intersectionCompletion C (hS hcS))] at hj
        exact hj haτ

/-- Sharpness witness for `canonicalLift_isLift_of_guard` and
`canonicalLift_maps_intersectionCompletion`: for `C = {Finset.univ} : NeuralCode 1`,
`D = {∅} : NeuralCode 1`, and the unique constant morphism `f : C → D`, `Finset.univ ∈ C`,
`f⁻¹(Tk_D(0)) = ∅`, `canonicalLift f` is not a lift of `f`, and `canonicalLift f Finset.univ` does
not lie in `intersectionCompletion D`. -/
theorem not_isLift_canonicalLift_of_univ_mem :
    let C : NeuralCode 1 := {Finset.univ}
    let D : NeuralCode 1 := {∅}
    ∃ f : CodeMorphism C D,
      Finset.univ ∈ C ∧
      f.preimage (simpleTrunk D 0) = ∅ ∧
      ¬ IsLift f (canonicalLift f) ∧
      (canonicalLift f ⟨Finset.univ, Finset.mem_univ _⟩).1 ∉ intersectionCompletion D := by
  intro C D
  have hfmem : ∀ c ∈ C,
      Finset.univ.filter (fun _ : Fin 1 ↦ c ∈ (∅ : NeuralCode 1)) ∈ D := by
    intro c _
    have h : Finset.univ.filter (fun _ : Fin 1 ↦ c ∈ (∅ : NeuralCode 1)) = ∅ := by
      ext j
      simp
    rw [h]
    exact Finset.mem_singleton_self ∅
  let f : CodeMorphism C D :=
    CodeMorphism.ofTrunks (fun _ ↦ ∅) (fun _ ↦ IsTrunk.empty C) hfmem
  have h0 : (0 : Fin 1) ∈ (canonicalLift f ⟨Finset.univ, Finset.mem_univ _⟩).1 := by
    rw [canonicalLift_apply, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Finset.subset_univ _⟩
  refine ⟨f, Finset.mem_singleton_self Finset.univ, ?_, ?_, ?_⟩
  · exact CodeMorphism.ofTrunks_preimage_simpleTrunk _ _ hfmem 0
  · intro hlift
    have heq := isLift_iff.mp hlift ⟨Finset.univ, Finset.mem_singleton_self Finset.univ⟩
    have hf0 : (f ⟨Finset.univ, Finset.mem_singleton_self Finset.univ⟩).1 = ∅ :=
      Finset.mem_singleton.mp (f ⟨Finset.univ, Finset.mem_singleton_self Finset.univ⟩).2
    rw [heq, hf0] at h0
    exact Finset.notMem_empty 0 h0
  · intro hmem
    obtain ⟨S, hSD, ⟨s, hs⟩, hroot⟩ := mem_intersectionCompletion_iff.mp hmem
    have hs0 : s = ∅ := Finset.mem_singleton.mp (hSD hs)
    have h0root : (0 : Fin 1) ∈ codeRoot S := hroot.symm ▸ h0
    exact Finset.notMem_empty 0 (hs0 ▸ (mem_codeRoot_iff.mp h0root) s hs)

private theorem filter_canonicalRep_codeRoot_eq {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D) {S : Finset (Finset (Fin n))} (hS : S ⊆ C) (hne : S.Nonempty) :
    Finset.univ.filter (fun j ↦
      (f.preimage (simpleTrunk D j)).Nonempty ∧ canonicalRep f j ⊆ codeRoot S) =
      codeRoot (S.attach.image (fun c ↦ (f ⟨c.1, hS c.2⟩).1)) := by
  ext j
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), mem_codeRoot_iff]
  constructor
  · rintro ⟨hne_j, hsub⟩ d hd
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hd
    have htr := trunk_codeRoot_eq_of_nonempty (f.preimage_simpleTrunk_isTrunk j) hne_j
    have hc : c.1 ∈ f.preimage (simpleTrunk D j) := by
      rw [htr, ← canonicalRep_def]
      refine mem_trunk_iff.mpr ⟨hS c.2, hsub.trans fun x hx ↦ ?_⟩
      exact (mem_codeRoot_iff.mp hx) c.1 c.2
    obtain ⟨_, hmem⟩ := CodeMorphism.mem_preimage_iff.mp hc
    exact (mem_simpleTrunk_iff.mp hmem).2
  · intro h
    obtain ⟨c₀, hc₀⟩ := hne
    have hj₀ : j ∈ (f ⟨c₀, hS hc₀⟩).1 :=
      h _ (Finset.mem_image_of_mem _ (Finset.mem_attach S ⟨c₀, hc₀⟩))
    have hne_j : (f.preimage (simpleTrunk D j)).Nonempty :=
      ⟨c₀, CodeMorphism.mem_preimage_iff.mpr
        ⟨hS hc₀, mem_simpleTrunk_iff.mpr ⟨(f ⟨c₀, hS hc₀⟩).2, hj₀⟩⟩⟩
    refine ⟨hne_j, fun x hx ↦ mem_codeRoot_iff.mpr fun c hcS ↦ ?_⟩
    have hj : j ∈ (f ⟨c, hS hcS⟩).1 :=
      h _ (Finset.mem_image_of_mem _ (Finset.mem_attach S ⟨c, hcS⟩))
    have hc_pre : c ∈ f.preimage (simpleTrunk D j) :=
      CodeMorphism.mem_preimage_iff.mpr
        ⟨hS hcS, mem_simpleTrunk_iff.mpr ⟨(f ⟨c, hS hcS⟩).2, hj⟩⟩
    rw [canonicalRep_def] at hx
    exact (mem_codeRoot_iff.mp hx) c hc_pre

/-- Unconditional canonical extension `completionLift f : Ĉ → D̂` of `f : C → D` to the
intersection completions (Remark 5.7 / Jeffs–Trang Lemma 13), sending trivial target neurons
(`f⁻¹(Tk_D(j)) = ∅`) to the empty trunk `∅`. -/
def completionLift {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k} (f : CodeMorphism C D) :
    CodeMorphism (intersectionCompletion C) (intersectionCompletion D) :=
  CodeMorphism.ofTrunks
    (fun j ↦ if (f.preimage (simpleTrunk D j)).Nonempty then
      trunk (intersectionCompletion C) (canonicalRep f j) else ∅)
    (fun j ↦ by
      split_ifs
      · exact IsTrunk.trunk _ _
      · exact IsTrunk.empty _)
    (fun σ hσ ↦ by
      have hfilt : Finset.univ.filter (fun j ↦ σ ∈
          if (f.preimage (simpleTrunk D j)).Nonempty then
            trunk (intersectionCompletion C) (canonicalRep f j) else ∅) =
          Finset.univ.filter (fun j ↦
            (f.preimage (simpleTrunk D j)).Nonempty ∧ canonicalRep f j ⊆ σ) := by
        ext j
        rw [Finset.mem_filter, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
          and_iff_right (Finset.mem_univ _)]
        split_ifs with hne
        · rw [mem_trunk_iff, and_iff_right hσ]
          exact ⟨fun h ↦ ⟨hne, h⟩, fun ⟨_, h⟩ ↦ h⟩
        · exact ⟨fun h ↦ absurd h (Finset.notMem_empty _), fun ⟨h, _⟩ ↦ absurd h hne⟩
      obtain ⟨S, hS, hne, rfl⟩ := mem_intersectionCompletion_iff.mp hσ
      rw [hfilt, filter_canonicalRep_codeRoot_eq f hS hne]
      refine mem_intersectionCompletion_iff.mpr
        ⟨S.attach.image (fun c ↦ (f ⟨c.1, hS c.2⟩).1), ?_, ?_, rfl⟩
      · intro d hd
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hd
        exact (f ⟨c.1, hS c.2⟩).2
      · obtain ⟨c, hc⟩ := hne
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach S ⟨c, hc⟩)⟩)

@[simp] theorem completionLift_apply {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D) (σ : intersectionCompletion C) :
    (completionLift f σ).1 = Finset.univ.filter (fun j ↦
      (f.preimage (simpleTrunk D j)).Nonempty ∧ canonicalRep f j ⊆ σ.1) := by
  rw [completionLift, CodeMorphism.ofTrunks_apply]
  ext j
  rw [Finset.mem_filter, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    and_iff_right (Finset.mem_univ _)]
  split_ifs with hne
  · rw [mem_trunk_iff, and_iff_right σ.2]
    exact ⟨fun h ↦ ⟨hne, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · exact ⟨fun h ↦ absurd h (Finset.notMem_empty _), fun ⟨h, _⟩ ↦ absurd h hne⟩

/-- `completionLift f` restricts to `f` on `C ⊆ intersectionCompletion C` unconditionally. -/
theorem completionLift_restrict {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D) (c : C) :
    (completionLift f ⟨c.1, subset_intersectionCompletion C c.2⟩).1 = (f c).1 := by
  rw [completionLift_apply]
  ext j
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨hne, hsub⟩
    have htr := trunk_codeRoot_eq_of_nonempty (f.preimage_simpleTrunk_isTrunk j) hne
    have hc : c.1 ∈ f.preimage (simpleTrunk D j) := by
      rw [htr, ← canonicalRep_def]
      exact mem_trunk_iff.mpr ⟨c.2, hsub⟩
    exact (mem_simpleTrunk_iff.mp (CodeMorphism.coe_mem_preimage_iff.mp hc)).2
  · intro hj
    have hc : c.1 ∈ f.preimage (simpleTrunk D j) :=
      CodeMorphism.coe_mem_preimage_iff.mpr (mem_simpleTrunk_iff.mpr ⟨(f c).2, hj⟩)
    exact ⟨⟨c.1, hc⟩, fun x hx ↦ (mem_codeRoot_iff.mp (canonicalRep_def f j ▸ hx)) c.1 hc⟩

/-- Under the guard condition `hguard`, `completionLift f` agrees with `canonicalLift f` on
`intersectionCompletion C`. -/
theorem completionLift_eq_canonicalLift {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D)
    (hguard : ∀ j : Fin k, (f.preimage (simpleTrunk D j)).Nonempty ∨ Finset.univ ∉ C)
    (σ : intersectionCompletion C) :
    (completionLift f σ).1 = (canonicalLift f ⟨σ.1, Finset.mem_univ _⟩).1 := by
  rw [completionLift_apply, canonicalLift_apply]
  ext j
  rw [Finset.mem_filter, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    and_iff_right (Finset.mem_univ _)]
  refine ⟨fun ⟨_, hsub⟩ ↦ hsub, fun hsub ↦ ⟨?_, hsub⟩⟩
  by_contra hne
  have hnu := (hguard j).resolve_left hne
  have hsub' : σ.1 = Finset.univ := by
    rw [canonicalRep_def, Finset.not_nonempty_iff_eq_empty.mp hne, codeRoot_empty,
      Finset.univ_subset_iff] at hsub
    exact hsub
  obtain ⟨S, hS, ⟨c₀, hc₀⟩, hroot⟩ := mem_intersectionCompletion_iff.mp σ.2
  have hc₀u : c₀ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦
    (mem_codeRoot_iff.mp ((hroot.trans hsub').symm ▸ Finset.mem_univ x)) c₀ hc₀
  exact absurd (hc₀u ▸ hS hc₀) hnu

/-- Remark 5.7 (Jeffs–Trang Lemma 13): every morphism `f : C → D` extends uniquely to a morphism
`intersectionCompletion C → intersectionCompletion D`. -/
theorem existsUnique_codeMorphism_intersectionCompletion_ext {n k : ℕ} {C : NeuralCode n}
    {D : NeuralCode k} (f : CodeMorphism C D) :
    ∃! h : CodeMorphism (intersectionCompletion C) (intersectionCompletion D),
      ∀ c : C, (h ⟨c.1, subset_intersectionCompletion C c.2⟩).1 = (f c).1 := by
  refine ⟨completionLift f, completionLift_restrict f, fun h hext ↦ ?_⟩
  refine CodeMorphism.ext fun σ ↦ Subtype.ext ?_
  obtain ⟨S, hS, hne, hroot⟩ := mem_intersectionCompletion_iff.mp σ.2
  have heq_root : (completionLift f σ).1 =
      codeRoot (S.attach.image (fun c ↦ (f ⟨c.1, hS c.2⟩).1)) := by
    rw [completionLift_apply, ← hroot, filter_canonicalRep_codeRoot_eq f hS hne]
  rw [heq_root]
  ext j
  rw [mem_codeRoot_iff]
  rcases isTrunk_iff.mp (h.preimage_simpleTrunk_isTrunk j) with hemp | ⟨τ, hτ⟩
  · constructor
    · intro hj
      have hmem : σ.1 ∈ h.preimage (simpleTrunk (intersectionCompletion D) j) :=
        CodeMorphism.coe_mem_preimage_iff.mpr (mem_simpleTrunk_iff.mpr ⟨(h σ).2, hj⟩)
      rw [hemp] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    · intro hforall
      obtain ⟨c₀, hc₀⟩ := hne
      have hj := hforall _ (Finset.mem_image_of_mem _ (Finset.mem_attach S ⟨c₀, hc₀⟩))
      rw [← hext ⟨c₀, hS hc₀⟩] at hj
      have hmem : c₀ ∈ h.preimage (simpleTrunk (intersectionCompletion D) j) :=
        CodeMorphism.mem_preimage_iff.mpr ⟨subset_intersectionCompletion C (hS hc₀),
          mem_simpleTrunk_iff.mpr ⟨(h ⟨c₀, subset_intersectionCompletion C (hS hc₀)⟩).2, hj⟩⟩
      rw [hemp] at hmem
      exact absurd hmem (Finset.notMem_empty _)
  · have himm : ∀ (x : Finset (Fin n)) (hx : x ∈ intersectionCompletion C),
        j ∈ (h ⟨x, hx⟩).1 ↔ τ ⊆ x := fun x hx ↦ by
      have hmem : x ∈ h.preimage (simpleTrunk (intersectionCompletion D) j) ↔
          j ∈ (h ⟨x, hx⟩).1 :=
        ⟨fun h' ↦ (mem_simpleTrunk_iff.mp (CodeMorphism.mem_preimage_iff.mp h').2).2,
          fun hj ↦ CodeMorphism.mem_preimage_iff.mpr
            ⟨hx, mem_simpleTrunk_iff.mpr ⟨(h ⟨x, hx⟩).2, hj⟩⟩⟩
      rw [← hmem, hτ, mem_trunk_iff, and_iff_right hx]
    rw [himm σ.1 σ.2, ← hroot]
    constructor
    · intro hsub d hd
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hd
      rw [← hext ⟨c.1, hS c.2⟩, himm c.1 (subset_intersectionCompletion C (hS c.2))]
      exact hsub.trans fun a ha ↦ (mem_codeRoot_iff.mp ha) c.1 c.2
    · intro hforall a haτ
      refine mem_codeRoot_iff.mpr fun c hcS ↦ ?_
      have hj : j ∈ (f ⟨c, hS hcS⟩).1 :=
        hforall _ (Finset.mem_image_of_mem _ (Finset.mem_attach S ⟨c, hcS⟩))
      rw [← hext ⟨c, hS hcS⟩, himm c (subset_intersectionCompletion C (hS hcS))] at hj
      exact hj haτ

/-- The canonical adjoint extended to `Finset (Fin k) → Finset (Fin n)`. -/
def canonicalAdjointUniv {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D) : Finset (Fin k) → Finset (Fin n) :=
  fun d ↦ d.biUnion (canonicalRep f)

theorem canonicalAdjointUniv_def {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D) (d : Finset (Fin k)) :
    canonicalAdjointUniv f d = d.biUnion (canonicalRep f) := by
  rw [canonicalAdjointUniv]

theorem canonicalAdjoint_eq_canonicalAdjointUniv {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    (f : CodeMorphism C D) (d : D) :
    canonicalAdjoint f d = canonicalAdjointUniv f d.1 := by
  rw [canonicalAdjoint_def, canonicalAdjointUniv_def]
  exact Finset.biUnion_congr rfl fun j _ ↦ (canonicalRep_def f j).symm

/-- `canonicalAdjointUniv f` and `canonicalLift f` form a Galois connection between `2^[k]`
and `2^[n]`. -/
theorem galoisConnection_canonicalAdjoint_canonicalLift {n k : ℕ} {C : NeuralCode n}
    {D : NeuralCode k} (f : CodeMorphism C D) :
    GaloisConnection (canonicalAdjointUniv f)
      (fun σ ↦ (canonicalLift f ⟨σ, Finset.mem_univ _⟩).1) := by
  intro d σ
  dsimp only
  rw [canonicalAdjointUniv_def, canonicalLift_apply, Finset.biUnion_subset_iff_forall_subset,
    Finset.subset_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Lemma 5.9 (`lem:adjointiscanonical`): the canonical adjoint `fᵀ` and canonical lift `f̂`
satisfy `fᵀ(d) ⊆ σ ↔ d ⊆ f̂(σ)` for every `d ∈ D` and `σ ⊆ Fin n`. -/
theorem canonicalAdjoint_subset_iff_subset_canonicalLift {n k : ℕ} {C : NeuralCode n}
    {D : NeuralCode k} (f : CodeMorphism C D) (d : D) (σ : Finset (Fin n)) :
    canonicalAdjoint f d ⊆ σ ↔ d.1 ⊆ (canonicalLift f ⟨σ, Finset.mem_univ _⟩).1 := by
  rw [canonicalAdjoint_eq_canonicalAdjointUniv]
  exact galoisConnection_canonicalAdjoint_canonicalLift f d.1 σ

private theorem isBMF_comp_invMorphism_of_iso {n m k : ℕ} {C : NeuralCode n} {C' : NeuralCode m}
    {D : NeuralCode k} {f : CodeMorphism C D} (hf : IsBMF f) (e : CodeIso C C')
    (emb : Fin m → Fin n) (he : ∀ c : C, ∀ a : Fin m, a ∈ (e c).1 ↔ emb a ∈ c.1) :
    IsBMF (f.comp e.invMorphism) := by
  let f' := f.comp e.invMorphism
  obtain ⟨hf_surj, hf_adj⟩ := isBMF_iff.mp hf
  refine isBMF_iff.mpr ⟨fun d ↦ ?_, fun c' ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hf_surj d
    exact ⟨e c, by rw [CodeMorphism.comp_apply, e.left_inv, hc]⟩
  let c : C := e.invMorphism c'
  have hec : e c = c' := e.right_inv c'
  have hroot : ∀ (S : NeuralCode n), S ⊆ C → ∀ (a : Fin m),
      a ∈ codeRoot (e.invMorphism.preimage S) ↔ emb a ∈ codeRoot S := fun S hS a ↦ by
    simp only [mem_codeRoot_iff, CodeMorphism.mem_preimage_iff]
    refine ⟨fun h x hx ↦ ?_, fun h x ⟨hx, hxS⟩ ↦ ?_⟩
    · have hl : e.invMorphism (e ⟨x, hS hx⟩) = ⟨x, hS hx⟩ := e.left_inv ⟨x, hS hx⟩
      have hmem : ∃ hc : (e ⟨x, hS hx⟩).1 ∈ C',
          (e.invMorphism ⟨(e ⟨x, hS hx⟩).1, hc⟩).1 ∈ S :=
        ⟨(e ⟨x, hS hx⟩).2, by
          change (e.invMorphism (e ⟨x, hS hx⟩)).1 ∈ S
          rw [hl]; exact hx⟩
      exact (he ⟨x, hS hx⟩ a).mp (h _ hmem)
    · have h1 := (he (e.invMorphism ⟨x, hx⟩) a).mpr (h _ hxS)
      have hr : e (e.invMorphism ⟨x, hx⟩) = ⟨x, hx⟩ := e.right_inv ⟨x, hx⟩
      rwa [hr] at h1
  ext a
  rw [canonicalAdjoint_def, Finset.mem_biUnion]
  have hca := hf_adj c
  rw [canonicalAdjoint_def] at hca
  have hfc : (f' c').1 = (f c).1 :=
    congrArg Subtype.val (CodeMorphism.comp_apply f e.invMorphism c')
  rw [hfc]
  constructor
  · rintro ⟨j, hj, ha⟩
    have hpre : f'.preimage (simpleTrunk D j) =
        e.invMorphism.preimage (f.preimage (simpleTrunk D j)) :=
      CodeMorphism.preimage_comp f e.invMorphism (simpleTrunk D j)
    rw [hpre, hroot _ (CodeMorphism.preimage_subset f (simpleTrunk D j))] at ha
    have hemb : emb a ∈ c.1 := hca ▸ Finset.mem_biUnion.mpr ⟨j, hj, ha⟩
    have hae := (he c a).mpr hemb
    rwa [hec] at hae
  · intro ha
    rw [← hec] at ha
    have hemb := (he c a).mp ha
    rw [← hca, Finset.mem_biUnion] at hemb
    obtain ⟨j, hj, haj⟩ := hemb
    refine ⟨j, hj, ?_⟩
    rw [CodeMorphism.preimage_comp, hroot _ (CodeMorphism.preimage_subset f (simpleTrunk D j))]
    exact haj

/-- Deleting a trivial neuron from the source code preserves being a BMF. -/
theorem isBMF_deleteNeuron_of_trivial {n k : ℕ} {C : NeuralCode (n + 1)} {D : NeuralCode k}
    {f : CodeMorphism C D} (hf : IsBMF f) (i : Fin (n + 1)) (hi : IsTrivialNeuron C i) :
    IsBMF (f.comp (deleteNeuronIso_of_trivial C i hi).invMorphism) := by
  refine isBMF_comp_invMorphism_of_iso hf (deleteNeuronIso_of_trivial C i hi) i.succAbove ?_
  intro c a
  rw [show (deleteNeuronIso_of_trivial C i hi c).1 = (deleteNeuronMorphism C i c).1 from
    congrArg (fun m ↦ (m c).1) (deleteNeuronIso_of_trivial_toMorphism C i hi),
    deleteNeuronMorphism_apply, mem_deleteNeuronWord_iff]

/-- Deleting a redundant neuron from the source code preserves being a BMF. -/
theorem isBMF_deleteNeuron_of_redundant {n k : ℕ} {C : NeuralCode (n + 1)} {D : NeuralCode k}
    {f : CodeMorphism C D} (hf : IsBMF f) (i : Fin (n + 1)) (hi : IsRedundantNeuron C i) :
    IsBMF (f.comp (deleteNeuronIso_of_redundant C i hi).invMorphism) := by
  refine isBMF_comp_invMorphism_of_iso hf (deleteNeuronIso_of_redundant C i hi) i.succAbove ?_
  intro c a
  rw [show (deleteNeuronIso_of_redundant C i hi c).1 = (deleteNeuronMorphism C i c).1 from
    congrArg (fun m ↦ (m c).1) (deleteNeuronIso_of_redundant_toMorphism C i hi),
    deleteNeuronMorphism_apply, mem_deleteNeuronWord_iff]

/-- If `f : C → D` is a BMF, then `f ∘ ρ⁻¹ : ρ(C) → D` is a BMF. -/
theorem isBMF_comp_reductionIso_inv {n k : ℕ} {C : NeuralCode n} {D : NeuralCode k}
    {f : CodeMorphism C D} (hf : IsBMF f) :
    IsBMF (f.comp (reductionIso C).invMorphism) := by
  refine isBMF_comp_invMorphism_of_iso hf (reductionIso C) (reduceEmb C) ?_
  intro c a
  rw [reductionIso_apply, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- If `D` is a factor of `C`, then `D` is a factor of `ρ(C)`. -/
theorem isFactor_reducedCode_of_isFactor {k n : ℕ} {D : NeuralCode k} {C : NeuralCode n}
    (h : IsFactor D C) : IsFactor D (reducedCode C) := by
  obtain ⟨f, hf⟩ := isFactor_iff.mp h
  exact isFactor_iff.mpr ⟨_, isBMF_comp_reductionIso_inv hf⟩

private theorem comp_deleteNeuronMorphism_surjective {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode (r + 1)} {f : CodeMorphism C D} (hf : Function.Surjective f)
    (k : Fin (r + 1)) : Function.Surjective ((deleteNeuronMorphism D k).comp f) := fun ⟨d, hd⟩ ↦ by
  obtain ⟨y, hy, rfl⟩ := mem_deleteNeuron_iff.mp hd
  obtain ⟨c, hc⟩ := hf ⟨y, hy⟩
  exact ⟨c, Subtype.ext (by rw [CodeMorphism.comp_apply, hc, deleteNeuronMorphism_apply])⟩

private theorem mem_comp_deleteNeuronMorphism_iff {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode (r + 1)} (f : CodeMorphism C D) (k : Fin (r + 1)) (c : C) (j : Fin r) :
    j ∈ (((deleteNeuronMorphism D k).comp f) c).1 ↔ k.succAbove j ∈ (f c).1 := by
  simp [CodeMorphism.comp_apply, deleteNeuronMorphism_apply, mem_deleteNeuronWord_iff]

private theorem preimage_comp_deleteNeuronMorphism {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode (r + 1)} (f : CodeMorphism C D) (k : Fin (r + 1)) (j : Fin r) :
    ((deleteNeuronMorphism D k).comp f).preimage (simpleTrunk (deleteNeuron D k) j) =
      f.preimage (simpleTrunk D (k.succAbove j)) := by
  ext x
  simp only [CodeMorphism.mem_preimage_iff, CodeMorphism.comp_apply, mem_simpleTrunk_iff,
    deleteNeuronMorphism_apply, mem_deleteNeuronWord_iff]
  exact ⟨fun ⟨hx, _, hm⟩ ↦ ⟨hx, (f ⟨x, hx⟩).2, hm⟩,
    fun ⟨hx, _, hm⟩ ↦ ⟨hx, mem_deleteNeuron_iff.mpr ⟨_, (f ⟨x, hx⟩).2, rfl⟩, hm⟩⟩

/-- Composing a surjective morphism `f : C → D` with deletion of a redundant neuron `k` in `D`
deletes entry `k` from any representative of `f`, and `deleteNeuron D k` is isomorphic to `D`.
-/
theorem redundancy_in_image {n r : ℕ} {C : NeuralCode n} {D : NeuralCode (r + 1)}
    (f : CodeMorphism C D) (hf : Function.Surjective f) (k : Fin (r + 1))
    (hk : IsRedundantNeuron D k) :
    let f' := (deleteNeuronMorphism D k).comp f
    Function.Surjective f' ∧
    (∀ j : Fin r, f'.preimage (simpleTrunk (deleteNeuron D k) j) =
      f.preimage (simpleTrunk D (k.succAbove j))) ∧
    (∀ (τ : Fin (r + 1) → Finset (Fin n)),
      (∀ i, τ i ∈ trunkGens C (f.preimage (simpleTrunk D i))) →
      ∀ j, τ (k.succAbove j) ∈ trunkGens C (f'.preimage (simpleTrunk (deleteNeuron D k) j))) ∧
    CodesIso (deleteNeuron D k) D :=
  ⟨comp_deleteNeuronMorphism_surjective hf k,
    fun j ↦ preimage_comp_deleteNeuronMorphism f k j,
    fun _ hτ j ↦ by rw [preimage_comp_deleteNeuronMorphism]; exact hτ (k.succAbove j),
    codesIso_iff.mpr ⟨(deleteNeuronIso_of_redundant D k hk).symm⟩⟩

/-- Deleting neuron `k` in the target of a BMF `f : C → D` yields a BMF whenever `k` is
redundant to `σ` and `canonicalRep f k` equals the union of `canonicalRep f j` over `j ∈ σ`. -/
theorem isBMF_comp_deleteNeuron_of_root_eq {n r : ℕ} {C : NeuralCode n} {D : NeuralCode (r + 1)}
    {f : CodeMorphism C D} (hf : IsBMF f) {k : Fin (r + 1)} {σ : Finset (Fin (r + 1))}
    (hk : IsRedundantTo D k σ)
    (hroot : canonicalRep f k = σ.biUnion (canonicalRep f)) :
    IsBMF ((deleteNeuronMorphism D k).comp f) := by
  let f' := (deleteNeuronMorphism D k).comp f
  obtain ⟨hf_surj, hf_adj⟩ := isBMF_iff.mp hf
  refine isBMF_iff.mpr ⟨comp_deleteNeuronMorphism_surjective hf_surj k, fun c ↦ ?_⟩
  have hrep : ∀ j : Fin r, canonicalRep f' j = canonicalRep f (k.succAbove j) := fun j ↦ by
    rw [canonicalRep_def, canonicalRep_def, preimage_comp_deleteNeuronMorphism]
  have hk_not : k ∉ σ := (isRedundantTo_iff.mp hk).1
  have hk_iff : ∀ d ∈ D, (k ∈ d ↔ σ ⊆ d) := fun d hd ↦ by
    simpa [mem_simpleTrunk_iff, mem_trunk_iff, hd] using
      Finset.ext_iff.mp (isRedundantTo_iff.mp hk).2 d
  ext x
  have hca := hf_adj c
  rw [canonicalAdjoint_def] at hca
  rw [canonicalAdjoint_def, Finset.mem_biUnion, ← hca, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hx⟩
    rw [← canonicalRep_def, hrep j] at hx
    exact ⟨k.succAbove j, (mem_comp_deleteNeuronMorphism_iff f k c j).mp hj, hx⟩
  · rintro ⟨i, hi, hx⟩
    rw [← canonicalRep_def] at hx
    by_cases hik : i = k
    · subst hik
      rw [hroot, Finset.mem_biUnion] at hx
      obtain ⟨b, hbσ, hxb⟩ := hx
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (fun hbi : b = i ↦ hk_not (hbi ▸ hbσ))
      refine ⟨j, (mem_comp_deleteNeuronMorphism_iff f i c j).mpr
        ((hk_iff _ (f c).2).mp hi hbσ), ?_⟩
      rw [← canonicalRep_def, hrep j]; exact hxb
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      refine ⟨j, (mem_comp_deleteNeuronMorphism_iff f k c j).mpr hi, ?_⟩
      rw [← canonicalRep_def, hrep j]; exact hx

/-- Deleting a trivial neuron from the target of a BMF yields a BMF. -/
theorem isBMF_comp_deleteNeuron_of_trivial {n r : ℕ} {C : NeuralCode n} {D : NeuralCode (r + 1)}
    {f : CodeMorphism C D} (hf : IsBMF f) {k : Fin (r + 1)} (hk : IsTrivialNeuron D k) :
    IsBMF ((deleteNeuronMorphism D k).comp f) := by
  obtain ⟨hf_surj, hf_adj⟩ := isBMF_iff.mp hf
  refine isBMF_iff.mpr ⟨comp_deleteNeuronMorphism_surjective hf_surj k, fun c ↦ ?_⟩
  have hk_not : k ∉ (f c).1 := by
    rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem] at hk
    exact fun hmem ↦ hk _ (mem_simpleTrunk_iff.mpr ⟨(f c).2, hmem⟩)
  ext x
  have hca := hf_adj c
  rw [canonicalAdjoint_def] at hca
  rw [canonicalAdjoint_def, Finset.mem_biUnion, ← hca, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hx⟩
    rw [preimage_comp_deleteNeuronMorphism] at hx
    exact ⟨k.succAbove j, (mem_comp_deleteNeuronMorphism_iff f k c j).mp hj, hx⟩
  · rintro ⟨i, hi, hx⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (fun hik : i = k ↦ hk_not (hik ▸ hi))
    refine ⟨j, (mem_comp_deleteNeuronMorphism_iff f k c j).mpr hi, ?_⟩
    rw [preimage_comp_deleteNeuronMorphism]; exact hx

/-- Deleting a singleton-redundant neuron from the target of a BMF yields a BMF unconditionally. -/
theorem isBMF_comp_deleteNeuron_of_singleton_redundant {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode (r + 1)} {f : CodeMorphism C D} (hf : IsBMF f) {k j : Fin (r + 1)}
    (hk : IsRedundantTo D k {j}) :
    IsBMF ((deleteNeuronMorphism D k).comp f) := by
  refine isBMF_comp_deleteNeuron_of_root_eq hf hk ?_
  have htr : simpleTrunk D k = simpleTrunk D j := by
    simpa [simpleTrunk_def] using (isRedundantTo_iff.mp hk).2
  simp [canonicalRep_def, htr]

/-- Target-reduction property for simply redundant neurons (`|σ| ≤ 1`) when `C` is reduced:
deleting a simply redundant neuron from `D` preserves being a BMF and yields a factor
`deleteNeuron D k` of `C`. -/
theorem isBMF_comp_deleteNeuron_of_simplyRedundant {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode (r + 1)} (hC : IsReduced C) {f : CodeMorphism C D} (hf : IsBMF f)
    {k : Fin (r + 1)} (hk : IsSimplyRedundantNeuron D k) :
    IsBMF ((deleteNeuronMorphism D k).comp f) ∧ IsFactor (deleteNeuron D k) C := by
  obtain ⟨σ, hcard, hred⟩ := isSimplyRedundantNeuron_iff.mp hk
  have hbmf : IsBMF ((deleteNeuronMorphism D k).comp f) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      subst h0
      refine isBMF_comp_deleteNeuron_of_root_eq hf hred ?_
      have htr : simpleTrunk D k = D := by
        simpa [trunk_empty] using (isRedundantTo_iff.mp hred).2
      rw [canonicalRep_def, htr, CodeMorphism.preimage_self, Finset.biUnion_empty]
      ext x
      simp only [mem_codeRoot_iff, Finset.notMem_empty, iff_false]
      intro hall
      have htriv : IsRedundantTo C x ∅ := isRedundantTo_iff.mpr
        ⟨Finset.notMem_empty x, by
          ext c; simp only [mem_simpleTrunk_iff, trunk_empty]
          exact ⟨fun hc ↦ hc.1, fun hc ↦ ⟨hc, hall c hc⟩⟩⟩
      exact (isReduced_iff.mp hC).2 x (isRedundantNeuron_iff.mpr ⟨∅, htriv⟩)
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
      subst hj
      exact isBMF_comp_deleteNeuron_of_singleton_redundant hf hred
  exact ⟨hbmf, isFactor_iff.mpr ⟨_, hbmf⟩⟩

/-- Erratum #3 source code `C ⊆ 2^[4]` (reduced). -/
def bmfRedundancyErratumCodeC : NeuralCode 4 :=
  {∅, {2, 3}, {1}, {1, 2, 3}, {0}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2, 3}}

theorem bmfRedundancyErratumCodeC_def :
    bmfRedundancyErratumCodeC =
      {∅, {2, 3}, {1}, {1, 2, 3}, {0}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2, 3}} := by
  rw [bmfRedundancyErratumCodeC]

theorem mem_bmfRedundancyErratumCodeC_iff {c : Finset (Fin 4)} :
    c ∈ bmfRedundancyErratumCodeC ↔
      c = ∅ ∨ c = {2, 3} ∨ c = {1} ∨ c = {1, 2, 3} ∨
        c = {0} ∨ c = {0, 2, 3} ∨ c = {0, 1, 3} ∨ c = {0, 1, 2, 3} := by
  simp [bmfRedundancyErratumCodeC]

/-- Erratum #3 target code `D ⊆ 2^[4]`, where neuron `3` is redundant to `{0, 1}`. -/
def bmfRedundancyErratumCodeD : NeuralCode 4 :=
  {∅, {2}, {1}, {1, 2}, {0}, {0, 2}, {0, 1, 3}, {0, 1, 2, 3}}

theorem bmfRedundancyErratumCodeD_def :
    bmfRedundancyErratumCodeD =
      {∅, {2}, {1}, {1, 2}, {0}, {0, 2}, {0, 1, 3}, {0, 1, 2, 3}} := by
  rw [bmfRedundancyErratumCodeD]

theorem mem_bmfRedundancyErratumCodeD_iff {c : Finset (Fin 4)} :
    c ∈ bmfRedundancyErratumCodeD ↔
      c = ∅ ∨ c = {2} ∨ c = {1} ∨ c = {1, 2} ∨
        c = {0} ∨ c = {0, 2} ∨ c = {0, 1, 3} ∨ c = {0, 1, 2, 3} := by
  simp [bmfRedundancyErratumCodeD]

theorem isReduced_bmfRedundancyErratumCodeC : IsReduced bmfRedundancyErratumCodeC := by
  rw [isReduced_iff]
  refine ⟨fun i htriv ↦ ?_, fun i hred ↦ ?_⟩
  · rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem] at htriv
    exact htriv {0, 1, 2, 3} (mem_simpleTrunk_iff.mpr
      ⟨mem_bmfRedundancyErratumCodeC_iff.mpr (by decide), by fin_cases i <;> decide⟩)
  · obtain ⟨σ, hr⟩ := isRedundantNeuron_iff.mp hred
    obtain ⟨hiσ, htr⟩ := isRedundantTo_iff.mp hr
    have hmem : ∀ c ∈ ({∅, {2, 3}, {1}, {1, 2, 3}, {0}, {0, 2, 3}, {0, 1, 3},
        {0, 1, 2, 3}} : Finset (Finset (Fin 4))), i ∈ c ↔ σ ⊆ c := fun c hc ↦ by
      have hext := Finset.ext_iff.mp htr c
      simpa [mem_simpleTrunk_iff, mem_trunk_iff, bmfRedundancyErratumCodeC_def, hc] using hext
    have hdec : ∀ (a : Fin 4) (τ : Finset (Fin 4)),
        ¬ (a ∉ τ ∧ ∀ c ∈ ({∅, {2, 3}, {1}, {1, 2, 3}, {0}, {0, 2, 3}, {0, 1, 3},
          {0, 1, 2, 3}} : Finset (Finset (Fin 4))), a ∈ c ↔ τ ⊆ c) := by decide
    exact hdec i σ ⟨hiσ, hmem⟩

theorem isRedundantTo_bmfRedundancyErratumCodeD :
    IsRedundantTo bmfRedundancyErratumCodeD 3 {0, 1} := by
  refine isRedundantTo_iff.mpr ⟨by decide, ?_⟩
  ext c; rw [mem_simpleTrunk_iff, mem_trunk_iff, mem_bmfRedundancyErratumCodeD_iff]
  constructor <;> rintro ⟨hc, hcond⟩ <;> refine ⟨hc, ?_⟩ <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hcond <;> decide

theorem isFactor_bmfRedundancyErratumCodeD_codeC :
    IsFactor bmfRedundancyErratumCodeD bmfRedundancyErratumCodeC := by
  let T : Fin 4 → NeuralCode 4 := ![
    simpleTrunk bmfRedundancyErratumCodeC 0, simpleTrunk bmfRedundancyErratumCodeC 1,
    simpleTrunk bmfRedundancyErratumCodeC 2, trunk bmfRedundancyErratumCodeC {0, 1, 3}
  ]
  have hT : ∀ j : Fin 4, IsTrunk bmfRedundancyErratumCodeC (T j) := fun j ↦ by
    fin_cases j
    · exact IsTrunk.simpleTrunk _ 0
    · exact IsTrunk.simpleTrunk _ 1
    · exact IsTrunk.simpleTrunk _ 2
    · exact IsTrunk.trunk _ {0, 1, 3}
  let fw : Finset (Fin 4) → Finset (Fin 4) := fun c ↦
    Finset.univ.filter (fun j : Fin 4 ↦ if j = 3 then ({0, 1, 3} : Finset (Fin 4)) ⊆ c else j ∈ c)
  have hfw : ∀ c ∈ bmfRedundancyErratumCodeC,
      Finset.univ.filter (fun j ↦ c ∈ T j) = fw c := fun c hc ↦ by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fw]
    fin_cases j <;> simp [T, mem_simpleTrunk_iff, mem_trunk_iff, hc]
  have hmem : ∀ c ∈ bmfRedundancyErratumCodeC,
      Finset.univ.filter (fun j ↦ c ∈ T j) ∈ bmfRedundancyErratumCodeD := fun c hc ↦ by
    rw [hfw c hc, bmfRedundancyErratumCodeD_def]
    rw [bmfRedundancyErratumCodeC_def] at hc; revert c hc; decide
  let f := CodeMorphism.ofTrunks T hT hmem
  refine isFactor_iff.mpr ⟨f, isBMF_iff.mpr ⟨?_, ?_⟩⟩
  · intro ⟨d, hd⟩
    have hex : ∃ c ∈ ({∅, {2, 3}, {1}, {1, 2, 3}, {0}, {0, 2, 3}, {0, 1, 3},
        {0, 1, 2, 3}} : Finset (Finset (Fin 4))), fw c = d := by
      rw [bmfRedundancyErratumCodeD_def] at hd; revert d hd; decide
    obtain ⟨c, hc, hcd⟩ := hex
    have hcC : c ∈ bmfRedundancyErratumCodeC := bmfRedundancyErratumCodeC_def ▸ hc
    exact ⟨⟨c, hcC⟩, Subtype.ext (by rw [CodeMorphism.ofTrunks_apply, hfw c hcC, hcd])⟩
  · intro ⟨c, hc⟩
    have hpre : ∀ j : Fin 4, f.preimage (simpleTrunk bmfRedundancyErratumCodeD j) = T j :=
      fun j ↦ by
        ext x; simp only [f, CodeMorphism.mem_preimage_iff, mem_simpleTrunk_iff,
          CodeMorphism.ofTrunks_apply, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, _, hj⟩ ↦ hj, fun hj ↦ ⟨(hT j).subset hj, hmem x ((hT j).subset hj), hj⟩⟩
    let R : Fin 4 → Finset (Fin 4) := ![{0}, {1}, {2, 3}, {0, 1, 3}]
    have hCmem : ∀ s ∈ ({({0} : Finset (Fin 4)), {1}, {2, 3}, {0, 1, 3}} :
        Finset (Finset (Fin 4))), s ∈ bmfRedundancyErratumCodeC := by
      rw [bmfRedundancyErratumCodeC_def]; decide
    have hroot : ∀ j : Fin 4, codeRoot (T j) = R j := fun j ↦ by
      ext x; rw [mem_codeRoot_iff]
      fin_cases j
      · refine ⟨fun h ↦ h {0} (mem_simpleTrunk_iff.mpr ⟨hCmem {0} (by decide), by decide⟩),
          fun hx σ hσ ↦ (Finset.mem_singleton.mp hx ▸ (mem_simpleTrunk_iff.mp hσ).2)⟩
      · refine ⟨fun h ↦ h {1} (mem_simpleTrunk_iff.mpr ⟨hCmem {1} (by decide), by decide⟩),
          fun hx σ hσ ↦ (Finset.mem_singleton.mp hx ▸ (mem_simpleTrunk_iff.mp hσ).2)⟩
      · refine ⟨fun h ↦ h {2, 3} (mem_simpleTrunk_iff.mpr ⟨hCmem {2, 3} (by decide), by decide⟩),
          fun hx σ hσ ↦ ?_⟩
        obtain ⟨hσC, h2⟩ := mem_simpleTrunk_iff.mp hσ
        rcases mem_bmfRedundancyErratumCodeC_iff.mp hσC with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert x h2 hx <;> decide
      · refine ⟨fun h ↦ h {0, 1, 3} (mem_trunk_iff.mpr ⟨hCmem {0, 1, 3} (by decide), by decide⟩),
          fun hx σ hσ ↦ (mem_trunk_iff.mp hσ).2 hx⟩
    have hca : canonicalAdjoint f (f ⟨c, hc⟩) = (fw c).biUnion R := by
      rw [canonicalAdjoint_def, CodeMorphism.ofTrunks_apply, hfw c hc]
      exact Finset.biUnion_congr rfl fun j _ ↦ by rw [hpre j, hroot j]
    rw [hca]; clear hca; rw [bmfRedundancyErratumCodeC_def] at hc; revert c hc; decide

theorem deleteNeuron_bmfRedundancyErratumCodeD :
    deleteNeuron bmfRedundancyErratumCodeD 3 = (Finset.univ : NeuralCode 3) := by
  ext d
  rw [mem_deleteNeuron_iff, iff_true_right (Finset.mem_univ d), bmfRedundancyErratumCodeD_def]
  have hdw : ∀ c : Finset (Fin 4),
      deleteNeuronWord 3 c = Finset.univ.filter (fun j : Fin 3 ↦ (3 : Fin 4).succAbove j ∈ c) :=
    fun c ↦ Finset.ext fun j ↦ by simp [mem_deleteNeuronWord_iff]
  simp_rw [hdw]; revert d; decide

/-- Erratum #3 counterexample: deleting the non-simply redundant neuron `3` from
`bmfRedundancyErratumCodeD` yields `2^[3]`, which is not a factor of
`bmfRedundancyErratumCodeC`. -/
theorem not_isFactor_deleteNeuron_bmfRedundancyErratumCodeD :
    ¬ IsFactor (deleteNeuron bmfRedundancyErratumCodeD 3) bmfRedundancyErratumCodeC := by
  rw [deleteNeuron_bmfRedundancyErratumCodeD, isFactor_iff]
  rintro ⟨f, hf⟩
  obtain ⟨hf_surj, hf_adj⟩ := isBMF_iff.mp hf
  have hrep_mem : ∀ j : Fin 3, canonicalRep f j ∈ bmfRedundancyErratumCodeC := fun j ↦ by
    obtain ⟨c, hc⟩ := hf_surj ⟨{j}, Finset.mem_univ _⟩
    have hca := hf_adj c
    rw [hc, canonicalAdjoint_def] at hca; dsimp only at hca
    rw [Finset.singleton_biUnion, ← canonicalRep_def] at hca
    rw [hca]; exact c.2
  have hcw : ∀ (c : Finset (Fin 4)) (hc : c ∈ bmfRedundancyErratumCodeC),
      c = (f ⟨c, hc⟩).1.biUnion (canonicalRep f) := fun c hc ↦ by
    have hca := hf_adj ⟨c, hc⟩; rw [canonicalAdjoint_def] at hca; exact hca.symm
  have has_atom : ∀ w ∈ bmfRedundancyErratumCodeC, ∀ x ∈ w,
      ∃ j : Fin 3, x ∈ canonicalRep f j ∧ canonicalRep f j ⊆ w := fun w hw x hxw ↦ by
    have heq := hcw w hw; rw [heq, Finset.mem_biUnion] at hxw
    obtain ⟨j, hj, hxj⟩ := hxw
    refine ⟨j, hxj, fun y hy ↦ ?_⟩; rw [heq, Finset.mem_biUnion]; exact ⟨j, hj, hy⟩
  have huniq : ∀ w ∈ ({({0} : Finset (Fin 4)), {1}, {2, 3}, {0, 1, 3}} :
      Finset (Finset (Fin 4))), w ∈ bmfRedundancyErratumCodeC ∧
        ∃ x ∈ w, ∀ s ∈ bmfRedundancyErratumCodeC, x ∈ s → s ⊆ w → s = w := by
    rw [bmfRedundancyErratumCodeC_def]; decide
  have hsub4 : ({({0} : Finset (Fin 4)), {1}, {2, 3}, {0, 1, 3}} :
      Finset (Finset (Fin 4))) ⊆ Finset.univ.image (canonicalRep f) := fun w hw ↦ by
    obtain ⟨hwC, x, hxw, hxuniq⟩ := huniq w hw
    obtain ⟨j, hxj, hsub⟩ := has_atom w hwC x hxw
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hxuniq _ (hrep_mem j) hxj hsub⟩
  have hcard4 : ({({0} : Finset (Fin 4)), {1}, {2, 3}, {0, 1, 3}} :
      Finset (Finset (Fin 4))).card = 4 := by decide
  have hcard : 4 ≤ (Finset.univ.image (canonicalRep f)).card :=
    hcard4.symm.le.trans (Finset.card_le_card hsub4)
  have hle3 : (Finset.univ.image (canonicalRep f)).card ≤ 3 :=
    (Finset.card_image_le).trans (by simp)
  omega

private theorem isReduced_univ_three : IsReduced (Finset.univ : NeuralCode 3) := by
  rw [isReduced_iff]; refine ⟨fun i htriv ↦ ?_, fun i hred ↦ ?_⟩
  · rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem] at htriv
    exact htriv {i} (mem_simpleTrunk_iff.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩)
  · obtain ⟨σ, hr⟩ := isRedundantNeuron_iff.mp hred; obtain ⟨hiσ, htr⟩ := isRedundantTo_iff.mp hr
    exact hiσ (mem_simpleTrunk_iff.mp (htr ▸ mem_trunk_iff.mpr
      ⟨Finset.mem_univ _, Finset.Subset.rfl⟩)).2

/-- Erratum #3 corollary for the canonical reduced code `ρ(D)`: since `deleteNeuron D 3 = 2^[3]`
is reduced and isomorphic to `D`, `ρ(D)` is a permutation of `2^[3]` (hence equal to `2^[3]`), so
`ρ(D)` is not a factor of `bmfRedundancyErratumCodeC`. -/
theorem not_isFactor_reducedCode_bmfRedundancyErratumCodeD :
    ¬ IsFactor (reducedCode bmfRedundancyErratumCodeD) bmfRedundancyErratumCodeC := by
  have hiso : CodesIso bmfRedundancyErratumCodeD (Finset.univ : NeuralCode 3) :=
    deleteNeuron_bmfRedundancyErratumCodeD ▸ codesIso_iff.mpr
      ⟨deleteNeuronIso_of_redundant bmfRedundancyErratumCodeD 3
        (isRedundantNeuron_iff.mpr ⟨{0, 1}, isRedundantTo_bmfRedundancyErratumCodeD⟩)⟩
  obtain ⟨π₀, _, hred_univ⟩ := isReduced_codeIso_exists_equiv isReduced_univ_three
    (isReduced_reducedCode (Finset.univ : NeuralCode 3))
    (reductionIso (Finset.univ : NeuralCode 3))
  obtain ⟨_, π, hperm⟩ := reducedCode_unique_up_to_perm hiso
  have hred_eq : reducedCode bmfRedundancyErratumCodeD = Finset.univ := by
    ext s; simp only [Finset.mem_univ, iff_true]
    have hm : s.map π.toEmbedding ∈ reducedCode (Finset.univ : NeuralCode 3) := by
      rw [hred_univ, Finset.mem_image]
      exact ⟨(s.map π.toEmbedding).map π₀.symm.toEmbedding, Finset.mem_univ _, by ext x; simp⟩
    rw [hperm, Finset.mem_image] at hm; obtain ⟨t, ht, hts⟩ := hm
    rwa [show t = s from Finset.ext fun x ↦ by simpa using congrArg (π x ∈ ·) hts] at ht
  rw [isFactor_iff]; rintro ⟨f, hf⟩; obtain ⟨hf_surj, hf_adj⟩ := isBMF_iff.mp hf
  have hrep_mem : ∀ j : Fin (reduceDim bmfRedundancyErratumCodeD),
      canonicalRep f j ∈ bmfRedundancyErratumCodeC := fun j ↦ by
    obtain ⟨c, hc⟩ := hf_surj ⟨{j}, hred_eq ▸ Finset.mem_univ _⟩
    have hca := hf_adj c; rw [hc, canonicalAdjoint_def] at hca; dsimp only at hca
    rw [Finset.singleton_biUnion, ← canonicalRep_def] at hca; rw [hca]; exact c.2
  have has_atom : ∀ w ∈ bmfRedundancyErratumCodeC, ∀ x ∈ w,
      ∃ j : Fin (reduceDim bmfRedundancyErratumCodeD),
        x ∈ canonicalRep f j ∧ canonicalRep f j ⊆ w := fun w hw x hxw ↦ by
    have heq : w = (f ⟨w, hw⟩).1.biUnion (canonicalRep f) := by
      have hca := hf_adj ⟨w, hw⟩; rw [canonicalAdjoint_def] at hca; exact hca.symm
    rw [heq, Finset.mem_biUnion] at hxw; obtain ⟨j, hj, hxj⟩ := hxw
    exact ⟨j, hxj, fun y hy ↦ by rw [heq, Finset.mem_biUnion]; exact ⟨j, hj, hy⟩⟩
  have huniq : ∀ w ∈ ({({0} : Finset (Fin 4)), {1}, {2, 3}, {0, 1, 3}} :
      Finset (Finset (Fin 4))), w ∈ bmfRedundancyErratumCodeC ∧
        ∃ x ∈ w, ∀ s ∈ bmfRedundancyErratumCodeC, x ∈ s → s ⊆ w → s = w := by
    rw [bmfRedundancyErratumCodeC_def]; decide
  have hsub4 : ({({0} : Finset (Fin 4)), {1}, {2, 3}, {0, 1, 3}} :
      Finset (Finset (Fin 4))) ⊆ Finset.univ.image (canonicalRep f) := fun w hw ↦ by
    obtain ⟨hwC, x, hxw, hxuniq⟩ := huniq w hw; obtain ⟨j, hxj, hsub⟩ := has_atom w hwC x hxw
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hxuniq _ (hrep_mem j) hxj hsub⟩
  have hcard : 4 ≤ (Finset.univ.image (canonicalRep f)).card :=
    le_trans (by decide) (Finset.card_le_card hsub4)
  have hle : (Finset.univ.image (canonicalRep f)).card ≤ reduceDim bmfRedundancyErratumCodeD :=
    (Finset.card_image_le).trans (by simp)
  have h0 : Fintype.card (Fin 3) = Fintype.card (Fin (reduceDim (Finset.univ : NeuralCode 3))) :=
    Fintype.card_congr π₀
  simp only [Fintype.card_fin] at h0; omega

/-- Reduced 3-neuron source code `2^[3]` used to witness Theorem 5.12. -/
def witnessSourceC : NeuralCode 3 := Finset.univ

theorem witnessSourceC_def : witnessSourceC = (Finset.univ : NeuralCode 3) := by rw [witnessSourceC]

/-- Target 4-neuron code obtained by duplicating neuron `2` of `witnessSourceC` as neuron `3`,
so neuron `3` is simply redundant to `{2}`. -/
def witnessTargetD : NeuralCode 4 :=
  {∅, {0}, {1}, {2, 3}, {0, 1}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}}

theorem witnessTargetD_def : witnessTargetD =
    {∅, {0}, {1}, {2, 3}, {0, 1}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by rw [witnessTargetD]

theorem mem_witnessTargetD_iff {c : Finset (Fin 4)} :
    c ∈ witnessTargetD ↔ c = ∅ ∨ c = {0} ∨ c = {1} ∨ c = {2, 3} ∨
      c = {0, 1} ∨ c = {0, 2, 3} ∨ c = {1, 2, 3} ∨ c = {0, 1, 2, 3} := by simp [witnessTargetD]

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 5.12
(`isBMF_comp_deleteNeuron_of_simplyRedundant`): `witnessSourceC` is reduced, neuron `3` is simply
redundant to `{2}` in `witnessTargetD`, and there exists a BMF `f : witnessSourceC → witnessTargetD`
whose composition with deleting neuron `3` remains a BMF and realizes
`deleteNeuron witnessTargetD 3` as a factor of `witnessSourceC`. -/
theorem isBMF_comp_deleteNeuron_of_simplyRedundant_witness :
    IsReduced witnessSourceC ∧ IsSimplyRedundantNeuron witnessTargetD 3 ∧
      ∃ f : CodeMorphism witnessSourceC witnessTargetD,
        IsBMF f ∧ IsBMF ((deleteNeuronMorphism witnessTargetD 3).comp f) ∧
          IsFactor (deleteNeuron witnessTargetD 3) witnessSourceC := by
  have hC : IsReduced witnessSourceC := witnessSourceC_def ▸ isReduced_univ_three
  have hk : IsSimplyRedundantNeuron witnessTargetD 3 := by
    refine isSimplyRedundantNeuron_iff.mpr ⟨{2}, by decide, isRedundantTo_iff.mpr ⟨by decide, ?_⟩⟩
    ext c; rw [mem_simpleTrunk_iff, mem_trunk_iff, mem_witnessTargetD_iff]
    constructor <;> rintro ⟨hc, hcond⟩ <;> refine ⟨hc, ?_⟩ <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hcond <;> decide
  let T : Fin 4 → NeuralCode 3 := ![simpleTrunk witnessSourceC 0, simpleTrunk witnessSourceC 1,
    simpleTrunk witnessSourceC 2, simpleTrunk witnessSourceC 2]
  have hT : ∀ j : Fin 4, IsTrunk witnessSourceC (T j) := fun j ↦ by
    fin_cases j <;> exact IsTrunk.simpleTrunk _ _
  let fw : Finset (Fin 3) → Finset (Fin 4) := fun c ↦ Finset.univ.filter (fun j : Fin 4 ↦
    if j = 0 then (0 : Fin 3) ∈ c else if j = 1 then (1 : Fin 3) ∈ c else (2 : Fin 3) ∈ c)
  have hfw : ∀ c ∈ witnessSourceC, Finset.univ.filter (fun j ↦ c ∈ T j) = fw c := fun c hc ↦ by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fw]
    fin_cases j <;> simp [T, mem_simpleTrunk_iff, hc]
  have hmem : ∀ c ∈ witnessSourceC,
      Finset.univ.filter (fun j ↦ c ∈ T j) ∈ witnessTargetD := fun c hc ↦ by
    rw [hfw c hc, witnessTargetD_def]; revert c; decide
  let f := CodeMorphism.ofTrunks T hT hmem
  have hf : IsBMF f := by
    refine isBMF_iff.mpr ⟨fun ⟨d, hd⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · obtain ⟨c, hcd⟩ : ∃ c : Finset (Fin 3), fw c = d := by
        rw [witnessTargetD_def] at hd; revert d hd; decide
      have hcC : c ∈ witnessSourceC := witnessSourceC_def ▸ Finset.mem_univ c
      exact ⟨⟨c, hcC⟩, Subtype.ext (by rw [CodeMorphism.ofTrunks_apply, hfw c hcC, hcd])⟩
    · have hpre : ∀ j : Fin 4, f.preimage (simpleTrunk witnessTargetD j) = T j := fun j ↦ by
        ext x; simp only [f, CodeMorphism.mem_preimage_iff, mem_simpleTrunk_iff,
          CodeMorphism.ofTrunks_apply, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, _, hj⟩ ↦ hj, fun hj ↦ ⟨(hT j).subset hj, hmem x ((hT j).subset hj), hj⟩⟩
      let R : Fin 4 → Finset (Fin 3) := ![{0}, {1}, {2}, {2}]
      have hroot : ∀ j : Fin 4, codeRoot (T j) = R j := fun j ↦ by
        ext x; rw [mem_codeRoot_iff]
        fin_cases j <;> exact ⟨fun h ↦ h _ (mem_simpleTrunk_iff.mpr
          ⟨witnessSourceC_def ▸ Finset.mem_univ _, by decide⟩),
          fun hx σ hσ ↦ (Finset.mem_singleton.mp hx ▸ (mem_simpleTrunk_iff.mp hσ).2)⟩
      rw [canonicalAdjoint_def, CodeMorphism.ofTrunks_apply, hfw c hc,
        Finset.biUnion_congr rfl fun j _ ↦ by rw [hpre j, hroot j]]; revert c; decide
  obtain ⟨hbmf', hfac'⟩ := isBMF_comp_deleteNeuron_of_simplyRedundant hC hf hk
  exact ⟨hC, hk, f, hf, hbmf', hfac'⟩

end Papers.arxiv_2603_10837
