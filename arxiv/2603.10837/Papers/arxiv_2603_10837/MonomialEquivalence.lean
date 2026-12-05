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

public import Papers.arxiv_2603_10837.AdjointsCovering
public import Papers.arxiv_2603_10837.Pullbacks

/-!
# Morphism–Monomial Map Equivalence for Neural Rings

Formalization of the Section 4.2 (`sec:pullback`) bijection between morphisms of combinatorial
neural codes `CodeMorphism C D` and monomial / zero-or-monomial `ZMod 2`-algebra homomorphisms
`NeuralRing D →ₐ[ZMod 2] NeuralRing C` of `arXiv:2603.10837v1`, proved under standard Lean
axioms.

## Main declarations

* `pullbackAlgHom_injective`: injectivity of pullback `f ↦ pullbackAlgHom f`.
* `neuralRingMk_monomialOfSet_univ_eq_zero`: `x^[n] = 0` in `NeuralRing C` when
  `Finset.univ ∉ C`.
* `isMonomialMap_pullbackAlgHom_iff`, `pullbackAlgHom_isMonomialMap_of_guard`,
  `pullbackAlgHom_isMonomialMap_of_univ_notMem`: exact characterization of when `pullbackAlgHom f`
  is a monomial map.
* `exists_representsMonomialMap_of_isMonomialMap`: matrix representation of monomial maps.
* `existsUnique_codeMorphism_pullbackAlgHom_eq_of_isMonomialMap`,
  `codeMorphismEquivMonomialMap_of_univ_notMem`, `codeMorphismEquivMonomialMap`: bijection
  between code morphisms (satisfying the nonempty-preimage / `Finset.univ ∉ C` guard) and monic
  monomial maps of neural rings.
* `IsZeroOrMonomialMap`, `pullbackAlgHom_isZeroOrMonomialMap`,
  `existsUnique_codeMorphism_pullbackAlgHom_eq_of_isZeroOrMonomialMap`,
  `codeMorphismEquivZeroOrMonomialMap`: Jeffs's unrestricted contravariant equivalence between all
  code morphisms `CodeMorphism C D` and zero-or-monomial `ZMod 2`-algebra homomorphisms.
* `codeMorphismEquivMonomialMap_exampleMorphCV`, `pullbackAlgHom_trivialNeuron_not_isMonomialMap`:
  non-degenerate witness for `codeMorphismEquivMonomialMap` via `exampleMorphCV`, and concrete
  witness on `C = {∅, Finset.univ}`, `D = {∅}` showing `IsZeroOrMonomialMap (pullbackAlgHom f)`
  while `¬ IsMonomialMap (pullbackAlgHom f)`.

## Source correspondence

Corresponds to Section 4.2 (`sec:pullback`) and Example 4.4 (`ex:nonuniquemonomialmap`,
witnessed by `codeMorphismEquivMonomialMap_exampleMorphCV`) of `arXiv:2603.10837v1`,
formalizing both Jeffs's unrestricted zero-or-monomial equivalence (`IsZeroOrMonomialMap`,
`pullbackAlgHom_isZeroOrMonomialMap`,
`existsUnique_codeMorphism_pullbackAlgHom_eq_of_isZeroOrMonomialMap`,
`codeMorphismEquivZeroOrMonomialMap`) and the guarded monic monomial equivalence
(`codeMorphismEquivMonomialMap`, separated by `pullbackAlgHom_trivialNeuron_not_isMonomialMap`).
-/

public section

namespace Papers.arxiv_2603_10837

open scoped Papers.arxiv_2603_10837

/-- Pullback along code morphisms is injective on `CodeMorphism C D`. -/
theorem pullbackAlgHom_injective {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r} :
    Function.Injective (pullbackAlgHom (C := C) (D := D)) := by
  intro f₁ f₂ heq
  apply CodeMorphism.ext
  intro c
  let g : D → ZMod 2 := fun d ↦ if d = f₁ c then 1 else 0
  let y : NeuralRing D := (neuralRingAlgEquiv D).symm g
  have h1 : neuralRingAlgEquiv C (pullbackAlgHom f₁ y) c =
      neuralRingAlgEquiv C (pullbackAlgHom f₂ y) c :=
    congrArg (fun z ↦ neuralRingAlgEquiv C z c) (congrArg (fun φ ↦ φ y) heq)
  simp only [neuralRingAlgEquiv_pullbackAlgHom, y, AlgEquiv.apply_symm_apply, g, ↓reduceIte]
    at h1
  by_contra hne
  have h0 : (if f₂ c = f₁ c then (1 : ZMod 2) else 0) = 0 := by simp [Ne.symm hne]
  rw [h0] at h1
  exact absurd h1 (by decide)

theorem neuralRingMk_monomialOfSet_univ_eq_zero {n : ℕ} {C : NeuralCode n}
    (hnu : Finset.univ ∉ C) : neuralRingMk C (monomialOfSet Finset.univ) = 0 := by
  apply (neuralRingAlgEquiv C).injective
  ext c
  rw [neuralRingAlgEquiv_neuralRingMk, eval_monomialOfSet, vecProd_codewordVec, map_zero,
    Pi.zero_apply]
  have hne : ¬ Finset.univ ⊆ c.1 := fun hsub ↦
    hnu (Finset.eq_univ_iff_forall.mpr (fun x ↦ hsub (Finset.mem_univ x)) ▸ c.2)
  simp [hne]

private theorem pullbackAlgHom_coordFunc_of_nonempty_preimage {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode r} (f : CodeMorphism C D) {j : Fin r}
    (hne : (f.preimage (simpleTrunk D j)).Nonempty) :
    pullbackAlgHom f (coordFunc D j) = neuralRingMk C (monomialOfSet (canonicalRep f j)) := by
  apply (neuralRingAlgEquiv C).injective
  ext c
  rw [neuralRingAlgEquiv_pullbackAlgHom, neuralRingAlgEquiv_coordFunc,
    neuralRingAlgEquiv_neuralRingMk, eval_monomialOfSet, vecProd_codewordVec]
  have htr : f.preimage (simpleTrunk D j) = trunk C (canonicalRep f j) := by
    rw [canonicalRep_def]
    exact trunk_codeRoot_eq_of_nonempty (f.preimage_simpleTrunk_isTrunk j) hne
  have hiff : j ∈ (f c).1 ↔ canonicalRep f j ⊆ c.1 := by
    have hmem : c.1 ∈ f.preimage (simpleTrunk D j) ↔ j ∈ (f c).1 := by
      simp [mem_simpleTrunk_iff, (f c).2]
    rw [← hmem, htr, mem_trunk_iff, and_iff_right c.2]
  simp [hiff]

/-- Exact characterization of when `pullbackAlgHom f` is a monomial map. -/
theorem isMonomialMap_pullbackAlgHom_iff {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) :
    IsMonomialMap (pullbackAlgHom f) ↔
      ∀ j : Fin r, (f.preimage (simpleTrunk D j)).Nonempty ∨ Finset.univ ∉ C := by
  rw [isMonomialMap_iff]
  constructor
  · intro h j
    by_cases hnu : Finset.univ ∈ C
    · left
      obtain ⟨τ, hτ⟩ := h j
      have hev := congrArg (fun z ↦ neuralRingAlgEquiv C z ⟨Finset.univ, hnu⟩) hτ
      rw [neuralRingAlgEquiv_pullbackAlgHom, neuralRingAlgEquiv_coordFunc,
        neuralRingAlgEquiv_neuralRingMk, eval_monomialOfSet, vecProd_codewordVec] at hev
      simp only [Finset.subset_univ, ↓reduceIte] at hev
      have hj : j ∈ (f ⟨Finset.univ, hnu⟩).1 := by
        by_contra hnj
        simp only [hnj, ↓reduceIte] at hev
        exact absurd hev (by decide)
      exact ⟨Finset.univ, CodeMorphism.mem_preimage_iff.mpr
        ⟨hnu, mem_simpleTrunk_iff.mpr ⟨(f ⟨Finset.univ, hnu⟩).2, hj⟩⟩⟩
    · exact Or.inr hnu
  · intro h j
    by_cases hne : (f.preimage (simpleTrunk D j)).Nonempty
    · exact ⟨canonicalRep f j, pullbackAlgHom_coordFunc_of_nonempty_preimage f hne⟩
    · have hnu : Finset.univ ∉ C := (h j).resolve_left hne
      have he : f.preimage (simpleTrunk D j) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      exact ⟨Finset.univ, (pullbackAlgHom_coordFunc_of_empty_preimage f he).trans
        (neuralRingMk_monomialOfSet_univ_eq_zero hnu).symm⟩

theorem pullbackAlgHom_isMonomialMap_of_guard {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D)
    (hguard : ∀ j : Fin r, (f.preimage (simpleTrunk D j)).Nonempty ∨ Finset.univ ∉ C) :
    IsMonomialMap (pullbackAlgHom f) :=
  (isMonomialMap_pullbackAlgHom_iff f).mpr hguard

theorem pullbackAlgHom_isMonomialMap_of_univ_notMem {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode r} (hnu : Finset.univ ∉ C) (f : CodeMorphism C D) :
    IsMonomialMap (pullbackAlgHom f) :=
  pullbackAlgHom_isMonomialMap_of_guard f (fun _ ↦ Or.inr hnu)

/-- Every monomial map `R_D →ₐ[ZMod 2] R_C` is represented by an `r × n` Boolean matrix. -/
theorem exists_representsMonomialMap_of_isMonomialMap {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode r} {φ : NeuralRing D →ₐ[ZMod 2] NeuralRing C} (hφ : IsMonomialMap φ) :
    ∃ M : Matrix (Fin r) (Fin n) BoolSemifield, RepresentsMonomialMap M φ := by
  classical
  choose τ hτ using isMonomialMap_iff.mp hφ
  refine ⟨repMatrixOfTuple τ, representsMonomialMap_iff.mpr fun j ↦ ?_⟩
  rw [boolVecSupport_repMatrixOfTuple_row, hτ j]

private theorem exists_unique_delta_eq_one {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (ψ : (D → ZMod 2) →ₐ[ZMod 2] (C → ZMod 2)) (c : C) :
    ∃! d : D, ψ (fun x ↦ if x = d then 1 else 0) c = 1 := by
  classical
  let δ : D → (D → ZMod 2) := fun d x ↦ if x = d then 1 else 0
  have hsum1 : ∑ d : D, δ d = 1 := by ext x; simp [δ]
  have hsum : (∑ d : D, ψ (δ d) c) = 1 := by
    rw [← Finset.sum_apply, ← map_sum, hsum1, map_one, Pi.one_apply]
  have hex : ∃ d : D, ψ (δ d) c = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ d : D, ψ (δ d) c = 0 := fun d ↦
      (zmod2_eq_zero_or_one (ψ (δ d) c)).resolve_right (hnone d)
    have hs0 : (∑ d : D, ψ (δ d) c) = 0 := Finset.sum_eq_zero fun d _ ↦ hzero d
    rw [hs0] at hsum
    exact absurd hsum (by decide)
  obtain ⟨d₀, hd₀⟩ := hex
  refine ⟨d₀, hd₀, fun d hd ↦ ?_⟩
  by_contra hne
  have hmul0 : δ d * δ d₀ = 0 := by
    ext x
    dsimp only [Pi.mul_apply, Pi.zero_apply, δ]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    · simp
    · simp
    · simp
  have hprod : ψ (δ d) c * ψ (δ d₀) c = 0 := by
    have := congrArg (fun f : C → ZMod 2 ↦ f c) (map_mul ψ (δ d) (δ d₀))
    simpa [hmul0] using this.symm
  rw [hd, hd₀, mul_one] at hprod
  exact absurd hprod (by decide)

/-- Every monomial `ZMod 2`-algebra homomorphism `R_D →ₐ[ZMod 2] R_C` is the pullback of a
unique morphism of codes `C → D`. -/
theorem existsUnique_codeMorphism_pullbackAlgHom_eq_of_isMonomialMap {n r : ℕ}
    {C : NeuralCode n} {D : NeuralCode r} {φ : NeuralRing D →ₐ[ZMod 2] NeuralRing C}
    (hφ : IsMonomialMap φ) : ∃! f : CodeMorphism C D, pullbackAlgHom f = φ := by
  classical
  let δ : D → (D → ZMod 2) := fun d x ↦ if x = d then 1 else 0
  let ψ : (D → ZMod 2) →ₐ[ZMod 2] (C → ZMod 2) :=
    (neuralRingAlgEquiv C).toAlgHom.comp (φ.comp (neuralRingAlgEquiv D).symm.toAlgHom)
  let fFun : C → D := fun c ↦ Classical.choose (exists_unique_delta_eq_one ψ c).exists
  have hfδ_one : ∀ c : C, ψ (δ (fFun c)) c = 1 :=
    fun c ↦ Classical.choose_spec (exists_unique_delta_eq_one ψ c).exists
  have hfδ_zero : ∀ c : C, ∀ d : D, d ≠ fFun c → ψ (δ d) c = 0 := by
    intro c d hne
    refine (zmod2_eq_zero_or_one (ψ (δ d) c)).resolve_right fun h1 ↦ hne ?_
    exact (exists_unique_delta_eq_one ψ c).unique h1 (hfδ_one c)
  have hψ_eval : ∀ (g : D → ZMod 2) (c : C), ψ g c = g (fFun c) := fun g c ↦ by
    have hg : g = ∑ d : D, algebraMap (ZMod 2) (D → ZMod 2) (g d) * δ d := by
      ext x
      rw [Finset.sum_apply, Finset.sum_eq_single x]
      · simp [δ]
      · intro d _ hne; simp [δ, hne.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    calc
      ψ g c = (∑ d : D, ψ (algebraMap (ZMod 2) (D → ZMod 2) (g d) * δ d)) c := by
        conv_lhs => rw [hg, map_sum]
      _ = ∑ d : D, g d * ψ (δ d) c := by
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [map_mul, AlgHom.commutes]
        rfl
      _ = g (fFun c) * ψ (δ (fFun c)) c :=
        Finset.sum_eq_single (fFun c) (fun d _ hne ↦ by rw [hfδ_zero c d hne, mul_zero])
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)
      _ = g (fFun c) := by rw [hfδ_one c, mul_one]
  choose τ hτ using isMonomialMap_iff.mp hφ
  have hf_trunk : ∀ T : NeuralCode r, IsTrunk D T →
      IsTrunk C (C.filter (fun c ↦ ∃ hc : c ∈ C, (fFun ⟨c, hc⟩).1 ∈ T)) := by
    rw [CodeMorphism.isTrunk_preimage_iff_simpleTrunk fFun]
    intro j
    have heq : C.filter (fun c ↦ ∃ hc : c ∈ C, (fFun ⟨c, hc⟩).1 ∈ simpleTrunk D j) =
        trunk C (τ j) := by
      ext c
      simp only [Finset.mem_filter, mem_simpleTrunk_iff, mem_trunk_iff]
      have hcoord : ∀ hc : c ∈ C, j ∈ (fFun ⟨c, hc⟩).1 ↔ τ j ⊆ c := fun hc ↦ by
        have h1 : neuralRingAlgEquiv D (coordFunc D j) (fFun ⟨c, hc⟩) = 1 ↔
            j ∈ (fFun ⟨c, hc⟩).1 := by
          rw [neuralRingAlgEquiv_coordFunc]
          by_cases hj : j ∈ (fFun ⟨c, hc⟩).1 <;> simp [hj]
        have h2 : ψ (neuralRingAlgEquiv D (coordFunc D j)) ⟨c, hc⟩ =
            neuralRingAlgEquiv C (φ (coordFunc D j)) ⟨c, hc⟩ := by
          simp [ψ]
        have h3 : neuralRingAlgEquiv C (neuralRingMk C (monomialOfSet (τ j))) ⟨c, hc⟩ = 1 ↔
            τ j ⊆ c := by
          rw [neuralRingAlgEquiv_neuralRingMk, eval_monomialOfSet, vecProd_codewordVec]
          by_cases hsub : τ j ⊆ c <;> simp [hsub]
        rw [← h1, ← hψ_eval (neuralRingAlgEquiv D (coordFunc D j)) ⟨c, hc⟩, h2, hτ j, h3]
      constructor
      · rintro ⟨hc, _, _, hj⟩; exact ⟨hc, (hcoord hc).mp hj⟩
      · rintro ⟨hc, hsub⟩; exact ⟨hc, hc, (fFun ⟨c, hc⟩).2, (hcoord hc).mpr hsub⟩
    rw [heq]
    exact IsTrunk.trunk C (τ j)
  let f : CodeMorphism C D := ⟨fFun, hf_trunk⟩
  refine ⟨f, ?_, fun f' hf' ↦ pullbackAlgHom_injective (hf'.trans ?_)⟩
  · ext y
    apply (neuralRingAlgEquiv C).injective
    ext c
    rw [neuralRingAlgEquiv_pullbackAlgHom, ← hψ_eval (neuralRingAlgEquiv D y) c]
    simp [ψ]
  · ext y
    apply (neuralRingAlgEquiv C).injective
    ext c
    rw [neuralRingAlgEquiv_pullbackAlgHom, ← hψ_eval (neuralRingAlgEquiv D y) c]
    simp [ψ]

/-- When `Finset.univ ∉ C`, morphisms `C → D` are in bijection with monomial `ZMod 2`-algebra
homomorphisms `R_D →ₐ[ZMod 2] R_C`. -/
noncomputable def codeMorphismEquivMonomialMap_of_univ_notMem {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode r} (hnu : Finset.univ ∉ C) :
    CodeMorphism C D ≃ {φ : NeuralRing D →ₐ[ZMod 2] NeuralRing C // IsMonomialMap φ} where
  toFun f := ⟨pullbackAlgHom f, pullbackAlgHom_isMonomialMap_of_univ_notMem hnu f⟩
  invFun φ := Classical.choose
    (existsUnique_codeMorphism_pullbackAlgHom_eq_of_isMonomialMap φ.2).exists
  left_inv f := pullbackAlgHom_injective (Classical.choose_spec
    (existsUnique_codeMorphism_pullbackAlgHom_eq_of_isMonomialMap
      (pullbackAlgHom_isMonomialMap_of_univ_notMem hnu f)).exists)
  right_inv φ := Subtype.ext (Classical.choose_spec
    (existsUnique_codeMorphism_pullbackAlgHom_eq_of_isMonomialMap φ.2).exists)

/-- General bijection between morphisms `C → D` whose pullbacks are monomial maps and monomial
maps `R_D →ₐ[ZMod 2] R_C`. -/
noncomputable def codeMorphismEquivMonomialMap {n r : ℕ} (C : NeuralCode n) (D : NeuralCode r) :
    {f : CodeMorphism C D //
        ∀ j : Fin r, (f.preimage (simpleTrunk D j)).Nonempty ∨ Finset.univ ∉ C} ≃
      {φ : NeuralRing D →ₐ[ZMod 2] NeuralRing C // IsMonomialMap φ} where
  toFun f := ⟨pullbackAlgHom f.1, (isMonomialMap_pullbackAlgHom_iff f.1).mpr f.2⟩
  invFun φ :=
    let f := Classical.choose
      (existsUnique_codeMorphism_pullbackAlgHom_eq_of_isMonomialMap φ.2).exists
    have hf : pullbackAlgHom f = φ.1 := Classical.choose_spec
      (existsUnique_codeMorphism_pullbackAlgHom_eq_of_isMonomialMap φ.2).exists
    ⟨f, (isMonomialMap_pullbackAlgHom_iff f).mp (hf ▸ φ.2)⟩
  left_inv f := Subtype.ext (pullbackAlgHom_injective (Classical.choose_spec
    (existsUnique_codeMorphism_pullbackAlgHom_eq_of_isMonomialMap
      ((isMonomialMap_pullbackAlgHom_iff f.1).mpr f.2)).exists))
  right_inv φ := Subtype.ext (Classical.choose_spec
    (existsUnique_codeMorphism_pullbackAlgHom_eq_of_isMonomialMap φ.2).exists)

/-- A `ZMod 2`-algebra homomorphism `R_D →ₐ[ZMod 2] R_C` is a zero-or-monomial map if every
coordinate function maps either to `0` or to a monomial `x^τ` in `R_C` (Jeffs's convention,
where `x^∅ = 1` and `0` is allowed alongside monomials). -/
def IsZeroOrMonomialMap {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (φ : NeuralRing D →ₐ[ZMod 2] NeuralRing C) : Prop :=
  ∀ j : Fin r, φ (coordFunc D j) = 0 ∨
    ∃ τ : Finset (Fin n), φ (coordFunc D j) = neuralRingMk C (monomialOfSet τ)

theorem isZeroOrMonomialMap_iff {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {φ : NeuralRing D →ₐ[ZMod 2] NeuralRing C} :
    IsZeroOrMonomialMap φ ↔
      ∀ j : Fin r, φ (coordFunc D j) = 0 ∨
        ∃ τ : Finset (Fin n), φ (coordFunc D j) = neuralRingMk C (monomialOfSet τ) := by
  rw [IsZeroOrMonomialMap]

/-- Every code morphism `f : C → D` induces a zero-or-monomial pullback `f^* : R_D →ₐ[ZMod 2] R_C`
without any assumption on `Finset.univ ∈ C` or non-triviality of image neurons. -/
theorem pullbackAlgHom_isZeroOrMonomialMap {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) :
    IsZeroOrMonomialMap (pullbackAlgHom f) := by
  rw [isZeroOrMonomialMap_iff]
  intro j
  by_cases hne : (f.preimage (simpleTrunk D j)).Nonempty
  · exact Or.inr ⟨canonicalRep f j, pullbackAlgHom_coordFunc_of_nonempty_preimage f hne⟩
  · exact Or.inl (pullbackAlgHom_coordFunc_of_empty_preimage f
      (Finset.not_nonempty_iff_eq_empty.mp hne))

/-- Every zero-or-monomial `ZMod 2`-algebra homomorphism `R_D →ₐ[ZMod 2] R_C` is the pullback of a
unique morphism of codes `C → D` (Jeffs's unrestricted contravariant equivalence). -/
theorem existsUnique_codeMorphism_pullbackAlgHom_eq_of_isZeroOrMonomialMap {n r : ℕ}
    {C : NeuralCode n} {D : NeuralCode r} {φ : NeuralRing D →ₐ[ZMod 2] NeuralRing C}
    (hφ : IsZeroOrMonomialMap φ) : ∃! f : CodeMorphism C D, pullbackAlgHom f = φ := by
  classical
  let δ : D → (D → ZMod 2) := fun d x ↦ if x = d then 1 else 0
  let ψ : (D → ZMod 2) →ₐ[ZMod 2] (C → ZMod 2) :=
    (neuralRingAlgEquiv C).toAlgHom.comp (φ.comp (neuralRingAlgEquiv D).symm.toAlgHom)
  let fFun : C → D := fun c ↦ Classical.choose (exists_unique_delta_eq_one ψ c).exists
  have hfδ_one : ∀ c : C, ψ (δ (fFun c)) c = 1 :=
    fun c ↦ Classical.choose_spec (exists_unique_delta_eq_one ψ c).exists
  have hfδ_zero : ∀ c : C, ∀ d : D, d ≠ fFun c → ψ (δ d) c = 0 := by
    intro c d hne
    refine (zmod2_eq_zero_or_one (ψ (δ d) c)).resolve_right fun h1 ↦ hne ?_
    exact (exists_unique_delta_eq_one ψ c).unique h1 (hfδ_one c)
  have hψ_eval : ∀ (g : D → ZMod 2) (c : C), ψ g c = g (fFun c) := fun g c ↦ by
    have hg : g = ∑ d : D, algebraMap (ZMod 2) (D → ZMod 2) (g d) * δ d := by
      ext x
      rw [Finset.sum_apply, Finset.sum_eq_single x]
      · simp [δ]
      · intro d _ hne; simp [δ, hne.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    calc
      ψ g c = (∑ d : D, ψ (algebraMap (ZMod 2) (D → ZMod 2) (g d) * δ d)) c := by
        conv_lhs => rw [hg, map_sum]
      _ = ∑ d : D, g d * ψ (δ d) c := by
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [map_mul, AlgHom.commutes]
        rfl
      _ = g (fFun c) * ψ (δ (fFun c)) c :=
        Finset.sum_eq_single (fFun c) (fun d _ hne ↦ by rw [hfδ_zero c d hne, mul_zero])
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)
      _ = g (fFun c) := by rw [hfδ_one c, mul_one]
  have hf_trunk : ∀ T : NeuralCode r, IsTrunk D T →
      IsTrunk C (C.filter (fun c ↦ ∃ hc : c ∈ C, (fFun ⟨c, hc⟩).1 ∈ T)) := by
    rw [CodeMorphism.isTrunk_preimage_iff_simpleTrunk fFun]
    intro j
    have hcoord_eval : ∀ (c : Finset (Fin n)) (hc : c ∈ C),
        (j ∈ (fFun ⟨c, hc⟩).1) ↔
          neuralRingAlgEquiv C (φ (coordFunc D j)) ⟨c, hc⟩ = 1 := fun c hc ↦ by
      have h1 : neuralRingAlgEquiv D (coordFunc D j) (fFun ⟨c, hc⟩) = 1 ↔
          j ∈ (fFun ⟨c, hc⟩).1 := by
        rw [neuralRingAlgEquiv_coordFunc]
        by_cases hj : j ∈ (fFun ⟨c, hc⟩).1 <;> simp [hj]
      have h2 : ψ (neuralRingAlgEquiv D (coordFunc D j)) ⟨c, hc⟩ =
          neuralRingAlgEquiv C (φ (coordFunc D j)) ⟨c, hc⟩ := by
        simp [ψ]
      rw [← h1, ← hψ_eval (neuralRingAlgEquiv D (coordFunc D j)) ⟨c, hc⟩, h2]
    rcases (isZeroOrMonomialMap_iff.mp hφ) j with hz | ⟨τ, hτ⟩
    · have heq : C.filter (fun c ↦ ∃ hc : c ∈ C, (fFun ⟨c, hc⟩).1 ∈ simpleTrunk D j) = ∅ := by
        ext c
        simp only [Finset.mem_filter, mem_simpleTrunk_iff, Finset.notMem_empty, iff_false]
        rintro ⟨hc, _, _, hj⟩
        have h1 := (hcoord_eval c hc).mp hj
        rw [hz, map_zero, Pi.zero_apply] at h1
        exact absurd h1 (by decide)
      rw [heq]
      exact IsTrunk.empty C
    · have heq : C.filter (fun c ↦ ∃ hc : c ∈ C, (fFun ⟨c, hc⟩).1 ∈ simpleTrunk D j) =
          trunk C τ := by
        ext c
        simp only [Finset.mem_filter, mem_simpleTrunk_iff, mem_trunk_iff]
        have hcoord : ∀ hc : c ∈ C, j ∈ (fFun ⟨c, hc⟩).1 ↔ τ ⊆ c := fun hc ↦ by
          have h3 : neuralRingAlgEquiv C (neuralRingMk C (monomialOfSet τ)) ⟨c, hc⟩ = 1 ↔
              τ ⊆ c := by
            rw [neuralRingAlgEquiv_neuralRingMk, eval_monomialOfSet, vecProd_codewordVec]
            by_cases hsub : τ ⊆ c <;> simp [hsub]
          rw [hcoord_eval c hc, hτ, h3]
        constructor
        · rintro ⟨hc, _, _, hj⟩; exact ⟨hc, (hcoord hc).mp hj⟩
        · rintro ⟨hc, hsub⟩; exact ⟨hc, hc, (fFun ⟨c, hc⟩).2, (hcoord hc).mpr hsub⟩
      rw [heq]
      exact IsTrunk.trunk C τ
  let f : CodeMorphism C D := ⟨fFun, hf_trunk⟩
  refine ⟨f, ?_, fun f' hf' ↦ pullbackAlgHom_injective (hf'.trans ?_)⟩
  · ext y
    apply (neuralRingAlgEquiv C).injective
    ext c
    rw [neuralRingAlgEquiv_pullbackAlgHom, ← hψ_eval (neuralRingAlgEquiv D y) c]
    simp [ψ]
  · ext y
    apply (neuralRingAlgEquiv C).injective
    ext c
    rw [neuralRingAlgEquiv_pullbackAlgHom, ← hψ_eval (neuralRingAlgEquiv D y) c]
    simp [ψ]

/-- Unconditional bijection between morphisms `C → D` and zero-or-monomial `ZMod 2`-algebra
homomorphisms `R_D →ₐ[ZMod 2] R_C` (Jeffs's convention). -/
noncomputable def codeMorphismEquivZeroOrMonomialMap {n r : ℕ} (C : NeuralCode n)
    (D : NeuralCode r) :
    CodeMorphism C D ≃
      {φ : NeuralRing D →ₐ[ZMod 2] NeuralRing C // IsZeroOrMonomialMap φ} where
  toFun f := ⟨pullbackAlgHom f, pullbackAlgHom_isZeroOrMonomialMap f⟩
  invFun φ := Classical.choose
    (existsUnique_codeMorphism_pullbackAlgHom_eq_of_isZeroOrMonomialMap φ.2).exists
  left_inv f := pullbackAlgHom_injective (Classical.choose_spec
    (existsUnique_codeMorphism_pullbackAlgHom_eq_of_isZeroOrMonomialMap
      (pullbackAlgHom_isZeroOrMonomialMap f)).exists)
  right_inv φ := Subtype.ext (Classical.choose_spec
    (existsUnique_codeMorphism_pullbackAlgHom_eq_of_isZeroOrMonomialMap φ.2).exists)

/-- Non-degenerate witness for `codeMorphismEquivMonomialMap`: `exampleMorphCV` has nonempty
preimages of all simple trunks of `exampleCodeV`, and `pullbackAlgHom exampleMorphCV` is a
monomial map. -/
theorem codeMorphismEquivMonomialMap_exampleMorphCV :
    (∀ j : Fin 3, (exampleMorphCV.preimage (simpleTrunk exampleCodeV j)).Nonempty) ∧
      IsMonomialMap (pullbackAlgHom exampleMorphCV) := by
  refine ⟨fun j ↦ ?_, isMonomialMap_of_representsMonomialMap representsMonomialMap_exampleMatH⟩
  fin_cases j
  · refine ⟨{0, 1}, CodeMorphism.mem_preimage_iff.mpr ⟨mem_exampleCode1_iff.mpr
      (Or.inr (Or.inl rfl)), mem_simpleTrunk_iff.mpr ⟨(exampleMorphCV ⟨{0, 1},
      mem_exampleCode1_iff.mpr (Or.inr (Or.inl rfl))⟩).2, ?_⟩⟩⟩
    rw [exampleMorphCV_apply, exampleTupleH_def]
    decide
  · refine ⟨{1, 2}, CodeMorphism.mem_preimage_iff.mpr ⟨mem_exampleCode1_iff.mpr
      (Or.inr (Or.inr (Or.inl rfl))), mem_simpleTrunk_iff.mpr ⟨(exampleMorphCV ⟨{1, 2},
      mem_exampleCode1_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩).2, ?_⟩⟩⟩
    rw [exampleMorphCV_apply, exampleTupleH_def]
    decide
  · refine ⟨{2, 3}, CodeMorphism.mem_preimage_iff.mpr ⟨mem_exampleCode1_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), mem_simpleTrunk_iff.mpr ⟨(exampleMorphCV ⟨{2, 3},
      mem_exampleCode1_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩).2, ?_⟩⟩⟩
    rw [exampleMorphCV_apply, exampleTupleH_def]
    decide

/-- Sharpness witness distinguishing zero-or-monomial maps (`codeMorphismEquivZeroOrMonomialMap`)
from monic monomial maps (`codeMorphismEquivMonomialMap`): for
`C = {∅, Finset.univ} : NeuralCode 1`, `D = {∅} : NeuralCode 1`, and the constant code morphism
`f : CodeMorphism C D`, `Finset.univ ∈ C` and `f⁻¹(Tk_D(0)) = ∅`, so `pullbackAlgHom f` is a
zero-or-monomial map (`coordFunc D 0 ↦ 0`) but not a monic monomial map. -/
theorem pullbackAlgHom_trivialNeuron_not_isMonomialMap :
    let C : NeuralCode 1 := {∅, Finset.univ}
    let D : NeuralCode 1 := {∅}
    ∃ f : CodeMorphism C D,
      Finset.univ ∈ C ∧
      f.preimage (simpleTrunk D 0) = ∅ ∧
      IsZeroOrMonomialMap (pullbackAlgHom f) ∧
      ¬ IsMonomialMap (pullbackAlgHom f) := by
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
  have huniv : Finset.univ ∈ C := Finset.mem_insert_of_mem (Finset.mem_singleton_self Finset.univ)
  have hpre : f.preimage (simpleTrunk D 0) = ∅ :=
    CodeMorphism.ofTrunks_preimage_simpleTrunk (fun _ ↦ ∅) (fun _ ↦ IsTrunk.empty C) hfmem 0
  refine ⟨f, huniv, hpre, pullbackAlgHom_isZeroOrMonomialMap f, fun hmon ↦ ?_⟩
  rcases (isMonomialMap_pullbackAlgHom_iff f).mp hmon 0 with hne | hnu
  · obtain ⟨x, hx⟩ := hne
    exact Finset.notMem_empty x (hpre ▸ hx)
  · exact hnu huniv

end Papers.arxiv_2603_10837
