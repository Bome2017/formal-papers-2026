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

public import Papers.arxiv_2603_10837.NeuralRings
public import Papers.arxiv_2603_10837.TrunkMorphisms

/-!
# Morphism Representatives, Pullbacks, and Monomial Maps

Formalization of Sections 4.1–4.2 of `arXiv:2603.10837v1` under standard Lean axioms:

* Section 4.1: `IsRepresentative`, `repMatrixOfTuple`, `morphismOfTuple`, and the representation
  formulas (`eq: T`, `eq:morphismsets`, `eq:morphismvecs`), plus the `RepresentsCode` bridge for
  the canonical representative `fun j ↦ codeRoot (f.preimage (simpleTrunk D j))`.
* Section 4.2: `pullbackAlgHom`, `IsMonomialMap`, `RepresentsMonomialMap`, functoriality, the
  composition law `[φ ∘ ψ] = [ψ] * [φ]` over `BoolSemifield`, and Example 4.4
  (`ex:nonuniquemonomialmap`).
-/

public section

namespace Papers.arxiv_2603_10837

open scoped Papers.arxiv_2603_10837

/-! ### Section 4.1: Representatives of morphisms -/

/-- A tuple `t : Fin r → Finset (Fin n)` is a representative of `f : CodeMorphism C D` if
`t j ∈ trunkGens C (f.preimage (simpleTrunk D j))` for every `j : Fin r`. -/
def IsRepresentative {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) (t : Fin r → Finset (Fin n)) : Prop :=
  ∀ j : Fin r, t j ∈ trunkGens C (f.preimage (simpleTrunk D j))

@[simp] theorem isRepresentative_iff {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {f : CodeMorphism C D} {t : Fin r → Finset (Fin n)} :
    IsRepresentative f t ↔ ∀ j : Fin r, t j ∈ trunkGens C (f.preimage (simpleTrunk D j)) := by
  rw [IsRepresentative]

theorem isRepresentative_iff_nonempty_and_trunk {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {f : CodeMorphism C D} {t : Fin r → Finset (Fin n)} :
    IsRepresentative f t ↔
      ∀ j : Fin r, (f.preimage (simpleTrunk D j)).Nonempty ∧
        f.preimage (simpleTrunk D j) = trunk C (t j) := by
  rw [isRepresentative_iff]
  refine forall_congr' fun j ↦ ⟨fun hj ↦ ?_, fun ⟨hne, heq⟩ ↦ (mem_trunkGens_iff hne).mpr heq⟩
  have hne : (f.preimage (simpleTrunk D j)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, trunkGens_empty] at hj
    exact Finset.notMem_empty _ hj
  exact ⟨hne, (mem_trunkGens_iff hne).mp hj⟩

theorem canonicalRep_isRepresentative {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) (hne : ∀ j : Fin r, (f.preimage (simpleTrunk D j)).Nonempty) :
    IsRepresentative f (fun j ↦ codeRoot (f.preimage (simpleTrunk D j))) :=
  isRepresentative_iff.mpr fun j ↦
    codeRoot_mem_trunkGens (f.preimage_simpleTrunk_isTrunk j) (hne j)

/-- The `r × n` Boolean matrix whose `i`-th row has support `t i`. -/
def repMatrixOfTuple {r n : ℕ} (t : Fin r → Finset (Fin n)) :
    Matrix (Fin r) (Fin n) BoolSemifield :=
  fun i j ↦ if j ∈ t i then 1 else 0

theorem repMatrixOfTuple_def {r n : ℕ} (t : Fin r → Finset (Fin n)) :
    repMatrixOfTuple t = fun i j ↦ if j ∈ t i then 1 else 0 := by
  ext i j; rw [repMatrixOfTuple]

@[simp] theorem repMatrixOfTuple_apply {r n : ℕ} (t : Fin r → Finset (Fin n))
    (i : Fin r) (j : Fin n) :
    repMatrixOfTuple t i j = if j ∈ t i then 1 else 0 := by
  rw [repMatrixOfTuple]

theorem repMatrixOfTuple_row {r n : ℕ} (t : Fin r → Finset (Fin n)) (i : Fin r) :
    repMatrixOfTuple t i = codewordBoolVec (t i) := by
  ext j; simp [codewordBoolVec_apply]

@[simp] theorem boolVecSupport_repMatrixOfTuple_row {r n : ℕ}
    (t : Fin r → Finset (Fin n)) (i : Fin r) :
    boolVecSupport (repMatrixOfTuple t i) = t i := by
  rw [repMatrixOfTuple_row, boolVecSupport_codewordBoolVec]

theorem representsCode_repMatrixOfTuple {r n : ℕ} (t : Fin r → Finset (Fin n)) :
    RepresentsCode (repMatrixOfTuple t) (Finset.univ.image t) := by
  rw [representsCode_iff, matrixCode_def]
  ext c; simp

theorem representsCode_canonicalRep {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) :
    RepresentsCode (repMatrixOfTuple (fun j ↦ codeRoot (f.preimage (simpleTrunk D j))))
      (Finset.univ.image (fun j ↦ codeRoot (f.preimage (simpleTrunk D j)))) :=
  representsCode_repMatrixOfTuple _

/-- Morphism `C → D` determined by a tuple `t : Fin r → Finset (Fin n)` via
`c ↦ {j | t j ⊆ c}`. -/
def morphismOfTuple {n r : ℕ} (C : NeuralCode n) (D : NeuralCode r)
    (t : Fin r → Finset (Fin n))
    (hmem : ∀ c ∈ C, Finset.univ.filter (fun j ↦ t j ⊆ c) ∈ D) : CodeMorphism C D :=
  CodeMorphism.ofTrunks (fun j ↦ trunk C (t j)) (fun j ↦ IsTrunk.trunk C (t j))
    (fun c hc ↦ by
      have hfilt : Finset.univ.filter (fun j ↦ c ∈ trunk C (t j)) =
          Finset.univ.filter (fun j ↦ t j ⊆ c) := by
        ext j; simp [mem_trunk_iff, hc]
      simpa only [hfilt] using hmem c hc)

@[simp] theorem morphismOfTuple_apply {n r : ℕ} (C : NeuralCode n) (D : NeuralCode r)
    (t : Fin r → Finset (Fin n))
    (hmem : ∀ c ∈ C, Finset.univ.filter (fun j ↦ t j ⊆ c) ∈ D) (c : C) :
    (morphismOfTuple C D t hmem c).1 = Finset.univ.filter (fun j ↦ t j ⊆ c.1) := by
  rw [morphismOfTuple, CodeMorphism.ofTrunks_apply]
  ext j; simp [mem_trunk_iff, c.2]

private theorem vecProd_codewordBoolVec {n : ℕ} (c σ : Finset (Fin n)) :
    vecProd (codewordBoolVec c) σ = if σ ⊆ c then 1 else 0 := by
  by_cases h : σ ⊆ c
  · simp [h]
  · simp only [h, ↓reduceIte]
    rcases BoolSemifield.eq_zero_or_eq_one (vecProd (codewordBoolVec c) σ) with hz | ho
    · exact hz
    · exact absurd ((vecProd_codewordBoolVec_eq_one_iff c σ).mp ho) h

theorem morphismOfTuple_vec_apply {n r : ℕ} (C : NeuralCode n) (D : NeuralCode r)
    (t : Fin r → Finset (Fin n))
    (hmem : ∀ c ∈ C, Finset.univ.filter (fun j ↦ t j ⊆ c) ∈ D) (c : C) (j : Fin r) :
    codewordBoolVec (morphismOfTuple C D t hmem c).1 j =
      vecProd (codewordBoolVec c.1) (t j) := by
  rw [codewordBoolVec_apply, morphismOfTuple_apply, vecProd_codewordBoolVec]
  simp

theorem morphismOfTuple_f2Vec_apply {n r : ℕ} (C : NeuralCode n) (D : NeuralCode r)
    (t : Fin r → Finset (Fin n))
    (hmem : ∀ c ∈ C, Finset.univ.filter (fun j ↦ t j ⊆ c) ∈ D) (c : C) (j : Fin r) :
    codewordVec (morphismOfTuple C D t hmem c).1 j =
      vecProd (codewordVec c.1) (t j) := by
  rw [codewordVec_apply, morphismOfTuple_apply, vecProd_codewordVec]
  simp

theorem isRepresentative_apply_eq {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {f : CodeMorphism C D} {t : Fin r → Finset (Fin n)} (ht : IsRepresentative f t) (c : C) :
    (f c).1 = Finset.univ.filter (fun j ↦ t j ⊆ c.1) := by
  rw [CodeMorphism.apply_eq_filter]
  ext j
  have htr := (isRepresentative_iff_nonempty_and_trunk.mp ht j).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, htr, mem_trunk_iff, c.2]

theorem isRepresentative_vec_apply_eq {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {f : CodeMorphism C D} {t : Fin r → Finset (Fin n)} (ht : IsRepresentative f t)
    (c : C) (j : Fin r) :
    codewordBoolVec (f c).1 j = vecProd (codewordBoolVec c.1) (t j) := by
  rw [codewordBoolVec_apply, isRepresentative_apply_eq ht c, vecProd_codewordBoolVec]
  simp

theorem isRepresentative_f2Vec_apply_eq {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {f : CodeMorphism C D} {t : Fin r → Finset (Fin n)} (ht : IsRepresentative f t)
    (c : C) (j : Fin r) :
    codewordVec (f c).1 j = vecProd (codewordVec c.1) (t j) := by
  rw [codewordVec_apply, isRepresentative_apply_eq ht c, vecProd_codewordVec]
  simp

/-! ### Section 4.2: Pullback homomorphism and monomial maps -/

private noncomputable def funPullbackAlgHom {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) : (D → ZMod 2) →ₐ[ZMod 2] (C → ZMod 2) where
  toFun g c := g (f c)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The pullback `ZMod 2`-algebra homomorphism `f^* : R_D →ₐ[ZMod 2] R_C` of a morphism `f`. -/
noncomputable def pullbackAlgHom {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) : NeuralRing D →ₐ[ZMod 2] NeuralRing C :=
  (neuralRingAlgEquiv C).symm.toAlgHom.comp
    ((funPullbackAlgHom f).comp (neuralRingAlgEquiv D).toAlgHom)

@[simp] theorem neuralRingAlgEquiv_pullbackAlgHom {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) (x : NeuralRing D) (c : C) :
    neuralRingAlgEquiv C (pullbackAlgHom f x) c = neuralRingAlgEquiv D x (f c) := by
  rw [pullbackAlgHom, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  rfl

@[simp] theorem neuralRingAlgEquiv_neuralRingMk {n : ℕ} (C : NeuralCode n)
    (p : MvPolynomial (Fin n) (ZMod 2)) (c : C) :
    neuralRingAlgEquiv C (neuralRingMk C p) c = MvPolynomial.eval (codewordVec c.1) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [neuralRingMk_def]
  | add p q hp hq =>
    simp only [map_add, Pi.add_apply, hp, hq]
  | mul_X p i hp =>
    rw [neuralRingMk_def, map_mul, map_mul, Pi.mul_apply, ← neuralRingMk_def, hp,
      ← coordFunc_def, neuralRingAlgEquiv_coordFunc, map_mul, MvPolynomial.eval_X,
      codewordVec_apply]

@[simp] theorem pullbackAlgHom_id {n : ℕ} (C : NeuralCode n) :
    pullbackAlgHom (CodeMorphism.id C) = AlgHom.id (ZMod 2) (NeuralRing C) := by
  ext x
  apply (neuralRingAlgEquiv C).injective
  ext c
  simp [CodeMorphism.id_apply]

theorem pullbackAlgHom_comp {n r k : ℕ} {C : NeuralCode n} {D : NeuralCode r} {E : NeuralCode k}
    (g : CodeMorphism D E) (f : CodeMorphism C D) :
    pullbackAlgHom (g.comp f) = (pullbackAlgHom f).comp (pullbackAlgHom g) := by
  ext x
  apply (neuralRingAlgEquiv C).injective
  ext c
  simp [CodeMorphism.comp_apply]

theorem pullbackAlgHom_coordFunc_of_isRepresentative {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode r} {f : CodeMorphism C D} {t : Fin r → Finset (Fin n)}
    (ht : IsRepresentative f t) (j : Fin r) :
    pullbackAlgHom f (coordFunc D j) = neuralRingMk C (monomialOfSet (t j)) := by
  apply (neuralRingAlgEquiv C).injective
  ext c
  rw [neuralRingAlgEquiv_pullbackAlgHom, neuralRingAlgEquiv_coordFunc,
    neuralRingAlgEquiv_neuralRingMk, eval_monomialOfSet, vecProd_codewordVec,
    isRepresentative_apply_eq ht c]
  simp

theorem pullbackAlgHom_coordFunc_of_empty_preimage {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode r} (f : CodeMorphism C D) {j : Fin r}
    (he : f.preimage (simpleTrunk D j) = ∅) :
    pullbackAlgHom f (coordFunc D j) = 0 := by
  apply (neuralRingAlgEquiv C).injective
  ext c
  rw [neuralRingAlgEquiv_pullbackAlgHom, neuralRingAlgEquiv_coordFunc, map_zero, Pi.zero_apply]
  have hnot : j ∉ (f c).1 := fun hj ↦ by
    have hmem : c.1 ∈ f.preimage (simpleTrunk D j) :=
      CodeMorphism.coe_mem_preimage_iff.mpr (mem_simpleTrunk_iff.mpr ⟨(f c).2, hj⟩)
    rw [he] at hmem
    exact Finset.notMem_empty _ hmem
  simp [hnot]

/-- A `ZMod 2`-algebra homomorphism `R_D →ₐ[ZMod 2] R_C` is a monomial map if every coordinate
function maps to a monomial in `R_C`. -/
def IsMonomialMap {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (φ : NeuralRing D →ₐ[ZMod 2] NeuralRing C) : Prop :=
  ∀ j : Fin r, ∃ τ : Finset (Fin n), φ (coordFunc D j) = neuralRingMk C (monomialOfSet τ)

theorem isMonomialMap_iff {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {φ : NeuralRing D →ₐ[ZMod 2] NeuralRing C} :
    IsMonomialMap φ ↔
      ∀ j : Fin r, ∃ τ : Finset (Fin n), φ (coordFunc D j) = neuralRingMk C (monomialOfSet τ) := by
  rw [IsMonomialMap]

/-- Matrix `M : Matrix (Fin r) (Fin n) BoolSemifield` represents a monomial map
`φ : R_D →ₐ[ZMod 2] R_C` if `φ(x_j) = x^{supp(M_j)}` for each `j : Fin r`. -/
def RepresentsMonomialMap {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (M : Matrix (Fin r) (Fin n) BoolSemifield)
    (φ : NeuralRing D →ₐ[ZMod 2] NeuralRing C) : Prop :=
  ∀ j : Fin r, φ (coordFunc D j) = neuralRingMk C (monomialOfSet (boolVecSupport (M j)))

theorem representsMonomialMap_iff {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {M : Matrix (Fin r) (Fin n) BoolSemifield} {φ : NeuralRing D →ₐ[ZMod 2] NeuralRing C} :
    RepresentsMonomialMap M φ ↔
      ∀ j : Fin r, φ (coordFunc D j) = neuralRingMk C (monomialOfSet (boolVecSupport (M j))) := by
  rw [RepresentsMonomialMap]

theorem isMonomialMap_of_representsMonomialMap {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {M : Matrix (Fin r) (Fin n) BoolSemifield} {φ : NeuralRing D →ₐ[ZMod 2] NeuralRing C}
    (h : RepresentsMonomialMap M φ) : IsMonomialMap φ :=
  isMonomialMap_iff.mpr fun j ↦ ⟨boolVecSupport (M j), representsMonomialMap_iff.mp h j⟩

theorem representsMonomialMap_repMatrixOfTuple_of_isRepresentative {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode r} {f : CodeMorphism C D} {t : Fin r → Finset (Fin n)}
    (ht : IsRepresentative f t) :
    RepresentsMonomialMap (repMatrixOfTuple t) (pullbackAlgHom f) :=
  representsMonomialMap_iff.mpr fun j ↦ by
    rw [boolVecSupport_repMatrixOfTuple_row]
    exact pullbackAlgHom_coordFunc_of_isRepresentative ht j

private theorem zmod2_prod_eq_one_iff {α : Type*} (s : Finset α) (u : α → ZMod 2) :
    (∏ a ∈ s, u a = 1) ↔ ∀ a ∈ s, u a = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.forall_mem_insert, ← ih]
    rcases zmod2_eq_zero_or_one (u x) with h | h <;>
      rcases zmod2_eq_zero_or_one (∏ a ∈ s, u a) with p | p <;> simp [h, p]

private theorem neuralRingMk_monomialOfSet {n : ℕ} (C : NeuralCode n) (σ : Finset (Fin n)) :
    neuralRingMk C (monomialOfSet σ) = ∏ i ∈ σ, coordFunc C i := by
  simp [monomialOfSet_def, coordFunc_def, neuralRingMk_def, map_prod]

/-- Composition of monomial maps is represented by the Boolean matrix product
`[φ ∘ ψ] = [ψ] * [φ]`. -/
theorem representsMonomialMap_comp {m r n : ℕ} {C : NeuralCode m} {D : NeuralCode r}
    {E : NeuralCode n} {M₂ : Matrix (Fin m) (Fin r) BoolSemifield}
    {M₁ : Matrix (Fin r) (Fin n) BoolSemifield} {ψ : NeuralRing C →ₐ[ZMod 2] NeuralRing D}
    {φ : NeuralRing D →ₐ[ZMod 2] NeuralRing E} (hψ : RepresentsMonomialMap M₂ ψ)
    (hφ : RepresentsMonomialMap M₁ φ) :
    RepresentsMonomialMap (M₂ * M₁) (φ.comp ψ) := by
  rw [representsMonomialMap_iff] at hψ hφ ⊢
  intro i
  rw [AlgHom.comp_apply, hψ i, neuralRingMk_monomialOfSet, map_prod]
  simp_rw [hφ, neuralRingMk_monomialOfSet]
  apply (neuralRingAlgEquiv E).injective
  ext e
  simp only [map_prod, Finset.prod_apply, neuralRingAlgEquiv_coordFunc]
  have heqL : (∏ x ∈ boolVecSupport (M₂ i), ∏ x_1 ∈ boolVecSupport (M₁ x),
      if x_1 ∈ e.1 then (1 : ZMod 2) else 0) = 1 ↔
      boolVecSupport ((M₂ * M₁) i) ⊆ e.1 := by
    simp only [zmod2_prod_eq_one_iff, Finset.subset_iff, mem_boolVecSupport_iff,
      Matrix.mul_apply, boolSemifield_sum_eq_one_iff, boolSemifield_mul_eq_one_iff, Finset.mem_univ,
      true_and]
    constructor
    · intro h k ⟨j, hj, hk⟩
      have hite := h j hj k hk
      split_ifs at hite with hke
      · exact hke
      · simp at hite
    · intro h j hj k hk
      simp [h ⟨j, hj, hk⟩]
  have heqR : (∏ x ∈ boolVecSupport ((M₂ * M₁) i), if x ∈ e.1 then (1 : ZMod 2) else 0) = 1 ↔
      boolVecSupport ((M₂ * M₁) i) ⊆ e.1 := by
    simp only [zmod2_prod_eq_one_iff, Finset.subset_iff]
    refine forall₂_congr fun x _ ↦ ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    split_ifs at h with hx
    · exact hx
    · simp at h
  rcases zmod2_eq_zero_or_one (∏ x ∈ boolVecSupport (M₂ i), ∏ x_1 ∈ boolVecSupport (M₁ x),
      if x_1 ∈ e.1 then (1 : ZMod 2) else 0) with h0 | h1 <;>
    rcases zmod2_eq_zero_or_one
      (∏ x ∈ boolVecSupport ((M₂ * M₁) i), if x ∈ e.1 then (1 : ZMod 2) else 0) with r0 | r1
  · rw [h0, r0]
  · exfalso
    have h1' := heqL.mpr (heqR.mp r1)
    rw [h0] at h1'
    exact absurd h1' (by decide)
  · exfalso
    have r1' := heqR.mpr (heqL.mp h1)
    rw [r0] at r1'
    exact absurd r1' (by decide)
  · rw [h1, r1]

theorem representsMonomialMap_pullbackAlgHom_comp {n r k : ℕ} {C : NeuralCode n}
    {D : NeuralCode r} {E : NeuralCode k} {f : CodeMorphism C D} {g : CodeMorphism D E}
    {M_f : Matrix (Fin r) (Fin n) BoolSemifield} {M_g : Matrix (Fin k) (Fin r) BoolSemifield}
    (hf : RepresentsMonomialMap M_f (pullbackAlgHom f))
    (hg : RepresentsMonomialMap M_g (pullbackAlgHom g)) :
    RepresentsMonomialMap (M_g * M_f) (pullbackAlgHom (g.comp f)) := by
  rw [pullbackAlgHom_comp]
  exact representsMonomialMap_comp hg hf

/-! ### Example 4.4 (`ex:nonuniquemonomialmap`) -/

/-- The 3-neuron target code `{∅, {0}, {1}, {2}, {0, 1}, {1, 2}, {0, 1, 2}}`. -/
def exampleCodeV : NeuralCode 3 :=
  {∅, {0}, {1}, {2}, {0, 1}, {1, 2}, {0, 1, 2}}

theorem exampleCodeV_def :
    exampleCodeV = {∅, {0}, {1}, {2}, {0, 1}, {1, 2}, {0, 1, 2}} := by
  rw [exampleCodeV]

theorem mem_exampleCodeV_iff {c : Finset (Fin 3)} :
    c ∈ exampleCodeV ↔
      c = ∅ ∨ c = {0} ∨ c = {1} ∨ c = {2} ∨
        c = {0, 1} ∨ c = {1, 2} ∨ c = {0, 1, 2} := by
  simp [exampleCodeV]

/-- First `3 × 4` binary matrix representing the pullback `exampleMorphCV`. -/
def exampleMatH : Matrix (Fin 3) (Fin 4) BoolSemifield :=
  Matrix.of ![
    ![1, 1, 0, 0],
    ![0, 1, 1, 0],
    ![0, 0, 1, 1]
  ]

theorem exampleMatH_def :
    exampleMatH = Matrix.of ![
      ![1, 1, 0, 0],
      ![0, 1, 1, 0],
      ![0, 0, 1, 1]
    ] := by
  rw [exampleMatH]

@[simp] theorem exampleMatH_apply (i : Fin 3) (j : Fin 4) :
    exampleMatH i j =
      (![![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 1]] : Fin 3 → Fin 4 → BoolSemifield) i j := by
  rw [exampleMatH]; rfl

/-- Second `3 × 4` binary matrix representing `exampleMorphCV` (differing at `(0, 1)`). -/
def exampleMatH' : Matrix (Fin 3) (Fin 4) BoolSemifield :=
  Matrix.of ![
    ![1, 0, 0, 0],
    ![0, 1, 1, 0],
    ![0, 0, 1, 1]
  ]

theorem exampleMatH'_def :
    exampleMatH' = Matrix.of ![
      ![1, 0, 0, 0],
      ![0, 1, 1, 0],
      ![0, 0, 1, 1]
    ] := by
  rw [exampleMatH']

@[simp] theorem exampleMatH'_apply (i : Fin 3) (j : Fin 4) :
    exampleMatH' i j =
      (![![1, 0, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 1]] : Fin 3 → Fin 4 → BoolSemifield) i j := by
  rw [exampleMatH']; rfl

theorem exampleMatH_ne_exampleMatH' : exampleMatH ≠ exampleMatH' := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 4) BoolSemifield ↦ M 0 1) h
  simp only [exampleMatH_apply, exampleMatH'_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    at h01
  exact boolSemifield_zero_ne_one h01.symm

/-- First representative tuple `({0, 1}, {1, 2}, {2, 3})` for `exampleMorphCV`. -/
def exampleTupleH : Fin 3 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}]

theorem exampleTupleH_def :
    exampleTupleH = ![{0, 1}, {1, 2}, {2, 3}] := by
  rw [exampleTupleH]

@[simp] theorem exampleTupleH_apply (j : Fin 3) :
    exampleTupleH j = (![{0, 1}, {1, 2}, {2, 3}] : Fin 3 → Finset (Fin 4)) j := by
  rw [exampleTupleH]

/-- Second representative tuple `({0}, {1, 2}, {2, 3})` for `exampleMorphCV`. -/
def exampleTupleH' : Fin 3 → Finset (Fin 4) := ![{0}, {1, 2}, {2, 3}]

theorem exampleTupleH'_def :
    exampleTupleH' = ![{0}, {1, 2}, {2, 3}] := by
  rw [exampleTupleH']

@[simp] theorem exampleTupleH'_apply (j : Fin 3) :
    exampleTupleH' j = (![{0}, {1, 2}, {2, 3}] : Fin 3 → Finset (Fin 4)) j := by
  rw [exampleTupleH']

private theorem mem_exampleCodeV_exampleTupleH :
    ∀ c ∈ exampleCode1, Finset.univ.filter (fun j ↦ exampleTupleH j ⊆ c) ∈ exampleCodeV := by
  intro c hc
  rw [mem_exampleCode1_iff] at hc
  rw [mem_exampleCodeV_iff]
  simp only [exampleTupleH_apply]
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The code morphism `exampleCode1 → exampleCodeV` witnessing non-unique representatives. -/
def exampleMorphCV : CodeMorphism exampleCode1 exampleCodeV :=
  morphismOfTuple exampleCode1 exampleCodeV exampleTupleH mem_exampleCodeV_exampleTupleH

@[simp] theorem exampleMorphCV_apply (c : exampleCode1) :
    (exampleMorphCV c).1 = Finset.univ.filter (fun j ↦ exampleTupleH j ⊆ c.1) := by
  rw [exampleMorphCV, morphismOfTuple_apply]

theorem preimage_simpleTrunk_exampleMorphCV_nonempty (j : Fin 3) :
    (exampleMorphCV.preimage (simpleTrunk exampleCodeV j)).Nonempty := by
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

theorem isRepresentative_exampleTupleH : IsRepresentative exampleMorphCV exampleTupleH := by
  rw [isRepresentative_iff_nonempty_and_trunk]
  intro j
  refine ⟨preimage_simpleTrunk_exampleMorphCV_nonempty j, ?_⟩
  ext c
  simp only [CodeMorphism.mem_preimage_iff, mem_simpleTrunk_iff, mem_trunk_iff,
    exampleMorphCV_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hc, _, hsub⟩; exact ⟨hc, hsub⟩
  · rintro ⟨hc, hsub⟩
    exact ⟨hc, mem_exampleCodeV_exampleTupleH c hc, hsub⟩

theorem isRepresentative_exampleTupleH' : IsRepresentative exampleMorphCV exampleTupleH' := by
  rw [isRepresentative_iff_nonempty_and_trunk]
  intro j
  refine ⟨preimage_simpleTrunk_exampleMorphCV_nonempty j, ?_⟩
  ext c
  simp only [CodeMorphism.mem_preimage_iff, mem_simpleTrunk_iff, mem_trunk_iff,
    exampleMorphCV_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hc, _, hsub⟩
    refine ⟨hc, ?_⟩
    fin_cases j <;> simp_all [exampleTupleH_apply, exampleTupleH'_apply, Finset.subset_iff]
  · rintro ⟨hc, hsub⟩
    refine ⟨hc, mem_exampleCodeV_exampleTupleH c hc, ?_⟩
    fin_cases j
    · have h0 : (0 : Fin 4) ∈ c := hsub (by simp)
      have h1 : (1 : Fin 4) ∈ c := by
        rw [mem_exampleCode1_iff] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert h0 <;> decide
      intro x hx
      rw [exampleTupleH_apply] at hx
      fin_cases x <;> first | exact h0 | exact h1 | exact absurd hx (by decide)
    · exact hsub
    · exact hsub

private theorem repMatrixOfTuple_exampleTupleH :
    repMatrixOfTuple exampleTupleH = exampleMatH := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem repMatrixOfTuple_exampleTupleH' :
    repMatrixOfTuple exampleTupleH' = exampleMatH' := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem representsMonomialMap_exampleMatH :
    RepresentsMonomialMap exampleMatH (pullbackAlgHom exampleMorphCV) := by
  rw [← repMatrixOfTuple_exampleTupleH]
  exact representsMonomialMap_repMatrixOfTuple_of_isRepresentative isRepresentative_exampleTupleH

theorem representsMonomialMap_exampleMatH' :
    RepresentsMonomialMap exampleMatH' (pullbackAlgHom exampleMorphCV) := by
  rw [← repMatrixOfTuple_exampleTupleH']
  exact representsMonomialMap_repMatrixOfTuple_of_isRepresentative isRepresentative_exampleTupleH'

end Papers.arxiv_2603_10837
