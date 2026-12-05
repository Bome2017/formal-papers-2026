module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Tesio, "How much do increasing
   events occur disjointly?", arXiv:2610.32658, https://arxiv.org/abs/2610.32658. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32658.Defs

/-!
# Exact Section Identities along a Coordinate

This module formalizes coordinate sections, last-coordinate sections, coordinate relabeling,
and the exact section decompositions of `productGap` and `totalInfProduct` from
`abkt.tex` (`arXiv:2610.32658`). All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.32658».coordSection`, `Papers.«arxiv-2610.32658».lastSection`,
  `Papers.«arxiv-2610.32658».prodLastSection`, `Papers.«arxiv-2610.32658».relabelEvent`.
- `Papers.«arxiv-2610.32658».sensitiveSet_eq_coordSection_sdiff_of_isUpperSet`,
  `Papers.«arxiv-2610.32658».bernoulliHomMeasure_real_coordSection`,
  `Papers.«arxiv-2610.32658».coordInf_eq_coordSection_sub`,
  `Papers.«arxiv-2610.32658».bernoulliHomMeasure_real_eq_lastSection`,
  `Papers.«arxiv-2610.32658».prod_bernoulliHomMeasure_real_eq_prodLastSection`,
  `Papers.«arxiv-2610.32658».coordInf_last_eq_lastSection_sub`,
  `Papers.«arxiv-2610.32658».coordInf_castSucc_eq_lastSection`.
- `Papers.«arxiv-2610.32658».prodLastSection_disjointTestimony_ff`,
  `Papers.«arxiv-2610.32658».prodLastSection_disjointTestimony_tf`,
  `Papers.«arxiv-2610.32658».prodLastSection_disjointTestimony_ft`,
  `Papers.«arxiv-2610.32658».prodLastSection_disjointTestimony_tt`,
  `Papers.«arxiv-2610.32658».symmDisjointPivotProb_last_eq`,
  `Papers.«arxiv-2610.32658».productGap_exact_section_identity`,
  `Papers.«arxiv-2610.32658».productGap_ge_section_weighted_add`,
  `Papers.«arxiv-2610.32658».totalInfProduct_exact_section_identity`.

## Source correspondence

- `abkt.tex` (`arXiv:2610.32658`):
  `abkt.tex:481-519` (sections), `abkt.tex:720-731` (pivotality identity),
  `abkt.tex:972-1343` (`lem:sections-of-disjoint-testimony`, `prop:exact-section-identity`),
  `abkt.tex:2208-2216` (`eq:section-decomposition-influences`), and
  `abkt.tex:2335-2422` (`eq:section-influence-comparison`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_32658

open MeasureTheory ProbabilityTheory
open scoped unitInterval

section PrivateHelpers

private lemma measurableSet_boolFun {ι : Type*} [Finite ι] (A : Set (ι → Bool)) :
    MeasurableSet A := by rw [measurableSpace_pi_bool_eq_top]; trivial

private lemma measurableSet_prod_boolFun {ι : Type*} [Finite ι]
    (E : Set ((ι → Bool) × (ι → Bool))) : MeasurableSet E :=
  Set.Countable.measurableSet (Set.to_countable E)

private lemma piCongrLeft_bool_apply {α ι : Type*} (e : α ≃ ι) (x : α → Bool) (i : ι) :
    Equiv.piCongrLeft (fun _ ↦ Bool) e x i = x (e.symm i) := by simp [Equiv.piCongrLeft_apply]

private lemma piCongrLeft_bool_setCoord {α ι : Type*} (e : α ≃ ι) (x : α → Bool)
    (a : α) (b : Bool) :
    Equiv.piCongrLeft (fun _ ↦ Bool) e (setCoord x a b) =
      setCoord (Equiv.piCongrLeft (fun _ ↦ Bool) e x) (e a) b := by
  ext i; rw [piCongrLeft_bool_apply]
  by_cases hi : i = e a
  · subst hi; simp
  · have hne : e.symm i ≠ a := fun h ↦ hi (by rw [← h, Equiv.apply_symm_apply])
    rw [setCoord_of_ne _ _ hne, setCoord_of_ne _ _ hi, piCongrLeft_bool_apply]

private lemma piCongrLeft_bool_le_iff {α ι : Type*} (e : α ≃ ι) {x y : α → Bool} :
    Equiv.piCongrLeft (fun _ ↦ Bool) e x ≤ Equiv.piCongrLeft (fun _ ↦ Bool) e y ↔ x ≤ y := by
  refine ⟨fun h a ↦ ?_, fun h i ↦ ?_⟩
  · simpa [piCongrLeft_bool_apply] using h (e a)
  · rw [piCongrLeft_bool_apply, piCongrLeft_bool_apply]; exact h (e.symm i)

private lemma snoc_le_snoc_iff {n : ℕ} {x y : Fin n → Bool} {b₁ b₂ : Bool} :
    (Fin.snoc x b₁ : Fin (n + 1) → Bool) ≤ Fin.snoc y b₂ ↔ x ≤ y ∧ b₁ ≤ b₂ := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hxy, hb⟩ i ↦ ?_⟩
  · simpa using h i.castSucc
  · simpa using h (Fin.last n)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> [simpa using hb; simpa using hxy j]

private lemma setCoord_snoc_castSucc {n : ℕ} (x : Fin n → Bool) (b : Bool) (i : Fin n)
    (b' : Bool) :
    setCoord (Fin.snoc x b : Fin (n + 1) → Bool) i.castSucc b' = Fin.snoc (setCoord x i b') b := by
  ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · rw [setCoord_of_ne _ _ (Fin.castSucc_ne_last i).symm, Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]; by_cases hji : j = i
    · subst hji; simp
    · rw [setCoord_of_ne _ _ (fun h ↦ hji (Fin.castSucc_injective n h)),
        setCoord_of_ne _ _ hji, Fin.snoc_castSucc]

private lemma setCoord_snoc_last {n : ℕ} (x : Fin n → Bool) (b b' : Bool) :
    setCoord (Fin.snoc x b : Fin (n + 1) → Bool) (Fin.last n) b' = Fin.snoc x b' := by
  ext k; refine Fin.lastCases (by simp) (fun j ↦ ?_) k
  rw [setCoord_of_ne _ _ (Fin.castSucc_ne_last j), Fin.snoc_castSucc, Fin.snoc_castSucc]

private def snocBoolEquiv (n : ℕ) : ((Fin n → Bool) × Bool) ≃ (Fin (n + 1) → Bool) where
  toFun z := Fin.snoc z.1 z.2
  invFun ω := (Fin.init ω, ω (Fin.last n))
  left_inv z := by ext1 <;> simp
  right_inv ω := Fin.snoc_init_self ω

private lemma measurable_comap_compl_setCoord {ι : Type*} (i : ι) (b : Bool) :
    Measurable[MeasurableSpace.comap ({i}ᶜ : Set ι).domRestrict MeasurableSpace.pi,
      MeasurableSpace.pi] (fun ω : ι → Bool ↦ setCoord ω i b) := by
  refine @Measurable.of_eval (ι → Bool) _ _
    (MeasurableSpace.comap ({i}ᶜ : Set ι).domRestrict MeasurableSpace.pi) _ _ fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simpa only [setCoord_same] using measurable_const
  · have heq : (fun ω : ι → Bool ↦ setCoord ω i b j) =
        (fun η : ({i}ᶜ : Set ι) → Bool ↦ η ⟨j, hji⟩) ∘ ({i}ᶜ : Set ι).domRestrict := by
      ext ω; exact setCoord_of_ne ω b hji
    rw [heq]
    exact (measurable_pi_apply (⟨j, hji⟩ : ({i}ᶜ : Set ι))).comp
      (Measurable.of_comap_le le_rfl)

private lemma measurableSet_comap_singleton_eval {ι : Type*} (i : ι) (b : Bool) :
    MeasurableSet[MeasurableSpace.comap ({i} : Set ι).domRestrict MeasurableSpace.pi]
      {ω : ι → Bool | ω i = b} :=
  ⟨(fun η : ({i} : Set ι) → Bool ↦ η ⟨i, rfl⟩) ⁻¹' {b},
    (measurableSet_singleton b).preimage (measurable_pi_apply _), rfl⟩

end PrivateHelpers

/-! ### Core section and relabeling definitions -/

section CoreDefinitions

/-- Coordinate-fixed section
$A_\varepsilon^{(i)} = \{x \mid x(i \leftarrow \varepsilon) \in A\}$. -/
def coordSection {ι : Type*} (A : Set (ι → Bool)) (i : ι) (b : Bool) : Set (ι → Bool) :=
  {x | setCoord x i b ∈ A}

/-- Definitional expansion of `coordSection`. -/
theorem coordSection_def {ι : Type*} (A : Set (ι → Bool)) (i : ι) (b : Bool) :
    coordSection A i b = {x | setCoord x i b ∈ A} := by rfl

/-- Membership characterization of `coordSection`. -/
@[simp, grind =]
theorem mem_coordSection {ι : Type*} {A : Set (ι → Bool)} {i : ι} {b : Bool}
    {x : ι → Bool} : x ∈ coordSection A i b ↔ setCoord x i b ∈ A := by rfl

/-- Last-coordinate section $A_\varepsilon = \{x \in \{0, 1\}^n \mid (x, \varepsilon) \in A\}$. -/
def lastSection {n : ℕ} (A : Set (Fin (n + 1) → Bool)) (b : Bool) : Set (Fin n → Bool) :=
  {x | Fin.snoc x b ∈ A}

/-- Definitional expansion of `lastSection`. -/
theorem lastSection_def {n : ℕ} (A : Set (Fin (n + 1) → Bool)) (b : Bool) :
    lastSection A b = {x | Fin.snoc x b ∈ A} := by rfl

/-- Membership characterization of `lastSection`. -/
@[simp, grind =]
theorem mem_lastSection {n : ℕ} {A : Set (Fin (n + 1) → Bool)} {b : Bool} {x : Fin n → Bool} :
    x ∈ lastSection A b ↔ Fin.snoc x b ∈ A := by rfl

/-- Product-space last-coordinate section
$C_{\varepsilon\eta} = \{(x, y) \mid ((x, \varepsilon), (y, \eta)) \in C\}$. -/
def prodLastSection {n : ℕ} (C : Set ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool)))
    (b₁ b₂ : Bool) : Set ((Fin n → Bool) × (Fin n → Bool)) :=
  {z | (Fin.snoc z.1 b₁, Fin.snoc z.2 b₂) ∈ C}

/-- Definitional expansion of `prodLastSection`. -/
theorem prodLastSection_def {n : ℕ}
    (C : Set ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool))) (b₁ b₂ : Bool) :
    prodLastSection C b₁ b₂ = {z | (Fin.snoc z.1 b₁, Fin.snoc z.2 b₂) ∈ C} := by rfl

/-- Membership characterization of `prodLastSection`. -/
@[simp, grind =]
theorem mem_prodLastSection {n : ℕ}
    {C : Set ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool))} {b₁ b₂ : Bool}
    {z : (Fin n → Bool) × (Fin n → Bool)} :
    z ∈ prodLastSection C b₁ b₂ ↔ (Fin.snoc z.1 b₁, Fin.snoc z.2 b₂) ∈ C := by rfl

/-- Relabeling an event $A \subseteq (\iota \to \mathrm{Bool})$ along $e : \alpha \simeq \iota$. -/
def relabelEvent {α ι : Type*} (e : α ≃ ι) (A : Set (ι → Bool)) : Set (α → Bool) :=
  (Equiv.piCongrLeft (fun _ ↦ Bool) e) ⁻¹' A

/-- Definitional expansion of `relabelEvent`. -/
theorem relabelEvent_def {α ι : Type*} (e : α ≃ ι) (A : Set (ι → Bool)) :
    relabelEvent e A = (Equiv.piCongrLeft (fun _ ↦ Bool) e) ⁻¹' A := by rfl

/-- Membership characterization of `relabelEvent`. -/
@[simp, grind =]
theorem mem_relabelEvent {α ι : Type*} {e : α ≃ ι} {A : Set (ι → Bool)} {x : α → Bool} :
    x ∈ relabelEvent e A ↔ Equiv.piCongrLeft (fun _ ↦ Bool) e x ∈ A := by rfl

end CoreDefinitions

/-! ### Coordinate relabeling invariance -/

section Relabeling

private lemma measurePreserving_piCongrLeft_hom {α ι : Type*} (p : unitInterval)
    (e : α ≃ ι) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e)
      (bernoulliHomMeasure α p) (bernoulliHomMeasure ι p) := by
  rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
  exact ⟨(MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e).measurable,
    map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ p) e⟩

private lemma measurePreserving_piCongrLeft_prod_hom {α ι : Type*} (p : unitInterval)
    (e : α ≃ ι) :
    MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e))
      ((bernoulliHomMeasure α p).prod (bernoulliHomMeasure α p))
      ((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)) :=
  (measurePreserving_piCongrLeft_hom p e).prod (measurePreserving_piCongrLeft_hom p e)

private lemma prod_bernoulliHomMeasure_real_preimage_piCongrLeft {α ι : Type*} (p : unitInterval)
    (e : α ≃ ι) (E : Set ((ι → Bool) × (ι → Bool))) :
    ((bernoulliHomMeasure α p).prod (bernoulliHomMeasure α p)).real
        (((MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e).prodCongr
          (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e)) ⁻¹' E) =
      ((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)).real E := by
  let me := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e
  let me2 := me.prodCongr me
  rw [measureReal_def, measureReal_def,
    (measurePreserving_piCongrLeft_prod_hom p e).measure_preimage_emb me2.measurableEmbedding E]

/-- Relabeling preserves increasing events. -/
theorem isUpperSet_relabelEvent {α ι : Type*} (e : α ≃ ι) {A : Set (ι → Bool)}
    (hA : IsUpperSet A) : IsUpperSet (relabelEvent e A) := fun _ _ hle hx ↦
  mem_relabelEvent.mpr (hA ((piCongrLeft_bool_le_iff e).mpr hle) (mem_relabelEvent.mp hx))

/-- Homogeneous Bernoulli product probability is invariant under coordinate relabeling. -/
theorem bernoulliHomMeasure_real_relabelEvent {α ι : Type*} (p : unitInterval)
    (e : α ≃ ι) (A : Set (ι → Bool)) :
    (bernoulliHomMeasure α p).real (relabelEvent e A) = (bernoulliHomMeasure ι p).real A := by
  let me := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e
  have hpre : relabelEvent e A = me ⁻¹' A := by
    ext x; rw [mem_relabelEvent, Set.mem_preimage, MeasurableEquiv.coe_piCongrLeft]
  rw [hpre, measureReal_def, measureReal_def,
    (measurePreserving_piCongrLeft_hom p e).measure_preimage_emb me.measurableEmbedding A]

/-- Membership characterization of `disjointTestimony` for relabeled events. -/
theorem mem_disjointTestimony_relabelEvent {α ι : Type*} {e : α ≃ ι}
    {A B : Set (ι → Bool)} {z : (α → Bool) × (α → Bool)} :
    z ∈ disjointTestimony (relabelEvent e A) (relabelEvent e B) ↔
      (Equiv.piCongrLeft (fun _ ↦ Bool) e z.1,
        Equiv.piCongrLeft (fun _ ↦ Bool) e z.2) ∈ disjointTestimony A B := by
  let φ := Equiv.piCongrLeft (fun _ ↦ Bool) e
  have hφ_apply : ∀ (u : α → Bool) (a : α), φ u (e a) = u a := fun u a ↦ by simp [φ]
  have hwit : ∀ (C : Set (ι → Bool)) (x : α → Bool) (K : Set α),
      IsCylinderWitness (relabelEvent e C) x K ↔ IsCylinderWitness C (φ x) (e '' K) := by
    intro C x K; rw [isCylinderWitness_iff, isCylinderWitness_iff]
    refine ⟨fun h y hy ↦ ?_, fun h x' hx' ↦ ?_⟩
    · have hx' : φ.symm y ∈ cylinderFiber x K := fun a ha ↦ by
        rw [Equiv.piCongrLeft_symm_apply, hy (e a) ⟨a, ha, rfl⟩, hφ_apply]
      simpa [φ] using h hx'
    · refine h fun i ⟨a, ha, hai⟩ ↦ ?_; subst hai
      rw [hφ_apply, hφ_apply, hx' a ha]
  simp only [mem_disjointTestimony]
  refine ⟨fun ⟨K, L, hKL, hK, hL⟩ ↦ ⟨e '' K, e '' L,
      (Set.disjoint_image_iff e.injective).mpr hKL, (hwit A z.1 K).mp hK, (hwit B z.2 L).mp hL⟩,
    fun ⟨K', L', hKL', hK', hL'⟩ ↦ ⟨e.symm '' K', e.symm '' L',
      (Set.disjoint_image_iff e.symm.injective).mpr hKL', ?_, ?_⟩⟩
  · rw [hwit A z.1, e.image_symm_eq_preimage, Set.image_preimage_eq _ e.surjective]; exact hK'
  · rw [hwit B z.2, e.image_symm_eq_preimage, Set.image_preimage_eq _ e.surjective]; exact hL'

/-- Disjoint testimony commutes with coordinate relabeling. -/
theorem disjointTestimony_relabelEvent {α ι : Type*} (e : α ≃ ι)
    (A B : Set (ι → Bool)) :
    disjointTestimony (relabelEvent e A) (relabelEvent e B) =
      (Prod.map (Equiv.piCongrLeft (fun _ ↦ Bool) e)
        (Equiv.piCongrLeft (fun _ ↦ Bool) e)) ⁻¹' disjointTestimony A B := by
  ext ⟨x, y⟩; exact mem_disjointTestimony_relabelEvent

/-- The product-space BK gap `productGap` is invariant under coordinate relabeling. -/
theorem productGap_relabelEvent {α ι : Type*} (p : unitInterval) (e : α ≃ ι)
    (A B : Set (ι → Bool)) :
    productGap p (relabelEvent e A) (relabelEvent e B) = productGap p A B := by
  rw [productGap_def, productGap_def, bernoulliHomMeasure_real_relabelEvent,
    bernoulliHomMeasure_real_relabelEvent]
  let me := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e
  let me2 := me.prodCongr me
  have hpre : disjointTestimony (relabelEvent e A) (relabelEvent e B) =
      me2 ⁻¹' disjointTestimony A B := by
    ext ⟨x, y⟩; exact mem_disjointTestimony_relabelEvent
  rw [hpre, prod_bernoulliHomMeasure_real_preimage_piCongrLeft]

/-- Coordinate influence transforms equivariantly under coordinate relabeling. -/
theorem coordInf_relabelEvent {α ι : Type*} (p : unitInterval) (e : α ≃ ι)
    (A : Set (ι → Bool)) (a : α) :
    coordInf p (relabelEvent e A) a = coordInf p A (e a) := by
  have hsens : sensitiveSet (relabelEvent e A) a = relabelEvent e (sensitiveSet A (e a)) := by
    ext x; simp only [mem_sensitiveSet, mem_relabelEvent, piCongrLeft_bool_setCoord]
  rw [coordInf_def, coordInf_def, hsens, bernoulliHomMeasure_real_relabelEvent]

/-- Total influence product `totalInfProduct` is invariant under coordinate relabeling. -/
theorem totalInfProduct_relabelEvent {α ι : Type*} [Fintype α] [Fintype ι]
    (p : unitInterval) (e : α ≃ ι) (A B : Set (ι → Bool)) :
    totalInfProduct p (relabelEvent e A) (relabelEvent e B) = totalInfProduct p A B := by
  rw [totalInfProduct_def, totalInfProduct_def]
  exact Fintype.sum_equiv e _ _ fun a ↦ by rw [coordInf_relabelEvent, coordInf_relabelEvent]

/-- Symmetric disjoint pivot probability transforms equivariantly under relabeling. -/
theorem symmDisjointPivotProb_relabelEvent {α ι : Type*} (p : unitInterval) (e : α ≃ ι)
    (A B : Set (ι → Bool)) (a : α) :
    symmDisjointPivotProb p (relabelEvent e A) (relabelEvent e B) a =
      symmDisjointPivotProb p A B (e a) := by
  let me := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e
  let me2 := me.prodCongr me
  have hpre : symmDisjointPivot (relabelEvent e A) (relabelEvent e B) a =
      me2 ⁻¹' symmDisjointPivot A B (e a) := by
    ext ⟨x, y⟩; change _ ↔ (me x, me y) ∈ symmDisjointPivot A B (e a)
    simp only [mem_symmDisjointPivot, mem_disjointTestimony_relabelEvent,
      piCongrLeft_bool_setCoord, me, MeasurableEquiv.coe_piCongrLeft]
  rw [symmDisjointPivotProb_def, symmDisjointPivotProb_def, hpre,
    prod_bernoulliHomMeasure_real_preimage_piCongrLeft]

/-- Coordinate $\rho_a$ transforms equivariantly under coordinate relabeling. -/
theorem rhoCoord_relabelEvent {α ι : Type*} (p : unitInterval) (e : α ≃ ι)
    (A B : Set (ι → Bool)) (a : α) :
    rhoCoord p (relabelEvent e A) (relabelEvent e B) a = rhoCoord p A B (e a) := by
  rw [rhoCoord_def, rhoCoord_def, coordInf_relabelEvent, coordInf_relabelEvent,
    symmDisjointPivotProb_relabelEvent]

/-- The $\ell^2$-norm $\|\rho(A, B)\|_2$ is invariant under coordinate relabeling. -/
theorem rhoL2Norm_relabelEvent {α ι : Type*} [Fintype α] [Fintype ι] (p : unitInterval)
    (e : α ≃ ι) (A B : Set (ι → Bool)) :
    rhoL2Norm p (relabelEvent e A) (relabelEvent e B) = rhoL2Norm p A B := by
  rw [rhoL2Norm_def, rhoL2Norm_def]; congr 1
  exact Fintype.sum_equiv e _ _ fun a ↦ by rw [rhoCoord_relabelEvent]

end Relabeling

/-! ### Coordinate sections, pivotality, and influences -/

section CoordSections

/-- Every coordinate section of an increasing event is increasing. -/
theorem isUpperSet_coordSection {ι : Type*} {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (i : ι) (b : Bool) : IsUpperSet (coordSection A i b) := fun _ _ hle hx ↦
  mem_coordSection.mpr (hA (setCoord_mono_left hle i b) (mem_coordSection.mp hx))

/-- For an increasing event $A$, $A_0^{(i)} \subseteq A_1^{(i)}$. -/
theorem coordSection_false_subset_true_of_isUpperSet {ι : Type*} {A : Set (ι → Bool)}
    (hA : IsUpperSet A) (i : ι) :
    coordSection A i false ⊆ coordSection A i true := fun x hx ↦
  mem_coordSection.mpr (hA (setCoord_mono_right x i (Bool.false_le true)) (mem_coordSection.mp hx))

/-- For an increasing event $A$, $\mathrm{Sens}_i(A) = A_1^{(i)} \setminus A_0^{(i)}$. -/
theorem sensitiveSet_eq_coordSection_sdiff_of_isUpperSet {ι : Type*} {A : Set (ι → Bool)}
    (hA : IsUpperSet A) (i : ι) :
    sensitiveSet A i = coordSection A i true \ coordSection A i false := by
  rw [← pivotalSet_eq_sensitiveSet_of_isUpperSet hA i]; ext x; simp [pivotalSet_def]

/-- Probability of $A \cap \{x_i = b\}$ in terms of the $b$-section along coordinate $i$. -/
theorem bernoulliHomMeasure_real_inter_eval_eq_coordSection {ι : Type*} (p : unitInterval)
    {A : Set (ι → Bool)} (hA : MeasurableSet A) (i : ι) (b : Bool) :
    (bernoulliHomMeasure ι p).real (A ∩ {x | x i = b}) =
      (if b then (p : ℝ) else 1 - (p : ℝ)) *
        (bernoulliHomMeasure ι p).real (coordSection A i b) := by
  have hinter : A ∩ {x : ι → Bool | x i = b} = coordSection A i b ∩ {x : ι → Bool | x i = b} := by
    ext x; simp only [Set.mem_inter_iff, mem_coordSection, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hxA, hxi⟩ ↦ ⟨?_, hxi⟩, fun ⟨hxA, hxi⟩ ↦ ⟨?_, hxi⟩⟩
    · rwa [show setCoord x i b = x by rw [← hxi, setCoord_self]]
    · rwa [← show setCoord x i b = x by rw [← hxi, setCoord_self]]
  have hind : IndepSet (coordSection A i b) {x : ι → Bool | x i = b}
      (bernoulliHomMeasure ι p) := by
    rw [bernoulliHomMeasure_def]
    exact (indep_comap_domRestrict_bernoulliProdMeasure (fun _ ↦ p)
      (disjoint_compl_left : Disjoint ({i}ᶜ : Set ι) {i})).indepSet_of_measurableSet
      (measurable_comap_compl_setCoord i b hA) (measurableSet_comap_singleton_eval i b)
  rw [hinter, measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, mul_comm, bernoulliHomMeasure_def]
  cases b <;> simp [bernoulliProdMeasure_real_eval_false, bernoulliProdMeasure_real_eval_true]

/-- Conditioning decomposition of $\mu_p(A)$ along coordinate $i$:
$\mu_p(A) = (1 - p) \mu_p(A_0^{(i)}) + p \mu_p(A_1^{(i)})$. -/
theorem bernoulliHomMeasure_real_coordSection {ι : Type*} [Finite ι] (p : unitInterval)
    (A : Set (ι → Bool)) (i : ι) :
    (bernoulliHomMeasure ι p).real A =
      (1 - (p : ℝ)) * (bernoulliHomMeasure ι p).real (coordSection A i false) +
        (p : ℝ) * (bernoulliHomMeasure ι p).real (coordSection A i true) := by
  have hunion : A = (A ∩ {x : ι → Bool | x i = false}) ∪ (A ∩ {x : ι → Bool | x i = true}) := by
    ext x; cases hxi : x i <;> simp [hxi]
  have hdisj : Disjoint (A ∩ {x : ι → Bool | x i = false})
      (A ∩ {x : ι → Bool | x i = true}) :=
    Set.disjoint_left.mpr fun _ ⟨_, h0⟩ ⟨_, h1⟩ ↦ Bool.false_ne_true (h0.symm.trans h1)
  have hA := measurableSet_boolFun A
  nth_rw 1 [hunion]
  rw [measureReal_union hdisj (measurableSet_boolFun _) (measure_ne_top _ _) (measure_ne_top _ _),
    bernoulliHomMeasure_real_inter_eval_eq_coordSection p hA i false,
    bernoulliHomMeasure_real_inter_eval_eq_coordSection p hA i true]
  simp

/-- For an increasing event $A$, $\mathrm{Inf}_i(A) = \mu_p(A_1^{(i)}) - \mu_p(A_0^{(i)})$. -/
theorem coordInf_eq_coordSection_sub {ι : Type*} [Finite ι] (p : unitInterval)
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (i : ι) :
    coordInf p A i =
      (bernoulliHomMeasure ι p).real (coordSection A i true) -
        (bernoulliHomMeasure ι p).real (coordSection A i false) := by
  rw [coordInf_def, sensitiveSet_eq_coordSection_sdiff_of_isUpperSet hA i,
    measureReal_sdiff (coordSection_false_subset_true_of_isUpperSet hA i)
      (measurableSet_boolFun _) (measure_ne_top _ _)]

end CoordSections

/-! ### Last-coordinate sections and conditioning decompositions -/

section LastSections

/-- Every last-coordinate section of an increasing event is increasing. -/
theorem isUpperSet_lastSection {n : ℕ} {A : Set (Fin (n + 1) → Bool)} (hA : IsUpperSet A)
    (b : Bool) : IsUpperSet (lastSection A b) := fun _ _ hle hx ↦
  mem_lastSection.mpr (hA (snoc_le_snoc_iff.mpr ⟨hle, le_rfl⟩) (mem_lastSection.mp hx))

/-- For an increasing event $A$, $A_0 \subseteq A_1$. -/
theorem lastSection_false_subset_true_of_isUpperSet {n : ℕ} {A : Set (Fin (n + 1) → Bool)}
    (hA : IsUpperSet A) : lastSection A false ⊆ lastSection A true := fun _ hx ↦
  mem_lastSection.mpr (hA (snoc_le_snoc_iff.mpr ⟨le_rfl, Bool.false_le true⟩)
    (mem_lastSection.mp hx))

private lemma bernoulliHomMeasure_real_snoc_singleton {n : ℕ} (p : unitInterval)
    (x : Fin n → Bool) (b : Bool) :
    (bernoulliHomMeasure (Fin (n + 1)) p).real {(Fin.snoc x b : Fin (n + 1) → Bool)} =
      (if b then (p : ℝ) else 1 - (p : ℝ)) * (bernoulliHomMeasure (Fin n) p).real {x} := by
  rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton,
    bernoulliProdMeasure_real_singleton, Fin.prod_univ_castSucc, Fin.snoc_last]
  simp_rw [Fin.snoc_castSucc]; rw [mul_comm]

private lemma sum_bernoulliHomMeasure_snoc {n : ℕ} (p : unitInterval)
    (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ ω : Fin (n + 1) → Bool, (bernoulliHomMeasure (Fin (n + 1)) p).real {ω} * f ω =
      (1 - (p : ℝ)) *
          ∑ x : Fin n → Bool, (bernoulliHomMeasure (Fin n) p).real {x} * f (Fin.snoc x false) +
        (p : ℝ) *
          ∑ x : Fin n → Bool, (bernoulliHomMeasure (Fin n) p).real {x} * f (Fin.snoc x true) := by
  rw [← Fintype.sum_equiv (snocBoolEquiv n)
    (fun z ↦ (bernoulliHomMeasure (Fin (n + 1)) p).real {snocBoolEquiv n z} *
      f (snocBoolEquiv n z))
    (fun ω ↦ (bernoulliHomMeasure (Fin (n + 1)) p).real {ω} * f ω) (fun _ ↦ rfl),
    Fintype.sum_prod_type_right]
  simp only [snocBoolEquiv, Equiv.coe_fn_mk, Fintype.sum_bool,
    bernoulliHomMeasure_real_snoc_singleton, ite_true, Bool.false_eq_true, ite_false,
    Finset.mul_sum]
  rw [add_comm]; congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma measureReal_eq_sum_singleton {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (μ : Measure ι) [IsFiniteMeasure μ] (A : Set ι) :
    μ.real A = ∑ ω : ι, μ.real {ω} * A.indicator 1 ω := by
  classical
  have hU : A = ⋃ ω ∈ A.toFinset, ({ω} : Set ι) := by ext ω; simp
  nth_rw 1 [hU]
  rw [measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun ω _ ↦ measurableSet_singleton ω),
    ← Finset.sum_indicator_subset _ A.toFinset.subset_univ]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ A <;> simp [hω]

/-- Measure of the last-coordinate `coordSection` coincides with `lastSection`. -/
theorem bernoulliHomMeasure_real_coordSection_last {n : ℕ} (p : unitInterval)
    (A : Set (Fin (n + 1) → Bool)) (b : Bool) :
    (bernoulliHomMeasure (Fin (n + 1)) p).real (coordSection A (Fin.last n) b) =
      (bernoulliHomMeasure (Fin n) p).real (lastSection A b) := by
  have hind : ∀ x b', (coordSection A (Fin.last n) b).indicator (1 : (Fin (n + 1) → Bool) → ℝ)
      (Fin.snoc x b') = (lastSection A b).indicator 1 x := fun x b' ↦ by
    have hmem : (Fin.snoc x b' : Fin (n + 1) → Bool) ∈ coordSection A (Fin.last n) b ↔
        x ∈ lastSection A b := by rw [mem_coordSection, setCoord_snoc_last, mem_lastSection]
    by_cases hx : x ∈ lastSection A b <;> simp [hx, hmem]
  rw [measureReal_eq_sum_singleton, sum_bernoulliHomMeasure_snoc]
  simp only [hind, ← measureReal_eq_sum_singleton]; ring

/-- Conditioning decomposition of $\mu_p(A)$ along the last coordinate:
$\mu_p(A) = (1 - p) \mu_p(A_0) + p \mu_p(A_1)$. -/
theorem bernoulliHomMeasure_real_eq_lastSection {n : ℕ} (p : unitInterval)
    (A : Set (Fin (n + 1) → Bool)) :
    (bernoulliHomMeasure (Fin (n + 1)) p).real A =
      (1 - (p : ℝ)) * (bernoulliHomMeasure (Fin n) p).real (lastSection A false) +
        (p : ℝ) * (bernoulliHomMeasure (Fin n) p).real (lastSection A true) := by
  rw [bernoulliHomMeasure_real_coordSection p A (Fin.last n),
    bernoulliHomMeasure_real_coordSection_last, bernoulliHomMeasure_real_coordSection_last]

/-- Four-term section decomposition of $(\mu_p \otimes \mu_p)(C)$ along the last coordinate. -/
theorem prod_bernoulliHomMeasure_real_eq_prodLastSection {n : ℕ} (p : unitInterval)
    (C : Set ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool))) :
    ((bernoulliHomMeasure (Fin (n + 1)) p).prod (bernoulliHomMeasure (Fin (n + 1)) p)).real C =
      (1 - (p : ℝ)) ^ 2 *
          ((bernoulliHomMeasure (Fin n) p).prod (bernoulliHomMeasure (Fin n) p)).real
            (prodLastSection C false false) +
        (p : ℝ) * (1 - (p : ℝ)) *
          ((bernoulliHomMeasure (Fin n) p).prod (bernoulliHomMeasure (Fin n) p)).real
            (prodLastSection C true false) +
        (p : ℝ) * (1 - (p : ℝ)) *
          ((bernoulliHomMeasure (Fin n) p).prod (bernoulliHomMeasure (Fin n) p)).real
            (prodLastSection C false true) +
        (p : ℝ) ^ 2 *
          ((bernoulliHomMeasure (Fin n) p).prod (bernoulliHomMeasure (Fin n) p)).real
            (prodLastSection C true true) := by
  let μn1 := bernoulliHomMeasure (Fin (n + 1)) p
  let μn := bernoulliHomMeasure (Fin n) p
  let eProd : (((Fin n → Bool) × (Fin n → Bool)) × (Bool × Bool)) ≃
      ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool)) :=
    ⟨fun ⟨⟨x, y⟩, ⟨b₁, b₂⟩⟩ ↦ (Fin.snoc x b₁, Fin.snoc y b₂),
     fun ⟨x, y⟩ ↦ ((Fin.init x, Fin.init y), (x (Fin.last n), y (Fin.last n))),
     fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext1 <;> simp,
     fun ⟨_, _⟩ ↦ by ext1 <;> exact Fin.snoc_init_self _⟩
  have heProd_sing : ∀ (w : (Fin n → Bool) × (Fin n → Bool)) (b₁ b₂ : Bool),
      (μn1.prod μn1).real {eProd (w, (b₁, b₂))} =
        ((if b₁ then (p : ℝ) else 1 - (p : ℝ)) * (if b₂ then (p : ℝ) else 1 - (p : ℝ))) *
          (μn.prod μn).real {w} := fun w b₁ b₂ ↦ by
    change (μn1.prod μn1).real {(Fin.snoc w.1 b₁, Fin.snoc w.2 b₂)} = _
    rw [← Set.singleton_prod_singleton (a := (Fin.snoc w.1 b₁ : Fin (n + 1) → Bool)),
      measureReal_prod_prod, ← Set.singleton_prod_singleton (a := w.1), measureReal_prod_prod,
      bernoulliHomMeasure_real_snoc_singleton, bernoulliHomMeasure_real_snoc_singleton]; ring
  have hind : ∀ (b₁ b₂ : Bool) (w : (Fin n → Bool) × (Fin n → Bool)),
      C.indicator (1 : ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool)) → ℝ)
        (eProd (w, (b₁, b₂))) = (prodLastSection C b₁ b₂).indicator 1 w := fun b₁ b₂ w ↦ by
    change C.indicator 1 (Fin.snoc w.1 b₁, Fin.snoc w.2 b₂) = _
    by_cases hw : w ∈ prodLastSection C b₁ b₂
    · simp [hw, mem_prodLastSection.mp hw]
    · simp [hw, mt mem_prodLastSection.mpr hw]
  rw [measureReal_eq_sum_singleton (μn1.prod μn1) C,
    ← Fintype.sum_equiv eProd (fun u ↦ (μn1.prod μn1).real {eProd u} * C.indicator 1 (eProd u))
      (fun z ↦ (μn1.prod μn1).real {z} * C.indicator 1 z) (fun _ ↦ rfl),
    Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, heProd_sing, hind, ite_true, Bool.false_eq_true, ite_false,
    mul_assoc, ← Finset.mul_sum, ← measureReal_eq_sum_singleton (μn.prod μn)]; ring

/-- For an increasing event $A$, $\mathrm{Inf}_n(A) = \mu_p(A_1) - \mu_p(A_0)$. -/
theorem coordInf_last_eq_lastSection_sub {n : ℕ} (p : unitInterval)
    {A : Set (Fin (n + 1) → Bool)} (hA : IsUpperSet A) :
    coordInf p A (Fin.last n) =
      (bernoulliHomMeasure (Fin n) p).real (lastSection A true) -
        (bernoulliHomMeasure (Fin n) p).real (lastSection A false) := by
  rw [coordInf_eq_coordSection_sub p hA (Fin.last n),
    bernoulliHomMeasure_real_coordSection_last, bernoulliHomMeasure_real_coordSection_last]

/-- Conditioning identity for coordinate influences along `Fin.last n`:
$\mathrm{Inf}_i(A) = (1 - p)\,\mathrm{Inf}_i(A_0) + p\,\mathrm{Inf}_i(A_1)$ for $i < n$. -/
theorem coordInf_castSucc_eq_lastSection {n : ℕ} (p : unitInterval)
    (A : Set (Fin (n + 1) → Bool)) (i : Fin n) :
    coordInf p A i.castSucc =
      (1 - (p : ℝ)) * coordInf p (lastSection A false) i +
        (p : ℝ) * coordInf p (lastSection A true) i := by
  have hsec : ∀ b : Bool, lastSection (sensitiveSet A i.castSucc) b =
      sensitiveSet (lastSection A b) i := fun b ↦ by
    ext x; rw [mem_lastSection, mem_sensitiveSet, mem_sensitiveSet, mem_lastSection,
      mem_lastSection, setCoord_snoc_castSucc, setCoord_snoc_castSucc]
  rw [coordInf_def, bernoulliHomMeasure_real_eq_lastSection p (sensitiveSet A i.castSucc),
    hsec false, hsec true, ← coordInf_def, ← coordInf_def]

end LastSections

/-! ### Sections of disjoint testimony and exact section identities -/

section DisjointTestimonySections

private lemma openCoords_snoc_false {n : ℕ} (x : Fin n → Bool) :
    openCoords (Fin.snoc x false : Fin (n + 1) → Bool) = Fin.castSucc '' openCoords x := by
  ext k; refine Fin.lastCases (by simp [mem_openCoords]) (fun j ↦ ?_) k
  simp [mem_openCoords, (Fin.castSucc_injective n).eq_iff]

private lemma openCoords_snoc_true {n : ℕ} (x : Fin n → Bool) :
    openCoords (Fin.snoc x true : Fin (n + 1) → Bool) =
      insert (Fin.last n) (Fin.castSucc '' openCoords x) := by
  ext k; refine Fin.lastCases (by simp [mem_openCoords]) (fun j ↦ ?_) k
  simp [mem_openCoords, (Fin.castSucc_injective n).eq_iff, Fin.castSucc_ne_last]

private lemma indicatorConfig_image_castSucc {n : ℕ} (K : Set (Fin n)) :
    indicatorConfig (Fin.castSucc '' K) = Fin.snoc (indicatorConfig K) false := by
  classical
  ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp [indicatorConfig_def, Fin.castSucc_ne_last]
  · simp [indicatorConfig_def, (Fin.castSucc_injective n).eq_iff]

private lemma indicatorConfig_insert_last {n : ℕ} (K : Set (Fin n)) :
    indicatorConfig (insert (Fin.last n) (Fin.castSucc '' K)) =
      Fin.snoc (indicatorConfig K) true := by
  classical
  ext k; refine Fin.lastCases (by simp [indicatorConfig_def]) (fun j ↦ ?_) k
  simp [indicatorConfig_def, (Fin.castSucc_injective n).eq_iff, Fin.castSucc_ne_last]

private lemma indicatorConfig_snoc_eq {n : ℕ} (K : Set (Fin (n + 1))) :
    indicatorConfig K =
      Fin.snoc (indicatorConfig (Fin.castSucc ⁻¹' K))
        (@decide (Fin.last n ∈ K) (Classical.propDecidable _)) := by
  classical
  ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp [indicatorConfig_def]

private lemma subset_castSucc_image_iff {n : ℕ} {K : Set (Fin (n + 1))} {S : Set (Fin n)} :
    K ⊆ Fin.castSucc '' S ↔ Fin.last n ∉ K ∧ Fin.castSucc ⁻¹' K ⊆ S := by
  refine ⟨fun hK ↦ ⟨fun hlast ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨hlast, hpre⟩ k hk ↦ ?_⟩
  · rcases hK hlast with ⟨j, _, hj⟩; exact Fin.castSucc_ne_last j hj
  · rcases hK hj with ⟨j', hj', heq⟩; exact (Fin.castSucc_injective n heq) ▸ hj'
  · refine Fin.lastCases (fun h ↦ False.elim (hlast h)) (fun j hj ↦ ⟨j, hpre hj, rfl⟩) k hk

private lemma subset_insert_last_castSucc_image_iff {n : ℕ} {K : Set (Fin (n + 1))}
    {S : Set (Fin n)} :
    K ⊆ insert (Fin.last n) (Fin.castSucc '' S) ↔ Fin.castSucc ⁻¹' K ⊆ S := by
  refine ⟨fun hK j hj ↦ ?_, fun hpre k hk ↦ ?_⟩
  · rcases hK hj with hlast | ⟨j', hj', heq⟩
    · exact False.elim (Fin.castSucc_ne_last j hlast)
    · exact (Fin.castSucc_injective n heq) ▸ hj'
  · refine Fin.lastCases (fun _ ↦ Or.inl rfl) (fun j hj ↦ Or.inr ⟨j, hpre hj, rfl⟩) k hk

/-- Lemma (`lem:sections-of-disjoint-testimony`), $00$-section:
$(A \boxtimes B)_{00} = A_0 \boxtimes B_0$. -/
theorem prodLastSection_disjointTestimony_ff {n : ℕ} {A B : Set (Fin (n + 1) → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodLastSection (disjointTestimony A B) false false =
      disjointTestimony (lastSection A false) (lastSection B false) := by
  classical
  ext ⟨x, y⟩
  rw [mem_prodLastSection, mem_disjointTestimony_iff_of_isUpperSet hA hB,
    mem_disjointTestimony_iff_of_isUpperSet (isUpperSet_lastSection hA false)
      (isUpperSet_lastSection hB false)]
  simp only [openCoords_snoc_false, subset_castSucc_image_iff]
  refine ⟨fun ⟨K, L, ⟨hKn, hKx⟩, ⟨hLn, hLy⟩, hKL, hKA, hLB⟩ ↦
      ⟨Fin.castSucc ⁻¹' K, Fin.castSucc ⁻¹' L, hKx, hLy, hKL.preimage Fin.castSucc, ?_, ?_⟩,
    fun ⟨K₀, L₀, hKx, hLy, hKL, hKA, hLB⟩ ↦ ⟨Fin.castSucc '' K₀, Fin.castSucc '' L₀,
      subset_castSucc_image_iff.mp (Set.image_mono hKx),
      subset_castSucc_image_iff.mp (Set.image_mono hLy),
      (Set.disjoint_image_iff (Fin.castSucc_injective n)).mpr hKL, ?_, ?_⟩⟩
  · rw [mem_lastSection]; rwa [indicatorConfig_snoc_eq K, decide_eq_false hKn] at hKA
  · rw [mem_lastSection]; rwa [indicatorConfig_snoc_eq L, decide_eq_false hLn] at hLB
  · rwa [indicatorConfig_image_castSucc]
  · rwa [indicatorConfig_image_castSucc]

/-- Lemma (`lem:sections-of-disjoint-testimony`), $10$-section:
$(A \boxtimes B)_{10} = A_1 \boxtimes B_0$. -/
theorem prodLastSection_disjointTestimony_tf {n : ℕ} {A B : Set (Fin (n + 1) → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodLastSection (disjointTestimony A B) true false =
      disjointTestimony (lastSection A true) (lastSection B false) := by
  classical
  ext ⟨x, y⟩
  rw [mem_prodLastSection, mem_disjointTestimony_iff_of_isUpperSet hA hB,
    mem_disjointTestimony_iff_of_isUpperSet (isUpperSet_lastSection hA true)
      (isUpperSet_lastSection hB false)]
  simp only [openCoords_snoc_true, openCoords_snoc_false,
    subset_insert_last_castSucc_image_iff, subset_castSucc_image_iff]
  refine ⟨fun ⟨K, L, hKx, ⟨hLn, hLy⟩, hKL, hKA, hLB⟩ ↦
      ⟨Fin.castSucc ⁻¹' K, Fin.castSucc ⁻¹' L, hKx, hLy, hKL.preimage Fin.castSucc, ?_, ?_⟩,
    fun ⟨K₀, L₀, hKx, hLy, hKL, hKA, hLB⟩ ↦ ⟨insert (Fin.last n) (Fin.castSucc '' K₀),
      Fin.castSucc '' L₀,
      subset_insert_last_castSucc_image_iff.mp (Set.insert_subset_insert (Set.image_mono hKx)),
      subset_castSucc_image_iff.mp (Set.image_mono hLy),
      Set.disjoint_insert_left.mpr ⟨by rintro ⟨j, _, hj⟩; exact Fin.castSucc_ne_last j hj,
        (Set.disjoint_image_iff (Fin.castSucc_injective n)).mpr hKL⟩, ?_, ?_⟩⟩
  · rw [mem_lastSection]; rw [indicatorConfig_snoc_eq K] at hKA
    exact hA (snoc_le_snoc_iff.mpr ⟨le_rfl, Bool.le_true _⟩) hKA
  · rw [mem_lastSection]; rwa [indicatorConfig_snoc_eq L, decide_eq_false hLn] at hLB
  · rwa [indicatorConfig_insert_last]
  · rwa [indicatorConfig_image_castSucc]

/-- Lemma (`lem:sections-of-disjoint-testimony`), $01$-section:
$(A \boxtimes B)_{01} = A_0 \boxtimes B_1$. -/
theorem prodLastSection_disjointTestimony_ft {n : ℕ} {A B : Set (Fin (n + 1) → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodLastSection (disjointTestimony A B) false true =
      disjointTestimony (lastSection A false) (lastSection B true) := by
  ext ⟨x, y⟩
  rw [mem_prodLastSection, ← prod_swap_mem_disjointTestimony,
    ← mem_prodLastSection (C := disjointTestimony B A) (b₁ := true) (b₂ := false) (z := (y, x)),
    prodLastSection_disjointTestimony_tf hB hA, prod_swap_mem_disjointTestimony]

/-- Lemma (`lem:sections-of-disjoint-testimony`), $11$-section:
$(A \boxtimes B)_{11} = (A_1 \boxtimes B_0) \cup (A_0 \boxtimes B_1)$. -/
theorem prodLastSection_disjointTestimony_tt {n : ℕ} {A B : Set (Fin (n + 1) → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodLastSection (disjointTestimony A B) true true =
      disjointTestimony (lastSection A true) (lastSection B false) ∪
        disjointTestimony (lastSection A false) (lastSection B true) := by
  classical
  ext ⟨x, y⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_prodLastSection, mem_disjointTestimony_iff_of_isUpperSet hA hB,
      openCoords_snoc_true, openCoords_snoc_true] at h
    rcases h with ⟨K, L, hKx, hLy, hKL, hKA, hLB⟩
    by_cases hLn : Fin.last n ∈ L
    · right
      rw [← prodLastSection_disjointTestimony_ft hA hB, mem_prodLastSection,
        mem_disjointTestimony_iff_of_isUpperSet hA hB, openCoords_snoc_false, openCoords_snoc_true]
      exact ⟨K, L, subset_castSucc_image_iff.mpr ⟨Set.disjoint_right.mp hKL hLn,
        subset_insert_last_castSucc_image_iff.mp hKx⟩, hLy, hKL, hKA, hLB⟩
    · left
      rw [← prodLastSection_disjointTestimony_tf hA hB, mem_prodLastSection,
        mem_disjointTestimony_iff_of_isUpperSet hA hB, openCoords_snoc_true, openCoords_snoc_false]
      exact ⟨K, L, hKx, subset_castSucc_image_iff.mpr ⟨hLn,
        subset_insert_last_castSucc_image_iff.mp hLy⟩, hKL, hKA, hLB⟩
  · rw [mem_prodLastSection]; dsimp only
    rcases h with h10 | h01
    · rw [← prodLastSection_disjointTestimony_tf hA hB, mem_prodLastSection] at h10
      dsimp only at h10
      exact isUpperSet_disjointTestimony hA hB
        (Prod.mk_le_mk.mpr ⟨le_rfl, snoc_le_snoc_iff.mpr ⟨le_rfl, Bool.false_le true⟩⟩) h10
    · rw [← prodLastSection_disjointTestimony_ft hA hB, mem_prodLastSection] at h01
      dsimp only at h01
      exact isUpperSet_disjointTestimony hA hB
        (Prod.mk_le_mk.mpr ⟨snoc_le_snoc_iff.mpr ⟨le_rfl, Bool.false_le true⟩, le_rfl⟩) h01

/-- Inclusion $(A_1 \boxtimes B_0) \cup (A_0 \boxtimes B_1) \subseteq A_1 \boxtimes B_1$
for increasing events $A, B$. -/
theorem disjointTestimony_lastSection_union_subset {n : ℕ} {A B : Set (Fin (n + 1) → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    disjointTestimony (lastSection A true) (lastSection B false) ∪
        disjointTestimony (lastSection A false) (lastSection B true) ⊆
      disjointTestimony (lastSection A true) (lastSection B true) :=
  Set.union_subset
    (disjointTestimony_mono Set.Subset.rfl (lastSection_false_subset_true_of_isUpperSet hB))
    (disjointTestimony_mono (lastSection_false_subset_true_of_isUpperSet hA) Set.Subset.rfl)

/-- Identification of the symmetric disjoint pivot probability at the last coordinate:
$\pi_n(A, B) = \nu_p(((A_1 \boxtimes B_0) \cap (A_0 \boxtimes B_1)) \setminus
(A_0 \boxtimes B_0))$. -/
theorem symmDisjointPivotProb_last_eq {n : ℕ} (p : unitInterval)
    {A B : Set (Fin (n + 1) → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    symmDisjointPivotProb p A B (Fin.last n) =
      ((bernoulliHomMeasure (Fin n) p).prod (bernoulliHomMeasure (Fin n) p)).real
        ((disjointTestimony (lastSection A true) (lastSection B false) ∩
          disjointTestimony (lastSection A false) (lastSection B true)) \
          disjointTestimony (lastSection A false) (lastSection B false)) := by
  have hsec : ∀ b₁ b₂ : Bool,
      prodLastSection (symmDisjointPivot A B (Fin.last n)) b₁ b₂ =
        (disjointTestimony (lastSection A true) (lastSection B false) ∩
          disjointTestimony (lastSection A false) (lastSection B true)) \
          disjointTestimony (lastSection A false) (lastSection B false) := fun b₁ b₂ ↦ by
    ext ⟨x, y⟩
    rw [mem_prodLastSection, mem_symmDisjointPivot]
    dsimp only
    simp_rw [setCoord_snoc_last]
    rw [← mem_prodLastSection (C := disjointTestimony A B) (b₁ := false) (b₂ := false)
        (z := (x, y)),
      ← mem_prodLastSection (C := disjointTestimony A B) (b₁ := true) (b₂ := false) (z := (x, y)),
      ← mem_prodLastSection (C := disjointTestimony A B) (b₁ := false) (b₂ := true) (z := (x, y)),
      prodLastSection_disjointTestimony_ff hA hB, prodLastSection_disjointTestimony_tf hA hB,
      prodLastSection_disjointTestimony_ft hA hB]
    simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  rw [symmDisjointPivotProb_def, prod_bernoulliHomMeasure_real_eq_prodLastSection,
    hsec false false, hsec true false, hsec false true, hsec true true]; ring

/-- Exact 6-term section decomposition of the product-space gap $D(A, B)$ along the last
coordinate. -/
theorem productGap_exact_section_identity {n : ℕ} (p : unitInterval)
    {A B : Set (Fin (n + 1) → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    productGap p A B =
      max (1 - (p : ℝ) - (p : ℝ)) 0 *
          productGap p (lastSection A false) (lastSection B false) +
        min (p : ℝ) (1 - (p : ℝ)) *
          productGap p (lastSection A true) (lastSection B false) +
        min (p : ℝ) (1 - (p : ℝ)) *
          productGap p (lastSection A false) (lastSection B true) +
        max ((p : ℝ) - (1 - (p : ℝ))) 0 *
          productGap p (lastSection A true) (lastSection B true) +
        min (p : ℝ) (1 - (p : ℝ)) ^ 2 *
          (coordInf p A (Fin.last n) * coordInf p B (Fin.last n) +
            symmDisjointPivotProb p A B (Fin.last n)) +
        max ((p : ℝ) - (1 - (p : ℝ))) 0 *
          ((bernoulliHomMeasure (Fin n) p).prod (bernoulliHomMeasure (Fin n) p)).real
            (disjointTestimony (lastSection A true) (lastSection B true) \
              (disjointTestimony (lastSection A true) (lastSection B false) ∪
                disjointTestimony (lastSection A false) (lastSection B true))) := by
  let μn := bernoulliHomMeasure (Fin n) p
  let νn := μn.prod μn
  let X00 := disjointTestimony (lastSection A false) (lastSection B false)
  let X10 := disjointTestimony (lastSection A true) (lastSection B false)
  let X01 := disjointTestimony (lastSection A false) (lastSection B true)
  let X11 := disjointTestimony (lastSection A true) (lastSection B true)
  have h00_sub : X00 ⊆ X10 ∩ X01 := Set.subset_inter
    (disjointTestimony_mono (lastSection_false_subset_true_of_isUpperSet hA) Set.Subset.rfl)
    (disjointTestimony_mono Set.Subset.rfl (lastSection_false_subset_true_of_isUpperSet hB))
  have hsdp : symmDisjointPivotProb p A B (Fin.last n) = νn.real (X10 ∩ X01) - νn.real X00 := by
    rw [symmDisjointPivotProb_last_eq p hA hB]
    exact measureReal_sdiff h00_sub (measurableSet_prod_boolFun _) (measure_ne_top _ _)
  have hunion_ie : νn.real (X10 ∪ X01) = νn.real X10 + νn.real X01 - νn.real (X10 ∩ X01) := by
    have h := measureReal_union_add_inter (μ := νn) (s := X10) (t := X01)
      (measurableSet_prod_boolFun _) (measure_ne_top _ _) (measure_ne_top _ _)
    linarith
  have hdiff_11 : νn.real (X11 \ (X10 ∪ X01)) = νn.real X11 - νn.real (X10 ∪ X01) :=
    measureReal_sdiff (disjointTestimony_lastSection_union_subset hA hB)
      (measurableSet_prod_boolFun _) (measure_ne_top _ _)
  rw [productGap_def, bernoulliHomMeasure_real_eq_lastSection p A,
    bernoulliHomMeasure_real_eq_lastSection p B,
    prod_bernoulliHomMeasure_real_eq_prodLastSection,
    prodLastSection_disjointTestimony_ff hA hB, prodLastSection_disjointTestimony_tf hA hB,
    prodLastSection_disjointTestimony_ft hA hB, prodLastSection_disjointTestimony_tt hA hB,
    coordInf_last_eq_lastSection_sub p hA, coordInf_last_eq_lastSection_sub p hB,
    productGap_def, productGap_def, productGap_def, productGap_def]
  change ((1 - (p : ℝ)) * μn.real (lastSection A false) +
        (p : ℝ) * μn.real (lastSection A true)) *
      ((1 - (p : ℝ)) * μn.real (lastSection B false) +
        (p : ℝ) * μn.real (lastSection B true)) -
      ((1 - (p : ℝ)) ^ 2 * νn.real X00 + (p : ℝ) * (1 - (p : ℝ)) * νn.real X10 +
        (p : ℝ) * (1 - (p : ℝ)) * νn.real X01 + (p : ℝ) ^ 2 * νn.real (X10 ∪ X01)) = _
  rw [hsdp, hdiff_11, hunion_ie]
  by_cases h : (p : ℝ) ≤ 1 - (p : ℝ)
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  · have hlt : 1 - (p : ℝ) < (p : ℝ) := lt_of_not_ge h
    rw [min_eq_right hlt.le, max_eq_right (sub_nonpos.mpr hlt.le),
      max_eq_left (sub_nonneg.mpr hlt.le)]; ring

/-- Weighted section lower bound (`eq:section-decomposition-influences`):
$D(A, B) \ge \sum_{\varepsilon, \eta \in \{0, 1\}} \lambda_{\varepsilon\eta}
D(A_\varepsilon, B_\eta) + (p \wedge q)^2 \mathrm{Inf}_n(A)\,\mathrm{Inf}_n(B)$. -/
theorem productGap_ge_section_weighted_add {n : ℕ} (p : unitInterval)
    {A B : Set (Fin (n + 1) → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    max (1 - (p : ℝ) - (p : ℝ)) 0 *
        productGap p (lastSection A false) (lastSection B false) +
      min (p : ℝ) (1 - (p : ℝ)) *
        productGap p (lastSection A true) (lastSection B false) +
      min (p : ℝ) (1 - (p : ℝ)) *
        productGap p (lastSection A false) (lastSection B true) +
      max ((p : ℝ) - (1 - (p : ℝ))) 0 *
        productGap p (lastSection A true) (lastSection B true) +
      min (p : ℝ) (1 - (p : ℝ)) ^ 2 *
        (coordInf p A (Fin.last n) * coordInf p B (Fin.last n)) ≤
      productGap p A B := by
  rw [productGap_exact_section_identity p hA hB]
  have hsdp_nn : 0 ≤ min (p : ℝ) (1 - (p : ℝ)) ^ 2 * symmDisjointPivotProb p A B (Fin.last n) :=
    mul_nonneg (sq_nonneg _) (symmDisjointPivotProb_nonneg p A B (Fin.last n))
  have hres_nn : 0 ≤ max ((p : ℝ) - (1 - (p : ℝ))) 0 *
      ((bernoulliHomMeasure (Fin n) p).prod (bernoulliHomMeasure (Fin n) p)).real
        (disjointTestimony (lastSection A true) (lastSection B true) \
          (disjointTestimony (lastSection A true) (lastSection B false) ∪
            disjointTestimony (lastSection A false) (lastSection B true))) :=
    mul_nonneg (le_max_right _ _) measureReal_nonneg
  linarith

/-- Exact comparison identity for total influence products (`eq:section-influence-comparison`). -/
theorem totalInfProduct_exact_section_identity {n : ℕ} (p : unitInterval)
    (A B : Set (Fin (n + 1) → Bool)) :
    totalInfProduct p A B =
      max (1 - (p : ℝ) - (p : ℝ)) 0 *
          totalInfProduct p (lastSection A false) (lastSection B false) +
        min (p : ℝ) (1 - (p : ℝ)) *
          totalInfProduct p (lastSection A true) (lastSection B false) +
        min (p : ℝ) (1 - (p : ℝ)) *
          totalInfProduct p (lastSection A false) (lastSection B true) +
        max ((p : ℝ) - (1 - (p : ℝ))) 0 *
          totalInfProduct p (lastSection A true) (lastSection B true) +
        coordInf p A (Fin.last n) * coordInf p B (Fin.last n) +
        min (p : ℝ) (1 - (p : ℝ)) ^ 2 *
          ∑ i : Fin n,
            (coordInf p (lastSection A true) i - coordInf p (lastSection A false) i) *
              (coordInf p (lastSection B true) i - coordInf p (lastSection B false) i) := by
  have hterm : ∀ i : Fin n,
      coordInf p A i.castSucc * coordInf p B i.castSucc =
        max (1 - (p : ℝ) - (p : ℝ)) 0 *
            (coordInf p (lastSection A false) i * coordInf p (lastSection B false) i) +
          min (p : ℝ) (1 - (p : ℝ)) *
            (coordInf p (lastSection A true) i * coordInf p (lastSection B false) i) +
          min (p : ℝ) (1 - (p : ℝ)) *
            (coordInf p (lastSection A false) i * coordInf p (lastSection B true) i) +
          max ((p : ℝ) - (1 - (p : ℝ))) 0 *
            (coordInf p (lastSection A true) i * coordInf p (lastSection B true) i) +
          min (p : ℝ) (1 - (p : ℝ)) ^ 2 *
            ((coordInf p (lastSection A true) i - coordInf p (lastSection A false) i) *
              (coordInf p (lastSection B true) i - coordInf p (lastSection B false) i)) := by
    intro i
    rw [coordInf_castSucc_eq_lastSection p A i, coordInf_castSucc_eq_lastSection p B i]
    by_cases h : (p : ℝ) ≤ 1 - (p : ℝ)
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · have hlt : 1 - (p : ℝ) < (p : ℝ) := lt_of_not_ge h
      rw [min_eq_right hlt.le, max_eq_right (sub_nonpos.mpr hlt.le),
        max_eq_left (sub_nonneg.mpr hlt.le)]; ring
  rw [totalInfProduct_def, Fin.sum_univ_castSucc]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← totalInfProduct_def]
  ring

end DisjointTestimonySections

end Papers.arxiv_2610_32658
