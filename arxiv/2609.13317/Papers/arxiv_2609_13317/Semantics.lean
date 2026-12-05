module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnus Boman, "A Catalogue of Properties of
   Binary Relations: Entailments, Incompatibilities, and Independence Results", arXiv:2609.13317
   (v1), https://arxiv.org/abs/2609.13317. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13317.Defs

/-!
# Semantic Entailment, Consistency, Independence, and Universe Reflection

This module formalizes the semantic entailment, consistency, and pairwise independence framework of
Section 4 and Section 7 in `arXiv:2609.13317v1`, together with universe invariance
across arbitrary Lean universes:
- **Universe lifting (`relUlift`) and downward Löwenheim--Skolem reflection**: `relUlift` lifts any
  binary relation `R : SetRel D D` from `Type u` to `Type (max u v)` while preserving
  `relTheory R`, and a countable Skolem-term quotient `SkolemCarrier` reflects `relTheory R` from
  any non-empty domain in `Type u` down to `Type 0` (`exists_type_zero_eq_relTheory`).
- **Semantic entailment, consistency, and independence**: `RelProperty.Entails.{u} Γ q`,
  `RelProperty.IsConsistent.{u} Γ`, and `RelProperty.Independent.{u} p q`, along with their
  universe-invariance equivalences `entails_iff_entails_zero`, `isConsistent_iff_isConsistent_zero`,
  and `independent_iff_independent_zero`.
- **Monotonicity**: `RelProperty.Entails.mono`, `RelProperty.Entails.mono_subset`, and
  `RelProperty.IsConsistent.mono_subset`.

## Main declarations

- `relUlift`, `mem_relUlift_iff`, `RelProperty.holds_relUlift_iff`, `relTheory_relUlift`,
  `satisfiesTheory_relUlift_iff`.
- `exists_type_zero_eq_relTheory`, `exists_eq_relTheory`.
- `RelProperty.Entails`, `RelProperty.entails_iff_entails_zero`.
- `RelProperty.IsConsistent`, `RelProperty.isConsistent_iff_isConsistent_zero`.
- `RelProperty.Independent`, `RelProperty.independent_symm`,
  `RelProperty.independent_iff_independent_zero`.
- `RelProperty.not_entails_of_countermodel`, `RelProperty.isConsistent_of_satisfiesTheory`,
  `exists_model_ulift`.
- `RelProperty.Entails.mono`, `RelProperty.Entails.mono_subset`,
  `RelProperty.IsConsistent.mono_subset`.

## Source correspondence

- `binary_relations_catalogue_Final.tex`: `relUlift`, `relUlift_def`, `mem_relUlift_iff`,
  `RelProperty.holds_relUlift_iff`, `relTheory_relUlift`, `satisfiesTheory_relUlift_iff`,
  `exists_type_zero_eq_relTheory`, `exists_eq_relTheory`, `RelProperty.Entails`,
  `RelProperty.entails_def`, `RelProperty.entails_iff`, `RelProperty.entails_iff_entails_zero`,
  `RelProperty.IsConsistent`, `RelProperty.isConsistent_def`, `RelProperty.isConsistent_iff`,
  `RelProperty.isConsistent_iff_isConsistent_zero`, `RelProperty.Independent`,
  `RelProperty.independent_def`, `RelProperty.independent_iff`, `RelProperty.independent_symm`,
  `RelProperty.independent_iff_independent_zero`, `RelProperty.not_entails_of_countermodel`,
  `RelProperty.isConsistent_of_satisfiesTheory`, `exists_model_ulift`, `RelProperty.Entails.mono`,
  `RelProperty.Entails.mono_subset`, `RelProperty.IsConsistent.mono_subset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13317

open SetRel

universe u v

/-! ### Universe lifting for binary relations -/

section UniverseLift

/-- Universe lift `relUlift.{v, u} R` of `R : SetRel D D` to `ULift.{v} D`. -/
def relUlift.{v', u'} {D : Type u'} (R : SetRel D D) :
    SetRel (ULift.{v'} D) (ULift.{v'} D) :=
  {(x, y) | (x.down, y.down) ∈ R}

/-- Definitional expansion of `relUlift`. -/
lemma relUlift_def.{v', u'} {D : Type u'} (R : SetRel D D) :
    relUlift.{v'} R = {(x, y) | (x.down, y.down) ∈ R} := rfl

/-- Membership in `relUlift R` reduces to membership of the underlying pair in `R`. -/
@[simp, grind =]
theorem mem_relUlift_iff.{v', u'} {D : Type u'} {R : SetRel D D} {x y : ULift.{v'} D} :
    (x, y) ∈ relUlift.{v'} R ↔ (x.down, y.down) ∈ R := Iff.rfl

/-- Every catalogued property `p : RelProperty` is invariant under `relUlift`. -/
@[simp]
theorem RelProperty.holds_relUlift_iff.{v', u'} {D : Type u'} (p : RelProperty)
    (R : SetRel D D) :
    p.Holds (relUlift.{v'} R) ↔ p.Holds R := by
  cases p
  · simp [isRefl_iff, ULift.forall]
  · simp [isIrrefl_iff, ULift.forall]
  · simp [ULift.forall, ULift.exists]
  · simp [isSymm_iff, ULift.forall]
  · simp [isAntisymm_iff, ULift.forall]
  · simp [isAsymm_iff, ULift.forall]
  · simp [isTrans_iff, ULift.forall]
  · simp [isAntiTrans_iff, ULift.forall]
  · simp [isNegTrans_iff, ULift.forall]
  · simp [isDense_iff, ULift.forall, ULift.exists]
  · simp [isStronglyConnex_iff, ULift.forall]
  · simp [isConnex_iff, ULift.forall]
  · simp [ULift.forall]
  · simp [isConvergent_iff, ULift.forall, ULift.exists]
  · simp [isWeaklyConnex_iff, ULift.forall]

/-- The set of properties satisfied by `relUlift R` coincides with `relTheory R`. -/
@[simp]
theorem relTheory_relUlift.{v', u'} {D : Type u'} (R : SetRel D D) :
    relTheory (relUlift.{v'} R) = relTheory R := by
  ext p
  simp

/-- `relUlift R` satisfies a property set `Γ` if and only if `R` satisfies `Γ`. -/
theorem satisfiesTheory_relUlift_iff.{v', u'} {D : Type u'} (R : SetRel D D)
    (Γ : Set RelProperty) :
    SatisfiesTheory (relUlift.{v'} R) Γ ↔ SatisfiesTheory R Γ := by
  simp [satisfiesTheory_iff]

end UniverseLift

/-! ### Downward Skolem reflection to `Type 0` -/

section SkolemReflection

private def fin3Triple {D : Type u} (x y z : D) : Fin 3 → D
  | 0 => x
  | 1 => y
  | 2 => z

private inductive SkolemTerm : Type
  | seed  : RelProperty → Fin 3 → SkolemTerm
  | ser   : SkolemTerm → SkolemTerm
  | dense : SkolemTerm → SkolemTerm → SkolemTerm
  | conv  : SkolemTerm → SkolemTerm → SkolemTerm

private lemma exists_skolemSer {D : Type u} (R : SetRel D D) (a x : D) :
    ∃ y : D, (∃ z : D, (x, z) ∈ R) → (x, y) ∈ R := by
  by_cases h : ∃ z : D, (x, z) ∈ R
  · obtain ⟨y, hy⟩ := h
    exact ⟨y, fun _ ↦ hy⟩
  · exact ⟨a, fun h' ↦ False.elim (h h')⟩

private noncomputable def skolemSer {D : Type u} (R : SetRel D D) (a x : D) : D :=
  Classical.choose (exists_skolemSer R a x)

private lemma skolemSer_spec {D : Type u} {R : SetRel D D} (a : D) {x : D}
    (h : ∃ y : D, (x, y) ∈ R) : (x, skolemSer R a x) ∈ R :=
  Classical.choose_spec (exists_skolemSer R a x) h

private lemma exists_skolemDense {D : Type u} (R : SetRel D D) (a x y : D) :
    ∃ z : D, (∃ w : D, (x, w) ∈ R ∧ (w, y) ∈ R) → (x, z) ∈ R ∧ (z, y) ∈ R := by
  by_cases h : ∃ w : D, (x, w) ∈ R ∧ (w, y) ∈ R
  · obtain ⟨z, hz⟩ := h
    exact ⟨z, fun _ ↦ hz⟩
  · exact ⟨a, fun h' ↦ False.elim (h h')⟩

private noncomputable def skolemDense {D : Type u} (R : SetRel D D) (a x y : D) : D :=
  Classical.choose (exists_skolemDense R a x y)

private lemma skolemDense_spec {D : Type u} {R : SetRel D D} (a : D) {x y : D}
    (h : ∃ z : D, (x, z) ∈ R ∧ (z, y) ∈ R) :
    (x, skolemDense R a x y) ∈ R ∧ (skolemDense R a x y, y) ∈ R :=
  Classical.choose_spec (exists_skolemDense R a x y) h

private lemma exists_skolemConv {D : Type u} (R : SetRel D D) (a y z : D) :
    ∃ w : D, (∃ u : D, (y, u) ∈ R ∧ (z, u) ∈ R) → (y, w) ∈ R ∧ (z, w) ∈ R := by
  by_cases h : ∃ u : D, (y, u) ∈ R ∧ (z, u) ∈ R
  · obtain ⟨w, hw⟩ := h
    exact ⟨w, fun _ ↦ hw⟩
  · exact ⟨a, fun h' ↦ False.elim (h h')⟩

private noncomputable def skolemConv {D : Type u} (R : SetRel D D) (a y z : D) : D :=
  Classical.choose (exists_skolemConv R a y z)

private lemma skolemConv_spec {D : Type u} {R : SetRel D D} (a : D) {y z : D}
    (h : ∃ w : D, (y, w) ∈ R ∧ (z, w) ∈ R) :
    (y, skolemConv R a y z) ∈ R ∧ (z, skolemConv R a y z) ∈ R :=
  Classical.choose_spec (exists_skolemConv R a y z) h

private noncomputable def skolemEval {D : Type u} (R : SetRel D D) (a₀ : D)
    (seeds : RelProperty → Fin 3 → D) : SkolemTerm → D
  | .seed q i => seeds q i
  | .ser t => skolemSer R a₀ (skolemEval R a₀ seeds t)
  | .dense t₁ t₂ =>
      skolemDense R a₀ (skolemEval R a₀ seeds t₁) (skolemEval R a₀ seeds t₂)
  | .conv t₁ t₂ =>
      skolemConv R a₀ (skolemEval R a₀ seeds t₁) (skolemEval R a₀ seeds t₂)

private noncomputable def skolemSetoid {D : Type u} (R : SetRel D D) (a₀ : D)
    (seeds : RelProperty → Fin 3 → D) : Setoid SkolemTerm :=
  Setoid.ker (skolemEval R a₀ seeds)

private abbrev SkolemCarrier {D : Type u} (R : SetRel D D) (a₀ : D)
    (seeds : RelProperty → Fin 3 → D) : Type :=
  Quotient (skolemSetoid R a₀ seeds)

private instance instNonemptySkolemCarrier {D : Type u} (R : SetRel D D) (a₀ : D)
    (seeds : RelProperty → Fin 3 → D) : Nonempty (SkolemCarrier R a₀ seeds) :=
  ⟨Quotient.mk (skolemSetoid R a₀ seeds) (.seed .p1 0)⟩

private noncomputable def skolemEmbed {D : Type u} (R : SetRel D D) (a₀ : D)
    (seeds : RelProperty → Fin 3 → D) : SkolemCarrier R a₀ seeds → D :=
  Quotient.lift (skolemEval R a₀ seeds) (fun _ _ h ↦ h)

private lemma skolemEmbed_injective {D : Type u} (R : SetRel D D) (a₀ : D)
    (seeds : RelProperty → Fin 3 → D) :
    Function.Injective (skolemEmbed R a₀ seeds) := by
  intro x y
  refine Quotient.inductionOn₂ x y fun s t h ↦ Quotient.sound h

private def skolemRel {D : Type u} (R : SetRel D D) (a₀ : D)
    (seeds : RelProperty → Fin 3 → D) :
    SetRel (SkolemCarrier R a₀ seeds) (SkolemCarrier R a₀ seeds) :=
  {(x, y) | (skolemEmbed R a₀ seeds x, skolemEmbed R a₀ seeds y) ∈ R}

private lemma holds_skolemRel_of_holds {D : Type u} {R : SetRel D D} (a₀ : D)
    (seeds : RelProperty → Fin 3 → D) {p : RelProperty} (hp : p.Holds R) :
    p.Holds (skolemRel R a₀ seeds) := by
  have hinj := skolemEmbed_injective R a₀ seeds
  cases p
  · rw [RelProperty.holds_p1, isRefl_iff] at hp ⊢
    exact fun x ↦ hp (skolemEmbed R a₀ seeds x)
  · rw [RelProperty.holds_p2, isIrrefl_iff] at hp ⊢
    exact fun x ↦ hp (skolemEmbed R a₀ seeds x)
  · rw [RelProperty.holds_p3, isSerial_iff] at hp ⊢
    intro x
    refine Quotient.inductionOn x fun t ↦ ?_
    refine ⟨Quotient.mk (skolemSetoid R a₀ seeds) (.ser t), ?_⟩
    exact skolemSer_spec a₀ (hp (skolemEval R a₀ seeds t))
  · rw [RelProperty.holds_p4, isSymm_iff] at hp ⊢
    exact fun _ _ hxy ↦ hp hxy
  · rw [RelProperty.holds_p5, isAntisymm_iff] at hp ⊢
    exact fun _ _ hxy hyx ↦ hinj (hp hxy hyx)
  · rw [RelProperty.holds_p6, isAsymm_iff] at hp ⊢
    exact fun _ _ hxy ↦ hp hxy
  · rw [RelProperty.holds_p7, isTrans_iff] at hp ⊢
    exact fun _ _ _ hxy hyz ↦ hp hxy hyz
  · rw [RelProperty.holds_p8, isAntiTrans_iff] at hp ⊢
    exact fun _ _ _ hxy hyz ↦ hp hxy hyz
  · rw [RelProperty.holds_p9, isNegTrans_iff] at hp ⊢
    exact fun _ _ _ hxy hyz ↦ hp hxy hyz
  · rw [RelProperty.holds_p10, isDense_iff] at hp ⊢
    intro x y
    refine Quotient.inductionOn₂ x y fun t₁ t₂ hxy ↦ ?_
    refine ⟨Quotient.mk (skolemSetoid R a₀ seeds) (.dense t₁ t₂), ?_⟩
    exact skolemDense_spec a₀ (hp hxy)
  · rw [RelProperty.holds_p11, isStronglyConnex_iff] at hp ⊢
    exact fun x y ↦ hp (skolemEmbed R a₀ seeds x) (skolemEmbed R a₀ seeds y)
  · rw [RelProperty.holds_p12, isConnex_iff] at hp ⊢
    intro x y
    rcases hp (skolemEmbed R a₀ seeds x) (skolemEmbed R a₀ seeds y) with hxy | hyx | heq
    · exact Or.inl hxy
    · exact Or.inr (Or.inl hyx)
    · exact Or.inr (Or.inr (hinj heq))
  · rw [RelProperty.holds_p13, isEuclidean_iff] at hp ⊢
    exact fun _ _ _ hxy hxz ↦ hp hxy hxz
  · rw [RelProperty.holds_p14, isConvergent_iff] at hp ⊢
    intro x y z
    refine Quotient.inductionOn₃ x y z fun t₁ t₂ t₃ hxy hxz ↦ ?_
    refine ⟨Quotient.mk (skolemSetoid R a₀ seeds) (.conv t₂ t₃), ?_⟩
    exact skolemConv_spec a₀ (hp hxy hxz)
  · rw [RelProperty.holds_p15, isWeaklyConnex_iff] at hp ⊢
    intro x y z hxy hxz
    rcases hp hxy hxz with hyz | hzy | heq
    · exact Or.inl hyz
    · exact Or.inr (Or.inl hzy)
    · exact Or.inr (Or.inr (hinj heq))

private lemma exists_full_skolem_seeds {D : Type u} [Nonempty D] (R : SetRel D D) :
    ∃ (a₀ : D) (seeds : RelProperty → Fin 3 → D),
      ∀ q : RelProperty, q.Holds (skolemRel R a₀ seeds) ↔ q.Holds R := by
  classical
  obtain ⟨d₀⟩ := ‹Nonempty D›
  have htriple : ∀ q : RelProperty, ∃ t : Fin 3 → D, ¬ q.Holds R →
      ((q = .p1 → (t 0, t 0) ∉ R) ∧
       (q = .p2 → (t 0, t 0) ∈ R) ∧
       (q = .p3 → ¬ ∃ y, (t 0, y) ∈ R) ∧
       (q = .p4 → (t 0, t 1) ∈ R ∧ (t 1, t 0) ∉ R) ∧
       (q = .p5 → (t 0, t 1) ∈ R ∧ (t 1, t 0) ∈ R ∧ t 0 ≠ t 1) ∧
       (q = .p6 → (t 0, t 1) ∈ R ∧ (t 1, t 0) ∈ R) ∧
       (q = .p7 → (t 0, t 1) ∈ R ∧ (t 1, t 2) ∈ R ∧ (t 0, t 2) ∉ R) ∧
       (q = .p8 → (t 0, t 1) ∈ R ∧ (t 1, t 2) ∈ R ∧ (t 0, t 2) ∈ R) ∧
       (q = .p9 → (t 0, t 1) ∉ R ∧ (t 1, t 2) ∉ R ∧ (t 0, t 2) ∈ R) ∧
       (q = .p10 → (t 0, t 1) ∈ R ∧ ∀ z, (t 0, z) ∈ R → (z, t 1) ∉ R) ∧
       (q = .p11 → (t 0, t 1) ∉ R ∧ (t 1, t 0) ∉ R) ∧
       (q = .p12 → (t 0, t 1) ∉ R ∧ (t 1, t 0) ∉ R ∧ t 0 ≠ t 1) ∧
       (q = .p13 → (t 0, t 1) ∈ R ∧ (t 0, t 2) ∈ R ∧ (t 1, t 2) ∉ R) ∧
       (q = .p14 → (t 0, t 1) ∈ R ∧ (t 0, t 2) ∈ R ∧ ∀ w, (t 1, w) ∈ R → (t 2, w) ∉ R) ∧
       (q = .p15 → (t 0, t 1) ∈ R ∧ (t 0, t 2) ∈ R ∧ (t 1, t 2) ∉ R ∧ (t 2, t 1) ∉ R ∧
         t 1 ≠ t 2)) := by
    intro q
    by_cases hq : q.Holds R
    · exact ⟨fun _ ↦ d₀, fun hnq ↦ False.elim (hnq hq)⟩
    · cases q
      · rw [RelProperty.holds_p1, isRefl_iff, not_forall] at hq
        obtain ⟨a, ha⟩ := hq
        exact ⟨fin3Triple a d₀ d₀, fun _ ↦ ⟨fun _ ↦ ha, by simp⟩⟩
      · rw [RelProperty.holds_p2, isIrrefl_iff, not_forall] at hq
        obtain ⟨a, ha⟩ := hq
        exact ⟨fin3Triple a d₀ d₀, fun _ ↦ ⟨by simp, fun _ ↦ not_not.mp ha, by simp⟩⟩
      · rw [RelProperty.holds_p3, isSerial_iff, not_forall] at hq
        obtain ⟨a, ha⟩ := hq
        exact ⟨fin3Triple a d₀ d₀, fun _ ↦ ⟨by simp, by simp, fun _ ↦ ha, by simp⟩⟩
      · rw [RelProperty.holds_p4, isSymm_iff] at hq
        push Not at hq
        obtain ⟨a, b, hab, hba⟩ := hq
        exact ⟨fin3Triple a b d₀, fun _ ↦
          ⟨by simp, by simp, by simp, fun _ ↦ ⟨hab, hba⟩, by simp⟩⟩
      · rw [RelProperty.holds_p5, isAntisymm_iff] at hq
        push Not at hq
        obtain ⟨a, b, hab, hba, hne⟩ := hq
        exact ⟨fin3Triple a b d₀, fun _ ↦
          ⟨by simp, by simp, by simp, by simp, fun _ ↦ ⟨hab, hba, hne⟩, by simp⟩⟩
      · rw [RelProperty.holds_p6, isAsymm_iff] at hq
        push Not at hq
        obtain ⟨a, b, hab, hba⟩ := hq
        exact ⟨fin3Triple a b d₀, fun _ ↦
          ⟨by simp, by simp, by simp, by simp, by simp, fun _ ↦ ⟨hab, hba⟩, by simp⟩⟩
      · rw [RelProperty.holds_p7, isTrans_iff] at hq
        push Not at hq
        obtain ⟨a, b, c, hab, hbc, hac⟩ := hq
        exact ⟨fin3Triple a b c, fun _ ↦
          ⟨by simp, by simp, by simp, by simp, by simp, by simp,
            fun _ ↦ ⟨hab, hbc, hac⟩, by simp⟩⟩
      · rw [RelProperty.holds_p8, isAntiTrans_iff] at hq
        push Not at hq
        obtain ⟨a, b, c, hab, hbc, hac⟩ := hq
        exact ⟨fin3Triple a b c, fun _ ↦
          ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
            fun _ ↦ ⟨hab, hbc, hac⟩, by simp⟩⟩
      · rw [RelProperty.holds_p9, isNegTrans_iff] at hq
        push Not at hq
        obtain ⟨a, b, c, hab, hbc, hac⟩ := hq
        exact ⟨fin3Triple a b c, fun _ ↦
          ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
            fun _ ↦ ⟨hab, hbc, hac⟩, by simp⟩⟩
      · rw [RelProperty.holds_p10, isDense_iff] at hq
        push Not at hq
        obtain ⟨a, b, hab, hno⟩ := hq
        exact ⟨fin3Triple a b d₀, fun _ ↦
          ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
            fun _ ↦ ⟨hab, hno⟩, by simp⟩⟩
      · rw [RelProperty.holds_p11, isStronglyConnex_iff] at hq
        push Not at hq
        obtain ⟨a, b, hab, hba⟩ := hq
        exact ⟨fin3Triple a b d₀, fun _ ↦
          ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
            by simp, fun _ ↦ ⟨hab, hba⟩, by simp⟩⟩
      · rw [RelProperty.holds_p12, isConnex_iff] at hq
        push Not at hq
        obtain ⟨a, b, hab, hba, hne⟩ := hq
        exact ⟨fin3Triple a b d₀, fun _ ↦
          ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
            by simp, by simp, fun _ ↦ ⟨hab, hba, hne⟩, by simp⟩⟩
      · rw [RelProperty.holds_p13, isEuclidean_iff] at hq
        push Not at hq
        obtain ⟨a, b, c, hab, hac, hbc⟩ := hq
        exact ⟨fin3Triple a b c, fun _ ↦
          ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
            by simp, by simp, by simp, fun _ ↦ ⟨hab, hac, hbc⟩, by simp⟩⟩
      · rw [RelProperty.holds_p14, isConvergent_iff] at hq
        push Not at hq
        obtain ⟨a, b, c, hab, hac, hno⟩ := hq
        exact ⟨fin3Triple a b c, fun _ ↦
          ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
            by simp, by simp, by simp, by simp, fun _ ↦ ⟨hab, hac, hno⟩, by simp⟩⟩
      · rw [RelProperty.holds_p15, isWeaklyConnex_iff] at hq
        push Not at hq
        obtain ⟨a, b, c, hab, hac, hbc, hcb, hne⟩ := hq
        exact ⟨fin3Triple a b c, fun _ ↦
          ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
            by simp, by simp, by simp, by simp, by simp,
            fun _ ↦ ⟨hab, hac, hbc, hcb, hne⟩⟩⟩
  let seeds : RelProperty → Fin 3 → D := fun q ↦ Classical.choose (htriple q)
  refine ⟨d₀, seeds, fun q ↦ ⟨fun hq ↦ ?_, holds_skolemRel_of_holds d₀ seeds⟩⟩
  by_contra hnq
  have hspec := Classical.choose_spec (htriple q) hnq
  have hinj := skolemEmbed_injective R d₀ seeds
  cases q
  · rw [RelProperty.holds_p1, isRefl_iff] at hq
    exact hspec.1 rfl (hq (Quotient.mk _ (.seed .p1 0)))
  · rw [RelProperty.holds_p2, isIrrefl_iff] at hq
    exact hq (Quotient.mk _ (.seed .p2 0)) (hspec.2.1 rfl)
  · rw [RelProperty.holds_p3, isSerial_iff] at hq
    obtain ⟨y, hy⟩ := hq (Quotient.mk _ (.seed .p3 0))
    exact hspec.2.2.1 rfl ⟨skolemEmbed R d₀ seeds y, hy⟩
  · rw [RelProperty.holds_p4, isSymm_iff] at hq
    obtain ⟨hab, hba⟩ := hspec.2.2.2.1 rfl
    exact hba (@hq (Quotient.mk _ (.seed .p4 0)) (Quotient.mk _ (.seed .p4 1)) hab)
  · rw [RelProperty.holds_p5, isAntisymm_iff] at hq
    obtain ⟨hab, hba, hne⟩ := hspec.2.2.2.2.1 rfl
    exact hne (congrArg (skolemEmbed R d₀ seeds)
      (@hq (Quotient.mk _ (.seed .p5 0)) (Quotient.mk _ (.seed .p5 1)) hab hba))
  · rw [RelProperty.holds_p6, isAsymm_iff] at hq
    obtain ⟨hab, hba⟩ := hspec.2.2.2.2.2.1 rfl
    exact @hq (Quotient.mk _ (.seed .p6 0)) (Quotient.mk _ (.seed .p6 1)) hab hba
  · rw [RelProperty.holds_p7, isTrans_iff] at hq
    obtain ⟨hab, hbc, hac⟩ := hspec.2.2.2.2.2.2.1 rfl
    exact hac (@hq (Quotient.mk _ (.seed .p7 0)) (Quotient.mk _ (.seed .p7 1))
      (Quotient.mk _ (.seed .p7 2)) hab hbc)
  · rw [RelProperty.holds_p8, isAntiTrans_iff] at hq
    obtain ⟨hab, hbc, hac⟩ := hspec.2.2.2.2.2.2.2.1 rfl
    exact @hq (Quotient.mk _ (.seed .p8 0)) (Quotient.mk _ (.seed .p8 1))
      (Quotient.mk _ (.seed .p8 2)) hab hbc hac
  · rw [RelProperty.holds_p9, isNegTrans_iff] at hq
    obtain ⟨hab, hbc, hac⟩ := hspec.2.2.2.2.2.2.2.2.1 rfl
    exact @hq (Quotient.mk _ (.seed .p9 0)) (Quotient.mk _ (.seed .p9 1))
      (Quotient.mk _ (.seed .p9 2)) hab hbc hac
  · rw [RelProperty.holds_p10, isDense_iff] at hq
    obtain ⟨hab, hno⟩ := hspec.2.2.2.2.2.2.2.2.2.1 rfl
    obtain ⟨z, haz, hzb⟩ := @hq (Quotient.mk _ (.seed .p10 0))
      (Quotient.mk _ (.seed .p10 1)) hab
    exact hno (skolemEmbed R d₀ seeds z) haz hzb
  · rw [RelProperty.holds_p11, isStronglyConnex_iff] at hq
    obtain ⟨hab, hba⟩ := hspec.2.2.2.2.2.2.2.2.2.2.1 rfl
    rcases hq (Quotient.mk _ (.seed .p11 0)) (Quotient.mk _ (.seed .p11 1)) with h1 | h2
    · exact hab h1
    · exact hba h2
  · rw [RelProperty.holds_p12, isConnex_iff] at hq
    obtain ⟨hab, hba, hne⟩ := hspec.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    rcases hq (Quotient.mk _ (.seed .p12 0)) (Quotient.mk _ (.seed .p12 1)) with h1 | h2 | h3
    · exact hab h1
    · exact hba h2
    · exact hne (congrArg (skolemEmbed R d₀ seeds) h3)
  · rw [RelProperty.holds_p13, isEuclidean_iff] at hq
    obtain ⟨hab, hac, hbc⟩ := hspec.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    exact hbc (@hq (Quotient.mk _ (.seed .p13 0)) (Quotient.mk _ (.seed .p13 1))
      (Quotient.mk _ (.seed .p13 2)) hab hac)
  · rw [RelProperty.holds_p14, isConvergent_iff] at hq
    obtain ⟨hab, hac, hno⟩ := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    obtain ⟨w, hbw, hcw⟩ := @hq (Quotient.mk _ (.seed .p14 0)) (Quotient.mk _ (.seed .p14 1))
      (Quotient.mk _ (.seed .p14 2)) hab hac
    exact hno (skolemEmbed R d₀ seeds w) hbw hcw
  · rw [RelProperty.holds_p15, isWeaklyConnex_iff] at hq
    obtain ⟨hab, hac, hbc, hcb, hne⟩ := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl
    rcases @hq (Quotient.mk _ (.seed .p15 0)) (Quotient.mk _ (.seed .p15 1))
      (Quotient.mk _ (.seed .p15 2)) hab hac with h1 | h2 | h3
    · exact hbc h1
    · exact hcb h2
    · exact hne (congrArg (skolemEmbed R d₀ seeds) h3)

/-- Downward Löwenheim--Skolem reflection for the fifteen-property catalogue: every binary
relation `R : SetRel D D` on a non-empty domain in any universe `u` has the exact same
`relTheory` as a binary relation on a non-empty domain in `Type 0`. -/
theorem exists_type_zero_eq_relTheory {D : Type u} [Nonempty D] (R : SetRel D D) :
    ∃ (D₀ : Type) (_ : Nonempty D₀) (R₀ : SetRel D₀ D₀), relTheory R₀ = relTheory R := by
  obtain ⟨a₀, seeds, hiff⟩ := exists_full_skolem_seeds R
  refine ⟨SkolemCarrier R a₀ seeds, inferInstance, skolemRel R a₀ seeds, ?_⟩
  ext q
  exact hiff q

/-- Universe transfer of theories: every binary relation `R : SetRel D D` on a non-empty domain
in universe `v` has the exact same `relTheory` as a binary relation on a non-empty domain in
any target universe `u`. -/
theorem exists_eq_relTheory {D : Type v} [Nonempty D] (R : SetRel D D) :
    ∃ (D' : Type u) (_ : Nonempty D') (R' : SetRel D' D'), relTheory R' = relTheory R := by
  obtain ⟨D₀, _, R₀, h0⟩ := exists_type_zero_eq_relTheory R
  exact ⟨ULift.{u} D₀, inferInstance, relUlift.{u, 0} R₀, (relTheory_relUlift R₀).trans h0⟩

end SkolemReflection

/-! ### Semantic entailment, consistency, independence, and monotonicity -/

namespace RelProperty

/-- Semantic entailment $\Gamma \models q$ (`RelProperty.Entails.{u} Γ q`): for every non-empty
domain $D$ in universe `u` and every binary relation `R : SetRel D D`, if `R` satisfies all
properties in $\Gamma$, then `q` holds on `R`. -/
def Entails (Γ : Set RelProperty) (q : RelProperty) : Prop :=
  ∀ (D : Type u) [Nonempty D] (R : SetRel D D), SatisfiesTheory R Γ → q.Holds R

/-- Definitional expansion of `RelProperty.Entails`. -/
lemma entails_def (Γ : Set RelProperty) (q : RelProperty) :
    Entails.{u} Γ q =
      ∀ (D : Type u) [Nonempty D] (R : SetRel D D), SatisfiesTheory R Γ → q.Holds R := rfl

/-- Unfolding characterization of `RelProperty.Entails`. -/
@[simp, grind =]
theorem entails_iff {Γ : Set RelProperty} {q : RelProperty} :
    Entails.{u} Γ q ↔
      ∀ (D : Type u) [Nonempty D] (R : SetRel D D), SatisfiesTheory R Γ → q.Holds R := Iff.rfl

/-- Semantic entailment $\Gamma \models q$ in an arbitrary universe `u` is equivalent to semantic
entailment in `Type 0`. -/
theorem entails_iff_entails_zero {Γ : Set RelProperty} {q : RelProperty} :
    Entails.{u} Γ q ↔ Entails.{0} Γ q := by
  refine ⟨fun h D _ R hR ↦ ?_, fun h D _ R hR ↦ ?_⟩
  · obtain ⟨D', _, R', hth⟩ := exists_eq_relTheory.{u, 0} R
    have hR' : SatisfiesTheory R' Γ := by
      rw [satisfiesTheory_iff_subset_relTheory, hth]
      exact hR
    have hq' := h D' R' hR'
    change q ∈ relTheory R
    rw [← hth]
    exact hq'
  · obtain ⟨D₀, _, R₀, hth⟩ := exists_type_zero_eq_relTheory R
    have hR₀ : SatisfiesTheory R₀ Γ := by
      rw [satisfiesTheory_iff_subset_relTheory, hth]
      exact hR
    have hq₀ := h D₀ R₀ hR₀
    change q ∈ relTheory R
    rw [← hth]
    exact hq₀

/-- A set of relational properties $\Gamma$ is *consistent* (`RelProperty.IsConsistent.{u} Γ`) if it
is jointly satisfiable by some binary relation `R : SetRel D D` on a non-empty domain $D$ in
universe `u`. -/
def IsConsistent (Γ : Set RelProperty) : Prop :=
  ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D), SatisfiesTheory R Γ

/-- Definitional expansion of `RelProperty.IsConsistent`. -/
lemma isConsistent_def (Γ : Set RelProperty) :
    IsConsistent.{u} Γ =
      ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D), SatisfiesTheory R Γ := rfl

/-- Unfolding characterization of `RelProperty.IsConsistent`. -/
@[simp, grind =]
theorem isConsistent_iff {Γ : Set RelProperty} :
    IsConsistent.{u} Γ ↔
      ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D), SatisfiesTheory R Γ := Iff.rfl

/-- Consistency of a set of properties $\Gamma$ in universe `u` is equivalent to consistency in
`Type 0`. -/
theorem isConsistent_iff_isConsistent_zero {Γ : Set RelProperty} :
    IsConsistent.{u} Γ ↔ IsConsistent.{0} Γ := by
  refine ⟨fun ⟨D, _, R, hR⟩ ↦ ?_, fun ⟨D, _, R, hR⟩ ↦ ?_⟩
  · obtain ⟨D₀, hD₀, R₀, hth⟩ := exists_type_zero_eq_relTheory R
    refine ⟨D₀, hD₀, R₀, ?_⟩
    rw [satisfiesTheory_iff_subset_relTheory, hth]
    exact hR
  · exact ⟨ULift.{u} D, inferInstance, relUlift.{u, 0} R,
      (satisfiesTheory_relUlift_iff R Γ).mpr hR⟩

/-- Two relational properties $p, q$ are *pairwise independent* (`RelProperty.Independent.{u} p q`)
if neither $\{p\} \models q$ nor $\{q\} \models p$. -/
def Independent (p q : RelProperty) : Prop :=
  ¬ Entails.{u} {p} q ∧ ¬ Entails.{u} {q} p

/-- Definitional expansion of `RelProperty.Independent`. -/
lemma independent_def (p q : RelProperty) :
    Independent.{u} p q = (¬ Entails.{u} {p} q ∧ ¬ Entails.{u} {q} p) := rfl

/-- Unfolding characterization of `RelProperty.Independent`. -/
@[simp, grind =]
theorem independent_iff {p q : RelProperty} :
    Independent.{u} p q ↔ ¬ Entails.{u} {p} q ∧ ¬ Entails.{u} {q} p := Iff.rfl

/-- Pairwise independence is symmetric. -/
theorem independent_symm {p q : RelProperty} (h : Independent.{u} p q) :
    Independent.{u} q p :=
  ⟨h.2, h.1⟩

/-- Pairwise independence in universe `u` is equivalent to pairwise independence in `Type 0`. -/
theorem independent_iff_independent_zero {p q : RelProperty} :
    Independent.{u} p q ↔ Independent.{0} p q := by
  simp only [independent_iff, entails_iff_entails_zero]

/-- General countermodel principle for semantic non-entailment: if a relation `R : SetRel D D` on a
non-empty domain $D$ in any universe `v` satisfies $\Gamma$ and refutes $q$, then
$\Gamma \not\models q$ in every universe `u`. -/
theorem not_entails_of_countermodel {D : Type v} [Nonempty D] (R : SetRel D D)
    {Γ : Set RelProperty} {q : RelProperty}
    (hΓ : SatisfiesTheory R Γ) (hq : ¬ q.Holds R) : ¬ Entails.{u} Γ q := by
  obtain ⟨D', _, R', hth⟩ := exists_eq_relTheory.{u, v} R
  intro h
  have hR' : SatisfiesTheory R' Γ := by
    rw [satisfiesTheory_iff_subset_relTheory, hth]
    exact hΓ
  have hq' : q ∈ relTheory R' := h D' R' hR'
  rw [hth] at hq'
  exact hq hq'

/-- General witness principle for consistency: if a relation `R : SetRel D D` on a non-empty
domain $D$ in any universe `v` satisfies $\Gamma$, then $\Gamma$ is consistent in every
universe `u`. -/
theorem isConsistent_of_satisfiesTheory {D : Type v} [Nonempty D] (R : SetRel D D)
    {Γ : Set RelProperty} (hΓ : SatisfiesTheory R Γ) : IsConsistent.{u} Γ := by
  obtain ⟨D', hD', R', hth⟩ := exists_eq_relTheory.{u, v} R
  refine ⟨D', hD', R', ?_⟩
  rw [satisfiesTheory_iff_subset_relTheory, hth]
  exact hΓ

/-- Universe transfer of a model satisfying $\Gamma$ and refuting every property in $\Delta$ from
any universe `v` to any target universe `u`. -/
theorem exists_model_ulift {D : Type v} [Nonempty D] (R : SetRel D D)
    {Γ Δ : Set RelProperty} (hΓ : SatisfiesTheory R Γ) (hΔ : ∀ q ∈ Δ, ¬ q.Holds R) :
    ∃ (D' : Type u) (_ : Nonempty D') (R' : SetRel D' D'),
      SatisfiesTheory R' Γ ∧ ∀ q ∈ Δ, ¬ q.Holds R' := by
  obtain ⟨D', hD', R', hth⟩ := exists_eq_relTheory.{u, v} R
  refine ⟨D', hD', R', ?_, fun q hq hhold ↦ ?_⟩
  · rw [satisfiesTheory_iff_subset_relTheory, hth]
    exact hΓ
  · change q ∈ relTheory R' at hhold
    rw [hth] at hhold
    exact hΔ q hq hhold

/-- Monotonicity of semantic entailment under union with additional assumptions:
if $\Gamma \models q$, then $\Gamma \cup \Delta \models q$ for every $\Delta$. -/
theorem Entails.mono {Γ : Set RelProperty} {q : RelProperty}
    (h : Entails.{u} Γ q) (Δ : Set RelProperty) : Entails.{u} (Γ ∪ Δ) q :=
  fun D _ R hR ↦ h D R (fun p hp ↦ hR p (Or.inl hp))

/-- Monotonicity of semantic entailment under subset inclusion:
if $\Gamma \models q$ and $\Gamma \subseteq \Delta$, then $\Delta \models q$. -/
theorem Entails.mono_subset {Γ Δ : Set RelProperty} {q : RelProperty}
    (h : Entails.{u} Γ q) (hsub : Γ ⊆ Δ) : Entails.{u} Δ q :=
  fun D _ R hR ↦ h D R (fun p hp ↦ hR p (hsub hp))

/-- Downward monotonicity of consistency under subset inclusion:
if $\Delta$ is consistent and $\Gamma \subseteq \Delta$, then $\Gamma$ is consistent. -/
theorem IsConsistent.mono_subset {Γ Δ : Set RelProperty}
    (h : IsConsistent.{u} Δ) (hsub : Γ ⊆ Δ) : IsConsistent.{u} Γ := by
  obtain ⟨D, hD, R, hR⟩ := h
  exact ⟨D, hD, R, fun p hp ↦ hR p (hsub hp)⟩

end RelProperty

end Papers.arxiv_2609_13317
