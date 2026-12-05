module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehwan Kim, "Closure Atlases and
   Local-to-Global Obstructions in Finite Closure Systems", arXiv:2606.24909 (v1),
   https://arxiv.org/abs/2606.24909. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24909.Obstructions

/-!
# Compatible Local Closed Theories and Canonical Gluing

Formalizes Section 8 (`sec:closed-theory-gluing`) and the Section 9 outlook conservative-completion
example of Jaehwan Kim, *Closure Atlases and Local-to-Global Obstructions in Finite Closure
Systems* (`arXiv:2606.24909v1`).

## Main declarations

* `IsOverlapCompatible`, `isOverlapCompatible_def`, `isOverlapCompatible_iff`: overlap
  compatibility `T_α ∩ Σ_{αβ} = T_β ∩ Σ_{αβ}` for a family of local closed theories
  `T : ∀ α : A, (cl α).Closeds`.
* `canonicalUnion`, `coe_canonicalUnion`, `mem_canonicalUnion_iff`,
  `eq_canonicalUnion_of_forall_inter_eq`: the canonical union `T^∪ = ⋃ α, T_α ⊆ Σ_A` and its
  uniqueness among global sets restricting to each `T_α`.
* `counterexample_overlap_incompatibility_prevents_gluing`: counterexample showing that overlap
  incompatibility prevents exact global gluing even before any closure is applied.
* `canonicalUnion_inter_chart`, `canonical_closed_theory_gluing`, `canonicalUnion_isClosed`:
  the union-restriction lemma (`T^∪ ∩ Σ_α = T_α`) and canonical gluing theorem (`C_A(T^∪) = T^∪`).
* `example_successful_canonical_gluing`: two-chart gluing example `T₁ = {p, q}`, `T₂ = {q, r}`,
  `T^∪ = {p, q, r}`.
* `example_noncanonical_conservative_completion`: Section 9 outlook example with identity charts
  `Σ₁ = {p, r}`, `Σ₂ = {q, r}` and `T₁ = {p}`, `T₂ = {q}`, showing `r ∉ C_A(T^∪)` while the
  noncanonical global conservative realization adding `{p, q} ⇒ r` contains `r` in `D(T^∪)`.

## Source correspondence

* Definition (Compatible local closed theories and canonical union): `IsOverlapCompatible`,
  `isOverlapCompatible_def`, `isOverlapCompatible_iff`, `canonicalUnion`, `canonicalUnion_def`,
  `coe_canonicalUnion`, `mem_canonicalUnion_iff`, `eq_canonicalUnion_of_forall_inter_eq`.
* Counterexample `cex:overlap-incompatibility-prevents-gluing`: `idPropChartCl`,
  `incompatTheories`, `counterexample_overlap_incompatibility_prevents_gluing`.
* Lemma `lem:union-restriction`: `canonicalUnion_inter_chart`, `canonicalUnion_restrict_eq`.
* Theorem `thm:canonical-closed-theory-gluing` and Remark (Relation to the obstruction theorem):
  `atlasStep_canonicalUnion_eq`, `canonicalUnion_isClosed`, `canonical_closed_theory_gluing`,
  `canonical_closed_theory_gluing_of_obstructionSet_eq_empty`.
* Example `ex:successful-canonical-gluing`: `gluingTheories`,
  `example_successful_canonical_gluing`.
* Section 9 Outlook (conservative completions): `outlookCharts`, `outlookChartCl`,
  `outlookTheories`, `mixedRuleClosure`, `example_noncanonical_conservative_completion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_24909

section Gluing

variable {U A : Type*}

/-- A family `T : ∀ α : A, (cl α).Closeds` of local closed theories is *overlap-compatible* if
every pair of local theories agrees on their shared overlap language `Σ_{αβ} = chart α ∩ chart β`:
`T_α ∩ Σ_{αβ} = T_β ∩ Σ_{αβ}`. -/
def IsOverlapCompatible (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (T : ∀ α : A, (cl α).Closeds) : Prop :=
  ∀ α β : A,
    ((T α : Set.Iic (chart α)) : Set U) ∩ overlapLang chart α β =
      ((T β : Set.Iic (chart β)) : Set U) ∩ overlapLang chart α β

/-- Definitional characterization of `IsOverlapCompatible`. -/
theorem isOverlapCompatible_def (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α))) (T : ∀ α : A, (cl α).Closeds) :
    IsOverlapCompatible chart cl T ↔
      ∀ α β : A,
        ((T α : Set.Iic (chart α)) : Set U) ∩ overlapLang chart α β =
          ((T β : Set.Iic (chart β)) : Set U) ∩ overlapLang chart α β :=
  Iff.rfl

@[simp]
theorem isOverlapCompatible_iff {chart : A → Set U}
    {cl : ∀ α, ClosureOperator (Set.Iic (chart α))} {T : ∀ α : A, (cl α).Closeds} :
    IsOverlapCompatible chart cl T ↔
      ∀ α β : A,
        ((T α : Set.Iic (chart α)) : Set U) ∩ overlapLang chart α β =
          ((T β : Set.Iic (chart β)) : Set U) ∩ overlapLang chart α β :=
  Iff.rfl

/-- Under overlap compatibility, any sentence visible in both `chart α` and `chart β` belongs to
`T α` if and only if it belongs to `T β`. -/
theorem IsOverlapCompatible.mem_iff {chart : A → Set U}
    {cl : ∀ α, ClosureOperator (Set.Iic (chart α))} {T : ∀ α : A, (cl α).Closeds}
    (hT : IsOverlapCompatible chart cl T) {α β : A} {φ : U}
    (hα : φ ∈ chart α) (hβ : φ ∈ chart β) :
    φ ∈ ((T α : Set.Iic (chart α)) : Set U) ↔ φ ∈ ((T β : Set.Iic (chart β)) : Set U) := by
  have hov : φ ∈ overlapLang chart α β := mem_overlapLang_iff.mpr ⟨hα, hβ⟩
  have h := Set.ext_iff.mp (hT α β) φ
  simpa [hov] using h

/-- The *canonical union* `T^∪ = ⋃ α, T_α ⊆ Σ_A` of a family of local closed theories. -/
def canonicalUnion (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (T : ∀ α : A, (cl α).Closeds) : Set.Iic (atlasUniv chart) :=
  ⟨⋃ α : A, ((T α : Set.Iic (chart α)) : Set U),
    Set.iUnion_subset fun α ↦ (T α).1.2.trans (subset_atlasUniv chart α)⟩

/-- Definitional characterization of `canonicalUnion`. -/
theorem canonicalUnion_def (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (T : ∀ α : A, (cl α).Closeds) :
    canonicalUnion chart cl T =
      ⟨⋃ α : A, ((T α : Set.Iic (chart α)) : Set U),
        Set.iUnion_subset fun α ↦ (T α).1.2.trans (subset_atlasUniv chart α)⟩ := by
  rfl

@[simp]
theorem coe_canonicalUnion (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (T : ∀ α : A, (cl α).Closeds) :
    (canonicalUnion chart cl T : Set U) = ⋃ α : A, ((T α : Set.Iic (chart α)) : Set U) := by
  rfl

theorem mem_canonicalUnion_iff {chart : A → Set U}
    {cl : ∀ α, ClosureOperator (Set.Iic (chart α))} {T : ∀ α : A, (cl α).Closeds} {x : U} :
    x ∈ (canonicalUnion chart cl T : Set U) ↔
      ∃ α : A, x ∈ ((T α : Set.Iic (chart α)) : Set U) := by
  simp [coe_canonicalUnion]

/-- Each local closed theory `T_α` is contained in the canonical union `T^∪`. -/
theorem subset_canonicalUnion (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (T : ∀ α : A, (cl α).Closeds) (α : A) :
    ((T α : Set.Iic (chart α)) : Set U) ⊆ (canonicalUnion chart cl T : Set U) :=
  Set.subset_iUnion (fun β ↦ ((T β : Set.Iic (chart β)) : Set U)) α

/-- Uniqueness of the canonical union: any global subset `G ⊆ Σ_A` that restricts to `T_α` on
every chart `α` necessarily equals `T^∪`. -/
theorem eq_canonicalUnion_of_forall_inter_eq {chart : A → Set U}
    {cl : ∀ α, ClosureOperator (Set.Iic (chart α))} {T : ∀ α : A, (cl α).Closeds}
    {G : Set.Iic (atlasUniv chart)}
    (hG : ∀ α : A, (G : Set U) ∩ chart α = ((T α : Set.Iic (chart α)) : Set U)) :
    G = canonicalUnion chart cl T := by
  apply Subtype.ext
  ext x
  rw [coe_canonicalUnion, Set.mem_iUnion]
  constructor
  · intro hxG
    obtain ⟨α, hxα⟩ := mem_atlasUniv_iff.mp (G.2 hxG)
    refine ⟨α, ?_⟩
    rw [← hG α]
    exact ⟨hxG, hxα⟩
  · rintro ⟨α, hxT⟩
    rw [← hG α] at hxT
    exact hxT.1

/-- Union-restriction lemma (`lem:union-restriction`): if `T` is overlap-compatible, then
`T^∪ ∩ chart α = T_α` for every chart `α`. -/
theorem canonicalUnion_inter_chart {chart : A → Set U}
    {cl : ∀ α, ClosureOperator (Set.Iic (chart α))} {T : ∀ α : A, (cl α).Closeds}
    (hT : IsOverlapCompatible chart cl T) (α : A) :
    (canonicalUnion chart cl T : Set U) ∩ chart α = ((T α : Set.Iic (chart α)) : Set U) := by
  ext φ
  simp only [Set.mem_inter_iff, mem_canonicalUnion_iff]
  constructor
  · rintro ⟨⟨β, hφβ⟩, hφα⟩
    exact (hT.mem_iff hφα ((T β).1.2 hφβ)).mpr hφβ
  · intro hφα
    exact ⟨⟨α, hφα⟩, (T α).1.2 hφα⟩

/-- Subtype form of `canonicalUnion_inter_chart`: restricting `canonicalUnion chart cl T` to
`Set.Iic (chart α)` recovers `(T α : Set.Iic (chart α))` when `T` is overlap-compatible. -/
theorem canonicalUnion_restrict_eq {chart : A → Set U}
    {cl : ∀ α, ClosureOperator (Set.Iic (chart α))} {T : ∀ α : A, (cl α).Closeds}
    (hT : IsOverlapCompatible chart cl T) (α : A) :
    (⟨(canonicalUnion chart cl T : Set U) ∩ chart α, Set.inter_subset_right⟩ :
      Set.Iic (chart α)) = (T α : Set.Iic (chart α)) := by
  apply Subtype.ext
  exact canonicalUnion_inter_chart hT α

/-- For any overlap-compatible family `T` of local closed theories, the canonical union `T^∪` is a
fixed point of the atlas step operator `G_A`. -/
theorem atlasStep_canonicalUnion_eq {chart : A → Set U}
    {cl : ∀ α, ClosureOperator (Set.Iic (chart α))} {T : ∀ α : A, (cl α).Closeds}
    (hT : IsOverlapCompatible chart cl T) :
    atlasStep chart cl (canonicalUnion chart cl T) = canonicalUnion chart cl T := by
  rw [atlasStep_eq_self_iff]
  intro α
  rw [canonicalUnion_restrict_eq hT α, (T α).2.closure_eq]
  exact subset_canonicalUnion chart cl T α

/-- The canonical union `T^∪` of an overlap-compatible family of local closed theories is closed
for the atlas-generated closure `C_A`. -/
theorem canonicalUnion_isClosed {chart : A → Set U}
    {cl : ∀ α, ClosureOperator (Set.Iic (chart α))} (hfin : (atlasUniv chart).Finite)
    {T : ∀ α : A, (cl α).Closeds} (hT : IsOverlapCompatible chart cl T) :
    (atlasClosure chart cl hfin).IsClosed (canonicalUnion chart cl T) :=
  (isClosed_atlasClosure_iff chart cl hfin (canonicalUnion chart cl T)).mpr
    (atlasStep_canonicalUnion_eq hT)

/-- Canonical gluing theorem (`thm:canonical-closed-theory-gluing`): for any overlap-compatible
family `T` of local closed theories, `T^∪` restricts to `T_α` on every chart `α` and satisfies
`C_A(T^∪) = T^∪` unconditionally (whether or not `Obs(A) = ∅`). -/
theorem canonical_closed_theory_gluing {chart : A → Set U}
    {cl : ∀ α, ClosureOperator (Set.Iic (chart α))} (hfin : (atlasUniv chart).Finite)
    {T : ∀ α : A, (cl α).Closeds} (hT : IsOverlapCompatible chart cl T) :
    (∀ α : A,
      (canonicalUnion chart cl T : Set U) ∩ chart α = ((T α : Set.Iic (chart α)) : Set U)) ∧
    atlasClosure chart cl hfin (canonicalUnion chart cl T) = canonicalUnion chart cl T :=
  ⟨canonicalUnion_inter_chart hT, (canonicalUnion_isClosed hfin hT).closure_eq⟩

/-- Relation to the obstruction theorem (Remark after `thm:canonical-closed-theory-gluing`):
when `Obs(A) = ∅`, `C_A` is also a global conservative realization, so any overlap-compatible
family of local closed theories glues into a closed theory of the canonical conservative
realization `C_A`. -/
theorem canonical_closed_theory_gluing_of_obstructionSet_eq_empty {chart : A → Set U}
    {cl : ∀ α, ClosureOperator (Set.Iic (chart α))} (hfin : (atlasUniv chart).Finite)
    (hobs : obstructionSet chart cl hfin = ∅) {T : ∀ α : A, (cl α).Closeds}
    (hT : IsOverlapCompatible chart cl T) :
    IsGlobalConservativeRealization chart cl (atlasClosure chart cl hfin) ∧
    (∀ α : A,
      (canonicalUnion chart cl T : Set U) ∩ chart α = ((T α : Set.Iic (chart α)) : Set U)) ∧
    (atlasClosure chart cl hfin).IsClosed (canonicalUnion chart cl T) :=
  ⟨(local_to_global_obstruction_criterion chart cl hfin).2.mpr hobs,
    canonicalUnion_inter_chart hT, canonicalUnion_isClosed hfin hT⟩

end Gluing

section ExamplesAndCounterexamples

/-- Identity local closure operators on `propCharts` (`Σ₁ = {p, q}`, `Σ₂ = {q, r}`). -/
def idPropChartCl : ∀ α : TwoChart, ClosureOperator (Set.Iic (propCharts α)) :=
  fun α ↦ ClosureOperator.id (Set.Iic (propCharts α))

@[simp]
theorem coe_idPropChartCl (α : TwoChart) (S : Set.Iic (propCharts α)) :
    (idPropChartCl α S : Set ThreeSent) = (S : Set ThreeSent) := by
  rfl

/-- Incompatible local closed theories `T₁ = {p, q}` and `T₂ = {r}` on `propCharts`
(`cex:overlap-incompatibility-prevents-gluing`). -/
def incompatTheories : ∀ α : TwoChart, (idPropChartCl α).Closeds
  | .one => ⟨⟨{.p, .q}, by simp⟩,
      (idPropChartCl .one).isClosed_iff.mpr (Subtype.ext (coe_idPropChartCl .one _))⟩
  | .two => ⟨⟨{.r}, by simp⟩,
      (idPropChartCl .two).isClosed_iff.mpr (Subtype.ext (coe_idPropChartCl .two _))⟩

@[simp]
theorem coe_incompatTheories_one :
    ((incompatTheories .one : Set.Iic (propCharts .one)) : Set ThreeSent) = {.p, .q} := by
  rfl

@[simp]
theorem coe_incompatTheories_two :
    ((incompatTheories .two : Set.Iic (propCharts .two)) : Set ThreeSent) = {.r} := by
  rfl

/-- Counterexample (`cex:overlap-incompatibility-prevents-gluing`): on `Σ₁ = {p, q}` and
`Σ₂ = {q, r}` with identity closures, `T₁ = {p, q}` and `T₂ = {r}` are locally closed but
disagree on `Σ₁₂ = {q}`, and no global subset `G ⊆ Σ_A` restricts to both `T₁` and `T₂`. -/
theorem counterexample_overlap_incompatibility_prevents_gluing :
    overlapLang propCharts .one .two = {.q} ∧
    ((incompatTheories .one : Set.Iic (propCharts .one)) : Set ThreeSent) ∩
      overlapLang propCharts .one .two = {.q} ∧
    ((incompatTheories .two : Set.Iic (propCharts .two)) : Set ThreeSent) ∩
      overlapLang propCharts .one .two = ∅ ∧
    ¬ IsOverlapCompatible propCharts idPropChartCl incompatTheories ∧
    ¬ ∃ G : Set.Iic (atlasUniv propCharts),
      (G : Set ThreeSent) ∩ propCharts .one = {.p, .q} ∧
      (G : Set ThreeSent) ∩ propCharts .two = {.r} := by
  have hov : overlapLang propCharts .one .two = {.q} := by
    rw [overlapLang_def]
    ext x
    cases x <;> simp
  have h1 : ((incompatTheories .one : Set.Iic (propCharts .one)) : Set ThreeSent) ∩
      overlapLang propCharts .one .two = {.q} := by
    rw [coe_incompatTheories_one, hov]
    ext x
    cases x <;> simp
  have h2 : ((incompatTheories .two : Set.Iic (propCharts .two)) : Set ThreeSent) ∩
      overlapLang propCharts .one .two = ∅ := by
    rw [coe_incompatTheories_two, hov]
    ext x
    cases x <;> simp
  have hnotcompat : ¬ IsOverlapCompatible propCharts idPropChartCl incompatTheories := by
    intro hcompat
    have heq := hcompat .one .two
    rw [h1, h2] at heq
    have hq : ThreeSent.q ∈ ({.q} : Set ThreeSent) := Set.mem_singleton _
    rw [heq] at hq
    exact hq
  have hnoG : ¬ ∃ G : Set.Iic (atlasUniv propCharts),
      (G : Set ThreeSent) ∩ propCharts .one = {.p, .q} ∧
      (G : Set ThreeSent) ∩ propCharts .two = {.r} := by
    rintro ⟨G, hG1, hG2⟩
    have hq1 : ThreeSent.q ∈ (G : Set ThreeSent) ∩ propCharts .one := by
      rw [hG1]
      simp
    have hq2 : ThreeSent.q ∈ (G : Set ThreeSent) ∩ propCharts .two :=
      ⟨hq1.1, by simp⟩
    rw [hG2] at hq2
    simp at hq2
  exact ⟨hov, h1, h2, hnotcompat, hnoG⟩

/-- Overlap-compatible local closed theories `T₁ = {p, q}` and `T₂ = {q, r}` for `propChartCl`
(`p ⊢₁ q`, `q ⊢₂ r`) in `ex:successful-canonical-gluing`. -/
def gluingTheories : ∀ α : TwoChart, (propChartCl α).Closeds
  | .one => ⟨⟨{.p, .q}, by simp⟩,
      (propChartCl .one).isClosed_iff.mpr <| Subtype.ext <| by
        ext x
        change x ∈ (propChartCl .one ⟨{.p, .q}, by simp⟩ : Set ThreeSent) ↔
          x ∈ ({.p, .q} : Set ThreeSent)
        cases x <;> simp [mem_propChartCl_one_iff]⟩
  | .two => ⟨⟨{.q, .r}, by simp⟩,
      (propChartCl .two).isClosed_iff.mpr <| Subtype.ext <| by
        ext x
        change x ∈ (propChartCl .two ⟨{.q, .r}, by simp⟩ : Set ThreeSent) ↔
          x ∈ ({.q, .r} : Set ThreeSent)
        cases x <;> simp [mem_propChartCl_two_iff]⟩

@[simp]
theorem coe_gluingTheories_one :
    ((gluingTheories .one : Set.Iic (propCharts .one)) : Set ThreeSent) = {.p, .q} := by
  rfl

@[simp]
theorem coe_gluingTheories_two :
    ((gluingTheories .two : Set.Iic (propCharts .two)) : Set ThreeSent) = {.q, .r} := by
  rfl

/-- Successful canonical gluing (`ex:successful-canonical-gluing`): for `Σ₁ = {p, q}`,
`Σ₂ = {q, r}` with `p ⊢₁ q` and `q ⊢₂ r`, the local closed theories `T₁ = {p, q}` and
`T₂ = {q, r}` agree on `Σ₁₂ = {q}`, glue to `T^∪ = {p, q, r}`, restrict back to `T₁` and `T₂`,
and satisfy `G_A(T^∪) = T^∪` and `C_A(T^∪) = T^∪`. -/
theorem example_successful_canonical_gluing :
    overlapLang propCharts .one .two = {.q} ∧
    IsOverlapCompatible propCharts propChartCl gluingTheories ∧
    (canonicalUnion propCharts propChartCl gluingTheories : Set ThreeSent) = {.p, .q, .r} ∧
    (canonicalUnion propCharts propChartCl gluingTheories : Set ThreeSent) ∩ propCharts .one =
      ((gluingTheories .one : Set.Iic (propCharts .one)) : Set ThreeSent) ∧
    (canonicalUnion propCharts propChartCl gluingTheories : Set ThreeSent) ∩ propCharts .two =
      ((gluingTheories .two : Set.Iic (propCharts .two)) : Set ThreeSent) ∧
    atlasStep propCharts propChartCl (canonicalUnion propCharts propChartCl gluingTheories) =
      canonicalUnion propCharts propChartCl gluingTheories ∧
    atlasClosure propCharts propChartCl atlasUniv_propCharts_finite
      (canonicalUnion propCharts propChartCl gluingTheories) =
      canonicalUnion propCharts propChartCl gluingTheories := by
  have hov : overlapLang propCharts .one .two = {.q} := by
    rw [overlapLang_def]
    ext x
    cases x <;> simp
  have hcompat : IsOverlapCompatible propCharts propChartCl gluingTheories := by
    intro α β
    rw [overlapLang_def]
    cases α <;> cases β <;> ext x <;> cases x <;> simp
  have hunion :
      (canonicalUnion propCharts propChartCl gluingTheories : Set ThreeSent) = {.p, .q, .r} := by
    ext x
    rw [mem_canonicalUnion_iff]
    cases x with
    | p =>
      refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨.one, by simp⟩⟩
    | q =>
      refine ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ ⟨.one, by simp⟩⟩
    | r =>
      refine ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ ⟨.two, by simp⟩⟩
  have hgluing := canonical_closed_theory_gluing atlasUniv_propCharts_finite hcompat
  exact ⟨hov, hcompat, hunion, hgluing.1 .one, hgluing.1 .two,
    atlasStep_canonicalUnion_eq hcompat, hgluing.2⟩

/-- Chart universes `Σ₁ = {p, r}` and `Σ₂ = {q, r}` for the Section 9 outlook conservative
completion example. -/
def outlookCharts : TwoChart → Set ThreeSent
  | .one => {.p, .r}
  | .two => {.q, .r}

@[simp]
theorem outlookCharts_one : outlookCharts .one = {.p, .r} := by
  rfl

@[simp]
theorem outlookCharts_two : outlookCharts .two = {.q, .r} := by
  rfl

@[simp]
theorem atlasUniv_outlookCharts : atlasUniv outlookCharts = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  rw [mem_atlasUniv_iff]
  cases x with
  | p => exact ⟨.one, by simp⟩
  | q => exact ⟨.two, by simp⟩
  | r => exact ⟨.one, by simp⟩

/-- Finiteness of `atlasUniv outlookCharts`. -/
theorem atlasUniv_outlookCharts_finite : (atlasUniv outlookCharts).Finite :=
  atlasUniv_finite fun α ↦ Set.toFinite (outlookCharts α)

/-- Identity local chart closures on `outlookCharts`. -/
def outlookChartCl : ∀ α : TwoChart, ClosureOperator (Set.Iic (outlookCharts α)) :=
  fun α ↦ ClosureOperator.id (Set.Iic (outlookCharts α))

@[simp]
theorem coe_outlookChartCl (α : TwoChart) (S : Set.Iic (outlookCharts α)) :
    (outlookChartCl α S : Set ThreeSent) = (S : Set ThreeSent) := by
  rfl

/-- Overlap-compatible local closed theories `T₁ = {p}` and `T₂ = {q}` on `outlookCharts`. -/
def outlookTheories : ∀ α : TwoChart, (outlookChartCl α).Closeds
  | .one => ⟨⟨{.p}, by simp⟩,
      (outlookChartCl .one).isClosed_iff.mpr (Subtype.ext (coe_outlookChartCl .one _))⟩
  | .two => ⟨⟨{.q}, by simp⟩,
      (outlookChartCl .two).isClosed_iff.mpr (Subtype.ext (coe_outlookChartCl .two _))⟩

@[simp]
theorem coe_outlookTheories_one :
    ((outlookTheories .one : Set.Iic (outlookCharts .one)) : Set ThreeSent) = {.p} := by
  rfl

@[simp]
theorem coe_outlookTheories_two :
    ((outlookTheories .two : Set.Iic (outlookCharts .two)) : Set ThreeSent) = {.q} := by
  rfl

private def mixedRuleFun (X : Set.Iic (atlasUniv outlookCharts)) :
    Set.Iic (atlasUniv outlookCharts) :=
  ⟨{x | x ∈ (X : Set ThreeSent) ∨
      (ThreeSent.p ∈ (X : Set ThreeSent) ∧ ThreeSent.q ∈ (X : Set ThreeSent) ∧ x = .r)},
    by
      intro x _
      rw [atlasUniv_outlookCharts]
      exact Set.mem_univ x⟩

private theorem mixedRuleFun_monotone : Monotone mixedRuleFun := by
  intro X Y hXY x hx
  rcases hx with hxX | ⟨hpX, hqX, rfl⟩
  · exact Or.inl (hXY hxX)
  · exact Or.inr ⟨hXY hpX, hXY hqX, rfl⟩

private theorem mixedRuleFun_extensive (X : Set.Iic (atlasUniv outlookCharts)) :
    X ≤ mixedRuleFun X :=
  fun _ hx ↦ Or.inl hx

private theorem mixedRuleFun_idempotent (X : Set.Iic (atlasUniv outlookCharts)) :
    mixedRuleFun (mixedRuleFun X) ≤ mixedRuleFun X := by
  intro x hx
  rcases hx with hx1 | ⟨hp1, hq1, rfl⟩
  · exact hx1
  · have hpX : ThreeSent.p ∈ (X : Set ThreeSent) := by
      rcases hp1 with hp | ⟨_, _, hpr⟩
      · exact hp
      · cases hpr
    have hqX : ThreeSent.q ∈ (X : Set ThreeSent) := by
      rcases hq1 with hq | ⟨_, _, hqr⟩
      · exact hq
      · cases hqr
    exact Or.inr ⟨hpX, hqX, rfl⟩

/-- Noncanonical global closure operator on `atlasUniv outlookCharts` adding the mixed-premise
rule `{p, q} ⇒ r` invisible inside every single chart `Σ₁ = {p, r}` and `Σ₂ = {q, r}`. -/
def mixedRuleClosure : ClosureOperator (Set.Iic (atlasUniv outlookCharts)) :=
  ClosureOperator.mk' mixedRuleFun mixedRuleFun_monotone mixedRuleFun_extensive
    mixedRuleFun_idempotent

/-- Definitional characterization of `mixedRuleClosure`. -/
theorem coe_mixedRuleClosure (X : Set.Iic (atlasUniv outlookCharts)) :
    (mixedRuleClosure X : Set ThreeSent) =
      {x | x ∈ (X : Set ThreeSent) ∨
        (ThreeSent.p ∈ (X : Set ThreeSent) ∧ ThreeSent.q ∈ (X : Set ThreeSent) ∧ x = .r)} := by
  rfl

@[simp]
theorem mem_mixedRuleClosure_iff (X : Set.Iic (atlasUniv outlookCharts)) (x : ThreeSent) :
    x ∈ (mixedRuleClosure X : Set ThreeSent) ↔
      x ∈ (X : Set ThreeSent) ∨
        (ThreeSent.p ∈ (X : Set ThreeSent) ∧ ThreeSent.q ∈ (X : Set ThreeSent) ∧ x = .r) := by
  rfl

/-- Section 9 outlook example (noncanonical conservative completion): for identity charts
`Σ₁ = {p, r}`, `Σ₂ = {q, r}` and local closed theories `T₁ = {p}`, `T₂ = {q}`, the canonical
union is `T^∪ = {p, q}` with `r ∉ C_A(T^∪)`, yet the global closure operator `D` adding the mixed
rule `{p, q} ⇒ r` is a global conservative realization with `r ∈ D(T^∪)`. -/
theorem example_noncanonical_conservative_completion :
    overlapLang outlookCharts .one .two = {.r} ∧
    IsOverlapCompatible outlookCharts outlookChartCl outlookTheories ∧
    (canonicalUnion outlookCharts outlookChartCl outlookTheories : Set ThreeSent) = {.p, .q} ∧
    ThreeSent.r ∉ (atlasClosure outlookCharts outlookChartCl atlasUniv_outlookCharts_finite
      (canonicalUnion outlookCharts outlookChartCl outlookTheories) : Set ThreeSent) ∧
    ∃ D : ClosureOperator (Set.Iic (atlasUniv outlookCharts)),
      IsGlobalConservativeRealization outlookCharts outlookChartCl D ∧
      ThreeSent.r ∈ (D (canonicalUnion outlookCharts outlookChartCl outlookTheories) :
        Set ThreeSent) := by
  have hov : overlapLang outlookCharts .one .two = {.r} := by
    rw [overlapLang_def]
    ext x
    cases x <;> simp
  have hcompat : IsOverlapCompatible outlookCharts outlookChartCl outlookTheories := by
    intro α β
    rw [overlapLang_def]
    cases α <;> cases β <;> ext x <;> cases x <;> simp
  have hunion :
      (canonicalUnion outlookCharts outlookChartCl outlookTheories : Set ThreeSent) = {.p, .q} := by
    ext x
    rw [mem_canonicalUnion_iff]
    cases x with
    | p =>
      refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨.one, by simp⟩⟩
    | q =>
      refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨.two, by simp⟩⟩
    | r =>
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro ⟨α, hα⟩
        cases α <;> simp at hα
      · rcases h with h1 | h2
        · cases h1
        · cases h2
  have hnot_CA :
      ThreeSent.r ∉ (atlasClosure outlookCharts outlookChartCl atlasUniv_outlookCharts_finite
        (canonicalUnion outlookCharts outlookChartCl outlookTheories) : Set ThreeSent) := by
    rw [(canonical_closed_theory_gluing atlasUniv_outlookCharts_finite hcompat).2, hunion]
    simp
  have hcons : IsGlobalConservativeRealization outlookCharts outlookChartCl mixedRuleClosure := by
    rw [isGlobalConservativeRealization_iff]
    intro α S
    ext x
    simp only [Set.mem_inter_iff, mem_mixedRuleClosure_iff, coe_outlookChartCl]
    constructor
    · rintro ⟨hxS | ⟨hpS, hqS, rfl⟩, hxα⟩
      · exact hxS
      · cases α with
        | one =>
          have hq1 : ThreeSent.q ∈ outlookCharts .one := S.2 hqS
          simp at hq1
        | two =>
          have hp2 : ThreeSent.p ∈ outlookCharts .two := S.2 hpS
          simp at hp2
    · intro hxS
      exact ⟨Or.inl hxS, S.2 hxS⟩
  have hrD : ThreeSent.r ∈
      (mixedRuleClosure (canonicalUnion outlookCharts outlookChartCl outlookTheories) :
        Set ThreeSent) := by
    rw [mem_mixedRuleClosure_iff]
    right
    refine ⟨?_, ?_, rfl⟩
    · rw [hunion]
      simp
    · rw [hunion]
      simp
  exact ⟨hov, hcompat, hunion, hnot_CA, mixedRuleClosure, hcons, hrD⟩

end ExamplesAndCounterexamples

end Papers.arxiv_2606_24909
