module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Rucy Carneiro Alves de Lima, Victor
   Henrique Cabral Pinheiro, Evgenii Dolzhkov, Joseph Haske, "Towards Datalog on Quantum
   Annealers: Compiling Recursive Logic Programs with Bottom-up Semantics to 2-local Ising
   Models", arXiv:2608.04645, https://arxiv.org/abs/2608.04645. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04645.Binarization

/-!
# Stage 2: Relevant Grounding (`C2 : P^bin → P^gnd`)

Formalizes Stage 2 of the compiler from Section 3.2 and Appendix A of `arXiv:2608.04645`:
instantiating binary rules over the Herbrand
universe while restricting to the relevant base (`C2.relevantBase`) and dropping tautological
instances whose head already occurs in their own body.

## Main definitions

* `GroundBinaryRule`, `GroundBinaryProgram`: variable-free binary rules and programs.
* `GroundBinaryRule.Satisfies`, `GroundBinaryProgram.toProgram`: ground satisfaction and embedding.
* `C2.edbFacts`, `C2.idbPreds`, `C2.relevantBase`: relevant Herbrand base.
* `C2.fullGnd`, `C2.run`, `C2.runWithEDB`: unrestricted and relevant grounding compilers.
* `C2.programAtoms`: ground atoms occurring in a ground binary program.

## Main results

* `C2.minimalModel_subset_relevantBase`: the minimal model lies inside `C2.relevantBase`.
* `C2.minimalModel_subset_programAtoms`: the minimal model lies inside the program's atoms.
* `C2.isModel_fullGnd_iff`, `C2.oneStep_closure_eq`: full-grounding model equivalence and
  one-step closure agreement on interpretations contained in `C2.binRelevantBase`.
* `C2.correct`, `C2.correct_edb`: Lemma 2 (Grounding Correctness).
-/

public section

namespace Papers.arxiv_2608_04645

universe u v w

/-- A ground (variable-free) binary Datalog rule `head ← body` with at most two body atoms. -/
@[ext]
structure GroundBinaryRule (S : Signature.{u, v, w}) where
  /-- Ground head atom. -/
  head : GroundAtom S
  /-- Finite set of at most two ground body atoms. -/
  body : Finset (GroundAtom S)
  /-- Body arity bound: at most two body atoms. -/
  card_body_le : body.card ≤ 2

/-- Decidable equality on ground binary rules. -/
instance instDecidableEqGroundBinaryRule {S : Signature.{u, v, w}}
 : DecidableEq (GroundBinaryRule S) := by
  intro r₁ r₂
  refine decidable_of_iff (r₁.head = r₂.head ∧ r₁.body = r₂.body) ?_
  constructor
  · rintro ⟨h₁, h₂⟩
    exact GroundBinaryRule.ext h₁ h₂
  · intro h
    subst h
    exact ⟨rfl, rfl⟩

/-- Direct satisfaction of a ground binary rule by a Herbrand interpretation. -/
def GroundBinaryRule.Satisfies {S : Signature.{u, v, w}}
    (I : Interpretation S) (gr : GroundBinaryRule S) : Prop :=
  (∀ b ∈ gr.body, b ∈ I) → gr.head ∈ I

/-- Characterization of ground rule satisfaction. -/
theorem GroundBinaryRule.satisfies_iff {S : Signature.{u, v, w}}
    (I : Interpretation S) (gr : GroundBinaryRule S) :
    gr.Satisfies I ↔ ((∀ b ∈ gr.body, b ∈ I) → gr.head ∈ I) :=
  Iff.rfl

/-- Embed a ground binary rule as a general safe Datalog `Rule`. -/
def GroundBinaryRule.toRule {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) : Rule S where
  head := gr.head.toAtom
  body := gr.body.image GroundAtom.toAtom
  safe := (safe_iff _ _).2 fun v hv ↦ False.elim (gr.head.not_hasVar_toAtom v hv)

/-- The head of `gr.toRule` is `gr.head.toAtom`. -/
@[simp]
theorem GroundBinaryRule.toRule_head {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) : gr.toRule.head = gr.head.toAtom := by
  rfl

/-- The body of `gr.toRule` is `gr.body.image GroundAtom.toAtom`. -/
@[simp]
theorem GroundBinaryRule.toRule_body {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) : gr.toRule.body = gr.body.image GroundAtom.toAtom := by
  rfl

/-- A ground binary rule has no variables when embedded as a general `Rule`. -/
theorem GroundBinaryRule.toRule_vars_eq_empty {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) : gr.toRule.vars = ∅ := by
  rw [Rule.vars_eq_body_vars, GroundBinaryRule.toRule_body]
  ext v
  simp

/-- Satisfaction of `gr.toRule` coincides with direct ground satisfaction `gr.Satisfies`. -/
theorem GroundBinaryRule.satisfies_toRule_iff {S : Signature.{u, v, w}}
    (I : Interpretation S) (gr : GroundBinaryRule S) :
    gr.toRule.Satisfies I ↔ gr.Satisfies I := by
  rw [Rule.satisfies_iff, GroundBinaryRule.satisfies_iff]
  constructor
  · intro h hbody
    have hvars := gr.toRule_vars_eq_empty
    let θ : Valuation S gr.toRule.vars := fun v ↦
      False.elim (by rw [hvars] at v; exact Finset.notMem_empty v.1 v.2)
    have hsat := h θ fun a ha ↦ by
      rw [GroundBinaryRule.toRule_body] at ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rw [Atom.applyOn_toAtom]
      exact hbody b hb
    have hhead : gr.toRule.head.applyOn gr.toRule.head_vars_subset θ = gr.head :=
      Atom.applyOn_toAtom gr.head _ θ
    rwa [hhead] at hsat
  · intro h θ hbody
    have hhead : gr.toRule.head.applyOn gr.toRule.head_vars_subset θ = gr.head :=
      Atom.applyOn_toAtom gr.head _ θ
    rw [hhead]
    apply h
    intro b hb
    have ha : b.toAtom ∈ gr.toRule.body := by
      rw [GroundBinaryRule.toRule_body]
      exact Finset.mem_image_of_mem _ hb
    have hbI := hbody b.toAtom ha
    rwa [Atom.applyOn_toAtom] at hbI

/-- A ground binary Datalog program is a finite set of ground binary rules. -/
abbrev GroundBinaryProgram (S : Signature.{u, v, w}) := Finset (GroundBinaryRule S)

/-- Embed a ground binary program as a general Datalog program. -/
def GroundBinaryProgram.toProgram {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) : Program S :=
  P.image GroundBinaryRule.toRule

/-- Membership in `GroundBinaryProgram.toProgram P`. -/
theorem GroundBinaryProgram.mem_toProgram_iff {S : Signature.{u, v, w}}
    {P : GroundBinaryProgram S} {r : Rule S} :
    r ∈ GroundBinaryProgram.toProgram P ↔ ∃ gr ∈ P, gr.toRule = r :=
  Finset.mem_image

/-- Model characterization for a ground binary program via direct ground rule satisfaction. -/
theorem GroundBinaryProgram.isModel_toProgram_iff {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) (E I : Interpretation S) :
    IsModel (GroundBinaryProgram.toProgram P) E I ↔
      E ⊆ I ∧ ∀ gr ∈ P, gr.Satisfies I := by
  rw [isModel_iff]
  constructor
  · rintro ⟨hE, hP⟩
    refine ⟨hE, fun gr hgr ↦ ?_⟩
    exact (gr.satisfies_toRule_iff I).1
      (hP gr.toRule (GroundBinaryProgram.mem_toProgram_iff.2 ⟨gr, hgr, rfl⟩))
  · rintro ⟨hE, hP⟩
    refine ⟨hE, fun r hr ↦ ?_⟩
    obtain ⟨gr, hgr, rfl⟩ := GroundBinaryProgram.mem_toProgram_iff.1 hr
    exact (gr.satisfies_toRule_iff I).2 (hP gr hgr)

namespace C2

/-- Bodiless ground fact heads of a ground binary program. -/
def edbFacts {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) : Interpretation S :=
  (P.filter fun gr ↦ gr.body = ∅).image GroundBinaryRule.head

/-- Intensional (non-empty-body head) predicates of a ground binary program. -/
def idbPreds {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) : Finset S.Pred :=
  (P.filter fun gr ↦ gr.body.Nonempty).image fun gr ↦ gr.head.pred

/-- Relevant Herbrand base of a ground binary program:
the EDB facts together with all ground atoms whose predicate is an intensional head predicate. -/
def relevantBase {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) : Interpretation S :=
  edbFacts P ∪ Finset.univ.filter fun g : GroundAtom S ↦ g.pred ∈ idbPreds P

/-- Membership characterization for `relevantBase P`. -/
theorem mem_relevantBase_iff {S : Signature.{u, v, w}}
    {P : GroundBinaryProgram S} {g : GroundAtom S} :
    g ∈ relevantBase P ↔
      (∃ gr ∈ P, gr.body = ∅ ∧ gr.head = g) ∨
      (∃ gr ∈ P, gr.body.Nonempty ∧ gr.head.pred = g.pred) := by
  simp only [relevantBase, edbFacts, idbPreds, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

/-- Every atom in `minimalModel (GroundBinaryProgram.toProgram P) ∅` lies in `relevantBase P`. -/
theorem minimalModel_subset_relevantBase {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) :
    minimalModel (GroundBinaryProgram.toProgram P) ∅ ⊆ relevantBase P := by
  apply minimalModel_subset_of_isModel
  rw [GroundBinaryProgram.isModel_toProgram_iff]
  refine ⟨Finset.empty_subset _, fun gr hgr ↦ ?_⟩
  rw [GroundBinaryRule.satisfies_iff]
  intro _
  by_cases hne : gr.body.Nonempty
  · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    exact Finset.mem_image.2 ⟨gr, Finset.mem_filter.2 ⟨hgr, hne⟩, rfl⟩
  · have hemp : gr.body = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    refine Finset.mem_union_left _ ?_
    exact Finset.mem_image.2 ⟨gr, Finset.mem_filter.2 ⟨hgr, hemp⟩, rfl⟩

/-- Ground atoms occurring in either the head or body of some rule in `P`. -/
def programAtoms {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) : Interpretation S :=
  P.biUnion fun gr ↦ insert gr.head gr.body

/-- Every atom in `minimalModel (GroundBinaryProgram.toProgram P) ∅` occurs in `programAtoms P`. -/
theorem minimalModel_subset_programAtoms {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) :
    minimalModel (GroundBinaryProgram.toProgram P) ∅ ⊆ programAtoms P := by
  apply minimalModel_subset_of_isModel
  rw [GroundBinaryProgram.isModel_toProgram_iff]
  refine ⟨Finset.empty_subset _, fun gr hgr ↦ ?_⟩
  rw [GroundBinaryRule.satisfies_iff]
  intro _
  exact Finset.mem_biUnion.2 ⟨gr, hgr, Finset.mem_insert_self _ _⟩

/-- Ground facts explicitly present as bodiless rules in a binary program `BP`. -/
def binEdbFacts {S : Signature.{u, v, w}}
    (BP : BinaryProgram S) : Interpretation S :=
  Finset.univ.filter fun g : GroundAtom S ↦ ∃ r ∈ BP, r.body = ∅ ∧ r.head = g.toAtom

/-- Intensional head predicates of a binary program `BP` (heads of rules with nonempty body). -/
def binIdbPreds {S : Signature.{u, v, w}}
    (BP : BinaryProgram S) : Finset S.Pred :=
  (BP.filter fun r ↦ r.body.Nonempty).image fun r ↦ r.head.pred

/-- Relevant Herbrand base computed before grounding from a binary program `BP`. -/
def binRelevantBase {S : Signature.{u, v, w}}
    (BP : BinaryProgram S) : Interpretation S :=
  binEdbFacts BP ∪ Finset.univ.filter fun g : GroundAtom S ↦ g.pred ∈ binIdbPreds BP

/-- Membership characterization for `binRelevantBase BP`. -/
theorem mem_binRelevantBase_iff {S : Signature.{u, v, w}}
    {BP : BinaryProgram S} {g : GroundAtom S} :
    g ∈ binRelevantBase BP ↔
      (∃ r ∈ BP, r.body = ∅ ∧ r.head = g.toAtom) ∨
      (∃ r ∈ BP, r.body.Nonempty ∧ r.head.pred = g.pred) := by
  simp only [binRelevantBase, binEdbFacts, binIdbPreds, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

/-- If an atom has no variables, applying any valuation reconstructs it via `GroundAtom.toAtom`. -/
private theorem toAtom_applyOn_of_vars_eq_empty {S : Signature.{u, v, w}}
 {a : Atom S} {V : Finset S.Var}
    (ha : a.vars ⊆ V) (hvars : a.vars = ∅) (θ : Valuation S V) :
    (a.applyOn ha θ).toAtom = a := by
  have hg : a.IsGround := by
    rw [Atom.isGround_iff_not_hasVar]
    intro v hv
    have hmem : v ∈ a.vars := (Atom.mem_vars_iff a v).2 hv
    rw [hvars] at hmem
    exact Finset.notMem_empty v hmem
  obtain ⟨g, hga⟩ := GroundAtom.exists_toAtom_of_isGround hg
  subst hga
  rw [Atom.applyOn_toAtom]

/-- Instantiate a binary rule `r` by a valuation `θ` on its variables. -/
def groundInstance {S : Signature.{u, v, w}}
    (r : BinaryRule S) (θ : Valuation S r.toRule.vars) : GroundBinaryRule S where
  head := r.toRule.head.applyOn r.toRule.head_vars_subset θ
  body := r.toRule.body.attach.image fun a ↦ a.1.applyOn (r.toRule.body_vars_subset a.2) θ
  card_body_le := (Finset.card_image_le).trans
    (by rw [Finset.card_attach, BinaryRule.toRule_body]; exact r.card_body_le)

/-- Unrestricted (full) grounding of a binary program `BP`: every rule instantiated at every
valuation `θ : vars(r) → Const`. -/
def fullGnd {S : Signature.{u, v, w}}
    (BP : BinaryProgram S) : GroundBinaryProgram S :=
  BP.biUnion fun r ↦ Finset.univ.image (groundInstance r)

/-- Stage 2 compiler `C2.run`: keeps only relevant ground instances whose body atoms lie in
`binRelevantBase BP` and whose head does not occur in its own body (`\mathcal{G}(r)`). -/
def run {S : Signature.{u, v, w}}
    (BP : BinaryProgram S) : GroundBinaryProgram S :=
  (fullGnd BP).filter fun gr ↦
    (∀ b ∈ gr.body, b ∈ binRelevantBase BP) ∧ gr.head ∉ gr.body

/-- Stage 2 compiler with an explicit EDB `D`, emitting each EDB fact as a bodiless rule. -/
def runWithEDB {S : Signature.{u, v, w}}
    (BP : BinaryProgram S) (D : Interpretation S) : GroundBinaryProgram S :=
  run (BP ∪ edbBinaryRules D)

/-- The head of `groundInstance r θ`. -/
@[simp]
theorem groundInstance_head {S : Signature.{u, v, w}}
    (r : BinaryRule S) (θ : Valuation S r.toRule.vars) :
    (groundInstance r θ).head = r.toRule.head.applyOn r.toRule.head_vars_subset θ := by
  rfl

/-- Membership in the body of `groundInstance r θ`. -/
theorem mem_groundInstance_body_iff {S : Signature.{u, v, w}}
    {r : BinaryRule S} {θ : Valuation S r.toRule.vars} {g : GroundAtom S} :
    g ∈ (groundInstance r θ).body ↔
      ∃ a, ∃ ha : a ∈ r.toRule.body, a.applyOn (r.toRule.body_vars_subset ha) θ = g := by
  simp [groundInstance]

/-- Membership characterization for `C2.run BP`. -/
theorem mem_run_iff {S : Signature.{u, v, w}}
    {BP : BinaryProgram S} {gr : GroundBinaryRule S} :
    gr ∈ run BP ↔
      (∃ r ∈ BP, ∃ θ : Valuation S r.toRule.vars, groundInstance r θ = gr) ∧
      (∀ b ∈ gr.body, b ∈ binRelevantBase BP) ∧ gr.head ∉ gr.body := by
  simp [run, fullGnd]

/-- Membership characterization for `C2.runWithEDB BP D`. -/
theorem mem_runWithEDB_iff {S : Signature.{u, v, w}}
    {BP : BinaryProgram S} {D : Interpretation S} {gr : GroundBinaryRule S} :
    gr ∈ runWithEDB BP D ↔ gr ∈ run (BP ∪ edbBinaryRules D) :=
  Iff.rfl

/-- Every ground instance of a rule in `BP` has its head inside `binRelevantBase BP`. -/
theorem head_mem_binRelevantBase {S : Signature.{u, v, w}}
    {BP : BinaryProgram S} {gr : GroundBinaryRule S} (hgr : gr ∈ fullGnd BP) :
    gr.head ∈ binRelevantBase BP := by
  obtain ⟨r, hr, hinst⟩ := Finset.mem_biUnion.1 hgr
  obtain ⟨θ, _, rfl⟩ := Finset.mem_image.1 hinst
  by_cases hne : r.body.Nonempty
  · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    refine Finset.mem_image.2 ⟨r, Finset.mem_filter.2 ⟨hr, hne⟩, ?_⟩
    change r.head.pred = (r.toRule.head.applyOn r.toRule.head_vars_subset θ).pred
    rw [Atom.applyOn_pred, BinaryRule.toRule_head]
  · have hemp : r.body = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    have hvars : r.toRule.head.vars = ∅ := by
      have hsub := (safe_iff_vars_subset r.head r.body).1 r.safe
      rw [hemp, Finset.biUnion_empty, Finset.subset_empty] at hsub
      simpa [BinaryRule.toRule_head] using hsub
    refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, r, hr, hemp, ?_⟩)
    have heq := toAtom_applyOn_of_vars_eq_empty r.toRule.head_vars_subset hvars θ
    simpa [groundInstance, BinaryRule.toRule_head] using heq.symm

/-- Step (i) of Lemma 2: unrestricted grounding preserves models identically. -/
theorem isModel_fullGnd_iff {S : Signature.{u, v, w}}
    (BP : BinaryProgram S) (E I : Interpretation S) :
    IsModel (GroundBinaryProgram.toProgram (fullGnd BP)) E I ↔
      IsModel (BinaryProgram.toProgram BP) E I := by
  rw [GroundBinaryProgram.isModel_toProgram_iff, isModel_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h r hr
    obtain ⟨br, hbr, rfl⟩ := mem_toProgram_iff.1 hr
    rw [Rule.satisfies_iff]
    intro θ hbody
    have hmem : groundInstance br θ ∈ fullGnd BP :=
      Finset.mem_biUnion.2 ⟨br, hbr, Finset.mem_image.2 ⟨θ, Finset.mem_univ _, rfl⟩⟩
    have hsat := (GroundBinaryRule.satisfies_iff I (groundInstance br θ)).1 (h _ hmem)
    apply hsat
    intro b hb
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.1 hb
    exact hbody a ha
  · intro h gr hgr
    obtain ⟨br, hbr, hinst⟩ := Finset.mem_biUnion.1 hgr
    obtain ⟨θ, _, rfl⟩ := Finset.mem_image.1 hinst
    rw [GroundBinaryRule.satisfies_iff]
    intro hbody
    have hsat := (Rule.satisfies_iff I br.toRule).1
      (h br.toRule (mem_toProgram_iff.2 ⟨br, hbr, rfl⟩))
    apply hsat θ
    intro a ha
    exact hbody _ (Finset.mem_image.2 ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)

/-- Step (ii) of Lemma 2: on any interpretation `I ⊆ binRelevantBase BP`, the one-step closures
`I ∪ T(I)` of relevant grounding and full grounding agree identically. -/
theorem oneStep_closure_eq {S : Signature.{u, v, w}}
    (BP : BinaryProgram S) {I : Interpretation S} (hI : I ⊆ binRelevantBase BP) :
    I ∪ stepConsequence (GroundBinaryProgram.toProgram (run BP)) I =
      I ∪ stepConsequence (GroundBinaryProgram.toProgram (fullGnd BP)) I := by
  apply Finset.Subset.antisymm
  · intro g hg
    rcases Finset.mem_union.1 hg with hgI | hgStep
    · exact Finset.mem_union_left _ hgI
    · obtain ⟨r, hr, θ, hbody, rfl⟩ := mem_stepConsequence_iff.1 hgStep
      obtain ⟨gr, hgr, rfl⟩ := GroundBinaryProgram.mem_toProgram_iff.1 hr
      have hgrFull : gr ∈ fullGnd BP := (Finset.mem_filter.1 hgr).1
      exact Finset.mem_union_right _ (mem_stepConsequence_iff.2
        ⟨gr.toRule, GroundBinaryProgram.mem_toProgram_iff.2 ⟨gr, hgrFull, rfl⟩, θ, hbody, rfl⟩)
  · intro g hg
    rcases Finset.mem_union.1 hg with hgI | hgStep
    · exact Finset.mem_union_left _ hgI
    · obtain ⟨r, hr, θ, hbody, rfl⟩ := mem_stepConsequence_iff.1 hgStep
      obtain ⟨gr, hgr, rfl⟩ := GroundBinaryProgram.mem_toProgram_iff.1 hr
      have hhead : gr.toRule.head.applyOn gr.toRule.head_vars_subset θ = gr.head :=
        Atom.applyOn_toAtom gr.head _ θ
      have hbodyI : ∀ b ∈ gr.body, b ∈ I := by
        intro b hb
        have ha : b.toAtom ∈ gr.toRule.body := by
          rw [GroundBinaryRule.toRule_body]
          exact Finset.mem_image_of_mem _ hb
        have hb' := hbody b.toAtom ha
        rwa [Atom.applyOn_toAtom] at hb'
      by_cases hself : gr.head ∈ gr.body
      · rw [hhead]
        exact Finset.mem_union_left _ (hbodyI gr.head hself)
      · have hgrRun : gr ∈ run BP :=
          Finset.mem_filter.2 ⟨hgr, fun b hb ↦ hI (hbodyI b hb), hself⟩
        exact Finset.mem_union_right _ (mem_stepConsequence_iff.2
          ⟨gr.toRule, GroundBinaryProgram.mem_toProgram_iff.2 ⟨gr, hgrRun, rfl⟩, θ, hbody, rfl⟩)

/-- Lemma 2 (Grounding Correctness):
relevant grounding preserves the minimal Herbrand model on the full Herbrand base. -/
theorem correct {S : Signature.{u, v, w}}
    (BP : BinaryProgram S) :
    minimalModel (GroundBinaryProgram.toProgram (run BP)) ∅ =
      minimalModel (BinaryProgram.toProgram BP) ∅ := by
  -- First equate `BP` and `fullGnd BP`.
  have hfull : minimalModel (GroundBinaryProgram.toProgram (fullGnd BP)) ∅ =
      minimalModel (BinaryProgram.toProgram BP) ∅ := by
    ext g
    simp only [mem_minimalModel_iff, isModel_fullGnd_iff]
  rw [← hfull]
  apply Finset.Subset.antisymm
  · -- `run BP ⊆ fullGnd BP` implies `minimalModel (run BP) ∅ ⊆ minimalModel (fullGnd BP) ∅`.
    apply minimalModel_subset_of_isModel
    rw [GroundBinaryProgram.isModel_toProgram_iff]
    have hmod := (GroundBinaryProgram.isModel_toProgram_iff (fullGnd BP) ∅ _).1
      (isModel_minimalModel (GroundBinaryProgram.toProgram (fullGnd BP)) ∅)
    exact ⟨hmod.1, fun gr hgr ↦ hmod.2 gr (Finset.mem_filter.1 hgr).1⟩
  · -- Conversely, `M := minimalModel (run BP) ∅` lies in `binRelevantBase BP` and models
    -- `fullGnd BP`.
    set M := minimalModel (GroundBinaryProgram.toProgram (run BP)) ∅
    have hMsub : M ⊆ binRelevantBase BP := by
      apply minimalModel_subset_of_isModel
      rw [GroundBinaryProgram.isModel_toProgram_iff]
      refine ⟨Finset.empty_subset _, fun gr hgr ↦ ?_⟩
      rw [GroundBinaryRule.satisfies_iff]
      intro _
      exact head_mem_binRelevantBase (Finset.mem_filter.1 hgr).1
    apply minimalModel_subset_of_isModel
    rw [GroundBinaryProgram.isModel_toProgram_iff]
    refine ⟨Finset.empty_subset _, fun gr hgr ↦ ?_⟩
    rw [GroundBinaryRule.satisfies_iff]
    intro hbody
    by_cases hself : gr.head ∈ gr.body
    · exact hbody gr.head hself
    · have hgrRun : gr ∈ run BP :=
        Finset.mem_filter.2 ⟨hgr, fun b hb ↦ hMsub (hbody b hb), hself⟩
      have hmod := (GroundBinaryProgram.isModel_toProgram_iff (run BP) ∅ M).1
        (isModel_minimalModel (GroundBinaryProgram.toProgram (run BP)) ∅)
      exact (GroundBinaryRule.satisfies_iff M gr).1 (hmod.2 gr hgrRun) hbody

/-- Lemma 2 with explicit EDB `D` absorbed as bodiless ground rules:
the minimal model of `runWithEDB BP D` at empty EDB equals `minimalModel BP.toProgram D`. -/
theorem correct_edb_empty {S : Signature.{u, v, w}}
    (BP : BinaryProgram S) (D : Interpretation S) :
    minimalModel (GroundBinaryProgram.toProgram (runWithEDB BP D)) ∅ =
      minimalModel (BinaryProgram.toProgram BP) D := by
  rw [runWithEDB, correct, BinaryProgram.toProgram_union, edbBinaryRules_toProgram,
    minimalModel_edb_absorb]

/-- Lemma 2 with explicit EDB `D` retained on both sides:
`\Mod_{\mathcal{C}_2(P^{bin})}(\mathcal{D}) = \Mod_{P^{bin}}(\mathcal{D})`. -/
theorem correct_edb {S : Signature.{u, v, w}}
    (BP : BinaryProgram S) (D : Interpretation S) :
    minimalModel (GroundBinaryProgram.toProgram (runWithEDB BP D)) D =
      minimalModel (BinaryProgram.toProgram BP) D := by
  rw [← correct_edb_empty BP D]
  have hDsub : D ⊆ minimalModel (GroundBinaryProgram.toProgram (runWithEDB BP D)) ∅ := by
    rw [correct_edb_empty]
    exact ((isModel_iff _ _ _).1 (isModel_minimalModel (BinaryProgram.toProgram BP) D)).1
  apply Finset.Subset.antisymm
  · apply minimalModel_subset_of_isModel
    rw [isModel_iff]
    exact ⟨hDsub, ((isModel_iff _ _ _).1 (isModel_minimalModel _ ∅)).2⟩
  · apply minimalModel_subset_of_isModel
    rw [isModel_iff]
    exact ⟨Finset.empty_subset _, ((isModel_iff _ _ _).1 (isModel_minimalModel _ D)).2⟩

end C2

end Papers.arxiv_2608_04645
