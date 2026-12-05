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

public import Papers.arxiv_2608_04645.Datalog
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Stage 1: Binarization (`C1 : P → P^bin`)

Formalizes Stage 1 of the compiler from Section 3.1 and Appendix A of `arXiv:2608.04645`:
right-to-left folding of Datalog rules with more
than two body atoms into rules with at most two body atoms using fresh auxiliary predicates.

## Main definitions

* `BinaryRule`, `BinaryProgram`: safe Datalog rules and programs with at most two body atoms.
* `AuxSupply`: fuel-bounded supply of fresh auxiliary atoms with prescribed variable sets.
* `C1.excess`, `C1.restrictNonAux`: split budget and projection onto non-auxiliary predicates.
* `C1.binarizeOrdered`, `C1.run`: right-to-left rule binarization and Stage 1 compiler.

## Main results

* `C1.minimalModel_split`: single-split conservative extension lemma.
* `C1.correct`: Lemma 1 (Binarization Correctness).
-/

public section

namespace Papers.arxiv_2608_04645

universe u v w

/-- A safe definite Datalog rule with at most two body atoms. -/
@[ext]
structure BinaryRule (S : Signature.{u, v, w}) where
  /-- Head atom derived by the rule. -/
  head : Atom S
  /-- Finite set of at most two body atoms. -/
  body : Finset (Atom S)
  /-- Range-restriction: every head variable occurs in the body. -/
  safe : Safe head body
  /-- Body arity bound: at most two body atoms. -/
  card_body_le : body.card ≤ 2

/-- Decidable equality on binary rules. -/
instance instDecidableEqBinaryRule {S : Signature.{u, v, w}}
 :
    DecidableEq (BinaryRule S) := by
  intro r₁ r₂
  refine decidable_of_iff (r₁.head = r₂.head ∧ r₁.body = r₂.body) ?_
  constructor
  · rintro ⟨h₁, h₂⟩
    exact BinaryRule.ext h₁ h₂
  · intro h
    subst h
    exact ⟨rfl, rfl⟩

/-- Forget the body-size bound to view a `BinaryRule` as a `Rule`. -/
def BinaryRule.toRule {S : Signature.{u, v, w}} (r : BinaryRule S) : Rule S where
  head := r.head
  body := r.body
  safe := r.safe

/-- Viewing binary rules as general rules is injective. -/
theorem BinaryRule.toRule_injective {S : Signature.{u, v, w}} :
    Function.Injective (@BinaryRule.toRule S) := by
  intro r₁ r₂ h
  exact BinaryRule.ext (congrArg Rule.head h) (congrArg Rule.body h)

/-- The head of `r.toRule` is `r.head`. -/
@[simp]
theorem BinaryRule.toRule_head {S : Signature.{u, v, w}} (r : BinaryRule S) :
    r.toRule.head = r.head := by
  rfl

/-- The body of `r.toRule` is `r.body`. -/
@[simp]
theorem BinaryRule.toRule_body {S : Signature.{u, v, w}} (r : BinaryRule S) :
    r.toRule.body = r.body := by
  rfl

/-- A binary Datalog program is a finite set of binary rules. -/
abbrev BinaryProgram (S : Signature.{u, v, w}) := Finset (BinaryRule S)

/-- Embed a binary program as a general Datalog program. -/
def BinaryProgram.toProgram {S : Signature.{u, v, w}}
    (BP : BinaryProgram S) : Program S :=
  BP.image BinaryRule.toRule

/-- Membership in `BinaryProgram.toProgram BP`. -/
theorem mem_toProgram_iff {S : Signature.{u, v, w}}
    {BP : BinaryProgram S} {r : Rule S} :
    r ∈ BinaryProgram.toProgram BP ↔ ∃ br ∈ BP, br.toRule = r :=
  Finset.mem_image

/-- Embedding binary programs distributes over union. -/
theorem BinaryProgram.toProgram_union {S : Signature.{u, v, w}}
    (BP₁ BP₂ : BinaryProgram S) :
    BinaryProgram.toProgram (BP₁ ∪ BP₂) =
      BinaryProgram.toProgram BP₁ ∪ BinaryProgram.toProgram BP₂ :=
  Finset.image_union _ _

/-- Turn a ground atom into a bodiless binary fact rule. -/
def GroundAtom.toBinaryFact {S : Signature.{u, v, w}} (g : GroundAtom S) : BinaryRule S where
  head := g.toAtom
  body := ∅
  safe := g.safe_toAtom_empty
  card_body_le := by simp

/-- The head of `g.toBinaryFact` is `g.toAtom`. -/
@[simp]
theorem GroundAtom.toBinaryFact_head {S : Signature.{u, v, w}} (g : GroundAtom S) :
    g.toBinaryFact.head = g.toAtom := by
  rfl

/-- The body of `g.toBinaryFact` is empty. -/
@[simp]
theorem GroundAtom.toBinaryFact_body {S : Signature.{u, v, w}} (g : GroundAtom S) :
    g.toBinaryFact.body = ∅ := by
  rfl

/-- Viewing `g.toBinaryFact` as a `Rule` gives `g.toFact`. -/
@[simp]
theorem GroundAtom.toBinaryFact_toRule {S : Signature.{u, v, w}} (g : GroundAtom S) :
    g.toBinaryFact.toRule = g.toFact :=
  Rule.ext (by simp [GroundAtom.toBinaryFact]) (by simp [GroundAtom.toBinaryFact])

/-- Encode an EDB as bodiless binary fact rules. -/
def edbBinaryRules {S : Signature.{u, v, w}}
    (D : Interpretation S) : BinaryProgram S :=
  D.image GroundAtom.toBinaryFact

/-- Membership in `edbBinaryRules D`. -/
theorem mem_edbBinaryRules_iff {S : Signature.{u, v, w}}
    {D : Interpretation S} {r : BinaryRule S} :
    r ∈ edbBinaryRules D ↔ ∃ g ∈ D, g.toBinaryFact = r :=
  Finset.mem_image

/-- `edbBinaryRules` embeds into `edbRules`. -/
theorem edbBinaryRules_toProgram {S : Signature.{u, v, w}}
    (D : Interpretation S) :
    BinaryProgram.toProgram (edbBinaryRules D) = edbRules D := by
  ext r
  rw [mem_toProgram_iff, mem_edbRules_iff]
  simp only [edbBinaryRules, Finset.mem_image]
  constructor
  · rintro ⟨br, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨g, hg, g.toBinaryFact_toRule.symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g.toBinaryFact, ⟨g, hg, rfl⟩, g.toBinaryFact_toRule⟩

/-- A fuel-bounded supply of fresh auxiliary atoms: for each split index `c < K` and variable
set `V`, `atom c V` produces an auxiliary atom whose variables are precisely `V`, with distinct
split indices using distinct predicate symbols. -/
structure AuxSupply {S : Signature.{u, v, w}}
    (isAux : S.Pred → Bool) (K : ℕ) where
  /-- Fresh auxiliary atom for split index `c` carrying variables `V`. -/
  atom : ℕ → Finset S.Var → Atom S
  /-- The auxiliary atom carries exactly the requested variables `V`. -/
  vars_eq : ∀ c, c < K → ∀ V, (atom c V).vars = V
  /-- Every supplied atom uses an auxiliary predicate. -/
  is_aux : ∀ c, c < K → ∀ V, isAux (atom c V).pred = true
  /-- Distinct split indices produce distinct predicate symbols. -/
  pred_inj : ∀ c c', c < K → c' < K → ∀ V V',
    (atom c V).pred = (atom c' V').pred → c = c'

namespace C1

/-- The number of binarization splits needed for a program `P`: `∑ r ∈ P, (r.body.card - 2)`. -/
def excess {S : Signature.{u, v, w}} (P : Program S) : ℕ :=
  ∑ r ∈ P, (r.body.card - 2)

/-- The empty program requires zero binarization splits. -/
@[simp]
theorem excess_empty {S : Signature.{u, v, w}} : excess (∅ : Program S) = 0 := by
  simp [excess]

/-- A singleton program `{r}` requires `r.body.card - 2` binarization splits. -/
@[simp]
theorem excess_singleton {S : Signature.{u, v, w}} (r : Rule S) :
    excess ({r} : Program S) = r.body.card - 2 := by
  simp [excess]

/-- Inserting a fresh rule `r ∉ P` adds `r.body.card - 2` to `excess`. -/
theorem excess_insert {S : Signature.{u, v, w}}
 {r : Rule S} {P : Program S} (hr : r ∉ P) :
    excess (insert r P) = (r.body.card - 2) + excess P := by
  simp [excess, Finset.sum_insert hr]

/-- `excess` is additive on disjoint unions of programs. -/
theorem excess_union_of_disjoint {S : Signature.{u, v, w}}
 {P Q : Program S} (h : Disjoint P Q) :
    excess (P ∪ Q) = excess P + excess Q := by
  simp [excess, Finset.sum_union h]

/-- Fact-only EDB programs require zero binarization splits. -/
@[simp]
theorem excess_edbRules {S : Signature.{u, v, w}}
 (E : Interpretation S) :
    excess (edbRules E) = 0 := by
  unfold excess
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  obtain ⟨g, _, rfl⟩ := (mem_edbRules_iff (S := S)).1 hr
  simp

/-- Restrict an interpretation to non-auxiliary predicates. -/
def restrictNonAux {S : Signature.{u, v, w}}
    (isAux : S.Pred → Bool) (I : Interpretation S) : Interpretation S :=
  I.filter fun g ↦ isAux g.pred = false

/-- Membership in `restrictNonAux isAux I`. -/
@[simp]
theorem mem_restrictNonAux_iff {S : Signature.{u, v, w}}
    (isAux : S.Pred → Bool) (I : Interpretation S) (g : GroundAtom S) :
    g ∈ restrictNonAux isAux I ↔ g ∈ I ∧ isAux g.pred = false :=
  Finset.mem_filter

/-- Predicate freshness: `p` does not collide with any auxiliary atom at index `c' ≥ c`. -/
def FreshFrom {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K) (c : ℕ) (p : S.Pred) : Prop :=
  ∀ c', c ≤ c' → c' < K → ∀ V, p ≠ (supply.atom c' V).pred

/-- Every predicate in a rule avoids auxiliary predicates at index `≥ c`. -/
def RuleFreshFrom {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K) (c : ℕ) (r : Rule S) : Prop :=
  FreshFrom supply c r.head.pred ∧ ∀ a ∈ r.body, FreshFrom supply c a.pred

/-- A non-auxiliary predicate is fresh from any index `c`. -/
theorem freshFrom_of_nonAux {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K)
    {p : S.Pred} (hp : isAux p = false) (c : ℕ) :
    FreshFrom supply c p := by
  intro c' _ hc' V heq
  have htrue := supply.is_aux c' hc' V
  rw [← heq, hp] at htrue
  cases htrue

/-- Freshness is monotone in the counter `c`. -/
theorem FreshFrom.mono {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} {supply : AuxSupply isAux K}
    {c₁ c₂ : ℕ} {p : S.Pred} (h : FreshFrom supply c₁ p) (hle : c₁ ≤ c₂) :
    FreshFrom supply c₂ p :=
  fun c' hc' hcK V ↦ h c' (hle.trans hc') hcK V

/-- An auxiliary atom at index `c < K` is fresh from `c + 1`. -/
theorem freshFrom_succ_atom {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K)
    {c : ℕ} (hc : c < K) (V : Finset S.Var) :
    FreshFrom supply (c + 1) (supply.atom c V).pred := by
  intro c' hc' hc'K V' heq
  have hcc' := supply.pred_inj c c' hc hc'K V V' heq
  omega

/-- Variables carried by the auxiliary atom when splitting `{b₁, b₂}` off `rest`. -/
def splitVars {S : Signature.{u, v, w}}
    (head b₁ b₂ : Atom S) (rest : Finset (Atom S)) : Finset S.Var :=
  (b₁.vars ∪ b₂.vars) ∩ (head.vars ∪ rest.biUnion Atom.vars)

/-- Safety of the auxiliary rule `a_aux ← b₁, b₂`. -/
theorem safe_auxRule {S : Signature.{u, v, w}}
    {head b₁ b₂ a_aux : Atom S} {rest : Finset (Atom S)}
    (hvars : a_aux.vars = splitVars head b₁ b₂ rest) :
    Safe a_aux {b₁, b₂} := by
  rw [safe_iff_vars_subset, hvars]
  intro v hv
  have hmem : v ∈ b₁.vars ∪ b₂.vars := (Finset.mem_inter.1 hv).1
  rw [Finset.biUnion_insert, Finset.singleton_biUnion]
  exact hmem

/-- Safety of the reduced rule `head ← insert a_aux rest`. -/
theorem safe_remRule {S : Signature.{u, v, w}}
    {head b₁ b₂ a_aux : Atom S} {rest : Finset (Atom S)}
    (hsafe : Safe head (insert b₁ (insert b₂ rest)))
    (hvars : a_aux.vars = splitVars head b₁ b₂ rest) :
    Safe head (insert a_aux rest) := by
  rw [safe_iff_vars_subset] at hsafe ⊢
  intro v hv
  have hbody := hsafe hv
  rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.mem_union, Finset.mem_union] at hbody
  rw [Finset.biUnion_insert, Finset.mem_union]
  rcases hbody with hb1 | hb2 | hrest
  · left
    rw [hvars]
    exact Finset.mem_inter.2
      ⟨Finset.mem_union_left _ hb1, Finset.mem_union_left _ hv⟩
  · left
    rw [hvars]
    exact Finset.mem_inter.2
      ⟨Finset.mem_union_right _ hb2, Finset.mem_union_left _ hv⟩
  · exact Or.inr hrest

/-- Single-split conservative extension lemma: splitting two body atoms `{b₁, b₂}` of a rule `r`
into a fresh auxiliary atom `a_aux` carrying `splitVars r.head b₁ b₂ rest` preserves the minimal
Herbrand model on all predicates other than `a_aux.pred`. -/
theorem minimalModel_split {S : Signature.{u, v, w}}
    (E : Interpretation S) (Bg : Program S)
    (head b₁ b₂ a_aux : Atom S) (rest : Finset (Atom S))
    (hsafe : Safe head (insert b₁ (insert b₂ rest)))
    (hvars : a_aux.vars = splitVars head b₁ b₂ rest)
    (hE : ∀ g ∈ E, g.pred ≠ a_aux.pred)
    (hBg : ∀ ρ ∈ Bg, ρ.head.pred ≠ a_aux.pred ∧ ∀ a ∈ ρ.body, a.pred ≠ a_aux.pred)
    (hhead : head.pred ≠ a_aux.pred)
    (hb₁ : b₁.pred ≠ a_aux.pred) (hb₂ : b₂.pred ≠ a_aux.pred)
    (hrest : ∀ a ∈ rest, a.pred ≠ a_aux.pred) :
    let rOrig : Rule S := ⟨head, insert b₁ (insert b₂ rest), hsafe⟩
    let rAux : Rule S := ⟨a_aux, {b₁, b₂}, safe_auxRule hvars⟩
    let rRem : Rule S := ⟨head, insert a_aux rest, safe_remRule hsafe hvars⟩
    (minimalModel (insert rAux (insert rRem Bg)) E).filter (fun g ↦ g.pred ≠ a_aux.pred) =
      minimalModel (insert rOrig Bg) E := by
  intro rOrig rAux rRem
  set Q : Program S := insert rOrig Bg
  set Q' : Program S := insert rAux (insert rRem Bg)
  set M : Interpretation S := minimalModel Q E
  set M' : Interpretation S := minimalModel Q' E
  have hQfresh : ∀ ρ ∈ Q, ρ.head.pred ≠ a_aux.pred ∧ ∀ a ∈ ρ.body, a.pred ≠ a_aux.pred := by
    intro ρ hρ
    rcases Finset.mem_insert.1 hρ with rfl | hρBg
    · refine ⟨hhead, fun a ha ↦ ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha'
      · exact hb₁
      · rcases Finset.mem_insert.1 ha' with rfl | ha''
        · exact hb₂
        · exact hrest a ha''
    · exact hBg ρ hρBg
  -- Every atom in `M` avoids `a_aux.pred`.
  have hMfresh : ∀ g ∈ M, g.pred ≠ a_aux.pred := by
    have hmod : IsModel Q E (Finset.univ.filter fun g : GroundAtom S ↦ g.pred ≠ a_aux.pred) := by
      rw [isModel_iff]
      refine ⟨fun g hg ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hE g hg⟩, ?_⟩
      intro ρ hρ
      rw [Rule.satisfies_iff]
      intro θ _
      exact Finset.mem_filter.2
        ⟨Finset.mem_univ _, by rw [Atom.applyOn_pred]; exact (hQfresh ρ hρ).1⟩
    intro g hg
    exact (Finset.mem_filter.1 (minimalModel_subset_of_isModel hmod hg)).2
  -- Variable inclusions between `rAux`, `rRem`, and `rOrig`.
  have hrAux_vars : rAux.vars = b₁.vars ∪ b₂.vars := by
    rw [Rule.vars_eq_body_vars]
    change ({b₁, b₂} : Finset (Atom S)).biUnion Atom.vars = _
    rw [Finset.biUnion_insert, Finset.singleton_biUnion]
  have hrOrig_vars : rOrig.vars = b₁.vars ∪ b₂.vars ∪ rest.biUnion Atom.vars := by
    rw [Rule.vars_eq_body_vars]
    change (insert b₁ (insert b₂ rest)).biUnion Atom.vars = _
    rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_assoc]
  have hrAux_sub : rAux.vars ⊆ rOrig.vars := by
    rw [hrAux_vars, hrOrig_vars]
    exact Finset.subset_union_left
  have hrRem_sub : rRem.vars ⊆ rOrig.vars := by
    rw [Rule.vars_eq_body_vars]
    change (insert a_aux rest).biUnion Atom.vars ⊆ rOrig.vars
    rw [Finset.biUnion_insert, hvars, hrOrig_vars]
    intro v hv
    rcases Finset.mem_union.1 hv with hsplit | hrv
    · exact Finset.mem_union_left _ (Finset.mem_inter.1 hsplit).1
    · exact Finset.mem_union_right _ hrv
  apply Finset.Subset.antisymm
  · -- Direction 1: `M'.filter (·.pred ≠ a_aux.pred) ⊆ M`.
    let auxAtoms : Interpretation S :=
      Finset.univ.filter fun g : GroundAtom S ↦
        g.pred = a_aux.pred ∧
          ∃ θ : Valuation S rAux.vars,
            (∀ a (ha : a ∈ rAux.body), a.applyOn (rAux.body_vars_subset ha) θ ∈ M) ∧
              rAux.head.applyOn rAux.head_vars_subset θ = g
    let Mext : Interpretation S := M ∪ auxAtoms
    have hMext_model : IsModel Q' E Mext := by
      rw [isModel_iff]
      refine ⟨((isModel_iff Q E M).1 (isModel_minimalModel Q E)).1.trans Finset.subset_union_left,
        ?_⟩
      intro ρ hρ
      rw [Rule.satisfies_iff]
      intro θ hbody
      rcases Finset.mem_insert.1 hρ with rfl | hρ'
      · -- Case `ρ = rAux`.
        have hbodyM : ∀ a (ha : a ∈ rAux.body), a.applyOn (rAux.body_vars_subset ha) θ ∈ M := by
          intro a ha
          have haMext := hbody a ha
          rcases Finset.mem_union.1 haMext with haM | haAux
          · exact haM
          · exfalso
            have hp : (a.applyOn (rAux.body_vars_subset ha) θ).pred = a_aux.pred :=
              (Finset.mem_filter.1 haAux).2.1
            rw [Atom.applyOn_pred] at hp
            rcases Finset.mem_insert.1 ha with ha1 | ha2
            · rw [ha1] at hp
              exact hb₁ hp
            · rw [Finset.mem_singleton] at ha2
              rw [ha2] at hp
              exact hb₂ hp
        exact Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, Atom.applyOn_pred _ _ _, θ, hbodyM, rfl⟩)
      · rcases Finset.mem_insert.1 hρ' with rfl | hρBg
        · -- Case `ρ = rRem`: glue `θ` with witness `θAux` from `auxAtoms`.
          have hauxMem : a_aux.applyOn (rRem.body_vars_subset (Finset.mem_insert_self _ _)) θ ∈
              Mext :=
            hbody a_aux (Finset.mem_insert_self _ _)
          have hauxAtom : a_aux.applyOn (rRem.body_vars_subset (Finset.mem_insert_self _ _)) θ ∈
              auxAtoms := by
            rcases Finset.mem_union.1 hauxMem with hM | hA
            · exfalso
              exact hMfresh _ hM (Atom.applyOn_pred _ _ _)
            · exact hA
          obtain ⟨_, θAux, hAuxBody, hAuxEq⟩ := (Finset.mem_filter.1 hauxAtom).2
          have hagree : ∀ v (hv : v ∈ a_aux.vars),
              θAux ⟨v, rAux.head_vars_subset hv⟩ =
                θ ⟨v, rRem.body_vars_subset (Finset.mem_insert_self _ _) hv⟩ :=
            Atom.applyOn_eq_imp_val_eq rAux.head_vars_subset
              (rRem.body_vars_subset (Finset.mem_insert_self _ _)) θAux θ hAuxEq
          let θFull : Valuation S rOrig.vars := fun ⟨v, hv⟩ ↦
            if hvAux : v ∈ rAux.vars then θAux ⟨v, hvAux⟩
            else
              θ ⟨v, by
                have hv' : v ∈ rest.biUnion Atom.vars := by
                  rw [hrOrig_vars] at hv
                  rw [hrAux_vars] at hvAux
                  rcases Finset.mem_union.1 hv with h1 | h2
                  · exact False.elim (hvAux h1)
                  · exact h2
                obtain ⟨a, haRest, hva⟩ := Finset.mem_biUnion.1 hv'
                exact rRem.body_vars_subset (Finset.mem_insert_of_mem haRest) hva⟩
          have hFull_eq_Aux : ∀ v (hv : v ∈ rAux.vars),
              θFull ⟨v, hrAux_sub hv⟩ = θAux ⟨v, hv⟩ := by
            intro v hv
            simp [θFull, hv]
          have hFull_eq_Rem : ∀ v (hv : v ∈ head.vars ∪ rest.biUnion Atom.vars),
              ∀ (hvO : v ∈ rOrig.vars) (hvR : v ∈ rRem.vars),
                θFull ⟨v, hvO⟩ = θ ⟨v, hvR⟩ := by
            intro v hv hvO hvR
            by_cases hvAux : v ∈ rAux.vars
            · have hvSplit : v ∈ a_aux.vars := by
                rw [hvars, splitVars]
                rw [hrAux_vars] at hvAux
                exact Finset.mem_inter.2 ⟨hvAux, hv⟩
              simp only [θFull, hvAux, ↓reduceDIte]
              exact hagree v hvSplit
            · simp only [θFull, hvAux, ↓reduceDIte]
          have hOrigBody : ∀ a (ha : a ∈ rOrig.body),
              a.applyOn (rOrig.body_vars_subset ha) θFull ∈ M := by
            intro a ha
            rcases Finset.mem_insert.1 ha with ha1 | ha'
            · subst a
              have heq : b₁.applyOn (rOrig.body_vars_subset ha) θFull =
                  b₁.applyOn (rAux.body_vars_subset (Finset.mem_insert_self _ _)) θAux := by
                apply Atom.applyOn_congr
                intro v hv
                exact hFull_eq_Aux v (rAux.body_vars_subset (Finset.mem_insert_self _ _) hv)
              rw [heq]
              exact hAuxBody b₁ (Finset.mem_insert_self _ _)
            · rcases Finset.mem_insert.1 ha' with ha2 | haRest
              · subst a
                have heq : b₂.applyOn (rOrig.body_vars_subset ha) θFull =
                    b₂.applyOn (rAux.body_vars_subset
                      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) θAux := by
                  apply Atom.applyOn_congr
                  intro v hv
                  exact hFull_eq_Aux v
                    (rAux.body_vars_subset
                      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hv)
                rw [heq]
                exact hAuxBody b₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              · have haRem : a ∈ rRem.body := Finset.mem_insert_of_mem haRest
                have haMext := hbody a haRem
                have haM : a.applyOn (rRem.body_vars_subset haRem) θ ∈ M := by
                  rcases Finset.mem_union.1 haMext with hM | hA
                  · exact hM
                  · exfalso
                    have hp := (Finset.mem_filter.1 hA).2.1
                    rw [Atom.applyOn_pred] at hp
                    exact hrest a haRest hp
                have heq : a.applyOn (rOrig.body_vars_subset ha) θFull =
                    a.applyOn (rRem.body_vars_subset haRem) θ := by
                  apply Atom.applyOn_congr
                  intro v hv
                  exact hFull_eq_Rem v
                    (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, haRest, hv⟩))
                    (rOrig.body_vars_subset ha hv) (rRem.body_vars_subset haRem hv)
                rw [heq]
                exact haM
          have hHeadM : rOrig.head.applyOn rOrig.head_vars_subset θFull ∈ M :=
            ((Rule.satisfies_iff M rOrig).1
              (((isModel_iff Q E M).1 (isModel_minimalModel Q E)).2 rOrig
                (Finset.mem_insert_self _ _))) θFull hOrigBody
          have hHeadEq : rRem.head.applyOn rRem.head_vars_subset θ =
              rOrig.head.applyOn rOrig.head_vars_subset θFull := by
            apply Atom.applyOn_congr
            intro v hv
            exact (hFull_eq_Rem v (Finset.mem_union_left _ hv)
              (rOrig.head_vars_subset hv) (rRem.head_vars_subset hv)).symm
          rw [hHeadEq]
          exact Finset.mem_union_left _ hHeadM
        · -- Case `ρ ∈ Bg`.
          have hbodyM : ∀ a (ha : a ∈ ρ.body), a.applyOn (ρ.body_vars_subset ha) θ ∈ M := by
            intro a ha
            rcases Finset.mem_union.1 (hbody a ha) with haM | haAux
            · exact haM
            · exfalso
              have hp := (Finset.mem_filter.1 haAux).2.1
              rw [Atom.applyOn_pred] at hp
              exact (hBg ρ hρBg).2 a ha hp
          exact Finset.mem_union_left _
            (((Rule.satisfies_iff M ρ).1
              (((isModel_iff Q E M).1 (isModel_minimalModel Q E)).2 ρ
                (Finset.mem_insert_of_mem hρBg))) θ hbodyM)
    intro g hg
    obtain ⟨hgM', hgp⟩ := Finset.mem_filter.1 hg
    have hgMext := minimalModel_subset_of_isModel hMext_model hgM'
    rcases Finset.mem_union.1 hgMext with hgM | hgAux
    · exact hgM
    · exact False.elim (hgp (Finset.mem_filter.1 hgAux).2.1)
  · -- Direction 2: `M ⊆ M'.filter (·.pred ≠ a_aux.pred)`.
    let M₀ : Interpretation S := M'.filter fun g ↦ g.pred ≠ a_aux.pred
    have hM₀_model : IsModel Q E M₀ := by
      rw [isModel_iff]
      refine ⟨fun g hg ↦ Finset.mem_filter.2
        ⟨((isModel_iff Q' E M').1 (isModel_minimalModel Q' E)).1 hg, hE g hg⟩, ?_⟩
      intro ρ hρ
      rw [Rule.satisfies_iff]
      intro θ hbody
      rcases Finset.mem_insert.1 hρ with rfl | hρBg
      · -- Case `ρ = rOrig`: fire `rAux` then `rRem` in `M'`.
        have hbodyM' : ∀ a (ha : a ∈ rOrig.body), a.applyOn (rOrig.body_vars_subset ha) θ ∈ M' :=
          fun a ha ↦ (Finset.mem_filter.1 (hbody a ha)).1
        let θAux : Valuation S rAux.vars := fun v ↦ θ ⟨v.1, hrAux_sub v.2⟩
        have hAuxFire : rAux.head.applyOn rAux.head_vars_subset θAux ∈ M' := by
          apply ((Rule.satisfies_iff M' rAux).1
            (((isModel_iff Q' E M').1 (isModel_minimalModel Q' E)).2 rAux
              (Finset.mem_insert_self _ _))) θAux
          intro a ha
          rcases Finset.mem_insert.1 ha with ha1 | ha'
          · subst a
            have heq : b₁.applyOn (rAux.body_vars_subset ha) θAux =
                b₁.applyOn (rOrig.body_vars_subset (Finset.mem_insert_self _ _)) θ :=
              Atom.applyOn_congr _ _ _ _ fun _ _ ↦ rfl
            rw [heq]
            exact hbodyM' b₁ (Finset.mem_insert_self _ _)
          · rw [Finset.mem_singleton] at ha'
            subst a
            have haO : b₂ ∈ rOrig.body := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            have heq : b₂.applyOn (rAux.body_vars_subset ha) θAux =
                b₂.applyOn (rOrig.body_vars_subset haO) θ :=
              Atom.applyOn_congr _ _ _ _ fun _ _ ↦ rfl
            rw [heq]
            exact hbodyM' b₂ haO
        let θRem : Valuation S rRem.vars := fun v ↦ θ ⟨v.1, hrRem_sub v.2⟩
        have hRemFire : rRem.head.applyOn rRem.head_vars_subset θRem ∈ M' := by
          apply ((Rule.satisfies_iff M' rRem).1
            (((isModel_iff Q' E M').1 (isModel_minimalModel Q' E)).2 rRem
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))) θRem
          intro a ha
          rcases Finset.mem_insert.1 ha with ha1 | haRest
          · subst a
            have heq : a_aux.applyOn (rRem.body_vars_subset ha) θRem =
                rAux.head.applyOn rAux.head_vars_subset θAux :=
              Atom.applyOn_congr _ _ _ _ fun _ _ ↦ rfl
            rw [heq]
            exact hAuxFire
          · have haO : a ∈ rOrig.body :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haRest)
            have heq : a.applyOn (rRem.body_vars_subset ha) θRem =
                a.applyOn (rOrig.body_vars_subset haO) θ :=
              Atom.applyOn_congr _ _ _ _ fun _ _ ↦ rfl
            rw [heq]
            exact hbodyM' a haO
        have hHeadEq : rOrig.head.applyOn rOrig.head_vars_subset θ =
            rRem.head.applyOn rRem.head_vars_subset θRem :=
          Atom.applyOn_congr _ _ _ _ fun _ _ ↦ rfl
        rw [hHeadEq]
        exact Finset.mem_filter.2 ⟨hRemFire, by rw [Atom.applyOn_pred]; exact hhead⟩
      · -- Case `ρ ∈ Bg`.
        have hfire := ((Rule.satisfies_iff M' ρ).1
          (((isModel_iff Q' E M').1 (isModel_minimalModel Q' E)).2 ρ
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hρBg)))) θ
          (fun a ha ↦ (Finset.mem_filter.1 (hbody a ha)).1)
        exact Finset.mem_filter.2 ⟨hfire, by rw [Atom.applyOn_pred]; exact (hBg ρ hρBg).1⟩
    exact minimalModel_subset_of_isModel hM₀_model

/-- Filtering out an auxiliary predicate leaves `restrictNonAux` unchanged. -/
theorem restrictNonAux_filter_ne {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {p : S.Pred} (hp : isAux p = true) (I : Interpretation S) :
    restrictNonAux isAux (I.filter fun g ↦ g.pred ≠ p) = restrictNonAux isAux I := by
  ext g
  simp only [restrictNonAux, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hg, _⟩, hna⟩
    exact ⟨hg, hna⟩
  · rintro ⟨hg, hna⟩
    refine ⟨⟨hg, ?_⟩, hna⟩
    intro heq
    rw [heq, hp] at hna
    cases hna

/-- Computable right-to-left binarization of a rule whose body is given in reverse order
`revBody` (so the head of `revBody` is the rightmost body atom `b_n`). Returns the emitted
binary rules and the next fresh auxiliary index. -/
def binarizeRevList {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K)
    (head : Atom S) :
    (revBody : List (Atom S)) → (c : ℕ) →
    Safe head revBody.toFinset →
    c + (revBody.length - 2) ≤ K →
    List (BinaryRule S) × ℕ
  | [], c, hsafe, _ =>
      ([⟨head, ∅, by simpa using hsafe, by simp⟩], c)
  | [b₁], c, hsafe, _ =>
      ([⟨head, {b₁}, by simpa using hsafe, by simp⟩], c)
  | [b₂, b₁], c, hsafe, _ =>
      ([⟨head, {b₂, b₁}, by simpa using hsafe, Finset.card_le_two⟩], c)
  | bLast :: bPrev :: bNext :: rest, c, hsafe, hc =>
      let tailFin : Finset (Atom S) := (bNext :: rest).toFinset
      let V : Finset S.Var := splitVars head bLast bPrev tailFin
      let aAux : Atom S := supply.atom c V
      have hcK : c < K := by simp only [List.length_cons] at hc; omega
      have hvars : aAux.vars = V := supply.vars_eq c hcK V
      let rAux : BinaryRule S :=
        ⟨aAux, {bLast, bPrev}, safe_auxRule hvars, Finset.card_le_two⟩
      have hsafe' : Safe head (aAux :: bNext :: rest).toFinset := by
        have hsafe_ins : Safe head (insert bLast (insert bPrev tailFin)) := by
          simpa [tailFin] using hsafe
        simpa [tailFin] using safe_remRule hsafe_ins hvars
      have hc' : (c + 1) + ((aAux :: bNext :: rest).length - 2) ≤ K := by
        simp only [List.length_cons] at hc ⊢
        omega
      let res := binarizeRevList supply head (aAux :: bNext :: rest) (c + 1) hsafe' hc'
      (rAux :: res.1, res.2)
termination_by revBody => revBody.length

/-- Right-to-left binarization of a rule with body atoms listed left-to-right `[b₁, ..., b_n]`.
This directly implements the fold of Section 3.1 (`\mathcal{B}(r)`). -/
def binarizeOrdered {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K)
    (head : Atom S) (body : List (Atom S)) (c : ℕ)
    (hsafe : Safe head body.toFinset)
    (hc : c + (body.length - 2) ≤ K) :
    List (BinaryRule S) × ℕ :=
  binarizeRevList supply head body.reverse c
    (by simpa [List.toFinset_reverse] using hsafe)
    (by simpa [List.length_reverse] using hc)

/-- Explicit 3-rule expansion of `binarizeOrdered` on a 4-body-atom rule
`head ← b₁, b₂, b₃, b₄` (Section 3.1): emits `Aux₁(V₁) ← b₃, b₄`,
`Aux₂(V₂) ← b₂, Aux₁(V₁)`, and `head ← b₁, Aux₂(V₂)`, advancing the counter by `2`. -/
theorem binarizeOrdered_four {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K)
    (head b₁ b₂ b₃ b₄ : Atom S) (c : ℕ)
    (hsafe : Safe head ([b₁, b₂, b₃, b₄] : List (Atom S)).toFinset)
    (hc : c + (([b₁, b₂, b₃, b₄] : List (Atom S)).length - 2) ≤ K) :
    let V₁ := (b₃.vars ∪ b₄.vars) ∩ (head.vars ∪ (b₁.vars ∪ b₂.vars))
    let a₁ := supply.atom c V₁
    let V₂ := (b₂.vars ∪ a₁.vars) ∩ (head.vars ∪ b₁.vars)
    let a₂ := supply.atom (c + 1) V₂
    let res := binarizeOrdered supply head [b₁, b₂, b₃, b₄] c hsafe hc
    res.1.length = 3 ∧ res.2 = c + 2 ∧
    (res.1.map fun br ↦ br.head) = [a₁, a₂, head] ∧
    (res.1.map fun br ↦ br.body) = [{b₄, b₃}, {a₁, b₂}, {a₂, b₁}] := by
  dsimp only [binarizeOrdered]
  have hrev : ([b₁, b₂, b₃, b₄] : List (Atom S)).reverse = [b₄, b₃, b₂, b₁] := rfl
  simp only [hrev]
  rw [binarizeRevList]
  dsimp only
  rw [binarizeRevList]
  dsimp only
  rw [binarizeRevList]
  dsimp only
  have hV1 : splitVars head b₄ b₃ ([b₂, b₁] : List (Atom S)).toFinset =
      (b₃.vars ∪ b₄.vars) ∩ (head.vars ∪ (b₁.vars ∪ b₂.vars)) := by
    simp only [splitVars, List.toFinset_cons, List.toFinset_nil, Finset.biUnion_insert,
      Finset.biUnion_empty, Finset.union_empty]
    ext v
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hV2 : ∀ a₁ : Atom S,
      splitVars head a₁ b₂ ([b₁] : List (Atom S)).toFinset =
        (b₂.vars ∪ a₁.vars) ∩ (head.vars ∪ b₁.vars) := by
    intro a₁
    simp only [splitVars, List.toFinset_cons, List.toFinset_nil, Finset.biUnion_insert,
      Finset.biUnion_empty, Finset.union_empty]
    ext v
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, hV1, hV2,
    and_self]

/-- Exact counter advance of `binarizeRevList`: consumes `revBody.length - 2` fresh names. -/
theorem binarizeRevList_snd {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K)
    (head : Atom S) (revBody : List (Atom S)) (c : ℕ)
    (hsafe : Safe head revBody.toFinset) (hc : c + (revBody.length - 2) ≤ K) :
    (binarizeRevList supply head revBody c hsafe hc).2 = c + (revBody.length - 2) := by
  match revBody with
  | [] => simp [binarizeRevList]
  | [b₁] => simp [binarizeRevList]
  | [b₂, b₁] => simp [binarizeRevList]
  | bLast :: bPrev :: bNext :: rest =>
    rw [binarizeRevList]
    dsimp only
    rw [binarizeRevList_snd]
    simp only [List.length_cons]
    omega
termination_by revBody.length

/-- Freshness preservation for every binary rule emitted by `binarizeRevList`. -/
theorem binarizeRevList_fresh {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K)
    (head : Atom S) (revBody : List (Atom S)) (c : ℕ)
    (hsafe : Safe head revBody.toFinset) (hc : c + (revBody.length - 2) ≤ K)
    (hhead : FreshFrom supply c head.pred)
    (hbody : ∀ a ∈ revBody, FreshFrom supply c a.pred) :
    ∀ br ∈ (binarizeRevList supply head revBody c hsafe hc).1,
      RuleFreshFrom supply (c + (revBody.length - 2)) br.toRule := by
  match revBody with
  | [] =>
    intro br hbr
    simp only [binarizeRevList, List.mem_singleton] at hbr
    subst hbr
    exact ⟨hhead, fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩
  | [b₁] =>
    intro br hbr
    simp only [binarizeRevList, List.mem_singleton] at hbr
    subst hbr
    refine ⟨hhead, fun a ha ↦ ?_⟩
    rw [BinaryRule.toRule_body, Finset.mem_singleton] at ha
    subst a
    exact hbody b₁ List.mem_cons_self
  | [b₂, b₁] =>
    intro br hbr
    simp only [binarizeRevList, List.mem_singleton] at hbr
    subst hbr
    refine ⟨hhead, fun a ha ↦ ?_⟩
    rw [BinaryRule.toRule_body] at ha
    rcases Finset.mem_insert.1 ha with ha2 | ha'
    · subst a
      exact hbody b₂ List.mem_cons_self
    · rw [Finset.mem_singleton] at ha'
      subst a
      exact hbody b₁ (List.mem_cons_of_mem _ List.mem_cons_self)
  | bLast :: bPrev :: bNext :: rest =>
    rw [binarizeRevList]
    dsimp only
    intro br hbr
    have hcK : c < K := by simp only [List.length_cons] at hc; omega
    have hstep : c + 1 + ((supply.atom c (splitVars head bLast bPrev (bNext :: rest).toFinset) ::
        bNext :: rest).length - 2) = c + ((bLast :: bPrev :: bNext :: rest).length - 2) := by
      simp only [List.length_cons]; omega
    rcases List.mem_cons.1 hbr with rfl | hbr'
    · refine ⟨(freshFrom_succ_atom supply hcK _).mono (by simp only [List.length_cons]; omega), ?_⟩
      intro a ha
      rw [BinaryRule.toRule_body] at ha
      rcases Finset.mem_insert.1 ha with haL | ha'
      · subst a
        exact (hbody bLast List.mem_cons_self).mono (by omega)
      · rw [Finset.mem_singleton] at ha'
        subst a
        exact (hbody bPrev (List.mem_cons_of_mem _ List.mem_cons_self)).mono (by omega)
    · rw [← hstep]
      apply binarizeRevList_fresh supply head _ (c + 1) _ _
        (hhead.mono (Nat.le_succ c)) _ br hbr'
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact freshFrom_succ_atom supply hcK _
      · exact (hbody a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha'))).mono
          (Nat.le_succ c)
termination_by revBody.length

/-- Semantic preservation for `binarizeRevList`: replacing a single rule in a background
program `Bg` with its binarized rules preserves `restrictNonAux isAux (minimalModel _ E)`. -/
theorem binarizeRevList_correct {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K)
    (E : Interpretation S) (hE : ∀ g ∈ E, isAux g.pred = false)
    (head : Atom S) (revBody : List (Atom S)) (c : ℕ)
    (hsafe : Safe head revBody.toFinset) (hc : c + (revBody.length - 2) ≤ K)
    (Bg : Program S)
    (hBg : ∀ ρ ∈ Bg, RuleFreshFrom supply c ρ)
    (hhead : FreshFrom supply c head.pred)
    (hbody : ∀ a ∈ revBody, FreshFrom supply c a.pred) :
    restrictNonAux isAux
      (minimalModel
        (BinaryProgram.toProgram (binarizeRevList supply head revBody c hsafe hc).1.toFinset ∪ Bg)
        E) =
      restrictNonAux isAux (minimalModel (insert ⟨head, revBody.toFinset, hsafe⟩ Bg) E) := by
  match revBody with
  | [] =>
    have hEq : BinaryProgram.toProgram (binarizeRevList supply head [] c hsafe hc).1.toFinset ∪ Bg =
        insert ⟨head, [].toFinset, hsafe⟩ Bg := by
      ext ρ
      simp [binarizeRevList, BinaryProgram.toProgram, BinaryRule.toRule]
    rw [hEq]
  | [b₁] =>
    have hEq : BinaryProgram.toProgram (binarizeRevList supply head [b₁] c hsafe hc).1.toFinset ∪
        Bg = insert ⟨head, [b₁].toFinset, hsafe⟩ Bg := by
      ext ρ
      simp [binarizeRevList, BinaryProgram.toProgram, BinaryRule.toRule]
    rw [hEq]
  | [b₂, b₁] =>
    have hEq : BinaryProgram.toProgram
        (binarizeRevList supply head [b₂, b₁] c hsafe hc).1.toFinset ∪ Bg =
        insert ⟨head, [b₂, b₁].toFinset, hsafe⟩ Bg := by
      ext ρ
      simp [binarizeRevList, BinaryProgram.toProgram, BinaryRule.toRule]
    rw [hEq]
  | bLast :: bPrev :: bNext :: rest =>
    rw [binarizeRevList]
    dsimp only
    set tailFin : Finset (Atom S) := (bNext :: rest).toFinset
    set V : Finset S.Var := splitVars head bLast bPrev tailFin
    set aAux : Atom S := supply.atom c V
    have hcK : c < K := by simp only [List.length_cons] at hc; omega
    have hvars : aAux.vars = V := supply.vars_eq c hcK V
    set rAuxB : BinaryRule S :=
      ⟨aAux, {bLast, bPrev}, safe_auxRule hvars, Finset.card_le_two⟩
    have hsafeIns : Safe head (insert bLast (insert bPrev tailFin)) := by
      simpa [tailFin] using hsafe
    have hsafe' : Safe head (aAux :: bNext :: rest).toFinset := by
      simpa [tailFin] using safe_remRule hsafeIns hvars
    have hc' : (c + 1) + ((aAux :: bNext :: rest).length - 2) ≤ K := by
      simp only [List.length_cons] at hc ⊢
      omega
    set res := binarizeRevList supply head (aAux :: bNext :: rest) (c + 1) hsafe' hc'
    have hprogEq :
        BinaryProgram.toProgram (rAuxB :: res.1).toFinset ∪ Bg =
          BinaryProgram.toProgram res.1.toFinset ∪ insert rAuxB.toRule Bg := by
      ext ρ
      simp only [List.toFinset_cons, BinaryProgram.toProgram, Finset.image_insert,
        Finset.mem_union, Finset.mem_insert]
      tauto
    rw [hprogEq]
    have hBg' : ∀ ρ ∈ insert rAuxB.toRule Bg, RuleFreshFrom supply (c + 1) ρ := by
      intro ρ hρ
      rcases Finset.mem_insert.1 hρ with rfl | hρBg
      · refine ⟨freshFrom_succ_atom supply hcK V, fun a ha ↦ ?_⟩
        rw [BinaryRule.toRule_body] at ha
        rcases Finset.mem_insert.1 ha with haL | ha'
        · subst a
          exact (hbody bLast List.mem_cons_self).mono (Nat.le_succ c)
        · rw [Finset.mem_singleton] at ha'
          subst a
          exact (hbody bPrev (List.mem_cons_of_mem _ List.mem_cons_self)).mono (Nat.le_succ c)
      · exact ⟨(hBg ρ hρBg).1.mono (Nat.le_succ c),
          fun a ha ↦ ((hBg ρ hρBg).2 a ha).mono (Nat.le_succ c)⟩
    have hbody' : ∀ a ∈ aAux :: bNext :: rest, FreshFrom supply (c + 1) a.pred := by
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact freshFrom_succ_atom supply hcK V
      · exact (hbody a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha'))).mono (Nat.le_succ c)
    rw [binarizeRevList_correct supply E hE head (aAux :: bNext :: rest) (c + 1) hsafe' hc'
      (insert rAuxB.toRule Bg) hBg' (hhead.mono (Nat.le_succ c)) hbody']
    have hswap :
        insert (⟨head, (aAux :: bNext :: rest).toFinset, hsafe'⟩ : Rule S)
          (insert rAuxB.toRule Bg) =
        insert ⟨aAux, {bLast, bPrev}, safe_auxRule hvars⟩
          (insert ⟨head, insert aAux tailFin, safe_remRule hsafeIns hvars⟩ Bg) := by
      ext ρ
      simp only [Finset.mem_insert]
      have h1 : (⟨head, (aAux :: bNext :: rest).toFinset, hsafe'⟩ : Rule S) =
          ⟨head, insert aAux tailFin, safe_remRule hsafeIns hvars⟩ :=
        Rule.ext rfl (by simp [tailFin])
      have h2 : rAuxB.toRule = ⟨aAux, {bLast, bPrev}, safe_auxRule hvars⟩ := rfl
      rw [h1, h2]
      tauto
    rw [hswap]
    have hsplit := minimalModel_split E Bg head bLast bPrev aAux tailFin hsafeIns hvars
      (fun g hg ↦ freshFrom_of_nonAux supply (hE g hg) c c le_rfl hcK V)
      (fun ρ hρ ↦ ⟨(hBg ρ hρ).1 c le_rfl hcK V, fun a ha ↦ (hBg ρ hρ).2 a ha c le_rfl hcK V⟩)
      (hhead c le_rfl hcK V)
      (hbody bLast List.mem_cons_self c le_rfl hcK V)
      (hbody bPrev (List.mem_cons_of_mem _ List.mem_cons_self) c le_rfl hcK V)
      (fun a ha ↦ hbody a
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_toFinset.1 ha))) c le_rfl hcK V)
    dsimp only at hsplit
    rw [← restrictNonAux_filter_ne (supply.is_aux c hcK V), hsplit]
    congr 2
    ext ρ
    simp only [Finset.mem_insert]
    have h3 : (⟨head, insert bLast (insert bPrev tailFin), hsafeIns⟩ : Rule S) =
        ⟨head, (bLast :: bPrev :: bNext :: rest).toFinset, hsafe⟩ :=
      Rule.ext rfl (by simp [tailFin])
    rw [h3]
termination_by revBody.length

/-- Helper: binarize a list of rules sequentially, threading the fresh-name counter. -/
noncomputable def binarizeRules {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K) :
    (rs : List (Rule S)) → (c : ℕ) →
    c + (rs.map (fun r ↦ r.body.card - 2)).sum ≤ K →
    BinaryProgram S × ℕ
  | [], c, _ => (∅, c)
  | r :: rs, c, hc =>
      let bodyList := r.body.toList
      have hlen : bodyList.length = r.body.card := Finset.length_toList r.body
      have hsafe : Safe r.head bodyList.toFinset := by
        simpa [bodyList, List.toFinset_toList] using r.safe
      have hc₁ : c + (bodyList.length - 2) ≤ K := by
        rw [hlen]
        simp only [List.map_cons, List.sum_cons] at hc
        omega
      let res₁ := binarizeOrdered supply r.head bodyList c hsafe hc₁
      have hc₂ : res₁.2 + (rs.map (fun ρ ↦ ρ.body.card - 2)).sum ≤ K := by
        have hsnd : res₁.2 = c + (bodyList.length - 2) := by
          dsimp [res₁, binarizeOrdered]
          rw [binarizeRevList_snd, List.length_reverse]
        rw [hsnd, hlen]
        simp only [List.map_cons, List.sum_cons] at hc
        omega
      let res₂ := binarizeRules supply rs res₁.2 hc₂
      (res₁.1.toFinset ∪ res₂.1, res₂.2)

/-- Exact counter advance of `binarizeRules`. -/
theorem binarizeRules_snd {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K)
    (rs : List (Rule S)) (c : ℕ)
    (hc : c + (rs.map (fun r ↦ r.body.card - 2)).sum ≤ K) :
    (binarizeRules supply rs c hc).2 = c + (rs.map (fun r ↦ r.body.card - 2)).sum := by
  induction rs generalizing c with
  | nil => simp [binarizeRules]
  | cons r rs ih =>
    rw [binarizeRules]
    dsimp only
    rw [ih]
    have hlen : r.body.toList.length = r.body.card := Finset.length_toList r.body
    have hc₁ : c + (r.body.toList.length - 2) ≤ K := by
      rw [hlen]
      simp only [List.map_cons, List.sum_cons] at hc
      omega
    have hsnd :
        (binarizeOrdered supply r.head r.body.toList c
          (by simpa [List.toFinset_toList] using r.safe) hc₁).2 =
        c + (r.body.card - 2) := by
      dsimp [binarizeOrdered]
      rw [binarizeRevList_snd, List.length_reverse, hlen]
    rw [hsnd, List.map_cons, List.sum_cons]
    omega

/-- Semantic preservation for `binarizeRules` against a fresh background program `Bg`. -/
theorem binarizeRules_correct {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K)
    (E : Interpretation S) (hE : ∀ g ∈ E, isAux g.pred = false)
    (rs : List (Rule S)) (c : ℕ)
    (hc : c + (rs.map (fun r ↦ r.body.card - 2)).sum ≤ K)
    (Bg : Program S)
    (hBg : ∀ ρ ∈ Bg, RuleFreshFrom supply c ρ)
    (hrs : ∀ r ∈ rs, RuleFreshFrom supply c r) :
    restrictNonAux isAux
      (minimalModel (BinaryProgram.toProgram (binarizeRules supply rs c hc).1 ∪ Bg) E) =
      restrictNonAux isAux (minimalModel (rs.toFinset ∪ Bg) E) := by
  induction rs generalizing c Bg with
  | nil =>
    simp [binarizeRules, BinaryProgram.toProgram]
  | cons r rs ih =>
    rw [binarizeRules]
    dsimp only
    set bodyList := r.body.toList
    have hlen : bodyList.length = r.body.card := Finset.length_toList r.body
    have hsafe : Safe r.head bodyList.toFinset := by
      simpa [bodyList, List.toFinset_toList] using r.safe
    have hc₁ : c + (bodyList.length - 2) ≤ K := by
      rw [hlen]
      simp only [List.map_cons, List.sum_cons] at hc
      omega
    set res₁ := binarizeOrdered supply r.head bodyList c hsafe hc₁
    have hsnd : res₁.2 = c + (bodyList.length - 2) := by
      dsimp [res₁, binarizeOrdered]
      rw [binarizeRevList_snd, List.length_reverse]
    have hc₂ : res₁.2 + (rs.map (fun ρ ↦ ρ.body.card - 2)).sum ≤ K := by
      rw [hsnd, hlen]
      simp only [List.map_cons, List.sum_cons] at hc
      omega
    have hunion :
        BinaryProgram.toProgram (res₁.1.toFinset ∪ (binarizeRules supply rs res₁.2 hc₂).1) ∪ Bg =
          BinaryProgram.toProgram (binarizeRules supply rs res₁.2 hc₂).1 ∪
            (BinaryProgram.toProgram res₁.1.toFinset ∪ Bg) := by
      ext ρ
      simp only [BinaryProgram.toProgram, Finset.image_union, Finset.mem_union]
      tauto
    rw [hunion]
    have hres₁_fresh : ∀ ρ ∈ BinaryProgram.toProgram res₁.1.toFinset,
        RuleFreshFrom supply res₁.2 ρ := by
      intro ρ hρ
      obtain ⟨br, hbr, rfl⟩ := mem_toProgram_iff.1 hρ
      rw [List.mem_toFinset] at hbr
      have hbr' := binarizeRevList_fresh supply r.head bodyList.reverse c
        (by simpa [List.toFinset_reverse] using hsafe)
        (by simpa [List.length_reverse] using hc₁)
        (hrs r List.mem_cons_self).1
        (fun a ha ↦ (hrs r List.mem_cons_self).2 a (Finset.mem_toList.1 (List.mem_reverse.1 ha)))
        br hbr
      rw [hsnd]
      simpa [List.length_reverse] using hbr'
    have hBg' : ∀ ρ ∈ BinaryProgram.toProgram res₁.1.toFinset ∪ Bg,
        RuleFreshFrom supply res₁.2 ρ := by
      intro ρ hρ
      rcases Finset.mem_union.1 hρ with h1 | h2
      · exact hres₁_fresh ρ h1
      · exact ⟨(hBg ρ h2).1.mono (by omega), fun a ha ↦ ((hBg ρ h2).2 a ha).mono (by omega)⟩
    have hrs' : ∀ ρ ∈ rs, RuleFreshFrom supply res₁.2 ρ := by
      intro ρ hρ
      have h := hrs ρ (List.mem_cons_of_mem _ hρ)
      exact ⟨h.1.mono (by omega), fun a ha ↦ (h.2 a ha).mono (by omega)⟩
    rw [ih res₁.2 hc₂ (BinaryProgram.toProgram res₁.1.toFinset ∪ Bg) hBg' hrs']
    have hassoc : rs.toFinset ∪ (BinaryProgram.toProgram res₁.1.toFinset ∪ Bg) =
        BinaryProgram.toProgram res₁.1.toFinset ∪ (rs.toFinset ∪ Bg) := by
      ext ρ
      simp only [Finset.mem_union]
      tauto
    rw [hassoc]
    have hBg2 : ∀ ρ ∈ rs.toFinset ∪ Bg, RuleFreshFrom supply c ρ := by
      intro ρ hρ
      rcases Finset.mem_union.1 hρ with h1 | h2
      · exact hrs ρ (List.mem_cons_of_mem _ (List.mem_toFinset.1 h1))
      · exact hBg ρ h2
    have hstep := binarizeRevList_correct supply E hE r.head bodyList.reverse c
      (by simpa [List.toFinset_reverse] using hsafe)
      (by simpa [List.length_reverse] using hc₁)
      (rs.toFinset ∪ Bg) hBg2 (hrs r List.mem_cons_self).1
      (fun a ha ↦ (hrs r List.mem_cons_self).2 a (Finset.mem_toList.1 (List.mem_reverse.1 ha)))
    dsimp only [res₁, binarizeOrdered]
    rw [hstep]
    congr 2
    ext ρ
    simp only [List.toFinset_cons, Finset.mem_insert, Finset.mem_union]
    have hreq : (⟨r.head, bodyList.reverse.toFinset, by
        simpa [List.toFinset_reverse] using hsafe⟩ : Rule S) = r :=
      Rule.ext rfl (by simp [bodyList, List.toFinset_reverse])
    rw [hreq]
    tauto

private theorem sum_map_toList_excess {S : Signature.{u, v, w}} (P : Program S) :
    (P.toList.map (fun r ↦ r.body.card - 2)).sum = excess P := by
  rw [excess, Finset.sum_eq_multiset_sum, ← Finset.coe_toList P, Multiset.map_coe,
    Multiset.sum_coe]

/-- Stage 1 compiler `C1.run`: binarizes every rule of `P` into rules of body size at most `2`
using fresh auxiliary predicates from `supply`. -/
noncomputable def run {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K)
    (P : Program S)
    (_hP : ∀ ρ ∈ P, isAux ρ.head.pred = false ∧ ∀ a ∈ ρ.body, isAux a.pred = false)
    (hK : excess P ≤ K) : BinaryProgram S :=
  (binarizeRules supply P.toList 0 (by rw [sum_map_toList_excess]; omega)).1

/-- Lemma 1 (Binarization Correctness):
restricted to non-auxiliary predicates, the minimal Herbrand model of the binarized program
equals the minimal Herbrand model of the original program `P`. -/
theorem correct {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K)
    (E : Interpretation S) (P : Program S)
    (hP : ∀ ρ ∈ P, isAux ρ.head.pred = false ∧ ∀ a ∈ ρ.body, isAux a.pred = false)
    (hE : ∀ g ∈ E, isAux g.pred = false)
    (hK : excess P ≤ K) :
    restrictNonAux isAux (minimalModel (BinaryProgram.toProgram (run supply P hP hK)) E) =
      minimalModel P E := by
  have hc : 0 + (P.toList.map (fun r ↦ r.body.card - 2)).sum ≤ K := by
    rw [sum_map_toList_excess]; omega
  have hcor := binarizeRules_correct supply E hE P.toList 0 hc ∅
    (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
    (fun r hr ↦ by
      have hrP := Finset.mem_toList.1 hr
      exact ⟨freshFrom_of_nonAux supply (hP r hrP).1 0,
        fun a ha ↦ freshFrom_of_nonAux supply ((hP r hrP).2 a ha) 0⟩)
  have hrun : BinaryProgram.toProgram (run supply P hP hK) =
      BinaryProgram.toProgram (binarizeRules supply P.toList 0 hc).1 ∪ ∅ := by
    simp [run]
  rw [hrun, hcor]
  have hPeq : P.toList.toFinset ∪ ∅ = P := by
    simp
  rw [hPeq]
  have hMnonAux : ∀ g ∈ minimalModel P E, isAux g.pred = false := by
    have hmod : IsModel P E (Finset.univ.filter fun g : GroundAtom S ↦ isAux g.pred = false) := by
      rw [isModel_iff]
      refine ⟨fun g hg ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hE g hg⟩, ?_⟩
      intro r hr
      rw [Rule.satisfies_iff]
      intro θ _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Atom.applyOn_pred]; exact (hP r hr).1⟩
    intro g hg
    exact (Finset.mem_filter.1 (minimalModel_subset_of_isModel hmod hg)).2
  ext g
  simp only [restrictNonAux, Finset.mem_filter]
  exact ⟨fun h ↦ h.1, fun hg ↦ ⟨hg, hMnonAux g hg⟩⟩

/-- When every rule of `P` already has at most two body atoms, `excess P = 0` and
`C1.run` preserves the program's rule set verbatim. -/
theorem run_toProgram_of_binary {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ} (supply : AuxSupply isAux K)
    (P : Program S)
    (hP : ∀ ρ ∈ P, isAux ρ.head.pred = false ∧ ∀ a ∈ ρ.body, isAux a.pred = false)
    (hbin : ∀ ρ ∈ P, ρ.body.card ≤ 2)
    (hK : excess P ≤ K) :
    BinaryProgram.toProgram (run supply P hP hK) = P := by
  have haux : ∀ (rs : List (Rule S)) (c : ℕ)
      (hc : c + (rs.map (fun r ↦ r.body.card - 2)).sum ≤ K),
      (∀ r ∈ rs, r.body.card ≤ 2) →
      BinaryProgram.toProgram (binarizeRules supply rs c hc).1 = rs.toFinset := by
    intro rs
    induction rs with
    | nil =>
      intro c hc _
      simp [binarizeRules, BinaryProgram.toProgram]
    | cons r rs ih =>
      intro c hc hle
      rw [binarizeRules]
      dsimp only
      have hrle : r.body.card ≤ 2 := hle r List.mem_cons_self
      have hblen : r.body.toList.reverse.length ≤ 2 := by
        rw [List.length_reverse, Finset.length_toList]
        exact hrle
      have hsingle : ∀ (l : List (Atom S)) (hs : Safe r.head l.toFinset)
          (hlc : c + (l.length - 2) ≤ K), l.length ≤ 2 →
          BinaryProgram.toProgram (binarizeRevList supply r.head l c hs hlc).1.toFinset =
            {⟨r.head, l.toFinset, hs⟩} := by
        intro l hs hlc hll
        match l with
        | [] => ext ρ; simp [binarizeRevList, BinaryProgram.toProgram, BinaryRule.toRule]
        | [b₁] => ext ρ; simp [binarizeRevList, BinaryProgram.toProgram, BinaryRule.toRule]
        | [b₂, b₁] => ext ρ; simp [binarizeRevList, BinaryProgram.toProgram, BinaryRule.toRule]
        | _ :: _ :: _ :: _ => simp only [List.length_cons] at hll; omega
      have hhs : Safe r.head r.body.toList.reverse.toFinset := by
        simpa [List.toFinset_reverse] using r.safe
      have hhlc : c + (r.body.toList.reverse.length - 2) ≤ K := by
        rw [List.length_reverse, Finset.length_toList]
        simp only [List.map_cons, List.sum_cons] at hc
        omega
      have h1 := hsingle r.body.toList.reverse hhs hhlc hblen
      have hreq : (⟨r.head, r.body.toList.reverse.toFinset, hhs⟩ : Rule S) = r :=
        Rule.ext rfl (by simp [List.toFinset_reverse])
      rw [BinaryProgram.toProgram, Finset.image_union]
      change BinaryProgram.toProgram (binarizeOrdered supply r.head r.body.toList c _ _).1.toFinset
        ∪ BinaryProgram.toProgram (binarizeRules supply rs _ _).1 = (r :: rs).toFinset
      rw [ih _ _ (fun ρ hρ ↦ hle ρ (List.mem_cons_of_mem _ hρ))]
      dsimp only [binarizeOrdered]
      rw [h1, hreq]
      simp
  rw [run]
  have hres := haux P.toList 0 (by rw [sum_map_toList_excess]; omega)
    (fun r hr ↦ hbin r (Finset.mem_toList.1 hr))
  simpa using hres

end C1

end Papers.arxiv_2608_04645
