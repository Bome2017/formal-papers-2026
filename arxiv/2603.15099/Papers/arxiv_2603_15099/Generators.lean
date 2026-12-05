module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Laštovička, "Completeness of Relational
   Algebra via Cylindric Algebra", arXiv:2603.15099 (v1), https://arxiv.org/abs/2603.15099.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15099.SemanticEquiv
public import Papers.arxiv_2603_15099.AllowedFormulas
import all Papers.arxiv_2603_15099.SyntaxSemantics

/-!
# Generators, Cogenerators, Formula Complement, and Free-Variable Alignment

Formalizes the first half of Section 6 (lines 643–783) of Jan Laštovička, *Completeness of
Relational Algebra via Cylindric Algebra* (`arXiv:2603.15099v1`), under standard Lean axioms:
the derived disjunction connective `φ ∨* ψ`, canonical equality-pair attachment over equivalence
closures, normalized active-domain generators `gen(φ)` and cogenerators `cogen(φ)`, triviality of
cogenerators of positive formulas and generators of negative formulas, valuation containment in
generators and cogenerators, formula complement `φ̄`, and free-variable alignment `align(φ, ψ)`.

## Main declarations
- `Formula.orStar`, `Formula.fv_orStar`, `Formula.isNormalized_orStar`, `Formula.eval_orStar`,
  `Formula.union_eval_subset_orStar`: derived disjunction `φ ∨* ψ` aligning free variables to
  `FV(φ) ∩ FV(ψ)`.
- `attachEquivPairs`, `equivPairsFormula`: canonical normalized attachment and standalone
  conjunction of equality atoms spanning `cl_E(G)` from minimum representatives in `G`.
- `Formula.gen`, `Formula.cogen`, `Formula.eqWedge`, `Formula.coeqOrWedge`: mutual generator and
  cogenerator formulas and conjunction/disjunction equality-attachment formulas.
- `Formula.isNormalized_gen`, `Formula.isNormalized_cogen`, `Formula.fv_gen`,
  `Formula.fv_cogen`: normalized-form and free-variable (`gen₀`, `cogen₀`) invariants.
- `Formula.eval_cogen_of_isPositive`, `Formula.eval_gen_of_isNegative`: triviality (`Set.univ`)
  of cogenerators on positive formulas and generators on negative formulas.
- `Formula.eval_subset_eval_gen`, `Formula.compl_eval_subset_eval_cogen`: valuation bounds
  `‖φ‖_M ⊆ ‖gen(φ)‖_M` and `(‖φ‖_M)ᶜ ⊆ ‖cogen(φ)‖_M`.
- `Formula.isNegated`, `Formula.complement`, `Formula.align`, `Formula.eval_align_inter`:
  top-level negation test, double-negation-free formula complement, and free-variable alignment.
-/

public section

namespace Papers.arxiv_2603_15099

/-! ### Derived disjunction `φ ∨* ψ` and block existential helpers -/

namespace Formula

section OrStar

variable {R : Type*} {δ : R → ℕ} {X M : Type*}

/-- Definitional expansion of `Formula.existsSet`. -/
theorem existsSet_def [LinearOrder X] (S : Finset X) (φ : Formula R δ X) :
    existsSet S φ = (S.sort (· ≤ ·)).foldr Formula.exists_ φ := by rfl

/-- Characterization of `Formula.IsPositive` via `Formula.isPosBool = true`. -/
theorem isPositive_iff_isPosBool {φ : Formula R δ X} :
    φ.IsPositive ↔ φ.isPosBool = true := by
  induction φ with
  | verum | rel _ _ | eq _ _ => simp
  | not _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | exists_ _ _ ih => simp [ih]

/-- Characterization of `Formula.IsNegative` via `Formula.isPosBool = false`. -/
theorem isNegative_iff_isPosBool {φ : Formula R δ X} :
    φ.IsNegative ↔ φ.isPosBool = false := by
  rw [isNegative_iff_not_isPositive, isPositive_iff_isPosBool, Bool.not_eq_true]

/-- Block existential quantification `(∃S)φ` preserves `IsNormalized`. -/
theorem IsNormalized.existsSet [LinearOrder X] {sch : DBScheme R δ X}
    (S : Finset X) {φ : Formula R δ X} (hφ : φ.IsNormalized sch) :
    (Formula.existsSet S φ).IsNormalized sch := by
  have hfold : ∀ L : List X, (L.foldr Formula.exists_ φ).IsNormalized sch := by
    intro L
    induction L with
    | nil => exact hφ
    | cons x L ih => exact .exists_ x ih
  rw [existsSet_def]
  exact hfold (S.sort (· ≤ ·))

/-- Block existential quantification `(∃S)φ` preserves syntactic polarity `isPosBool`. -/
@[simp] theorem isPosBool_existsSet [LinearOrder X] (S : Finset X) (φ : Formula R δ X) :
    (existsSet S φ).isPosBool = φ.isPosBool := by
  have hfold : ∀ L : List X, (L.foldr Formula.exists_ φ).isPosBool = φ.isPosBool := by
    intro L
    induction L with
    | nil => rfl
    | cons x L ih => rw [List.foldr_cons, isPosBool_exists_, ih]
  rw [existsSet_def]
  exact hfold (S.sort (· ≤ ·))

/-- Block existential quantification `(∃S)φ` is positive if and only if `φ` is positive. -/
@[simp] theorem isPositive_existsSet_iff [LinearOrder X] {S : Finset X} {φ : Formula R δ X} :
    (existsSet S φ).IsPositive ↔ φ.IsPositive := by
  rw [isPositive_iff_isPosBool, isPositive_iff_isPosBool, isPosBool_existsSet]

/-- Block existential quantification `(∃S)φ` is negative if and only if `φ` is negative. -/
theorem isNegative_existsSet_iff [LinearOrder X] {S : Finset X} {φ : Formula R δ X} :
    (existsSet S φ).IsNegative ↔ φ.IsNegative := by
  rw [isNegative_iff_isPosBool, isNegative_iff_isPosBool, isPosBool_existsSet]

/-- Derived disjunction `φ ∨* ψ := (∃ FV(φ) \ FV(ψ))φ ∨ (∃ FV(ψ) \ FV(φ))ψ` whose free variables
equal `FV(φ) ∩ FV(ψ)`. -/
def orStar [LinearOrder X] (φ ψ : Formula R δ X) : Formula R δ X :=
  .or (existsSet (φ.fv \ ψ.fv) φ) (existsSet (ψ.fv \ φ.fv) ψ)

/-- Definitional expansion of `Formula.orStar`. -/
theorem orStar_def [LinearOrder X] (φ ψ : Formula R δ X) :
    φ.orStar ψ = .or (existsSet (φ.fv \ ψ.fv) φ) (existsSet (ψ.fv \ φ.fv) ψ) := by rfl

private theorem fv_existsSet_sdiff [LinearOrder X] (φ ψ : Formula R δ X) :
    (existsSet (φ.fv \ ψ.fv) φ).fv = φ.fv ∩ ψ.fv := by
  ext z
  simp only [fv_existsSet, Finset.mem_sdiff, Finset.mem_inter, not_and, Decidable.not_not]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂ h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ ↦ h₂⟩⟩

/-- Free variables of `φ ∨* ψ` equal `FV(φ) ∩ FV(ψ)`. -/
@[simp] theorem fv_orStar [LinearOrder X] (φ ψ : Formula R δ X) :
    (φ.orStar ψ).fv = φ.fv ∩ ψ.fv := by
  rw [orStar_def, fv_or, fv_existsSet_sdiff, fv_existsSet_sdiff, Finset.inter_comm ψ.fv φ.fv,
    Finset.union_idempotent]

/-- Derived disjunction `φ ∨* ψ` preserves `IsNormalized`. -/
theorem isNormalized_orStar [LinearOrder X] {sch : DBScheme R δ X}
    {φ ψ : Formula R δ X} (hφ : φ.IsNormalized sch) (hψ : ψ.IsNormalized sch) :
    (φ.orStar ψ).IsNormalized sch := by
  refine .or (hφ.existsSet _) (hψ.existsSet _) ?_
  rw [fv_existsSet_sdiff, fv_existsSet_sdiff, Finset.inter_comm]

/-- Valuation semantics of `φ ∨* ψ` in terms of set cylindrifications `C_{FV(φ) \ FV(ψ)}` and
`C_{FV(ψ) \ FV(φ)}`. -/
@[simp] theorem eval_orStar [LinearOrder X] (st : DBStructure R δ M)
    (φ ψ : Formula R δ X) :
    eval st (φ.orStar ψ) =
      cylOpSet (φ.fv \ ψ.fv) (eval st φ) ∪ cylOpSet (ψ.fv \ φ.fv) (eval st ψ) := by
  simp [orStar]

/-- Both `‖φ‖_M` and `‖ψ‖_M` are contained in `‖φ ∨* ψ‖_M`. -/
theorem union_eval_subset_orStar [LinearOrder X] (st : DBStructure R δ M)
    (φ ψ : Formula R δ X) :
    eval st φ ∪ eval st ψ ⊆ eval st (φ.orStar ψ) := by
  rw [eval_orStar]
  exact Set.union_subset_union (subset_cylOpSet _ _) (subset_cylOpSet _ _)

end OrStar

end Formula

/-! ### Canonical equality-pair attachment over equivalence closures -/

section EquivAttachment

variable {R : Type*} {δ : R → ℕ} {X M : Type*}

private noncomputable def equivRep [LinearOrder X] (E : X → X → Prop) (G : Finset X) (y : X)
    (hy : ∃ x ∈ G, E x y) : X := by
  classical
  exact (G.filter fun x ↦ E x y).min'
    (let ⟨x, hxG, hxy⟩ := hy; ⟨x, Finset.mem_filter.mpr ⟨hxG, hxy⟩⟩)

private theorem equivRep_mem_and_rel [LinearOrder X] (E : X → X → Prop) (G : Finset X) (y : X)
    (hy : ∃ x ∈ G, E x y) :
    equivRep E G y hy ∈ G ∧ E (equivRep E G y hy) y := by
  classical
  have hmem : equivRep E G y hy ∈ G.filter fun x ↦ E x y := by
    simp only [equivRep]
    exact Finset.min'_mem _ _
  exact Finset.mem_filter.mp hmem

private noncomputable def equivAttachPairs [Fintype X] [LinearOrder X]
    (E : X → X → Prop) (G : Finset X) : List (X × X) :=
  ((equivClosureSet E G).sort (· ≤ ·)).attach.filterMap fun ⟨y, hy⟩ ↦
    let r := equivRep E G y (mem_equivClosureSet.mp ((Finset.mem_sort (· ≤ ·)).mp hy))
    if y = r then none else some (r, y)

private theorem mem_equivAttachPairs_props [Fintype X] [LinearOrder X]
    {E : X → X → Prop} {G : Finset X} {p : X × X} (hp : p ∈ equivAttachPairs E G) :
    p.1 ∈ G ∧ p.2 ∈ equivClosureSet E G ∧ E p.1 p.2 ∧ p.2 ≠ p.1 := by
  rcases List.mem_filterMap.mp hp with ⟨⟨y, hy_sort⟩, _, hsome⟩
  have hy_cl : y ∈ equivClosureSet E G := (Finset.mem_sort (· ≤ ·)).mp hy_sort
  let hy := mem_equivClosureSet.mp hy_cl
  let r := equivRep E G y hy
  change (if y = r then none else some (r, y)) = some p at hsome
  split_ifs at hsome with hyr
  cases Option.some.inj hsome
  obtain ⟨hrG, hry⟩ := equivRep_mem_and_rel E G y hy
  exact ⟨hrG, hy_cl, hry, hyr⟩

private theorem mem_equivAttachPairs_of_mem_sdiff [Fintype X] [LinearOrder X]
    {E : X → X → Prop} {G : Finset X} {y : X}
    (hy_cl : y ∈ equivClosureSet E G) (hyG : y ∉ G) :
    ∃ r : X, (r, y) ∈ equivAttachPairs E G := by
  have hy_sort : y ∈ (equivClosureSet E G).sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hy_cl
  let hy := mem_equivClosureSet.mp hy_cl
  let r := equivRep E G y hy
  have hrG : r ∈ G := (equivRep_mem_and_rel E G y hy).1
  have hyr : y ≠ r := fun h ↦ hyG (h ▸ hrG)
  refine ⟨r, List.mem_filterMap.mpr ⟨⟨y, hy_sort⟩, List.mem_attach _ _, ?_⟩⟩
  change (if y = r then none else some (r, y)) = some (r, y)
  split_ifs with heq
  · exact (hyr heq).elim
  · rfl

private theorem equivAttachPairs_eq_nil_of_eq [Fintype X] [LinearOrder X] (G : Finset X) :
    equivAttachPairs (@Eq X) G = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun p hp ↦ ?_
  obtain ⟨_, _, hp_eq, hp_ne⟩ := mem_equivAttachPairs_props hp
  exact hp_ne hp_eq.symm

private def foldEqPairs : Formula R δ X → List (X × X) → Formula R δ X
  | base, [] => base
  | base, p :: L' => foldEqPairs (.and base (.eq p.1 p.2)) L'

private theorem eval_foldEqPairs (st : DBStructure R δ M) :
    ∀ (L : List (X × X)) (base : Formula R δ X),
      Formula.eval st (foldEqPairs base L) =
        Formula.eval st base ∩ Formula.eval st (foldEqPairs .verum L)
  | [], base => by simp [foldEqPairs]
  | p :: L', base => by
    dsimp only [foldEqPairs]
    rw [eval_foldEqPairs st L' (.and base (.eq p.1 p.2)),
      eval_foldEqPairs st L' (.and .verum (.eq p.1 p.2))]
    simp only [Formula.eval_and, Formula.eval_verum, Set.univ_inter]
    exact Set.inter_assoc _ _ _

private theorem subset_eval_foldEqPairs (st : DBStructure R δ M) {W : Set (Valuation X M)} :
    ∀ (L : List (X × X)) (base : Formula R δ X),
      W ⊆ Formula.eval st base → (∀ p ∈ L, W ⊆ diagSet p.1 p.2) →
      W ⊆ Formula.eval st (foldEqPairs base L)
  | [], _, hbase, _ => hbase
  | p :: L', base, hbase, hL => by
    refine subset_eval_foldEqPairs st L' (.and base (.eq p.1 p.2)) ?_
      (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))
    rw [Formula.eval_and, Formula.eval_eq]
    exact Set.subset_inter hbase (hL p List.mem_cons_self)

private theorem isNormalized_foldEqPairs [DecidableEq X] {sch : DBScheme R δ X} :
    ∀ (L : List (X × X)) (base : Formula R δ X),
      base.IsNormalized sch → (∀ p ∈ L, p.1 ∈ base.fv) →
      (foldEqPairs base L).IsNormalized sch
  | [], _, hbase, _ => hbase
  | p :: L', base, hbase, hL =>
    isNormalized_foldEqPairs L' (.and base (.eq p.1 p.2))
      (.and_eq hbase (hL p List.mem_cons_self))
      (fun q hq ↦ by
        rw [Formula.fv_and]
        exact Finset.mem_union_left _ (hL q (List.mem_cons_of_mem _ hq)))

private theorem fv_foldEqPairs [DecidableEq X] :
    ∀ (L : List (X × X)) (base : Formula R δ X),
      (∀ p ∈ L, p.1 ∈ base.fv) →
      (foldEqPairs base L).fv = base.fv ∪ (L.map Prod.snd).toFinset
  | [], base, _ => by simp [foldEqPairs]
  | p :: L', base, hL => by
    have hp1 : p.1 ∈ base.fv := hL p List.mem_cons_self
    have hstep_fv : (Formula.and base (.eq p.1 p.2)).fv = base.fv ∪ {p.2} := by
      ext z
      simp only [Formula.fv_and, Formula.fv_eq, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim (fun hzp1 ↦ Or.inl (hzp1 ▸ hp1)) Or.inr),
        fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr)⟩
    have ih := fv_foldEqPairs L' (.and base (.eq p.1 p.2))
      (fun q hq ↦ by
        rw [Formula.fv_and]
        exact Finset.mem_union_left _ (hL q (List.mem_cons_of_mem _ hq)))
    dsimp only [foldEqPairs]
    rw [ih, hstep_fv]
    ext z
    simp [Finset.mem_union]

/-- Attaches canonical equality atoms `(r_y ≈ y)` to `base` for every `y ∈ cl_E(FV(base))`
distinct from its minimum `E`-representative `r_y ∈ FV(base)` in linear order on `X`. -/
noncomputable def attachEquivPairs [Fintype X] [LinearOrder X]
    (E : X → X → Prop) (base : Formula R δ X) : Formula R δ X :=
  foldEqPairs base (equivAttachPairs E base.fv)

/-- Conjunction of canonical equality atoms `(r_y ≈ y)` spanning `cl_E(G)` from `G`, defaulting
to `.verum` when no variable outside the canonical representatives lies in `cl_E(G)`. -/
noncomputable def equivPairsFormula [Fintype X] [LinearOrder X]
    (E : X → X → Prop) (G : Finset X) : Formula R δ X :=
  foldEqPairs .verum (equivAttachPairs E G)

/-- Attaching canonical `E`-equality pairs to a normalized formula preserves `IsNormalized`. -/
theorem isNormalized_attachEquivPairs [Fintype X] [LinearOrder X] {sch : DBScheme R δ X}
    (E : X → X → Prop) {base : Formula R δ X} (hbase : base.IsNormalized sch) :
    (attachEquivPairs E base).IsNormalized sch :=
  isNormalized_foldEqPairs (equivAttachPairs E base.fv) base hbase
    (fun _ hp ↦ (mem_equivAttachPairs_props hp).1)

/-- For any reflexive relation `E`, `FV(attachEquivPairs E base) = cl_E(FV(base))`. -/
theorem fv_attachEquivPairs [Fintype X] [LinearOrder X] {E : X → X → Prop}
    (hRefl : ∀ x, E x x) (base : Formula R δ X) :
    (attachEquivPairs E base).fv = equivClosureSet E base.fv := by
  rw [attachEquivPairs, fv_foldEqPairs _ _ (fun _ hp ↦ (mem_equivAttachPairs_props hp).1)]
  refine Finset.Subset.antisymm (fun z hz ↦ ?_) (fun y hy ↦ ?_)
  · rcases Finset.mem_union.mp hz with hz_base | hz_snd
    · exact subset_equivClosureSet hRefl base.fv hz_base
    · rcases List.mem_map.mp (List.mem_toFinset.mp hz_snd) with ⟨p, hp, rfl⟩
      exact (mem_equivAttachPairs_props hp).2.1
  · by_cases hyG : y ∈ base.fv
    · exact Finset.mem_union_left _ hyG
    · obtain ⟨r, hry⟩ := mem_equivAttachPairs_of_mem_sdiff hy hyG
      exact Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(r, y), hry, rfl⟩))

/-- Semantics of `attachEquivPairs E base` factors into `‖base‖_M ∩ ‖equivPairsFormula E G‖_M`. -/
theorem eval_attachEquivPairs [Fintype X] [LinearOrder X] (st : DBStructure R δ M)
    (E : X → X → Prop) (base : Formula R δ X) :
    Formula.eval st (attachEquivPairs E base) =
      Formula.eval st base ∩ Formula.eval st (equivPairsFormula E base.fv) :=
  eval_foldEqPairs st (equivAttachPairs E base.fv) base

/-- When `E` is the identity relation `Eq`, `equivPairsFormula Eq G` equals `.verum`. -/
@[simp] theorem equivPairsFormula_eq_verum [Fintype X] [LinearOrder X] (G : Finset X) :
    (equivPairsFormula (@Eq X) G : Formula R δ X) = .verum := by
  simp [equivPairsFormula, equivAttachPairs_eq_nil_of_eq, foldEqPairs]

/-- Any valuation set `W` contained in `D_{ab}` for all `E`-related pairs `(a, b)` is contained
in `‖equivPairsFormula E G‖_M`. -/
theorem subset_eval_equivPairsFormula_of_diag [Fintype X] [LinearOrder X]
    (st : DBStructure R δ M) {E : X → X → Prop} (G : Finset X) {W : Set (Valuation X M)}
    (hdiag : ∀ a b, E a b → W ⊆ diagSet a b) :
    W ⊆ Formula.eval st (equivPairsFormula E G) :=
  subset_eval_foldEqPairs st (equivAttachPairs E G) .verum
    (by rw [Formula.eval_verum]; exact Set.subset_univ W)
    (fun p hp ↦ hdiag p.1 p.2 (mem_equivAttachPairs_props hp).2.2.1)

private theorem eval_foldEqPairs_subset_diagSet (st : DBStructure R δ M) {p : X × X} :
    ∀ (L : List (X × X)) (base : Formula R δ X),
      p ∈ L → Formula.eval st (foldEqPairs base L) ⊆ diagSet p.1 p.2
  | [], _, hp => nomatch hp
  | q :: L', base, hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · dsimp only [foldEqPairs]
      rw [eval_foldEqPairs st L' (.and base (.eq p.1 p.2)), Formula.eval_and, Formula.eval_eq]
      exact fun _ hv ↦ hv.1.2
    · exact eval_foldEqPairs_subset_diagSet st L' (.and base (.eq q.1 q.2)) hp'

/-- When `E` is an equivalence relation on `X`, every `E`-related pair `(x, y)` with `x ∈ G`
enforces the diagonal inclusion `‖equivPairsFormula E G‖_M ⊆ D_{xy}`. -/
theorem eval_equivPairsFormula_subset_diagSet [Fintype X] [LinearOrder X]
    (st : DBStructure R δ M) {E : X → X → Prop} (hE : Equivalence E) {G : Finset X}
    {x y : X} (hxG : x ∈ G) (hxy : E x y) :
    Formula.eval st (equivPairsFormula E G) ⊆ diagSet x y := by
  classical
  have hx_ex : ∃ z ∈ G, E z x := ⟨x, hxG, hE.refl x⟩
  have hy_ex : ∃ z ∈ G, E z y := ⟨x, hxG, hxy⟩
  have hflt : (G.filter fun z ↦ E z x) = (G.filter fun z ↦ E z y) := by
    ext z; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hzG, hzx⟩ ↦ ⟨hzG, hE.trans hzx hxy⟩,
      fun ⟨hzG, hzy⟩ ↦ ⟨hzG, hE.trans hzy (hE.symm hxy)⟩⟩
  have hrep_eq : equivRep E G x hx_ex = equivRep E G y hy_ex := by
    simp only [equivRep, hflt]
  let r := equivRep E G x hx_ex
  have hsub_r : ∀ (w : X) (hw_ex : ∃ z ∈ G, E z w), equivRep E G w hw_ex = r →
      Formula.eval st (equivPairsFormula E G) ⊆ diagSet r w := by
    intro w hw_ex hwr
    by_cases hwr' : w = r
    · subst hwr'; rw [diagSet_self]; exact Set.subset_univ _
    · have hw_cl : w ∈ equivClosureSet E G := mem_equivClosureSet.mpr hw_ex
      have hw_sort : w ∈ (equivClosureSet E G).sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hw_cl
      have hmem : (r, w) ∈ equivAttachPairs E G := by
        refine List.mem_filterMap.mpr ⟨⟨w, hw_sort⟩, List.mem_attach _ _, ?_⟩
        change (if w = equivRep E G w hw_ex then none else some (equivRep E G w hw_ex, w)) =
          some (r, w)
        simp only [hwr, hwr', ↓reduceIte]
      exact eval_foldEqPairs_subset_diagSet st (equivAttachPairs E G) .verum hmem
  have hrx := hsub_r x hx_ex rfl
  have hry := hsub_r y hy_ex hrep_eq.symm
  intro v hv
  exact (hrx hv).symm.trans (hry hv)

end EquivAttachment

/-! ### Active-domain generator `gen(φ)` and cogenerator `cogen(φ)` -/

namespace Formula

section GenCogen

variable {R : Type*} {δ : R → ℕ} {X M : Type*} [Fintype X] [LinearOrder X]

private noncomputable def genCogen (sch : DBScheme R δ X) :
    Formula R δ X → Formula R δ X × Formula R δ X
  | verum => (.verum, .verum)
  | rel r args => (sch.renameAtom r args, .verum)
  | eq _ _ => (.verum, .verum)
  | not φ => ((genCogen sch φ).2, (genCogen sch φ).1)
  | and φ₁ φ₂ =>
    let g₁ := (genCogen sch φ₁).1
    let g₂ := (genCogen sch φ₂).1
    let c₁ := (genCogen sch φ₁).2
    let c₂ := (genCogen sch φ₂).2
    (attachEquivPairs (and φ₁ φ₂).eqRel (.and g₁ g₂), c₁.orStar c₂)
  | or φ₁ φ₂ =>
    let g₁ := (genCogen sch φ₁).1
    let g₂ := (genCogen sch φ₂).1
    let c₁ := (genCogen sch φ₁).2
    let c₂ := (genCogen sch φ₂).2
    (g₁.orStar g₂, attachEquivPairs (or φ₁ φ₂).coeqRel (.and c₁ c₂))
  | exists_ x φ₁ =>
    (.exists_ x (genCogen sch φ₁).1, .exists_ x (genCogen sch φ₁).2)

/-- Normalized active-domain generator formula `gen(φ)` restricting valuations satisfying `φ`. -/
noncomputable def gen (sch : DBScheme R δ X) (φ : Formula R δ X) : Formula R δ X :=
  (genCogen sch φ).1

/-- Normalized active-domain cogenerator formula `cogen(φ)` restricting valuations refuting
`φ`. -/
noncomputable def cogen (sch : DBScheme R δ X) (φ : Formula R δ X) : Formula R δ X :=
  (genCogen sch φ).2

/-- Equality-conjunction formula `φ₁ ≈_∧ φ₂` attached in `gen(φ₁ ∧ φ₂)`. -/
noncomputable def eqWedge (sch : DBScheme R δ X) (φ₁ φ₂ : Formula R δ X) : Formula R δ X :=
  equivPairsFormula (and φ₁ φ₂).eqRel ((φ₁.gen sch).fv ∪ (φ₂.gen sch).fv)

/-- Dual coequality-conjunction formula attached in `cogen(φ₁ ∨ φ₂)`. -/
noncomputable def coeqOrWedge (sch : DBScheme R δ X) (φ₁ φ₂ : Formula R δ X) : Formula R δ X :=
  equivPairsFormula (or φ₁ φ₂).coeqRel ((φ₁.cogen sch).fv ∪ (φ₂.cogen sch).fv)

/-- Definitional expansion of `Formula.eqWedge`. -/
theorem eqWedge_def (sch : DBScheme R δ X) (φ₁ φ₂ : Formula R δ X) :
    eqWedge sch φ₁ φ₂ =
      equivPairsFormula (and φ₁ φ₂).eqRel ((φ₁.gen sch).fv ∪ (φ₂.gen sch).fv) := by rfl

/-- Definitional expansion of `Formula.coeqOrWedge`. -/
theorem coeqOrWedge_def (sch : DBScheme R δ X) (φ₁ φ₂ : Formula R δ X) :
    coeqOrWedge sch φ₁ φ₂ =
      equivPairsFormula (or φ₁ φ₂).coeqRel ((φ₁.cogen sch).fv ∪ (φ₂.cogen sch).fv) := by rfl

@[simp] theorem gen_verum (sch : DBScheme R δ X) :
    (verum : Formula R δ X).gen sch = .verum := by rfl
@[simp] theorem cogen_verum (sch : DBScheme R δ X) :
    (verum : Formula R δ X).cogen sch = .verum := by rfl
@[simp] theorem gen_rel (sch : DBScheme R δ X) (r : R) (args : Fin (δ r) → X) :
    (rel r args).gen sch = sch.renameAtom r args := by rfl
@[simp] theorem cogen_rel (sch : DBScheme R δ X) (r : R) (args : Fin (δ r) → X) :
    (rel r args).cogen sch = .verum := by rfl
@[simp] theorem gen_eq (sch : DBScheme R δ X) (x₁ x₂ : X) :
    (eq (R := R) (δ := δ) x₁ x₂).gen sch = .verum := by rfl
@[simp] theorem cogen_eq (sch : DBScheme R δ X) (x₁ x₂ : X) :
    (eq (R := R) (δ := δ) x₁ x₂).cogen sch = .verum := by rfl
@[simp] theorem gen_not (sch : DBScheme R δ X) (φ : Formula R δ X) :
    (not φ).gen sch = φ.cogen sch := by rfl
@[simp] theorem cogen_not (sch : DBScheme R δ X) (φ : Formula R δ X) :
    (not φ).cogen sch = φ.gen sch := by rfl

/-- Definitional rule for `gen(φ₁ ∧ φ₂)`. -/
theorem gen_and (sch : DBScheme R δ X) (φ₁ φ₂ : Formula R δ X) :
    (and φ₁ φ₂).gen sch =
      attachEquivPairs (and φ₁ φ₂).eqRel (.and (φ₁.gen sch) (φ₂.gen sch)) := by rfl

@[simp] theorem cogen_and (sch : DBScheme R δ X) (φ₁ φ₂ : Formula R δ X) :
    (and φ₁ φ₂).cogen sch = (φ₁.cogen sch).orStar (φ₂.cogen sch) := by rfl
@[simp] theorem gen_or (sch : DBScheme R δ X) (φ₁ φ₂ : Formula R δ X) :
    (or φ₁ φ₂).gen sch = (φ₁.gen sch).orStar (φ₂.gen sch) := by rfl

/-- Definitional rule for `cogen(φ₁ ∨ φ₂)`. -/
theorem cogen_or (sch : DBScheme R δ X) (φ₁ φ₂ : Formula R δ X) :
    (or φ₁ φ₂).cogen sch =
      attachEquivPairs (or φ₁ φ₂).coeqRel (.and (φ₁.cogen sch) (φ₂.cogen sch)) := by rfl

@[simp] theorem gen_exists_ (sch : DBScheme R δ X) (x : X) (φ₁ : Formula R δ X) :
    (exists_ x φ₁).gen sch = .exists_ x (φ₁.gen sch) := by rfl
@[simp] theorem cogen_exists_ (sch : DBScheme R δ X) (x : X) (φ₁ : Formula R δ X) :
    (exists_ x φ₁).cogen sch = .exists_ x (φ₁.cogen sch) := by rfl

/-- Generator of `φ₁ ∨ φ₂` coincides with that of the De Morgan encoding `¬(¬φ₁ ∧ ¬φ₂)`. -/
theorem gen_or_eq_not_and_not (sch : DBScheme R δ X) (φ₁ φ₂ : Formula R δ X) :
    (or φ₁ φ₂).gen sch = (not (and (not φ₁) (not φ₂))).gen sch := by rfl

/-- Cogenerator of `φ₁ ∨ φ₂` coincides with that of `¬(¬φ₁ ∧ ¬φ₂)`. -/
theorem cogen_or_eq_not_and_not (sch : DBScheme R δ X) (φ₁ φ₂ : Formula R δ X) :
    (or φ₁ φ₂).cogen sch = (not (and (not φ₁) (not φ₂))).cogen sch := by
  rw [cogen_or, cogen_not, gen_and, gen_not, gen_not, coeqRel_or_eq_not_and_not, coeqRel_not]

/-- Valuation semantics of `gen(φ₁ ∧ φ₂)` decomposes as `‖gen(φ₁)‖ ∩ ‖gen(φ₂)‖ ∩ ‖φ₁ ≈_∧ φ₂‖`. -/
theorem eval_gen_and (st : DBStructure R δ M) (sch : DBScheme R δ X) (φ₁ φ₂ : Formula R δ X) :
    eval st ((and φ₁ φ₂).gen sch) =
      eval st (φ₁.gen sch) ∩ eval st (φ₂.gen sch) ∩ eval st (eqWedge sch φ₁ φ₂) := by
  rw [gen_and, eval_attachEquivPairs, eval_and, fv_and, eqWedge_def]

/-- Valuation semantics of `cogen(φ₁ ∨ φ₂)` decomposes via `coeqOrWedge`. -/
theorem eval_cogen_or (st : DBStructure R δ M) (sch : DBScheme R δ X) (φ₁ φ₂ : Formula R δ X) :
    eval st ((or φ₁ φ₂).cogen sch) =
      eval st (φ₁.cogen sch) ∩ eval st (φ₂.cogen sch) ∩ eval st (coeqOrWedge sch φ₁ φ₂) := by
  rw [cogen_or, eval_attachEquivPairs, eval_and, fv_and, coeqOrWedge_def]

/-- Any valuation set satisfying all `eq(φ₁ ∧ φ₂)` diagonal constraints lies in `‖φ₁ ≈_∧ φ₂‖`. -/
theorem eval_subset_eqWedge_of_diag (st : DBStructure R δ M) (sch : DBScheme R δ X)
    {φ₁ φ₂ : Formula R δ X} {W : Set (Valuation X M)}
    (hdiag : ∀ x y, (and φ₁ φ₂).eqRel x y → W ⊆ diagSet x y) :
    W ⊆ eval st (eqWedge sch φ₁ φ₂) :=
  subset_eval_equivPairsFormula_of_diag st _ hdiag

/-- Conversely, every `eq(φ₁ ∧ φ₂)`-related pair `(x, y)` with `x ∈ FV(gen(φ₁)) ∪ FV(gen(φ₂))`
enforces `‖φ₁ ≈_∧ φ₂‖ ⊆ D_{xy}`. -/
theorem eval_eqWedge_subset_diagSet (st : DBStructure R δ M) (sch : DBScheme R δ X)
    {φ₁ φ₂ : Formula R δ X} {x y : X}
    (hx : x ∈ (φ₁.gen sch).fv ∪ (φ₂.gen sch).fv) (hxy : (and φ₁ φ₂).eqRel x y) :
    eval st (eqWedge sch φ₁ φ₂) ⊆ diagSet x y :=
  eval_equivPairsFormula_subset_diagSet st (equivalence_eqRel (and φ₁ φ₂)) hx hxy

/-- Any valuation set satisfying all `coeq(φ₁ ∨ φ₂)` diagonal constraints lies in
`‖coeqOrWedge sch φ₁ φ₂‖`. -/
theorem eval_subset_coeqOrWedge_of_diag (st : DBStructure R δ M) (sch : DBScheme R δ X)
    {φ₁ φ₂ : Formula R δ X} {W : Set (Valuation X M)}
    (hdiag : ∀ x y, (or φ₁ φ₂).coeqRel x y → W ⊆ diagSet x y) :
    W ⊆ eval st (coeqOrWedge sch φ₁ φ₂) :=
  subset_eval_equivPairsFormula_of_diag st _ hdiag

private theorem isNormalized_gen_and_cogen (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) (φ : Formula R δ X) :
    (φ.gen sch).IsNormalized sch ∧ (φ.cogen sch).IsNormalized sch := by
  induction φ with
  | verum => exact ⟨.verum, .verum⟩
  | rel r args => exact ⟨sch.isNormalized_renameAtom args (hvars r), .verum⟩
  | eq _ _ => exact ⟨.verum, .verum⟩
  | not _ ih => exact ⟨ih.2, ih.1⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    exact ⟨isNormalized_attachEquivPairs _ (.and ih₁.1 ih₂.1), isNormalized_orStar ih₁.2 ih₂.2⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    exact ⟨isNormalized_orStar ih₁.1 ih₂.1, isNormalized_attachEquivPairs _ (.and ih₁.2 ih₂.2)⟩
  | exists_ x _ ih => exact ⟨.exists_ x ih.1, .exists_ x ih.2⟩

/-- Under the standing fresh-variable bound `3 * δ r ≤ |X|`, `gen(φ)` is normalized. -/
theorem isNormalized_gen (sch : DBScheme R δ X) (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X)
    (φ : Formula R δ X) : (φ.gen sch).IsNormalized sch :=
  (isNormalized_gen_and_cogen sch hvars φ).1

/-- Under the standing fresh-variable bound `3 * δ r ≤ |X|`, `cogen(φ)` is normalized. -/
theorem isNormalized_cogen (sch : DBScheme R δ X) (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X)
    (φ : Formula R δ X) : (φ.cogen sch).IsNormalized sch :=
  (isNormalized_gen_and_cogen sch hvars φ).2

private theorem fv_gen_and_cogen (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) (φ : Formula R δ X) :
    (φ.gen sch).fv = φ.gen₀ ∧ (φ.cogen sch).fv = φ.cogen₀ := by
  induction φ with
  | verum => simp
  | rel r args => simp [sch.fv_renameAtom args (hvars r)]
  | eq _ _ => simp
  | not _ ih => simp [ih.1, ih.2]
  | and φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · rw [gen_and, fv_attachEquivPairs (and φ₁ φ₂).eqRel_refl, fv_and, ih₁.1, ih₂.1, gen₀_and]
    · rw [cogen_and, fv_orStar, ih₁.2, ih₂.2, cogen₀_and]
  | or φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · rw [gen_or, fv_orStar, ih₁.1, ih₂.1, gen₀_or]
    · rw [cogen_or, fv_attachEquivPairs (or φ₁ φ₂).coeqRel_refl, fv_and, ih₁.2, ih₂.2, cogen₀_or]
  | exists_ x _ ih =>
    exact ⟨by simp [ih.1], by simp [ih.2]⟩

/-- Free variables of `gen(φ)` equal the active-domain generator variable set `gen₀(φ)`. -/
theorem fv_gen (sch : DBScheme R δ X) (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X)
    (φ : Formula R δ X) : (φ.gen sch).fv = φ.gen₀ :=
  (fv_gen_and_cogen sch hvars φ).1

/-- Free variables of `cogen(φ)` equal the active-domain cogenerator variable set `cogen₀(φ)`. -/
theorem fv_cogen (sch : DBScheme R δ X) (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X)
    (φ : Formula R δ X) : (φ.cogen sch).fv = φ.cogen₀ :=
  (fv_gen_and_cogen sch hvars φ).2

/-! ### Triviality on positive/negative formulas and valuation bounds -/

private theorem eval_cogen_pos_and_gen_neg (st : DBStructure R δ M) (sch : DBScheme R δ X)
    (φ : Formula R δ X) :
    (φ.IsPositive → eval st (φ.cogen sch) = Set.univ) ∧
    (φ.IsNegative → eval st (φ.gen sch) = Set.univ) := by
  induction φ with
  | verum => exact ⟨fun _ ↦ by simp, fun h ↦ by simp at h⟩
  | rel _ _ => exact ⟨fun _ ↦ by simp, fun h ↦ by simp at h⟩
  | eq _ _ => exact ⟨fun _ ↦ by simp, fun h ↦ by simp at h⟩
  | not φ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ by simpa using ih.1 (isNegative_not_iff.mp h)⟩
    simpa using ih.2 (isNegative_iff_not_isPositive.mpr (isPositive_not_iff.mp h))
  | and φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases isPositive_and_iff.mp h with h₁ | h₂
      · simp [ih₁.1 h₁]
      · simp [ih₂.1 h₂]
    · obtain ⟨h₁, h₂⟩ := isNegative_and_iff.mp h
      rw [eval_gen_and, ih₁.2 h₁, ih₂.2 h₂, eqWedge_def, eqRel_eq_of_isNegative h,
        equivPairsFormula_eq_verum, eval_verum, Set.univ_inter, Set.univ_inter]
  | or φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨h₁, h₂⟩ := isPositive_or_iff.mp h
      rw [eval_cogen_or, ih₁.1 h₁, ih₂.1 h₂, coeqOrWedge_def, coeqRel_eq_of_isPositive h,
        equivPairsFormula_eq_verum, eval_verum, Set.univ_inter, Set.univ_inter]
    · rcases isNegative_or_iff.mp h with h₁ | h₂
      · simp [ih₁.2 h₁]
      · simp [ih₂.2 h₂]
  | exists_ x _ ih =>
    exact ⟨fun h ↦ by simp [ih.1 (isPositive_exists_iff.mp h)],
      fun h ↦ by simp [ih.2 (isNegative_exists_iff.mp h)]⟩

/-- If `φ` is syntactically positive, its cogenerator `cogen(φ)` evaluates to `Set.univ`. -/
theorem eval_cogen_of_isPositive (st : DBStructure R δ M) {sch : DBScheme R δ X}
    {φ : Formula R δ X} (h : φ.IsPositive) :
    eval st (φ.cogen sch) = Set.univ :=
  (eval_cogen_pos_and_gen_neg st sch φ).1 h

/-- If `φ` is syntactically negative, its generator `gen(φ)` evaluates to `Set.univ`. -/
theorem eval_gen_of_isNegative (st : DBStructure R δ M) {sch : DBScheme R δ X}
    {φ : Formula R δ X} (h : φ.IsNegative) :
    eval st (φ.gen sch) = Set.univ :=
  (eval_cogen_pos_and_gen_neg st sch φ).2 h

private theorem eval_subset_gen_and_compl_subset_cogen (st : DBStructure R δ M)
    (sch : DBScheme R δ X) (φ : Formula R δ X) :
    eval st φ ⊆ eval st (φ.gen sch) ∧ (eval st φ)ᶜ ⊆ eval st (φ.cogen sch) := by
  induction φ with
  | verum => simp
  | rel r args =>
    exact ⟨by simpa using (sch.eval_renameAtom st r args).symm.le, by simp⟩
  | eq _ _ => simp
  | not φ ih =>
    simp only [eval_not, compl_compl, gen_not, cogen_not]
    exact ⟨ih.2, ih.1⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · rw [eval_gen_and]
      refine Set.subset_inter ?_ (eval_subset_eqWedge_of_diag st sch fun _ _ hxy ↦
        eval_subset_diagSet_of_eqRel hxy)
      rw [eval_and]
      exact Set.inter_subset_inter ih₁.1 ih₂.1
    · rw [eval_and, Set.compl_inter, cogen_and]
      exact (Set.union_subset_union ih₁.2 ih₂.2).trans (union_eval_subset_orStar st _ _)
  | or φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · rw [eval_or, gen_or]
      exact (Set.union_subset_union ih₁.1 ih₂.1).trans (union_eval_subset_orStar st _ _)
    · rw [eval_cogen_or]
      refine Set.subset_inter ?_ (eval_subset_coeqOrWedge_of_diag st sch fun _ _ hxy ↦
        compl_eval_subset_diagSet_of_coeqRel hxy)
      rw [eval_or, Set.compl_union]
      exact Set.inter_subset_inter ih₁.2 ih₂.2
  | exists_ x φ₁ ih =>
    refine ⟨?_, ?_⟩
    · rw [eval_exists_, gen_exists_, eval_exists_]
      exact cylOp_mono x ih.1
    · rw [eval_exists_, cogen_exists_, eval_exists_]
      exact (compl_cylOp_subset_cylOp_compl x (eval st φ₁)).trans (cylOp_mono x ih.2)

/-- Every valuation satisfying `φ` satisfies its generator `gen(φ)`. -/
theorem eval_subset_eval_gen (st : DBStructure R δ M) (sch : DBScheme R δ X)
    (φ : Formula R δ X) :
    eval st φ ⊆ eval st (φ.gen sch) :=
  (eval_subset_gen_and_compl_subset_cogen st sch φ).1

/-- Every valuation refuting `φ` satisfies its cogenerator `cogen(φ)`. -/
theorem compl_eval_subset_eval_cogen (st : DBStructure R δ M) (sch : DBScheme R δ X)
    (φ : Formula R δ X) :
    (eval st φ)ᶜ ⊆ eval st (φ.cogen sch) :=
  (eval_subset_gen_and_compl_subset_cogen st sch φ).2

end GenCogen

/-! ### Top-level negation test, formula complement `φ̄`, and free-variable alignment -/

section ComplementAndAlign

variable {R : Type*} {δ : R → ℕ} {X M : Type*}

/-- Boolean test detecting whether `φ` has top-level connective `¬`. -/
def isNegated : Formula R δ X → Bool
  | .not _ => true
  | _ => false

@[simp] theorem isNegated_verum : (verum : Formula R δ X).isNegated = false := by rfl
@[simp] theorem isNegated_rel (r : R) (args : Fin (δ r) → X) :
    (rel r args).isNegated = false := by rfl
@[simp] theorem isNegated_eq (x₁ x₂ : X) :
    (eq (R := R) (δ := δ) x₁ x₂).isNegated = false := by rfl
@[simp] theorem isNegated_not (φ : Formula R δ X) : (not φ).isNegated = true := by rfl
@[simp] theorem isNegated_and (φ ψ : Formula R δ X) : (and φ ψ).isNegated = false := by rfl
@[simp] theorem isNegated_or (φ ψ : Formula R δ X) : (or φ ψ).isNegated = false := by rfl
@[simp] theorem isNegated_exists_ (x : X) (φ : Formula R δ X) :
    (exists_ x φ).isNegated = false := by rfl

/-- Derived disjunction `φ ∨* ψ` is never top-level negated. -/
@[simp] theorem isNegated_orStar [LinearOrder X] (φ ψ : Formula R δ X) :
    (φ.orStar ψ).isNegated = false := by rfl

/-- Block existential quantification `(∃S)φ` is not top-level negated whenever `φ` is not. -/
theorem isNegated_existsSet_of_not_isNegated [LinearOrder X] (S : Finset X) {φ : Formula R δ X}
    (h : φ.isNegated = false) : (existsSet S φ).isNegated = false := by
  rw [existsSet_def]
  cases S.sort (· ≤ ·) with
  | nil => exact h
  | cons _ _ => rfl

/-- No normalized formula has top-level connective `¬`. -/
theorem IsNormalized.isNegated_eq_false [DecidableEq X] {sch : DBScheme R δ X}
    {φ : Formula R δ X} (h : φ.IsNormalized sch) : φ.isNegated = false := by
  cases h <;> rfl

/-- Formula complement `φ̄`, stripping a leading negation when `φ = ¬φ₁` and prepending `¬`
otherwise. -/
def complement : Formula R δ X → Formula R δ X
  | .not φ₁ => φ₁
  | φ => .not φ

@[simp] theorem complement_verum : (verum : Formula R δ X).complement = .not .verum := by rfl
@[simp] theorem complement_rel (r : R) (args : Fin (δ r) → X) :
    (rel r args).complement = .not (.rel r args) := by rfl
@[simp] theorem complement_eq (x₁ x₂ : X) :
    (eq (R := R) (δ := δ) x₁ x₂).complement = .not (.eq x₁ x₂) := by rfl
@[simp] theorem complement_not (φ : Formula R δ X) : (not φ).complement = φ := by rfl
@[simp] theorem complement_and (φ ψ : Formula R δ X) :
    (and φ ψ).complement = .not (.and φ ψ) := by rfl
@[simp] theorem complement_or (φ ψ : Formula R δ X) :
    (or φ ψ).complement = .not (.or φ ψ) := by rfl
@[simp] theorem complement_exists_ (x : X) (φ : Formula R δ X) :
    (exists_ x φ).complement = .not (.exists_ x φ) := by rfl

/-- If `φ` is not negated, its complement is `.not φ`. -/
theorem complement_eq_not_of_not_isNegated {φ : Formula R δ X} (h : φ.isNegated = false) :
    φ.complement = .not φ := by
  cases φ <;> simp_all

/-- Complementing a non-negated formula yields a negated formula. -/
theorem isNegated_complement_of_not_isNegated {φ : Formula R δ X} (h : φ.isNegated = false) :
    φ.complement.isNegated = true := by
  rw [complement_eq_not_of_not_isNegated h, isNegated_not]

/-- Double complement is the identity on non-negated formulas. -/
@[simp] theorem complement_complement_of_not_isNegated {φ : Formula R δ X}
    (h : φ.isNegated = false) : φ.complement.complement = φ := by
  rw [complement_eq_not_of_not_isNegated h, complement_not]

/-- Re-negating the complement of a negated formula recovers the original formula. -/
theorem not_complement_of_isNegated {φ : Formula R δ X} (h : φ.isNegated = true) :
    .not φ.complement = φ := by
  cases φ <;> simp_all

/-- If `φ` has no double leading negation (`φ.complement.isNegated = !φ.isNegated`), then
`φ.complement` also satisfies `φ.complement.complement.isNegated = !φ.complement.isNegated`. -/
theorem isNegated_complement_complement_of_eq {φ : Formula R δ X}
    (h : φ.complement.isNegated = !φ.isNegated) :
    φ.complement.complement.isNegated = !φ.complement.isNegated := by
  cases φ with
  | not β =>
    simp only [complement_not, isNegated_not, Bool.not_true] at h ⊢
    rw [isNegated_complement_of_not_isNegated h, h]
    rfl
  | _ => rfl

/-- Valuation semantics of `φ.complement` is `(‖φ‖_M)ᶜ`. -/
@[simp] theorem eval_complement (st : DBStructure R δ M) (φ : Formula R δ X) :
    eval st φ.complement = (eval st φ)ᶜ := by
  cases φ <;> simp

/-- Free variables of `φ.complement` equal `FV(φ)`. -/
@[simp] theorem fv_complement [DecidableEq X] (φ : Formula R δ X) :
    φ.complement.fv = φ.fv := by
  cases φ <;> simp

/-- Syntactic variable equality of `φ.complement` equals `coeq(φ)`. -/
@[simp] theorem eqRel_complement (φ : Formula R δ X) :
    φ.complement.eqRel = φ.coeqRel := by
  cases φ <;> simp

/-- Syntactic variable coequality of `φ.complement` equals `eq(φ)`. -/
@[simp] theorem coeqRel_complement (φ : Formula R δ X) :
    φ.complement.coeqRel = φ.eqRel := by
  cases φ <;> simp

/-- Syntactic polarity `isPosBool` of `φ.complement` negates `φ.isPosBool`. -/
@[simp] theorem isPosBool_complement (φ : Formula R δ X) :
    φ.complement.isPosBool = !φ.isPosBool := by
  cases φ <;> simp

/-- `φ.complement` is positive if and only if `φ` is negative. -/
@[simp] theorem isPositive_complement_iff {φ : Formula R δ X} :
    φ.complement.IsPositive ↔ φ.IsNegative := by
  rw [isPositive_iff_isPosBool, isNegative_iff_isPosBool, isPosBool_complement]
  cases φ.isPosBool <;> simp

/-- `φ.complement` is negative if and only if `φ` is positive. -/
theorem isNegative_complement_iff {φ : Formula R δ X} :
    φ.complement.IsNegative ↔ φ.IsPositive := by
  rw [isNegative_iff_isPosBool, isPositive_iff_isPosBool, isPosBool_complement]
  cases φ.isPosBool <;> simp

/-- Free-variable alignment `align(φ, ψ)`: returns `φ` if `FV(φ) = FV(ψ)` and `φ ∧ (∃ FV(φ))ψ`
otherwise. -/
def align [LinearOrder X] (φ ψ : Formula R δ X) : Formula R δ X :=
  if φ.fv = ψ.fv then φ else .and φ (existsSet φ.fv ψ)

/-- Definitional expansion of `Formula.align`. -/
theorem align_def [LinearOrder X] (φ ψ : Formula R δ X) :
    align φ ψ = if φ.fv = ψ.fv then φ else .and φ (existsSet φ.fv ψ) := by rfl

/-- Valuation containment `‖align(φ, ψ)‖_M ⊆ ‖φ‖_M`. -/
theorem eval_align_subset [LinearOrder X] (st : DBStructure R δ M) (φ ψ : Formula R δ X) :
    eval st (align φ ψ) ⊆ eval st φ := by
  rw [align_def]
  split_ifs
  · exact Set.Subset.rfl
  · rw [eval_and]
    exact Set.inter_subset_left

/-- Alignment preserves syntactic variable equalities: `eq(φ) ⊆ eq(align(φ, ψ))`. -/
theorem eqRel_le_align [LinearOrder X] (φ ψ : Formula R δ X) {x y : X} (h : φ.eqRel x y) :
    (align φ ψ).eqRel x y := by
  rw [align_def]
  split_ifs
  · exact h
  · rw [eqRel_and]
    exact Relation.EqvGen.rel x y (Or.inl h)

/-- Whenever `FV(φ) ⊆ FV(ψ)`, `FV(align(φ, ψ)) = FV(ψ)`. -/
theorem fv_align [LinearOrder X] {φ ψ : Formula R δ X} (hsub : φ.fv ⊆ ψ.fv) :
    (align φ ψ).fv = ψ.fv := by
  rw [align_def]
  split_ifs with heq
  · exact heq
  · simp [Finset.union_sdiff_of_subset hsub]

/-- Alignment of normalized formulas `φ` and `ψ` is normalized. -/
theorem isNormalized_align [LinearOrder X] {sch : DBScheme R δ X} {φ ψ : Formula R δ X}
    (hφ : φ.IsNormalized sch) (hψ : ψ.IsNormalized sch) :
    (align φ ψ).IsNormalized sch := by
  rw [align_def]
  split_ifs
  · exact hφ
  · exact .and hφ (hψ.existsSet φ.fv)

/-- Alignment of a positive formula `φ` with any formula `ψ` is positive. -/
theorem isPosBool_align_of_isPositive [LinearOrder X] {φ ψ : Formula R δ X} (hφ : φ.IsPositive) :
    (align φ ψ).IsPositive := by
  rw [align_def]
  split_ifs
  · exact hφ
  · exact isPositive_and_iff.mpr (Or.inl hφ)

/-- Alignment preserves non-negation of `φ`. -/
theorem not_isNegated_align [LinearOrder X] {φ : Formula R δ X} (ψ : Formula R δ X)
    (h : φ.isNegated = false) : (align φ ψ).isNegated = false := by
  rw [align_def]
  split_ifs
  · exact h
  · rfl

/-- If `FV(φ) ⊆ FV(ψ)`, intersecting `‖align(φ, ψ)‖_M` with `‖ψ‖_M` equals `‖φ‖_M ∩ ‖ψ‖_M`. -/
theorem eval_align_inter [LinearOrder X] (st : DBStructure R δ M) {φ ψ : Formula R δ X}
    (hsub : φ.fv ⊆ ψ.fv) :
    eval st (align φ ψ) ∩ eval st ψ = eval st φ ∩ eval st ψ := by
  rcases hsub.eq_or_ssubset with heq | hssub
  · rw [align_def]
    split_ifs
    rfl
  · rw [align_def]
    split_ifs with heq
    · exact (hssub.ne heq).elim
    · rw [eval_and, eval_existsSet, Set.inter_assoc,
        Set.inter_eq_self_of_subset_right (subset_cylOpSet φ.fv (eval st ψ))]

end ComplementAndAlign

end Formula

namespace DBScheme

/-- Under `3 * δ r ≤ |X|`, the canonically renamed atom `sch.renameAtom r ys` is not top-level
negated. -/
theorem isNegated_renameAtom {R : Type*} {δ : R → ℕ} {X : Type*} [Fintype X] [LinearOrder X]
    (sch : DBScheme R δ X) {r : R} (ys : Fin (δ r) → X) (hcard : 3 * δ r ≤ Fintype.card X) :
    (sch.renameAtom r ys).isNegated = false :=
  (sch.isNormalized_renameAtom ys hcard).isNegated_eq_false

end DBScheme

end Papers.arxiv_2603_15099
