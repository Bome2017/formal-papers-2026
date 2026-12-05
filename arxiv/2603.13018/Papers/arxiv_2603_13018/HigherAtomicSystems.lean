module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, "Support is
   Search", arXiv:2603.13018 (v2), https://arxiv.org/abs/2603.13018. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.BaseExtension.Defs

/-!
# Higher-Level Atomic Systems

First-level atomic systems, Piecha–Schroeder-Heister higher-level atomic systems of bounded
finite level, embedding of `BaseExtension.AtomicRule` as level-2 higher-level rules, and the
third-level system example (proved under standard Lean axioms).

## Main declarations

- `Papers.«arxiv-2603.13018».IsFirstLevelRule`,
  `Papers.«arxiv-2603.13018».mkFirstLevelRule`,
  `Papers.«arxiv-2603.13018».FirstLevelDerives`,
  `Papers.«arxiv-2603.13018».firstLevelDerives_iff_atomicDerives`:
  first-level atomic rules and compositional derivability, coinciding with empty-context
  `BaseExtension.AtomicDerives`.
- `Papers.«arxiv-2603.13018».HigherRule`,
  `Papers.«arxiv-2603.13018».HigherRule.ofAtom`,
  `Papers.«arxiv-2603.13018».HigherRule.hasLevelAtMost`,
  `Papers.«arxiv-2603.13018».HigherRule.exists_hasLevelAtMost`,
  `Papers.«arxiv-2603.13018».HigherRule.ofAtomicRule`,
  `Papers.«arxiv-2603.13018».HigherRule.ofAtomicRule_hasLevelAtMost_two`:
  higher-level atomic rules with finite rule-discharge premises, level hierarchy, finite level
  existence, and embedding of `BaseExtension.AtomicRule`.
- `Papers.«arxiv-2603.13018».HasBoundedLevel`,
  `Papers.«arxiv-2603.13018».exists_hasBoundedLevel_of_finite`:
  bounded-level predicate for higher-level atomic systems and finite-set boundedness.
- `Papers.«arxiv-2603.13018».HigherDerives`,
  `Papers.«arxiv-2603.13018».higherDerives_mono`,
  `Papers.«arxiv-2603.13018».higherDerives_ofAtomicRule_iff`,
  `Papers.«arxiv-2603.13018».example_third_level_rule`,
  `Papers.«arxiv-2603.13018».example_third_level_rule_level`:
  derivability in higher-level atomic systems, equivalence with `BaseExtension.AtomicDerives`,
  and the third-level system example witnessing strict levels `3` and `2`.

## Source correspondence

- `support-is-search.tex` (`arXiv:2603.13018v2`, Section 2.1,
  Definition 1 `First-level atomic system`, Definition 2 `Higher-level atomic system`,
  Example 1 `A third-level rule`, `\label{ex:third-level}`).
-/

public section

universe u

namespace Papers.arxiv_2603_13018

open PaperLib

section FirstLevelAtomicSystems

variable {At : Type u}

/-- A `BaseExtension.AtomicRule` is first-level when none of its premises discharge any
hypotheses. -/
def IsFirstLevelRule (r : BaseExtension.AtomicRule At) : Prop :=
  ∀ prem ∈ r.premises, prem.discharged = ∅

theorem isFirstLevelRule_def (r : BaseExtension.AtomicRule At) :
    IsFirstLevelRule r ↔ ∀ prem ∈ r.premises, prem.discharged = ∅ := by
  rw [IsFirstLevelRule]

theorem isFirstLevelRule_iff (r : BaseExtension.AtomicRule At) :
    IsFirstLevelRule r ↔ ∀ prem ∈ r.premises, prem.discharged = ∅ := by
  rw [IsFirstLevelRule]

@[simp]
theorem isFirstLevelRule_ofAtom (a : At) :
    IsFirstLevelRule (BaseExtension.AtomicRule.ofAtom a) := by
  intro prem hp
  cases hp

/-- Construct a first-level `BaseExtension.AtomicRule` from atomic premises `prems` and an
atomic conclusion `concl`, with empty discharged hypothesis sets at every premise. -/
def mkFirstLevelRule (prems : List At) (concl : At) : BaseExtension.AtomicRule At where
  premises := prems.map fun a ↦ ⟨∅, Set.finite_empty, a⟩
  conclusion := concl

theorem mkFirstLevelRule_def (prems : List At) (concl : At) :
    mkFirstLevelRule prems concl =
      ⟨prems.map fun a ↦ ⟨∅, Set.finite_empty, a⟩, concl⟩ := by
  rw [mkFirstLevelRule]

@[simp, grind =]
theorem premises_mkFirstLevelRule (prems : List At) (concl : At) :
    (mkFirstLevelRule prems concl).premises =
      prems.map fun a ↦ ⟨∅, Set.finite_empty, a⟩ := by
  rw [mkFirstLevelRule]

@[simp, grind =]
theorem conclusion_mkFirstLevelRule (prems : List At) (concl : At) :
    (mkFirstLevelRule prems concl).conclusion = concl := by
  rw [mkFirstLevelRule]

@[simp]
theorem mkFirstLevelRule_nil (concl : At) :
    mkFirstLevelRule [] concl = BaseExtension.AtomicRule.ofAtom concl := by
  ext <;> simp

@[simp]
theorem isFirstLevelRule_mkFirstLevelRule (prems : List At) (concl : At) :
    IsFirstLevelRule (mkFirstLevelRule prems concl) := by
  intro prem hp
  rcases List.mem_map.mp hp with ⟨a, _, rfl⟩
  rfl

theorem eq_mkFirstLevelRule_of_isFirstLevelRule {r : BaseExtension.AtomicRule At}
    (hr : IsFirstLevelRule r) :
    r = mkFirstLevelRule
      (r.premises.map BaseExtension.AtomicPremise.conclusion) r.conclusion := by
  rcases r with ⟨prems, concl⟩
  rw [isFirstLevelRule_iff] at hr
  simp only [mkFirstLevelRule_def, BaseExtension.AtomicRule.mk.injEq, List.map_map, and_true]
  symm
  induction prems with
  | nil => rfl
  | cons prem ps ih =>
    simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
    constructor
    · ext <;> simp [hr prem (List.mem_cons_self ..)]
    · exact ih (fun p hp ↦ hr p (List.mem_cons_of_mem _ hp))

/-- Compositional derivability in a first-level atomic system `S`: an atom is derivable when
it is concluded by a rule in `S` whose premise atoms are all derivable in `S`. -/
inductive FirstLevelDerives (S : Set (BaseExtension.AtomicRule At)) : At → Prop where
  /-- Apply a rule `r ∈ S` whose premise conclusions are already derivable in `S`. -/
  | rule {r : BaseExtension.AtomicRule At} :
      r ∈ S →
      (∀ prem ∈ r.premises, FirstLevelDerives S prem.conclusion) →
      FirstLevelDerives S r.conclusion

theorem firstLevelDerives_mono {S S' : Set (BaseExtension.AtomicRule At)} {a : At}
    (hsub : S ⊆ S') (hd : FirstLevelDerives S a) : FirstLevelDerives S' a := by
  induction hd with
  | rule hr _ ih => exact .rule (hsub hr) ih

theorem firstLevelDerives_ofAtom {S : Set (BaseExtension.AtomicRule At)} {a : At}
    (ha : BaseExtension.AtomicRule.ofAtom a ∈ S) : FirstLevelDerives S a :=
  .rule ha (fun _ hp ↦ absurd hp List.not_mem_nil)

theorem firstLevelDerives_mkFirstLevelRule {S : Set (BaseExtension.AtomicRule At)}
    {prems : List At} {concl : At}
    (hr : mkFirstLevelRule prems concl ∈ S)
    (hprems : ∀ a ∈ prems, FirstLevelDerives S a) :
    FirstLevelDerives S concl := by
  refine .rule hr (fun prem hp ↦ ?_)
  rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
  exact hprems a ha

/-- In a system `S` of first-level rules, compositional derivability coincides with empty-context
natural-deduction derivability `BaseExtension.AtomicDerives S ∅ a`. -/
theorem firstLevelDerives_iff_atomicDerives {S : Set (BaseExtension.AtomicRule At)}
    (hS : ∀ r ∈ S, IsFirstLevelRule r) (a : At) :
    FirstLevelDerives S a ↔ BaseExtension.AtomicDerives S ∅ a := by
  constructor
  · intro hd
    induction hd with
    | @rule r hr _ ih =>
      refine BaseExtension.AtomicDerives.rule hr (fun prem hp ↦ ?_)
      have hprem := ih prem hp
      rw [Set.empty_union, hS r hr prem hp]
      exact hprem
  · intro hd
    have hAux : ∀ Γ b, BaseExtension.AtomicDerives S Γ b → Γ = ∅ → FirstLevelDerives S b := by
      intro Γ b hd'
      induction hd' with
      | hyp hp =>
        intro hΓ
        subst hΓ
        exact False.elim hp
      | @rule Γ r hr _ ih =>
        intro hΓ
        subst hΓ
        refine .rule hr (fun prem hp ↦ ih prem hp ?_)
        rw [Set.empty_union, hS r hr prem hp]
    exact hAux ∅ a hd rfl

end FirstLevelAtomicSystems

section HigherLevelAtomicSystems

/-- A higher-level atomic inference rule `(premises, conclusion)` in the sense of Piecha and
Schroeder-Heister: each premise `(Σ, a)` discharges a finite list `Σ` of higher-level rules
while deriving atomic sentence `a`. -/
inductive HigherRule (At : Type u) : Type u where
  | mk (premises : List (List (HigherRule At) × At)) (conclusion : At) : HigherRule At

namespace HigherRule

variable {At : Type u}

/-- The list of discharged-rule premises `(Σ, a)` of a higher-level rule. -/
def premises : HigherRule At → List (List (HigherRule At) × At)
  | .mk prems _ => prems

/-- The atomic conclusion of a higher-level rule. -/
def conclusion : HigherRule At → At
  | .mk _ concl => concl

@[simp, grind =]
theorem premises_mk (prems : List (List (HigherRule At) × At)) (concl : At) :
    (HigherRule.mk prems concl).premises = prems := by
  rw [premises]

@[simp, grind =]
theorem conclusion_mk (prems : List (List (HigherRule At) × At)) (concl : At) :
    (HigherRule.mk prems concl).conclusion = concl := by
  rw [conclusion]

@[simp]
theorem mk_premises_conclusion : ∀ r : HigherRule At, HigherRule.mk r.premises r.conclusion = r
  | .mk _ _ => by simp

@[ext]
theorem ext {r₁ r₂ : HigherRule At} (hp : r₁.premises = r₂.premises)
    (hc : r₁.conclusion = r₂.conclusion) : r₁ = r₂ := by
  cases r₁
  cases r₂
  simp only [premises_mk, conclusion_mk] at hp hc
  cases hp
  cases hc
  rfl

/-- Well-founded structural induction principle on `HigherRule At` via `sizeOf`. -/
theorem recOn_strong {P : HigherRule At → Prop}
    (h : ∀ prems concl, (∀ p ∈ prems, ∀ q ∈ p.1, P q) → P (.mk prems concl))
    (r : HigherRule At) : P r := by
  have hAux : ∀ n (r : HigherRule At), sizeOf r ≤ n → P r := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr
      cases r with
      | mk prems concl =>
        refine h prems concl (fun p hp q hq ↦ ?_)
        have hqp : sizeOf q < sizeOf p.1 := List.sizeOf_lt_of_mem hq
        have hpp : sizeOf p.1 < sizeOf p := by
          cases p
          simp only [Prod.mk.sizeOf_spec]
          omega
        have hps : sizeOf p < sizeOf prems := List.sizeOf_lt_of_mem hp
        have hsr : sizeOf prems < sizeOf (HigherRule.mk prems concl) := by
          simp only [HigherRule.mk.sizeOf_spec]
          omega
        have hlt : sizeOf q < n := by omega
        exact ih (sizeOf q) hlt q le_rfl
  exact hAux (sizeOf r) r le_rfl

/-- A level-0 higher-level atomic rule (atomic axiom with zero premises). -/
def ofAtom (a : At) : HigherRule At :=
  .mk [] a

theorem ofAtom_def (a : At) : ofAtom a = HigherRule.mk [] a := by
  rw [ofAtom]

@[simp, grind =]
theorem premises_ofAtom (a : At) : (ofAtom a).premises = [] := by
  rw [ofAtom_def, premises_mk]

@[simp, grind =]
theorem conclusion_ofAtom (a : At) : (ofAtom a).conclusion = a := by
  rw [ofAtom_def, conclusion_mk]

theorem ofAtom_injective : Function.Injective (ofAtom (At := At)) := by
  intro a b h
  have hc := congrArg conclusion h
  simpa using hc

@[simp]
theorem ofAtom_inj {a b : At} : ofAtom a = ofAtom b ↔ a = b :=
  ofAtom_injective.eq_iff

/-- Predicate `r.hasLevelAtMost n` expressing that higher-level rule `r` has level at most `n`:
level `0` admits only axioms, level `1` admits production rules without discharge, and level
`n + 2` admits rules discharging finite lists of rules of level at most `n`. -/
def hasLevelAtMost : HigherRule At → ℕ → Prop
  | .mk prems _, 0 => prems = []
  | .mk prems _, 1 => ∀ prem ∈ prems, prem.1 = []
  | .mk prems _, n + 2 => ∀ prem ∈ prems, ∀ q ∈ prem.1, q.hasLevelAtMost n

theorem hasLevelAtMost_zero (r : HigherRule At) : r.hasLevelAtMost 0 ↔ r.premises = [] := by
  cases r
  simp [hasLevelAtMost]

theorem hasLevelAtMost_one (r : HigherRule At) :
    r.hasLevelAtMost 1 ↔ ∀ prem ∈ r.premises, prem.1 = [] := by
  cases r
  simp [hasLevelAtMost]

theorem hasLevelAtMost_add_two (r : HigherRule At) (n : ℕ) :
    r.hasLevelAtMost (n + 2) ↔ ∀ prem ∈ r.premises, ∀ q ∈ prem.1, q.hasLevelAtMost n := by
  cases r
  simp [hasLevelAtMost]

@[simp]
theorem ofAtom_hasLevelAtMost (a : At) (n : ℕ) : (ofAtom a).hasLevelAtMost n := by
  rcases n with _ | _ | n <;> simp [ofAtom_def, hasLevelAtMost]

private theorem hasLevelAtMost_succ :
    ∀ k (r : HigherRule At), r.hasLevelAtMost k → r.hasLevelAtMost (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r hr
    cases r with
    | mk prems concl =>
      rcases k with _ | _ | k
      · simp only [hasLevelAtMost] at hr ⊢
        subst hr
        intro _ hp
        cases hp
      · simp only [hasLevelAtMost] at hr ⊢
        intro prem hp q hq
        have hnil := hr prem hp
        rw [hnil] at hq
        cases hq
      · simp only [hasLevelAtMost] at hr ⊢
        intro prem hp q hq
        exact ih k (by omega) q (hr prem hp q hq)

theorem hasLevelAtMost_mono {r : HigherRule At} {m n : ℕ} (hmn : m ≤ n)
    (hm : r.hasLevelAtMost m) : r.hasLevelAtMost n := by
  induction hmn with
  | refl => exact hm
  | step _ ih => exact hasLevelAtMost_succ _ r ih

/-- Every higher-level atomic rule has a finite level bound. -/
theorem exists_hasLevelAtMost (r : HigherRule At) : ∃ n : ℕ, r.hasLevelAtMost n := by
  induction r using HigherRule.recOn_strong with
  | h prems concl ih =>
    have hList : ∀ qs : List (HigherRule At),
        (∀ q ∈ qs, ∃ n : ℕ, q.hasLevelAtMost n) →
        ∃ m : ℕ, ∀ q ∈ qs, q.hasLevelAtMost m := by
      intro qs hqs
      induction qs with
      | nil => exact ⟨0, fun _ hq ↦ absurd hq List.not_mem_nil⟩
      | cons q qs ihqs =>
        obtain ⟨n₁, hn₁⟩ := hqs q (List.mem_cons_self ..)
        obtain ⟨n₂, hn₂⟩ := ihqs fun q' hq' ↦ hqs q' (List.mem_cons_of_mem _ hq')
        refine ⟨max n₁ n₂, fun q' hq' ↦ ?_⟩
        rcases List.mem_cons.mp hq' with rfl | hq'
        · exact hasLevelAtMost_mono (le_max_left n₁ n₂) hn₁
        · exact hasLevelAtMost_mono (le_max_right n₁ n₂) (hn₂ q' hq')
    have hPrems : ∀ ps : List (List (HigherRule At) × At),
        (∀ p ∈ ps, ∀ q ∈ p.1, ∃ n : ℕ, q.hasLevelAtMost n) →
        ∃ m : ℕ, ∀ p ∈ ps, ∀ q ∈ p.1, q.hasLevelAtMost m := by
      intro ps hps
      induction ps with
      | nil => exact ⟨0, fun _ hp ↦ absurd hp List.not_mem_nil⟩
      | cons p ps ihps =>
        obtain ⟨m₁, hm₁⟩ := hList p.1 (hps p (List.mem_cons_self ..))
        obtain ⟨m₂, hm₂⟩ := ihps fun p' hp' ↦ hps p' (List.mem_cons_of_mem _ hp')
        refine ⟨max m₁ m₂, fun p' hp' q hq ↦ ?_⟩
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact hasLevelAtMost_mono (le_max_left m₁ m₂) (hm₁ q hq)
        · exact hasLevelAtMost_mono (le_max_right m₁ m₂) (hm₂ p' hp' q hq)
    obtain ⟨m, hm⟩ := hPrems prems ih
    exact ⟨m + 2, (hasLevelAtMost_add_two (.mk prems concl) m).mpr hm⟩

/-- Embed a `BaseExtension.AtomicRule` into `HigherRule` by representing each finite set of
discharged basic hypotheses as a list of level-0 atomic axioms `HigherRule.ofAtom`. -/
noncomputable def ofAtomicRule (r : BaseExtension.AtomicRule At) : HigherRule At :=
  .mk
    (r.premises.map fun prem ↦
      (prem.discharged_finite.toFinset.toList.map HigherRule.ofAtom, prem.conclusion))
    r.conclusion

theorem ofAtomicRule_def (r : BaseExtension.AtomicRule At) :
    ofAtomicRule r =
      .mk
        (r.premises.map fun prem ↦
          (prem.discharged_finite.toFinset.toList.map HigherRule.ofAtom, prem.conclusion))
        r.conclusion := by
  rw [ofAtomicRule]

@[simp, grind =]
theorem premises_ofAtomicRule (r : BaseExtension.AtomicRule At) :
    (ofAtomicRule r).premises =
      r.premises.map fun prem ↦
        (prem.discharged_finite.toFinset.toList.map HigherRule.ofAtom, prem.conclusion) := by
  rw [ofAtomicRule_def, premises_mk]

@[simp, grind =]
theorem conclusion_ofAtomicRule (r : BaseExtension.AtomicRule At) :
    (ofAtomicRule r).conclusion = r.conclusion := by
  rw [ofAtomicRule_def, conclusion_mk]

@[simp]
theorem ofAtomicRule_ofAtom (a : At) :
    ofAtomicRule (BaseExtension.AtomicRule.ofAtom a) = ofAtom a := by
  ext <;> simp

theorem ofAtomicRule_hasLevelAtMost_one {r : BaseExtension.AtomicRule At}
    (hr : IsFirstLevelRule r) : (ofAtomicRule r).hasLevelAtMost 1 := by
  rw [hasLevelAtMost_one]
  intro prem hp
  simp only [premises_ofAtomicRule, List.mem_map] at hp
  rcases hp with ⟨prem₀, hp₀, rfl⟩
  simp [hr prem₀ hp₀]

/-- Every `BaseExtension.AtomicRule` embeds as a higher-level rule of level at most `2`. -/
theorem ofAtomicRule_hasLevelAtMost_two (r : BaseExtension.AtomicRule At) :
    (ofAtomicRule r).hasLevelAtMost 2 := by
  rw [hasLevelAtMost_add_two]
  intro prem hp q hq
  simp only [premises_ofAtomicRule, List.mem_map] at hp
  rcases hp with ⟨_, _, rfl⟩
  simp only [List.mem_map] at hq
  rcases hq with ⟨x, _, rfl⟩
  exact ofAtom_hasLevelAtMost x 0

end HigherRule

variable {At : Type u}

/-- A higher-level atomic system `S` has bounded finite level when there exists a uniform
bound `n : ℕ` such that every rule in `S` has level at most `n`. -/
def HasBoundedLevel (S : Set (HigherRule At)) : Prop :=
  ∃ n : ℕ, ∀ r ∈ S, r.hasLevelAtMost n

theorem hasBoundedLevel_def (S : Set (HigherRule At)) :
    HasBoundedLevel S ↔ ∃ n : ℕ, ∀ r ∈ S, r.hasLevelAtMost n := by
  rw [HasBoundedLevel]

theorem hasBoundedLevel_iff {S : Set (HigherRule At)} :
    HasBoundedLevel S ↔ ∃ n : ℕ, ∀ r ∈ S, r.hasLevelAtMost n := by
  rw [HasBoundedLevel]

theorem hasBoundedLevel_mono {S S' : Set (HigherRule At)} (hsub : S ⊆ S')
    (h : HasBoundedLevel S') : HasBoundedLevel S := by
  rcases h with ⟨n, hn⟩
  exact ⟨n, fun r hr ↦ hn r (hsub hr)⟩

@[simp]
theorem hasBoundedLevel_empty : HasBoundedLevel (∅ : Set (HigherRule At)) :=
  ⟨0, fun _ hr ↦ False.elim hr⟩

@[simp]
theorem hasBoundedLevel_union {S T : Set (HigherRule At)} :
    HasBoundedLevel (S ∪ T) ↔ HasBoundedLevel S ∧ HasBoundedLevel T := by
  constructor
  · intro h
    exact ⟨hasBoundedLevel_mono Set.subset_union_left h,
      hasBoundedLevel_mono Set.subset_union_right h⟩
  · rintro ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩
    refine ⟨max n₁ n₂, fun r hr ↦ ?_⟩
    rcases hr with hr | hr
    · exact HigherRule.hasLevelAtMost_mono (le_max_left n₁ n₂) (hn₁ r hr)
    · exact HigherRule.hasLevelAtMost_mono (le_max_right n₁ n₂) (hn₂ r hr)

@[simp]
theorem hasBoundedLevel_insert {r : HigherRule At} {S : Set (HigherRule At)} :
    HasBoundedLevel (insert r S) ↔ HasBoundedLevel S := by
  constructor
  · exact hasBoundedLevel_mono (Set.subset_insert r S)
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := r.exists_hasLevelAtMost
    refine ⟨max m n, fun q hq ↦ ?_⟩
    rcases hq with rfl | hq
    · exact HigherRule.hasLevelAtMost_mono (le_max_left m n) hm
    · exact HigherRule.hasLevelAtMost_mono (le_max_right m n) (hn q hq)

@[simp]
theorem hasBoundedLevel_singleton (r : HigherRule At) :
    HasBoundedLevel ({r} : Set (HigherRule At)) := by
  obtain ⟨n, hn⟩ := r.exists_hasLevelAtMost
  exact ⟨n, fun q hq ↦ by rcases hq with rfl; exact hn⟩

/-- Every finite set of higher-level atomic rules has bounded finite level. -/
theorem exists_hasBoundedLevel_of_finite {S : Set (HigherRule At)} (hS : S.Finite) :
    HasBoundedLevel S := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact hasBoundedLevel_empty
  | insert _ _ ih => exact hasBoundedLevel_insert.mpr ih

/-- Every embedded system of `BaseExtension.AtomicRule` has bounded finite level `2`. -/
theorem hasBoundedLevel_ofAtomicRule (S : Set (BaseExtension.AtomicRule At)) :
    HasBoundedLevel (HigherRule.ofAtomicRule '' S) := by
  refine ⟨2, fun r hr ↦ ?_⟩
  rcases hr with ⟨r₀, _, rfl⟩
  exact HigherRule.ofAtomicRule_hasLevelAtMost_two r₀

/-- Derivability `HigherDerives S a` of an atomic sentence `a` in a higher-level atomic
system `S`, allowing each premise `(Σ, b)` to adjoin discharged rules `Σ` to `S`. -/
inductive HigherDerives {At : Type u} : Set (HigherRule At) → At → Prop where
  /-- Apply a rule `r ∈ S` whose premises `(Σ, b)` are derivable under `S ∪ Σ`. -/
  | rule {S : Set (HigherRule At)} {r : HigherRule At} :
      r ∈ S →
      (∀ prem ∈ r.premises, HigherDerives (S ∪ {q | q ∈ prem.1}) prem.2) →
      HigherDerives S r.conclusion

theorem higherDerives_mono {S S' : Set (HigherRule At)} {a : At}
    (hsub : S ⊆ S') (hd : HigherDerives S a) : HigherDerives S' a := by
  induction hd generalizing S' with
  | rule hr _ ih =>
    exact .rule (hsub hr) (fun prem hp ↦ ih prem hp (Set.union_subset_union_left _ hsub))

theorem higherDerives_ofAtom {S : Set (HigherRule At)} {a : At}
    (ha : HigherRule.ofAtom a ∈ S) : HigherDerives S a := by
  simpa using HigherDerives.rule ha (fun _ hp ↦ absurd hp (by simp))

private theorem setOf_mem_map_ofAtom (prem : BaseExtension.AtomicPremise At) :
    {q : HigherRule At |
      q ∈ prem.discharged_finite.toFinset.toList.map HigherRule.ofAtom} =
    HigherRule.ofAtom '' prem.discharged := by
  ext q
  simp only [Set.mem_ofPred_eq, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset,
    Set.mem_image]

private theorem union_ofAtom_discharged_eq (S : Set (BaseExtension.AtomicRule At))
    (Γ : Set At) (prem : BaseExtension.AtomicPremise At) :
    (HigherRule.ofAtomicRule '' S ∪ HigherRule.ofAtom '' Γ) ∪
      {q : HigherRule At |
        q ∈ prem.discharged_finite.toFinset.toList.map HigherRule.ofAtom} =
    HigherRule.ofAtomicRule '' S ∪ HigherRule.ofAtom '' (Γ ∪ prem.discharged) := by
  rw [setOf_mem_map_ofAtom, Set.union_assoc, Set.image_union]

/-- Derivability in an embedded `BaseExtension.AtomicRule` base with adjoined atomic axioms
`Γ` coincides with `BaseExtension.AtomicDerives S Γ a`. -/
theorem higherDerives_ofAtomicRule_iff (S : Set (BaseExtension.AtomicRule At))
    (Γ : Set At) (a : At) :
    HigherDerives (HigherRule.ofAtomicRule '' S ∪ HigherRule.ofAtom '' Γ) a ↔
      BaseExtension.AtomicDerives S Γ a := by
  constructor
  · intro hd
    have hAux : ∀ T b, HigherDerives T b →
        ∀ Γ', T = HigherRule.ofAtomicRule '' S ∪ HigherRule.ofAtom '' Γ' →
        BaseExtension.AtomicDerives S Γ' b := by
      intro T b hd'
      induction hd' with
      | @rule T r hr _ ih =>
        intro Γ' hT
        subst hT
        rcases hr with ⟨r₀, hr₀, rfl⟩ | ⟨a₀, ha₀, rfl⟩
        · refine BaseExtension.AtomicDerives.rule hr₀ (fun prem hp ↦ ?_)
          have hp' : (prem.discharged_finite.toFinset.toList.map HigherRule.ofAtom,
              prem.conclusion) ∈ (HigherRule.ofAtomicRule r₀).premises := by
            rw [HigherRule.premises_ofAtomicRule]
            exact List.mem_map.mpr ⟨prem, hp, rfl⟩
          exact ih _ hp' (Γ' ∪ prem.discharged) (union_ofAtom_discharged_eq S Γ' prem)
        · rw [HigherRule.conclusion_ofAtom]
          exact BaseExtension.AtomicDerives.hyp ha₀
    exact hAux _ a hd Γ rfl
  · intro hd
    induction hd with
    | hyp hp =>
      exact higherDerives_ofAtom (Set.mem_union_right _ ⟨_, hp, rfl⟩)
    | @rule Γ' r hr _ ih =>
      refine .rule (r := HigherRule.ofAtomicRule r) (Set.mem_union_left _ ⟨r, hr, rfl⟩)
        (fun prem' hp' ↦ ?_)
      simp only [HigherRule.premises_ofAtomicRule, List.mem_map] at hp'
      rcases hp' with ⟨prem, hp, rfl⟩
      rw [union_ofAtom_discharged_eq]
      exact ih prem hp

/-- Empty-context specialization of `higherDerives_ofAtomicRule_iff`. -/
theorem higherDerives_ofAtomicRule_iff_empty (S : Set (BaseExtension.AtomicRule At)) (a : At) :
    HigherDerives (HigherRule.ofAtomicRule '' S) a ↔ BaseExtension.AtomicDerives S ∅ a := by
  have h := higherDerives_ofAtomicRule_iff S ∅ a
  simpa using h

/-- In the third-level system `{r₁, r₂}` where `r₁` discharges `a / b` to infer `d` from `c`
and `r₂` discharges `a` to infer `c` from `b`, the atom `d` is derivable. -/
theorem example_third_level_rule (a b c d : At) :
    let r₁ : HigherRule At := .mk [([.mk [([], a)] b], c)] d
    let r₂ : HigherRule At := .mk [([.ofAtom a], b)] c
    HigherDerives {r₁, r₂} d := by
  intro r₁ r₂
  refine .rule (r := r₁) (Set.mem_insert r₁ {r₂}) (fun prem hp ↦ ?_)
  simp only [r₁, HigherRule.premises_mk, List.mem_singleton] at hp
  subst hp
  refine .rule (r := r₂)
    (Set.mem_union_left _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (fun prem' hp' ↦ ?_)
  simp only [r₂, HigherRule.premises_mk, List.mem_singleton] at hp'
  subst hp'
  let q : HigherRule At := .mk [([], a)] b
  refine .rule (r := q)
    (Set.mem_union_left _ (Set.mem_union_right _ (List.mem_singleton.mpr rfl)))
    (fun prem'' hp'' ↦ ?_)
  simp only [q, HigherRule.premises_mk, List.mem_singleton] at hp''
  subst hp''
  exact higherDerives_ofAtom
    (Set.mem_union_left _ (Set.mem_union_right _ (List.mem_singleton.mpr rfl)))

/-- In the third-level system `{r₁, r₂}` (`ex:third-level`), `r₁` has strict level `3`, `r₂`
has strict level `2`, and `{r₁, r₂}` has bounded finite level. -/
theorem example_third_level_rule_level (a b c d : At) :
    let r₁ : HigherRule At := .mk [([.mk [([], a)] b], c)] d
    let r₂ : HigherRule At := .mk [([.ofAtom a], b)] c
    (r₁.hasLevelAtMost 3 ∧ ¬ r₁.hasLevelAtMost 2) ∧
      (r₂.hasLevelAtMost 2 ∧ ¬ r₂.hasLevelAtMost 1) ∧
      HasBoundedLevel ({r₁, r₂} : Set (HigherRule At)) := by
  intro r₁ r₂
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp [r₁, HigherRule.hasLevelAtMost]
  · simp [r₁, HigherRule.hasLevelAtMost]
  · simp [r₂, HigherRule.ofAtom_def, HigherRule.hasLevelAtMost]
  · simp [r₂, HigherRule.ofAtom_def, HigherRule.hasLevelAtMost]
  · simp

end HigherLevelAtomicSystems

end Papers.arxiv_2603_13018
