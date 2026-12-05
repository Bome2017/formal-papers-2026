module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Scozzari, Gianluca Amato,
   "Experimental evaluation of optimal abstract operators for sharing and linearity analysis",
   arXiv:2606.10056, https://arxiv.org/abs/2606.10056. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10056.Domains
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset

/-!
# The `match_sl` Operator in `ShLin`: Soundness and Optimizations (`arXiv:2606.10056`, Section 3.2)

Formalizes the declarative matching operator `match_sl` on `ShLin` presented in Figure 2
(`def:match`, `main.tex:570-588`) together with the two implementation optimizations
described in Section 3.2 (`main.tex:561-569`) and the concrete backward-unification flow
illustrated in Figure 1 (`fig:plai-flow`, `main.tex:488-559`).

## Main definitions

* `Papers.arxiv_2606_10056.nl`: the non-linearity overlap set
  `nl(X) = { v | ∃ B₁ ≠ B₂ ∈ X, v ∈ B₁ ∩ B₂ }` (`main.tex:578`).
* `Papers.arxiv_2606_10056.s2Prime`, `Papers.arxiv_2606_10056.s2DoublePrime`,
  `Papers.arxiv_2606_10056.sBar`, `Papers.arxiv_2606_10056.sProj`,
  `Papers.arxiv_2606_10056.lProj`, `Papers.arxiv_2606_10056.s0Prime`,
  `Papers.arxiv_2606_10056.s0DoublePrime`, `Papers.arxiv_2606_10056.matchSl`:
  exact Figure 2 definition of `match_sl([S₁, L₁, U₁], [S₂, L₂, U₂])` producing a
  well-formed `ShLinElem V` (`main.tex:574-584`).
* `Papers.arxiv_2606_10056.s2Cand`, `Papers.arxiv_2606_10056.s0DoublePrimePruned`,
  `Papers.arxiv_2606_10056.matchSlPruned`: candidate-restricted computation from
  `main.tex:568`.
* `Papers.arxiv_2606_10056.buildMatchStates`,
  `Papers.arxiv_2606_10056.s0DoublePrimeIncremental`,
  `Papers.arxiv_2606_10056.matchSlIncremental`: incremental pair-building algorithm
  from `main.tex:568` that never enumerates candidate subsets `X`.

## Main results

* `Papers.arxiv_2606_10056.lProj_eq_inf'`: equivalence of `lProj` with the finite
  intersection `⋂ { L₁ ∪ L ∪ (U \ B) | ⟨B, L⟩ ∈ H }` (`main.tex:580`).
* `Papers.arxiv_2606_10056.matchSl_sound`: full soundness of `matchSl` with respect
  to concrete matching of substitutions (`IsConcreteMatch`).
* `Papers.arxiv_2606_10056.s0DoublePrimePruned_eq`,
  `Papers.arxiv_2606_10056.matchSlPruned_eq`: exactness of restricting candidates to
  `{ C ∈ S''₂ | C ∩ U₁ ⊆ B ∩ U₂ }` (`main.tex:568`).
* `Papers.arxiv_2606_10056.nl_insert`, `Papers.arxiv_2606_10056.mem_buildMatchStates_iff`,
  `Papers.arxiv_2606_10056.s0DoublePrimeIncremental_eq`,
  `Papers.arxiv_2606_10056.matchSlIncremental_eq`: exactness of the incremental
  pair-building algorithm for any duplicate-free candidate list (`main.tex:568`).
* `Papers.arxiv_2606_10056.example_fig1_plai_matchSl` and
  `Papers.arxiv_2606_10056.witness_matchSl_sound_nontrivial_nl`: joint non-vacuity
  witnesses for `matchSl_sound`, Figure 1 (`fig:plai-flow`), and nontrivial `nl(X)`
  pruning.
-/

public section

namespace Papers.arxiv_2606_10056

universe u v w

open FirstOrder

section NonLinearOverlap

variable {V : Type w} [DecidableEq V]

/-- The non-linearity overlap set `nl(X)` of a collection `X` of sharing groups
(`main.tex:578`): `{ v | ∃ B₁, B₂ ∈ X, B₁ ≠ B₂ ∧ v ∈ B₁ ∩ B₂ }`. -/
def nl (X : Finset (Finset V)) : Finset V :=
  X.biUnion fun B₁ ↦ (X.erase B₁).biUnion fun B₂ ↦ B₁ ∩ B₂

/-- Membership characterization matching Figure 2 (`main.tex:578`). -/
theorem mem_nl_iff {X : Finset (Finset V)} {v : V} :
    v ∈ nl X ↔ ∃ B₁ ∈ X, ∃ B₂ ∈ X, B₁ ≠ B₂ ∧ v ∈ B₁ ∩ B₂ := by
  simp only [nl, Finset.mem_biUnion, Finset.mem_erase]
  constructor
  · rintro ⟨B₁, hB₁, B₂, ⟨hne, hB₂⟩, hv⟩
    exact ⟨B₁, hB₁, B₂, hB₂, hne.symm, hv⟩
  · rintro ⟨B₁, hB₁, B₂, hB₂, hne, hv⟩
    exact ⟨B₁, hB₁, B₂, ⟨hne.symm, hB₂⟩, hv⟩

@[simp]
theorem nl_empty : nl (∅ : Finset (Finset V)) = ∅ := by
  ext v
  simp [mem_nl_iff]

/-- Monotonicity of `nl` under inclusion of sets of sharing groups. -/
@[gcongr]
theorem nl_mono {X Y : Finset (Finset V)} (h : X ⊆ Y) : nl X ⊆ nl Y := by
  intro v hv
  rcases mem_nl_iff.1 hv with ⟨B₁, hB₁, B₂, hB₂, hne, hv'⟩
  exact mem_nl_iff.2 ⟨B₁, h hB₁, B₂, h hB₂, hne, hv'⟩

/-- Incremental recurrence for `nl`: inserting a fresh sharing group `C ∉ X` adds
precisely the overlap `(⋃ X) ∩ C`. -/
theorem nl_insert {C : Finset V} {X : Finset (Finset V)} (hC : C ∉ X) :
    nl (insert C X) = nl X ∪ (X.biUnion id ∩ C) := by
  ext v
  simp only [mem_nl_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_inter,
    Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨B₁, rfl | hB₁, B₂, rfl | hB₂, hne, hv1, hv2⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨⟨B₂, hB₂, hv2⟩, hv1⟩
    · exact Or.inr ⟨⟨B₁, hB₁, hv1⟩, hv2⟩
    · exact Or.inl ⟨B₁, hB₁, B₂, hB₂, hne, hv1, hv2⟩
  · rintro (⟨B₁, hB₁, B₂, hB₂, hne, hv⟩ | ⟨⟨B, hB, hvB⟩, hvC⟩)
    · exact ⟨B₁, Or.inr hB₁, B₂, Or.inr hB₂, hne, hv⟩
    · refine ⟨C, Or.inl rfl, B, Or.inr hB, fun h ↦ hC (h ▸ hB), hvC, hvB⟩

/-- Incremental disjointness check for the `L₁ ∩ nl(X) = ∅` constraint of Figure 2. -/
theorem inter_nl_insert_eq_empty_iff {L₁ C : Finset V} {X : Finset (Finset V)} (hC : C ∉ X) :
    L₁ ∩ nl (insert C X) = ∅ ↔ L₁ ∩ nl X = ∅ ∧ L₁ ∩ (X.biUnion id ∩ C) = ∅ := by
  rw [nl_insert hC, Finset.inter_union_distrib_left, Finset.union_eq_empty]

end NonLinearOverlap

/-! ### Declarative Definition of `match_sl` (Figure 2, `main.tex:570-588`) -/

section MatchSlDef

variable {V : Type w} [DecidableEq V]

/-- Sharing groups in `S₂` disjoint from `U₁`: `S'₂ = { B ∈ S₂ | B ∩ U₁ = ∅ }`
(`main.tex:579`). -/
def s2Prime (d₁ d₂ : ShLinElem V) : Finset (Finset V) :=
  d₂.groups.filter (fun B ↦ B ∩ d₁.vars = ∅)

/-- Sharing groups in `S₂` intersecting `U₁`: `S''₂ = S₂ \ S'₂` (`main.tex:580`). -/
def s2DoublePrime (d₁ d₂ : ShLinElem V) : Finset (Finset V) :=
  d₂.groups \ s2Prime d₁ d₂

theorem mem_s2Prime_iff {d₁ d₂ : ShLinElem V} {B : Finset V} :
    B ∈ s2Prime d₁ d₂ ↔ B ∈ d₂.groups ∧ B ∩ d₁.vars = ∅ := by
  simp [s2Prime]

theorem mem_s2DoublePrime_iff {d₁ d₂ : ShLinElem V} {B : Finset V} :
    B ∈ s2DoublePrime d₁ d₂ ↔ B ∈ d₂.groups ∧ (B ∩ d₁.vars).Nonempty := by
  simp only [s2DoublePrime, Finset.mem_sdiff, mem_s2Prime_iff, not_and,
    Finset.nonempty_iff_ne_empty]
  tauto

/-- Sharing groups in `S''₂` disjoint from `L₁`: `S̄ = { B ∈ S''₂ | B ∩ L₁ = ∅ }`
(`main.tex:581`). -/
def sBar (d₁ d₂ : ShLinElem V) : Finset (Finset V) :=
  (s2DoublePrime d₁ d₂).filter (fun B ↦ B ∩ d₁.lin = ∅)

theorem mem_sBar_iff {d₁ d₂ : ShLinElem V} {B : Finset V} :
    B ∈ sBar d₁ d₂ ↔ B ∈ s2DoublePrime d₁ d₂ ∧ B ∩ d₁.lin = ∅ := by
  simp [sBar]

/-- First projection `s(H) = { B | ⟨B, L⟩ ∈ H }` (`main.tex:579`). -/
def sProj (H : Finset (Finset V × Finset V)) : Finset (Finset V) :=
  H.image Prod.fst

theorem mem_sProj_iff {H : Finset (Finset V × Finset V)} {B : Finset V} :
    B ∈ sProj H ↔ ∃ L : Finset V, (B, L) ∈ H := by
  simp [sProj]

/-- Linearity projection `l(H) = ⋂ { L₁ ∪ L ∪ (U \ B) | ⟨B, L⟩ ∈ H }` within ambient
scope `U` (`main.tex:580`). -/
def lProj (U L₁ : Finset V) (H : Finset (Finset V × Finset V)) : Finset V :=
  U.filter (fun v ↦ ∀ p ∈ H, v ∈ L₁ ∪ p.2 ∪ (U \ p.1))

theorem mem_lProj_iff {U L₁ : Finset V} {H : Finset (Finset V × Finset V)} {v : V} :
    v ∈ lProj U L₁ H ↔ v ∈ U ∧ ∀ p ∈ H, v ∈ L₁ ∪ p.2 ∪ (U \ p.1) := by
  simp [lProj]

/-- Whenever `H` is nonempty and `L₁` and all `L`-components lie in `U`, `lProj U L₁ H`
coincides with the explicit intersection `H.inf' hne (fun p ↦ L₁ ∪ p.2 ∪ (U \ p.1))`
written in Figure 2 (`main.tex:580`). -/
theorem lProj_eq_inf' {U L₁ : Finset V} {H : Finset (Finset V × Finset V)}
    (hne : H.Nonempty) (hL₁ : L₁ ⊆ U) (hL : ∀ p ∈ H, p.2 ⊆ U) :
    lProj U L₁ H = H.inf' hne (fun p ↦ L₁ ∪ p.2 ∪ (U \ p.1)) := by
  ext v
  rw [mem_lProj_iff, Finset.mem_inf']
  constructor
  · exact fun ⟨_, hall⟩ ↦ hall
  · intro hall
    obtain ⟨p₀, hp₀⟩ := hne
    have hv₀ := hall p₀ hp₀
    have hvU : v ∈ U := by
      rcases Finset.mem_union.1 hv₀ with h1 | h2
      · rcases Finset.mem_union.1 h1 with hL1 | hL2
        · exact hL₁ hL1
        · exact hL p₀ hp₀ hL2
      · exact (Finset.mem_sdiff.1 h2).1
    exact ⟨hvU, hall⟩

/-- First pair component `S'₀ = { ⟨B, L₂⟩ | B ∈ S'₂ }` (`main.tex:581`). -/
def s0Prime (d₁ d₂ : ShLinElem V) : Finset (Finset V × Finset V) :=
  (s2Prime d₁ d₂).image (fun B ↦ (B, d₂.lin))

theorem mem_s0Prime_iff {d₁ d₂ : ShLinElem V} {p : Finset V × Finset V} :
    p ∈ s0Prime d₁ d₂ ↔ ∃ B ∈ s2Prime d₁ d₂, p = (B, d₂.lin) := by
  simp [s0Prime, eq_comm]

/-- Pair produced by a sharing group `B ∈ S₁` and a candidate subset `X ⊆ S''₂`
(`main.tex:582`): `⟨B ∪ ⋃ X, L₂ \ nl(X) \ ⋃(X ∩ S̄)⟩`. -/
def matchPair (d₂ : ShLinElem V) (sBarSet : Finset (Finset V))
    (B : Finset V) (X : Finset (Finset V)) : Finset V × Finset V :=
  (B ∪ X.biUnion id, (d₂.lin \ nl X) \ (X ∩ sBarSet).biUnion id)

@[simp]
theorem matchPair_fst (d₂ : ShLinElem V) (sBarSet : Finset (Finset V))
    (B : Finset V) (X : Finset (Finset V)) :
    (matchPair d₂ sBarSet B X).1 = B ∪ X.biUnion id := by
  rfl

@[simp]
theorem matchPair_snd (d₂ : ShLinElem V) (sBarSet : Finset (Finset V))
    (B : Finset V) (X : Finset (Finset V)) :
    (matchPair d₂ sBarSet B X).2 = (d₂.lin \ nl X) \ (X ∩ sBarSet).biUnion id := by
  rfl

/-- Second pair component `S''₀` (`main.tex:582-583`):
`{ ⟨B ∪ ⋃ X, L₂ \ nl(X) \ ⋃(X ∩ S̄)⟩ | B ∈ S₁, X ⊆ S''₂, B ∩ U₂ = (⋃ X) ∩ U₁, L₁ ∩ nl(X) = ∅ }`. -/
def s0DoublePrime (d₁ d₂ : ShLinElem V) : Finset (Finset V × Finset V) :=
  d₁.groups.biUnion fun B ↦
    ((s2DoublePrime d₁ d₂).powerset.filter (fun X ↦
        B ∩ d₂.vars = X.biUnion id ∩ d₁.vars ∧ d₁.lin ∩ nl X = ∅)).image
      (fun X ↦ matchPair d₂ (sBar d₁ d₂) B X)

theorem mem_s0DoublePrime_iff {d₁ d₂ : ShLinElem V} {p : Finset V × Finset V} :
    p ∈ s0DoublePrime d₁ d₂ ↔
      ∃ B ∈ d₁.groups, ∃ X ⊆ s2DoublePrime d₁ d₂,
        B ∩ d₂.vars = X.biUnion id ∩ d₁.vars ∧
        d₁.lin ∩ nl X = ∅ ∧
        p = matchPair d₂ (sBar d₁ d₂) B X := by
  simp only [s0DoublePrime, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_powerset]
  constructor
  · rintro ⟨B, hB, X, ⟨hX, hEq, hDisj⟩, rfl⟩
    exact ⟨B, hB, X, hX, hEq, hDisj, rfl⟩
  · rintro ⟨B, hB, X, hX, hEq, hDisj, rfl⟩
    exact ⟨B, hB, X, ⟨hX, hEq, hDisj⟩, rfl⟩

/-- The `match_sl` abstract operator on `ShLin` (`def:match`, Figure 2, `main.tex:574-584`),
returning a well-formed element of `ShLin` over scope `U₁ ∪ U₂`. -/
def matchSl (d₁ d₂ : ShLinElem V) : ShLinElem V where
  groups := sProj (s0Prime d₁ d₂ ∪ s0DoublePrime d₁ d₂)
  lin := lProj (d₁.vars ∪ d₂.vars) d₁.lin (s0Prime d₁ d₂ ∪ s0DoublePrime d₁ d₂)
  vars := d₁.vars ∪ d₂.vars
  groups_subset := by
    intro g hg
    rcases mem_sProj_iff.1 hg with ⟨L, hp⟩
    rcases Finset.mem_union.1 hp with hp1 | hp2
    · rcases mem_s0Prime_iff.1 hp1 with ⟨B, hB, hEq⟩
      have hgEq : g = B := congrArg Prod.fst hEq
      subst hgEq
      exact (d₂.groups_subset g (mem_s2Prime_iff.1 hB).1).trans Finset.subset_union_right
    · rcases mem_s0DoublePrime_iff.1 hp2 with ⟨B, hB, X, hX, _, _, hEq⟩
      have hgEq : g = B ∪ X.biUnion id := congrArg Prod.fst hEq
      subst hgEq
      refine Finset.union_subset ((d₁.groups_subset B hB).trans Finset.subset_union_left) ?_
      intro x hx
      rcases Finset.mem_biUnion.1 hx with ⟨C, hCX, hxC⟩
      have hC2 : C ∈ d₂.groups := (mem_s2DoublePrime_iff.1 (hX hCX)).1
      exact Finset.subset_union_right (d₂.groups_subset C hC2 hxC)
  empty_mem := by
    rintro ⟨g, hg⟩
    rcases mem_sProj_iff.1 hg with ⟨L, hp⟩
    rcases Finset.mem_union.1 hp with hp1 | hp2
    · rcases mem_s0Prime_iff.1 hp1 with ⟨B, hB, _⟩
      have hne2 : d₂.groups.Nonempty := ⟨B, (mem_s2Prime_iff.1 hB).1⟩
      have hempty2 : ∅ ∈ s2Prime d₁ d₂ :=
        mem_s2Prime_iff.2 ⟨d₂.empty_mem hne2, Finset.empty_inter _⟩
      exact mem_sProj_iff.2
        ⟨d₂.lin, Finset.mem_union_left _ (mem_s0Prime_iff.2 ⟨∅, hempty2, rfl⟩)⟩
    · rcases mem_s0DoublePrime_iff.1 hp2 with ⟨B, hB, _, _, _, _, _⟩
      have hempty1 : ∅ ∈ d₁.groups := d₁.empty_mem ⟨B, hB⟩
      have hp0 : matchPair d₂ (sBar d₁ d₂) ∅ ∅ ∈ s0DoublePrime d₁ d₂ :=
        mem_s0DoublePrime_iff.2
          ⟨∅, hempty1, ∅, Finset.empty_subset _, by simp, by simp, rfl⟩
      have hpair :
          (∅, (matchPair d₂ (sBar d₁ d₂) ∅ ∅).2) = matchPair d₂ (sBar d₁ d₂) ∅ ∅ :=
        Prod.ext (by simp [matchPair]) rfl
      refine mem_sProj_iff.2 ⟨(matchPair d₂ (sBar d₁ d₂) ∅ ∅).2, Finset.mem_union_right _ ?_⟩
      rw [hpair]
      exact hp0
  lin_subset := Finset.filter_subset _ _
  ground_subset_lin := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    refine mem_lProj_iff.2 ⟨hv.1, fun p hp ↦ ?_⟩
    refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hv.1, ?_⟩)
    intro hvp
    exact hv.2 (mem_varsOf_iff.2 ⟨p.1, mem_sProj_iff.2 ⟨p.2, hp⟩, hvp⟩)

@[simp]
theorem matchSl_vars (d₁ d₂ : ShLinElem V) :
    (matchSl d₁ d₂).vars = d₁.vars ∪ d₂.vars := by
  rfl

@[simp]
theorem matchSl_groups (d₁ d₂ : ShLinElem V) :
    (matchSl d₁ d₂).groups = sProj (s0Prime d₁ d₂ ∪ s0DoublePrime d₁ d₂) := by
  rfl

@[simp]
theorem matchSl_lin (d₁ d₂ : ShLinElem V) :
    (matchSl d₁ d₂).lin =
      lProj (d₁.vars ∪ d₂.vars) d₁.lin (s0Prime d₁ d₂ ∪ s0DoublePrime d₁ d₂) := by
  rfl

end MatchSlDef

/-! ### Soundness of `match_sl` with Respect to Concrete Matching -/

section MatchSlSoundness

variable {L : Language.{u, v}} {V : Type w} [DecidableEq V]

/-- Full soundness of `match_sl` (`def:match`, Figure 2, `main.tex:570-588`): whenever
`d₁ ▷ θ₁`, `d₂ ▷ θ₂`, and `θ` is a concrete matching of `θ₁` and `θ₂` via `δ`
(`IsConcreteMatch d₁.vars d₂.vars θ₁ θ₂ δ θ`), `matchSl d₁ d₂` correctly abstracts `θ`. -/
theorem matchSl_sound {d₁ d₂ : ShLinElem V} {θ₁ θ₂ δ θ : Subst L V}
    (h₁ : shLinApprox d₁ θ₁) (h₂ : shLinApprox d₂ θ₂)
    (hm : IsConcreteMatch d₁.vars d₂.vars θ₁ θ₂ δ θ) :
    shLinApprox (matchSl d₁ d₂) θ := by
  let U : Finset V := d₁.vars ∪ d₂.vars
  let V₁ : Finset V := d₁.vars.biUnion (fun x ↦ (θ₁ x).varFinset)
  let V₂ : Finset V := d₂.vars.biUnion (fun x ↦ (θ₂ x).varFinset)
  let V₁₂ : Finset V := (d₁.vars ∩ d₂.vars).biUnion (fun x ↦ (θ₂ x).varFinset)
  have h1' := shLinApprox_iff.1 h₁
  have h2' := shLinApprox_iff.1 h₂
  -- Helper: for any variable `v`, construct a pair `p ∈ S'₀ ∪ S''₀` with `p.1 = occ θ U v`
  -- such that every variable `y ∈ L₁ ∪ p.2 ∪ (U \ p.1)` satisfies `varCount v (θ y) ≤ 1`.
  have hper_var : ∀ v : V,
      ∃ p ∈ s0Prime d₁ d₂ ∪ s0DoublePrime d₁ d₂,
        p.1 = occ θ U v ∧
        ∀ y ∈ d₁.lin ∪ p.2 ∪ (U \ p.1), varCount v (θ y) ≤ 1 := by
    intro v
    by_cases hv1 : v ∈ V₁
    · -- Case 2: `v` occurs in `θ₁(U₁)`.
      let B : Finset V := occ θ₁ d₁.vars v
      have hB : B ∈ d₁.groups := h1'.1 v
      let W : Finset V := V₁₂.filter (fun w ↦ v ∈ (δ w).varFinset)
      let X : Finset (Finset V) := W.image (fun w ↦ occ θ₂ d₂.vars w)
      -- Step 2.1: Every `C ∈ X` lies in `S''₂`.
      have hX_sub : X ⊆ s2DoublePrime d₁ d₂ := by
        intro C hC
        rcases Finset.mem_image.1 hC with ⟨w, hwW, rfl⟩
        have hw12 : w ∈ V₁₂ := (Finset.mem_filter.1 hwW).1
        rcases Finset.mem_biUnion.1 hw12 with ⟨x, hx12, hwx⟩
        rcases Finset.mem_inter.1 hx12 with ⟨hx1, hx2⟩
        refine mem_s2DoublePrime_iff.2 ⟨h2'.1 w, ⟨x, Finset.mem_inter.2 ⟨?_, hx1⟩⟩⟩
        exact mem_occ_iff.2 ⟨hx2, hwx⟩
      -- Step 2.2: Exact formula for `varCount v (θ x)` on `x ∈ d₂.vars`.
      have hcnt2 : ∀ x ∈ d₂.vars,
          varCount v (θ x) =
            ∑ w ∈ W, varCount w (θ₂ x) * varCount v (δ w) := by
        intro x hx2
        rw [hm.agree_right x hx2, varCount_subst]
        have hsub : ∀ w ∈ (θ₂ x).varFinset, varCount w (θ₂ x) * varCount v (δ w) ≠ 0 →
            w ∈ W := by
          intro w hwx hne
          have hvδ : v ∈ (δ w).varFinset :=
            (varCount_pos_iff_mem_varFinset v (δ w)).1
              (Nat.pos_of_ne_zero (right_ne_zero_of_mul hne))
          refine Finset.mem_filter.2 ⟨?_, hvδ⟩
          by_contra hwNot12
          have hδw : δ w = .var w := hm.dom_delta w hwNot12
          rw [hδw, Language.Term.varFinset, Finset.mem_singleton] at hvδ
          subst hvδ
          have hvV2 : v ∈ V₂ \ V₁₂ :=
            Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨x, hx2, hwx⟩, hwNot12⟩
          exact Finset.disjoint_left.1 hm.apart hv1 hvV2
        have h1sum : ∑ w ∈ (θ₂ x).varFinset, varCount w (θ₂ x) * varCount v (δ w) =
            ∑ w ∈ (θ₂ x).varFinset ∩ W, varCount w (θ₂ x) * varCount v (δ w) := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left fun w hwx hnot ↦ ?_
          by_contra hne
          exact hnot (Finset.mem_inter.2 ⟨hwx, hsub w hwx hne⟩)
        rw [h1sum]
        refine Finset.sum_subset Finset.inter_subset_right fun w hwW hnot ↦ ?_
        have hwnot : w ∉ (θ₂ x).varFinset := fun hmem ↦
          hnot (Finset.mem_inter.2 ⟨hmem, hwW⟩)
        simp [(varCount_eq_zero_iff_not_mem_varFinset w (θ₂ x)).2 hwnot]
      -- Step 2.3: `occ θ d₂.vars v = X.biUnion id`.
      have hocc2 : occ θ d₂.vars v = X.biUnion id := by
        ext x
        simp only [mem_occ_iff, Finset.mem_biUnion, id_eq, X, Finset.mem_image]
        constructor
        · rintro ⟨hx2, hvx⟩
          have hpos : 0 < varCount v (θ x) := (varCount_pos_iff_mem_varFinset v (θ x)).2 hvx
          rw [hcnt2 x hx2, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)] at hpos
          rcases hpos with ⟨w, hwW, hprod⟩
          have hwx : w ∈ (θ₂ x).varFinset :=
            (varCount_pos_iff_mem_varFinset w (θ₂ x)).1
              (Nat.pos_of_ne_zero (left_ne_zero_of_mul (Nat.ne_of_gt hprod)))
          exact ⟨occ θ₂ d₂.vars w, ⟨w, hwW, rfl⟩, mem_occ_iff.2 ⟨hx2, hwx⟩⟩
        · rintro ⟨C, ⟨w, hwW, rfl⟩, hxC⟩
          rcases mem_occ_iff.1 hxC with ⟨hx2, hwx⟩
          refine ⟨hx2, (varCount_pos_iff_mem_varFinset v (θ x)).1 ?_⟩
          rw [hcnt2 x hx2]
          have h1 : 1 ≤ varCount w (θ₂ x) := (varCount_pos_iff_mem_varFinset w (θ₂ x)).2 hwx
          have h2 : 1 ≤ varCount v (δ w) :=
            (varCount_pos_iff_mem_varFinset v (δ w)).2 (Finset.mem_filter.1 hwW).2
          have hterm : 1 ≤ varCount w (θ₂ x) * varCount v (δ w) :=
            Nat.mul_pos h1 h2
          have hle : varCount w (θ₂ x) * varCount v (δ w) ≤
              ∑ w' ∈ W, varCount w' (θ₂ x) * varCount v (δ w') :=
            Finset.single_le_sum (f := fun w' ↦ varCount w' (θ₂ x) * varCount v (δ w'))
              (fun _ _ ↦ Nat.zero_le _) hwW
          omega
      -- Step 2.4: `occ θ U v = B ∪ X.biUnion id` and `B ∩ U₂ = (⋃ X) ∩ U₁`.
      have hocc1 : occ θ d₁.vars v = B := occ_congr hm.agree_left v
      have hoccU : occ θ U v = B ∪ X.biUnion id := by
        rw [occ_union, hocc1, hocc2]
      have hEqInter : B ∩ d₂.vars = X.biUnion id ∩ d₁.vars := by
        ext x
        simp only [Finset.mem_inter, ← hocc1, ← hocc2, mem_occ_iff]
        tauto
      -- Step 2.5: `L₁ ∩ nl(X) = ∅`.
      have hDisjL1 : d₁.lin ∩ nl X = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hxL1 hxnl
        rcases mem_nl_iff.1 hxnl with ⟨C₁, hC₁, C₂, hC₂, hneC, hx12⟩
        rcases Finset.mem_inter.1 hx12 with ⟨hx1, hx2⟩
        rcases Finset.mem_image.1 hC₁ with ⟨w₁, hw₁W, rfl⟩
        rcases Finset.mem_image.1 hC₂ with ⟨w₂, hw₂W, rfl⟩
        have hneW : w₁ ≠ w₂ := fun h ↦ hneC (by rw [h])
        have hxU1 : x ∈ d₁.vars := d₁.lin_subset hxL1
        have hxU2 : x ∈ d₂.vars := (mem_occ_iff.1 hx1).1
        have hw1x : w₁ ∈ (θ₂ x).varFinset := (mem_occ_iff.1 hx1).2
        have hw2x : w₂ ∈ (θ₂ x).varFinset := (mem_occ_iff.1 hx2).2
        have ht1 : 1 ≤ varCount w₁ (θ₂ x) * varCount v (δ w₁) := by
          have a := (varCount_pos_iff_mem_varFinset w₁ (θ₂ x)).2 hw1x
          have b := (varCount_pos_iff_mem_varFinset v (δ w₁)).2 (Finset.mem_filter.1 hw₁W).2
          exact Nat.mul_pos a b
        have ht2 : 1 ≤ varCount w₂ (θ₂ x) * varCount v (δ w₂) := by
          have a := (varCount_pos_iff_mem_varFinset w₂ (θ₂ x)).2 hw2x
          have b := (varCount_pos_iff_mem_varFinset v (δ w₂)).2 (Finset.mem_filter.1 hw₂W).2
          exact Nat.mul_pos a b
        have hpair : ({w₁, w₂} : Finset V) ⊆ W :=
          Finset.insert_subset_iff.2 ⟨hw₁W, Finset.singleton_subset_iff.2 hw₂W⟩
        have hsum := Finset.sum_le_sum_of_subset
          (f := fun w ↦ varCount w (θ₂ x) * varCount v (δ w)) hpair
        rw [Finset.sum_pair hneW, ← hcnt2 x hxU2, hm.agree_left x hxU1] at hsum
        have hlinx := (h1'.2 x hxL1).varCount_le_one v
        omega
      let p := matchPair d₂ (sBar d₁ d₂) B X
      have hp_mem : p ∈ s0DoublePrime d₁ d₂ :=
        mem_s0DoublePrime_iff.2 ⟨B, hB, X, hX_sub, hEqInter, hDisjL1, rfl⟩
      refine ⟨p, Finset.mem_union_right _ hp_mem, ?_, ?_⟩
      · simp [p, matchPair, hoccU]
      · intro y hy
        rcases Finset.mem_union.1 hy with hy12 | hyNot
        · rcases Finset.mem_union.1 hy12 with hyL1 | hyL2
          · rw [hm.agree_left y (d₁.lin_subset hyL1)]
            exact (h1'.2 y hyL1).varCount_le_one v
          · -- `y ∈ (d₂.lin \ nl X) \ (X ∩ sBar).biUnion id`.
            simp only [p, matchPair, Finset.mem_sdiff] at hyL2
            rcases hyL2 with ⟨⟨hyL2', hyNotNl⟩, hyNotBar⟩
            have hyU2 : y ∈ d₂.vars := d₂.lin_subset hyL2'
            rw [hcnt2 y hyU2]
            let Wy := W.filter (fun w ↦ w ∈ (θ₂ y).varFinset)
            have hsumEq :
                ∑ w ∈ W, varCount w (θ₂ y) * varCount v (δ w) =
                  ∑ w ∈ Wy, varCount w (θ₂ y) * varCount v (δ w) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ W) fun w hwW hnot ↦ ?_
              have hwnot : w ∉ (θ₂ y).varFinset := fun hmem ↦
                hnot (Finset.mem_filter.2 ⟨hwW, hmem⟩)
              simp [(varCount_eq_zero_iff_not_mem_varFinset w (θ₂ y)).2 hwnot]
            rw [hsumEq]
            by_cases hWyEmpty : Wy = ∅
            · rw [hWyEmpty, Finset.sum_empty]
              exact Nat.zero_le 1
            · obtain ⟨w₁, hw₁Wy⟩ := Finset.nonempty_iff_ne_empty.2 hWyEmpty
              rcases Finset.mem_filter.1 hw₁Wy with ⟨hw₁W, hw₁y⟩
              let C₁ := occ θ₂ d₂.vars w₁
              have hC₁X : C₁ ∈ X := Finset.mem_image.2 ⟨w₁, hw₁W, rfl⟩
              have hyC₁ : y ∈ C₁ := mem_occ_iff.2 ⟨hyU2, hw₁y⟩
              have hC₁NotBar : C₁ ∉ sBar d₁ d₂ := fun hbar ↦
                hyNotBar (Finset.mem_biUnion.2 ⟨C₁, Finset.mem_inter.2 ⟨hC₁X, hbar⟩, hyC₁⟩)
              have hC₁L1ne : (C₁ ∩ d₁.lin).Nonempty := by
                rw [Finset.nonempty_iff_ne_empty]
                intro hemp
                exact hC₁NotBar (mem_sBar_iff.2 ⟨hX_sub hC₁X, hemp⟩)
              obtain ⟨x₀, hx₀⟩ := hC₁L1ne
              rcases Finset.mem_inter.1 hx₀ with ⟨hx₀C₁, hx₀L1⟩
              have hx₀U1 : x₀ ∈ d₁.vars := d₁.lin_subset hx₀L1
              have hx₀U2 : x₀ ∈ d₂.vars := (mem_occ_iff.1 hx₀C₁).1
              have hw₁x₀ : w₁ ∈ (θ₂ x₀).varFinset := (mem_occ_iff.1 hx₀C₁).2
              -- Prove `Wy = {w₁}`: any `w₂ ∈ Wy` must equal `w₁`.
              have hWy_singleton : Wy = {w₁} := by
                ext w₂
                simp only [Finset.mem_singleton]
                refine ⟨fun hw₂Wy ↦ ?_, fun h ↦ h ▸ hw₁Wy⟩
                by_contra hneW
                rcases Finset.mem_filter.1 hw₂Wy with ⟨hw₂W, hw₂y⟩
                let C₂ := occ θ₂ d₂.vars w₂
                have hC₂X : C₂ ∈ X := Finset.mem_image.2 ⟨w₂, hw₂W, rfl⟩
                have hyC₂ : y ∈ C₂ := mem_occ_iff.2 ⟨hyU2, hw₂y⟩
                have hCeq : C₂ = C₁ := by
                  by_contra hCne
                  exact hyNotNl
                    (mem_nl_iff.2 ⟨C₂, hC₂X, C₁, hC₁X, hCne, Finset.mem_inter.2 ⟨hyC₂, hyC₁⟩⟩)
                have hx₀C₂ : x₀ ∈ C₂ := hCeq.symm ▸ hx₀C₁
                have hw₂x₀ : w₂ ∈ (θ₂ x₀).varFinset := (mem_occ_iff.1 hx₀C₂).2
                have ht1 : 1 ≤ varCount w₁ (θ₂ x₀) * varCount v (δ w₁) :=
                  Nat.mul_pos ((varCount_pos_iff_mem_varFinset w₁ (θ₂ x₀)).2 hw₁x₀)
                    ((varCount_pos_iff_mem_varFinset v (δ w₁)).2 (Finset.mem_filter.1 hw₁W).2)
                have ht2 : 1 ≤ varCount w₂ (θ₂ x₀) * varCount v (δ w₂) :=
                  Nat.mul_pos ((varCount_pos_iff_mem_varFinset w₂ (θ₂ x₀)).2 hw₂x₀)
                    ((varCount_pos_iff_mem_varFinset v (δ w₂)).2 (Finset.mem_filter.1 hw₂W).2)
                have hpair : ({w₁, w₂} : Finset V) ⊆ W :=
                  Finset.insert_subset_iff.2 ⟨hw₁W, Finset.singleton_subset_iff.2 hw₂W⟩
                have hsum := Finset.sum_le_sum_of_subset
                  (f := fun w ↦ varCount w (θ₂ x₀) * varCount v (δ w)) hpair
                rw [Finset.sum_pair (Ne.symm hneW), ← hcnt2 x₀ hx₀U2,
                  hm.agree_left x₀ hx₀U1] at hsum
                have hlinx₀ := (h1'.2 x₀ hx₀L1).varCount_le_one v
                omega
              rw [hWy_singleton, Finset.sum_singleton]
              -- Bound `varCount v (δ w₁) ≤ 1` using `x₀ ∈ C₁ ∩ d₁.lin`, and
              -- `varCount w₁ (θ₂ y) ≤ 1` using `y ∈ d₂.lin`.
              have hδ_le : varCount v (δ w₁) ≤ 1 := by
                have hw1pos : 1 ≤ varCount w₁ (θ₂ x₀) :=
                  (varCount_pos_iff_mem_varFinset w₁ (θ₂ x₀)).2 hw₁x₀
                have hterm : varCount v (δ w₁) ≤ varCount w₁ (θ₂ x₀) * varCount v (δ w₁) :=
                  Nat.le_mul_of_pos_left _ hw1pos
                have hle : varCount w₁ (θ₂ x₀) * varCount v (δ w₁) ≤
                    ∑ w ∈ W, varCount w (θ₂ x₀) * varCount v (δ w) :=
                  Finset.single_le_sum (f := fun w ↦ varCount w (θ₂ x₀) * varCount v (δ w))
                    (fun _ _ ↦ Nat.zero_le _) hw₁W
                rw [← hcnt2 x₀ hx₀U2, hm.agree_left x₀ hx₀U1] at hle
                have hlinx₀ := (h1'.2 x₀ hx₀L1).varCount_le_one v
                omega
              have hy_le : varCount w₁ (θ₂ y) ≤ 1 := (h2'.2 y hyL2').varCount_le_one w₁
              exact Nat.mul_le_mul hy_le hδ_le
        · -- `y ∈ U \ p.1`, so `v ∉ (θ y).varFinset`.
          rcases Finset.mem_sdiff.1 hyNot with ⟨hyU, hyNotP⟩
          have hnotMem : v ∉ (θ y).varFinset := fun hvMem ↦ by
            have hyOcc : y ∈ occ θ U v := mem_occ_iff.2 ⟨hyU, hvMem⟩
            rw [hoccU] at hyOcc
            exact hyNotP hyOcc
          rw [(varCount_eq_zero_iff_not_mem_varFinset v (θ y)).2 hnotMem]
          exact Nat.zero_le 1
    · -- Case 1: `v ∉ V₁`.
      have hv_not_delta : ∀ w ∈ V₁₂, v ∉ (δ w).varFinset := by
        intro w hw12 hvδ
        rcases Finset.mem_biUnion.1 hw12 with ⟨x, hx12, hwx⟩
        rcases Finset.mem_inter.1 hx12 with ⟨hx1, hx2⟩
        have hvθ : v ∈ (θ x).varFinset := by
          rw [hm.agree_right x hx2, varFinset_subst]
          exact Finset.mem_biUnion.2 ⟨w, hwx, hvδ⟩
        rw [hm.agree_left x hx1] at hvθ
        exact hv1 (Finset.mem_biUnion.2 ⟨x, hx1, hvθ⟩)
      have hcnt2_case1 : ∀ x ∈ d₂.vars,
          varCount v (θ x) = if v ∈ V₁₂ then 0 else varCount v (θ₂ x) := by
        intro x hx2
        rw [hm.agree_right x hx2, varCount_subst]
        split_ifs with hv12
        · refine Finset.sum_eq_zero fun w hwx ↦ ?_
          by_cases hw12 : w ∈ V₁₂
          · simp [(varCount_eq_zero_iff_not_mem_varFinset v (δ w)).2 (hv_not_delta w hw12)]
          · have hne : w ≠ v := fun h ↦ hw12 (h ▸ hv12)
            simp [hm.dom_delta w hw12, hne]
        · by_cases hvx : v ∈ (θ₂ x).varFinset
          · rw [Finset.sum_eq_single v]
            · simp [hm.dom_delta v hv12]
            · intro w _ hne
              by_cases hw12 : w ∈ V₁₂
              · simp [(varCount_eq_zero_iff_not_mem_varFinset v (δ w)).2 (hv_not_delta w hw12)]
              · simp [hm.dom_delta w hw12, hne]
            · intro hnot; exact absurd hvx hnot
          · rw [(varCount_eq_zero_iff_not_mem_varFinset v (θ₂ x)).2 hvx]
            refine Finset.sum_eq_zero fun w hwx ↦ ?_
            by_cases hw12 : w ∈ V₁₂
            · simp [(varCount_eq_zero_iff_not_mem_varFinset v (δ w)).2 (hv_not_delta w hw12)]
            · have hne : w ≠ v := fun h ↦ hvx (h ▸ hwx)
              simp [hm.dom_delta w hw12, hne]
      by_cases hv12 : v ∈ V₁₂
      · -- Subcase 1a: `v ∈ V₁₂`, so `occ θ U v = ∅` and `varCount v (θ y) = 0` for all `y ∈ U`.
        have hoccU : occ θ U v = ∅ := by
          ext x
          simp only [mem_occ_iff, U, Finset.mem_union, Finset.notMem_empty, iff_false, not_and]
          rintro (hx1 | hx2) hvx
          · rw [hm.agree_left x hx1] at hvx
            exact hv1 (Finset.mem_biUnion.2 ⟨x, hx1, hvx⟩)
          · have hpos := (varCount_pos_iff_mem_varFinset v (θ x)).2 hvx
            rw [hcnt2_case1 x hx2] at hpos
            simp only [hv12, ↓reduceIte] at hpos
            omega
        have hne2 : d₂.groups.Nonempty := ⟨occ θ₂ d₂.vars v, h2'.1 v⟩
        have hempS2' : ∅ ∈ s2Prime d₁ d₂ :=
          mem_s2Prime_iff.2 ⟨d₂.empty_mem hne2, Finset.empty_inter _⟩
        refine ⟨(∅, d₂.lin),
          Finset.mem_union_left _ (mem_s0Prime_iff.2 ⟨∅, hempS2', rfl⟩),
          hoccU.symm, ?_⟩
        intro y hy
        have hyU : y ∈ U := by
          rcases Finset.mem_union.1 hy with h12 | hdiff
          · rcases Finset.mem_union.1 h12 with hyL1 | hyL2
            · exact Finset.mem_union_left _ (d₁.lin_subset hyL1)
            · exact Finset.mem_union_right _ (d₂.lin_subset hyL2)
          · exact (Finset.mem_sdiff.1 hdiff).1
        have hnot : v ∉ (θ y).varFinset := fun hvMem ↦ by
          have hyOcc : y ∈ occ θ U v := mem_occ_iff.2 ⟨hyU, hvMem⟩
          rw [hoccU] at hyOcc
          exact Finset.notMem_empty y hyOcc
        rw [(varCount_eq_zero_iff_not_mem_varFinset v (θ y)).2 hnot]
        exact Nat.zero_le 1
      · -- Subcase 1b: `v ∉ V₁₂`, so `B = occ θ₂ d₂.vars v ∈ s2Prime` and `occ θ U v = B`.
        let B : Finset V := occ θ₂ d₂.vars v
        have hBprime : B ∈ s2Prime d₁ d₂ := by
          refine mem_s2Prime_iff.2 ⟨h2'.1 v, ?_⟩
          ext x
          simp only [B, Finset.mem_inter, mem_occ_iff, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨hx2, hvx⟩ hx1
          exact hv12 (Finset.mem_biUnion.2 ⟨x, Finset.mem_inter.2 ⟨hx1, hx2⟩, hvx⟩)
        have hoccU : occ θ U v = B := by
          ext x
          simp only [mem_occ_iff, U, Finset.mem_union, B]
          constructor
          · rintro ⟨hx1 | hx2, hvx⟩
            · rw [hm.agree_left x hx1] at hvx
              exact absurd (Finset.mem_biUnion.2 ⟨x, hx1, hvx⟩) hv1
            · refine ⟨hx2, (varCount_pos_iff_mem_varFinset v (θ₂ x)).1 ?_⟩
              have hpos := (varCount_pos_iff_mem_varFinset v (θ x)).2 hvx
              rw [hcnt2_case1 x hx2] at hpos
              simpa [hv12] using hpos
          · rintro ⟨hx2, hvx⟩
            refine ⟨Or.inr hx2, (varCount_pos_iff_mem_varFinset v (θ x)).1 ?_⟩
            rw [hcnt2_case1 x hx2]
            simp only [hv12, ↓reduceIte]
            exact (varCount_pos_iff_mem_varFinset v (θ₂ x)).2 hvx
        refine ⟨(B, d₂.lin),
          Finset.mem_union_left _ (mem_s0Prime_iff.2 ⟨B, hBprime, rfl⟩),
          hoccU.symm, ?_⟩
        intro y hy
        rcases Finset.mem_union.1 hy with h12 | hdiff
        · rcases Finset.mem_union.1 h12 with hyL1 | hyL2
          · have hy1 : y ∈ d₁.vars := d₁.lin_subset hyL1
            rw [hm.agree_left y hy1]
            have hnot : v ∉ (θ₁ y).varFinset := fun hvMem ↦
              hv1 (Finset.mem_biUnion.2 ⟨y, hy1, hvMem⟩)
            rw [(varCount_eq_zero_iff_not_mem_varFinset v (θ₁ y)).2 hnot]
            exact Nat.zero_le 1
          · rw [hcnt2_case1 y (d₂.lin_subset hyL2)]
            simp only [hv12, ↓reduceIte]
            exact (h2'.2 y hyL2).varCount_le_one v
        · rcases Finset.mem_sdiff.1 hdiff with ⟨hyU, hyNotB⟩
          have hnot : v ∉ (θ y).varFinset := fun hvMem ↦ by
            have hyOcc : y ∈ occ θ U v := mem_occ_iff.2 ⟨hyU, hvMem⟩
            rw [hoccU] at hyOcc
            exact hyNotB hyOcc
          rw [(varCount_eq_zero_iff_not_mem_varFinset v (θ y)).2 hnot]
          exact Nat.zero_le 1
  -- Assemble both conjuncts of `shLinApprox (matchSl d₁ d₂) θ`.
  refine shLinApprox_iff.2 ⟨fun v ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hper_var v with ⟨p, hp, hfst, _⟩
    rw [matchSl_groups, matchSl_vars]
    have hpeq : (occ θ (d₁.vars ∪ d₂.vars) v, p.2) = p := Prod.ext hfst.symm rfl
    exact mem_sProj_iff.2 ⟨p.2, hpeq.symm ▸ hp⟩
  · rw [isLinearVar_iff, isLinearTerm_iff]
    intro v
    rcases hper_var v with ⟨p, hp, _, hbound⟩
    rw [matchSl_lin, mem_lProj_iff] at hy
    exact hbound y (hy.2 p hp)

end MatchSlSoundness

/-! ### Section 3.2 Implementation Optimizations (`main.tex:568`) -/

section MatchSlOptimizations

variable {V : Type w} [DecidableEq V]

/-- Necessary condition from Section 3.2 (`main.tex:568`): whenever
`B ∩ U₂ = (⋃ X) ∩ U₁`, every `C ∈ X` satisfies `C ∩ U₁ ⊆ B ∩ U₂`. -/
theorem subset_inter_of_biUnion_inter_eq {B U₁ U₂ : Finset V} {X : Finset (Finset V)}
    (heq : B ∩ U₂ = X.biUnion id ∩ U₁) {C : Finset V} (hC : C ∈ X) :
    C ∩ U₁ ⊆ B ∩ U₂ := by
  rw [heq]
  intro x hx
  rcases Finset.mem_inter.1 hx with ⟨hxC, hxU1⟩
  exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨C, hC, hxC⟩, hxU1⟩

/-- Pruned candidate set `{ C ∈ S''₂ | C ∩ U₁ ⊆ B ∩ U₂ }` for a fixed sharing group
`B ∈ S₁` (`main.tex:568`). -/
def s2Cand (d₁ d₂ : ShLinElem V) (B : Finset V) : Finset (Finset V) :=
  (s2DoublePrime d₁ d₂).filter (fun C ↦ C ∩ d₁.vars ⊆ B ∩ d₂.vars)

/-- Candidate-pruned version of `S''₀` (`main.tex:568`), searching only subsets
`X ⊆ s2Cand d₁ d₂ B` rather than all subsets `X ⊆ S''₂`. -/
def s0DoublePrimePruned (d₁ d₂ : ShLinElem V) : Finset (Finset V × Finset V) :=
  d₁.groups.biUnion fun B ↦
    ((s2Cand d₁ d₂ B).powerset.filter (fun X ↦
        B ∩ d₂.vars = X.biUnion id ∩ d₁.vars ∧ d₁.lin ∩ nl X = ∅)).image
      (fun X ↦ matchPair d₂ (sBar d₁ d₂) B X)

/-- First optimization theorem (`main.tex:568`): restricting the candidate space to
`{ C ∈ S''₂ | C ∩ U₁ ⊆ B ∩ U₂ }` produces the exact same pair set `S''₀`. -/
theorem s0DoublePrimePruned_eq (d₁ d₂ : ShLinElem V) :
    s0DoublePrimePruned d₁ d₂ = s0DoublePrime d₁ d₂ := by
  ext p
  simp only [s0DoublePrimePruned, mem_s0DoublePrime_iff, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨B, hB, X, ⟨hX, hEq, hDisj⟩, rfl⟩
    exact ⟨B, hB, X, hX.trans (Finset.filter_subset _ _), hEq, hDisj, rfl⟩
  · rintro ⟨B, hB, X, hX, hEq, hDisj, rfl⟩
    refine ⟨B, hB, X, ⟨fun C hCX ↦ Finset.mem_filter.2 ⟨hX hCX, ?_⟩, hEq, hDisj⟩, rfl⟩
    exact subset_inter_of_biUnion_inter_eq hEq hCX

/-- Incremental pair-state builder (`main.tex:568`): processes a duplicate-free list of
candidate sharing groups `C`, incrementally maintaining `(⋃ X, L₂ \ nl(X) \ ⋃(X ∩ S̄))`
without ever materializing candidate subsets `X`, and pruning any branch violating
`L₁ ∩ ((⋃ X) ∩ C) = ∅`. -/
def buildMatchStates (L₁ L₂ : Finset V) (sBarSet : Finset (Finset V)) :
    List (Finset V) → Finset (Finset V × Finset V)
  | [] => {(∅, L₂)}
  | C :: rest =>
    let prev := buildMatchStates L₁ L₂ sBarSet rest
    prev ∪ (prev.filter (fun p ↦ L₁ ∩ (p.1 ∩ C) = ∅)).image
      (fun p ↦ (p.1 ∪ C, (p.2 \ (p.1 ∩ C)) \ (if C ∈ sBarSet then C else ∅)))

@[simp]
theorem buildMatchStates_nil (L₁ L₂ : Finset V) (sBarSet : Finset (Finset V)) :
    buildMatchStates L₁ L₂ sBarSet [] = {(∅, L₂)} := by
  rfl

@[simp]
theorem buildMatchStates_cons (L₁ L₂ : Finset V) (sBarSet : Finset (Finset V))
    (C : Finset V) (rest : List (Finset V)) :
    buildMatchStates L₁ L₂ sBarSet (C :: rest) =
      let prev := buildMatchStates L₁ L₂ sBarSet rest
      prev ∪ (prev.filter (fun p ↦ L₁ ∩ (p.1 ∩ C) = ∅)).image
        (fun p ↦ (p.1 ∪ C, (p.2 \ (p.1 ∩ C)) \ (if C ∈ sBarSet then C else ∅))) := by
  rfl

private lemma lin_sdiff_insert_step {L₂ C : Finset V} {X sBarSet : Finset (Finset V)}
    (hC : C ∉ X) :
    (((L₂ \ nl X) \ (X ∩ sBarSet).biUnion id) \ (X.biUnion id ∩ C)) \
        (if C ∈ sBarSet then C else ∅) =
      (L₂ \ nl (insert C X)) \ ((insert C X) ∩ sBarSet).biUnion id := by
  ext x
  rw [nl_insert hC]
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter,
    Finset.mem_insert, id_eq]
  by_cases hCbar : C ∈ sBarSet
  · simp only [hCbar, ↓reduceIte]
    constructor
    · rintro ⟨⟨⟨⟨hxL2, hxNl⟩, hxBar⟩, hxOv⟩, hxC⟩
      refine ⟨⟨hxL2, fun h ↦ h.elim hxNl hxOv⟩, ?_⟩
      rintro ⟨D, ⟨rfl | hDX, hDbar⟩, hxD⟩
      · exact hxC hxD
      · exact hxBar ⟨D, ⟨hDX, hDbar⟩, hxD⟩
    · rintro ⟨⟨hxL2, hxNot⟩, hxBar⟩
      refine ⟨⟨⟨⟨hxL2, fun h ↦ hxNot (Or.inl h)⟩, ?_⟩, fun h ↦ hxNot (Or.inr h)⟩,
        fun hxC ↦ hxBar ⟨C, ⟨Or.inl rfl, hCbar⟩, hxC⟩⟩
      rintro ⟨D, ⟨hDX, hDbar⟩, hxD⟩
      exact hxBar ⟨D, ⟨Or.inr hDX, hDbar⟩, hxD⟩
  · simp only [hCbar, ↓reduceIte, Finset.notMem_empty, not_false_eq_true, and_true]
    constructor
    · rintro ⟨⟨⟨hxL2, hxNl⟩, hxBar⟩, hxOv⟩
      refine ⟨⟨hxL2, fun h ↦ h.elim hxNl hxOv⟩, ?_⟩
      rintro ⟨D, ⟨rfl | hDX, hDbar⟩, hxD⟩
      · exact hCbar hDbar
      · exact hxBar ⟨D, ⟨hDX, hDbar⟩, hxD⟩
    · rintro ⟨⟨hxL2, hxNot⟩, hxBar⟩
      refine ⟨⟨⟨hxL2, fun h ↦ hxNot (Or.inl h)⟩, ?_⟩, fun h ↦ hxNot (Or.inr h)⟩
      rintro ⟨D, ⟨hDX, hDbar⟩, hxD⟩
      exact hxBar ⟨D, ⟨Or.inr hDX, hDbar⟩, hxD⟩

/-- Exact loop invariant of `buildMatchStates`: for any duplicate-free list `cands`,
the states generated are precisely the pairs `(⋃ X, L₂ \ nl(X) \ ⋃(X ∩ S̄))` over all
subsets `X ⊆ cands.toFinset` satisfying `L₁ ∩ nl(X) = ∅`. -/
theorem mem_buildMatchStates_iff (L₁ L₂ : Finset V) (sBarSet : Finset (Finset V))
    {cands : List (Finset V)} (hnd : cands.Nodup) (p : Finset V × Finset V) :
    p ∈ buildMatchStates L₁ L₂ sBarSet cands ↔
      ∃ X ⊆ cands.toFinset,
        L₁ ∩ nl X = ∅ ∧
        p = (X.biUnion id, (L₂ \ nl X) \ (X ∩ sBarSet).biUnion id) := by
  induction cands generalizing p with
  | nil =>
    simp only [buildMatchStates, List.toFinset_nil, Finset.subset_empty, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨∅, rfl, by simp, by simp⟩
    · rintro ⟨X, rfl, _, rfl⟩
      simp
  | cons C rest ih =>
    rcases List.nodup_cons.1 hnd with ⟨hCnot, hndRest⟩
    have hCnotF : C ∉ rest.toFinset := by simpa [List.mem_toFinset] using hCnot
    simp only [buildMatchStates, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      List.toFinset_cons]
    constructor
    · rintro (hp | ⟨q, ⟨hq, hqDisj⟩, rfl⟩)
      · rcases (ih hndRest p).1 hp with ⟨X, hX, hDisj, rfl⟩
        exact ⟨X, hX.trans (Finset.subset_insert C _), hDisj, rfl⟩
      · rcases (ih hndRest q).1 hq with ⟨X, hX, hDisj, rfl⟩
        have hCnotX : C ∉ X := fun hmem ↦ hCnotF (hX hmem)
        refine ⟨insert C X, Finset.insert_subset_insert C hX, ?_, ?_⟩
        · exact (inter_nl_insert_eq_empty_iff hCnotX).2 ⟨hDisj, hqDisj⟩
        · refine Prod.ext ?_ (lin_sdiff_insert_step hCnotX)
          ext x
          simp [Finset.mem_union, Finset.mem_biUnion, or_comm]
    · rintro ⟨X, hX, hDisj, rfl⟩
      by_cases hCX : C ∈ X
      · right
        let X' := X.erase C
        have hCnotX' : C ∉ X' := Finset.notMem_erase C X
        have hXeq : X = insert C X' := (Finset.insert_erase hCX).symm
        have hX'sub : X' ⊆ rest.toFinset := by
          intro D hD
          rcases Finset.mem_erase.1 hD with ⟨hne, hDX⟩
          rcases Finset.mem_insert.1 (hX hDX) with rfl | hrest
          · exact absurd rfl hne
          · exact hrest
        rw [hXeq] at hDisj
        rcases (inter_nl_insert_eq_empty_iff hCnotX').1 hDisj with ⟨hDisj', hOvDisj⟩
        let q := (X'.biUnion id, (L₂ \ nl X') \ (X' ∩ sBarSet).biUnion id)
        refine ⟨q, ⟨(ih hndRest q).2 ⟨X', hX'sub, hDisj', rfl⟩, hOvDisj⟩, ?_⟩
        refine Prod.ext ?_ ?_
        · ext x
          rw [hXeq]
          simp [q, Finset.mem_union, Finset.mem_biUnion, or_comm]
        · rw [hXeq]
          exact lin_sdiff_insert_step hCnotX'
      · left
        have hXsub : X ⊆ rest.toFinset := by
          intro D hD
          rcases Finset.mem_insert.1 (hX hD) with rfl | hrest
          · exact absurd hD hCX
          · exact hrest
        exact (ih hndRest _).2 ⟨X, hXsub, hDisj, rfl⟩

/-- Incremental construction of `S''₀` (`main.tex:568`), parameterized by any
duplicate-free list representation `candsOf B` of `s2Cand d₁ d₂ B`. -/
def s0DoublePrimeIncremental (d₁ d₂ : ShLinElem V)
    (candsOf : Finset V → List (Finset V)) : Finset (Finset V × Finset V) :=
  d₁.groups.biUnion fun B ↦
    ((buildMatchStates d₁.lin d₂.lin (sBar d₁ d₂) (candsOf B)).filter
      (fun p ↦ B ∩ d₂.vars = p.1 ∩ d₁.vars)).image
      (fun p ↦ (B ∪ p.1, p.2))

/-- Second optimization theorem (`main.tex:568`): incremental pair construction produces
the exact same pair set `S''₀` as the declarative specification of Figure 2. -/
theorem s0DoublePrimeIncremental_eq (d₁ d₂ : ShLinElem V)
    (candsOf : Finset V → List (Finset V))
    (hnd : ∀ B ∈ d₁.groups, (candsOf B).Nodup)
    (hset : ∀ B ∈ d₁.groups, (candsOf B).toFinset = s2Cand d₁ d₂ B) :
    s0DoublePrimeIncremental d₁ d₂ candsOf = s0DoublePrime d₁ d₂ := by
  rw [← s0DoublePrimePruned_eq]
  ext p
  simp only [s0DoublePrimeIncremental, s0DoublePrimePruned, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨B, hB, q, ⟨hq, hEq⟩, rfl⟩
    rcases (mem_buildMatchStates_iff d₁.lin d₂.lin (sBar d₁ d₂) (hnd B hB) q).1 hq with
      ⟨X, hX, hDisj, rfl⟩
    rw [hset B hB] at hX
    exact ⟨B, hB, X, ⟨hX, hEq, hDisj⟩, rfl⟩
  · rintro ⟨B, hB, X, ⟨hX, hEq, hDisj⟩, rfl⟩
    let q := (X.biUnion id, (d₂.lin \ nl X) \ (X ∩ sBar d₁ d₂).biUnion id)
    refine ⟨B, hB, q, ⟨?_, hEq⟩, rfl⟩
    rw [mem_buildMatchStates_iff d₁.lin d₂.lin (sBar d₁ d₂) (hnd B hB)]
    exact ⟨X, (hset B hB).symm ▸ hX, hDisj, rfl⟩

/-- Complete incremental `match_sl` implementation returning the exact `ShLinElem V`
computed by the declarative Figure 2 specification (`main.tex:568, 574-584`). -/
theorem matchSl_incremental_components (d₁ d₂ : ShLinElem V)
    (candsOf : Finset V → List (Finset V))
    (hnd : ∀ B ∈ d₁.groups, (candsOf B).Nodup)
    (hset : ∀ B ∈ d₁.groups, (candsOf B).toFinset = s2Cand d₁ d₂ B) :
    sProj (s0Prime d₁ d₂ ∪ s0DoublePrimeIncremental d₁ d₂ candsOf) = (matchSl d₁ d₂).groups ∧
      lProj (d₁.vars ∪ d₂.vars) d₁.lin (s0Prime d₁ d₂ ∪ s0DoublePrimeIncremental d₁ d₂ candsOf) =
        (matchSl d₁ d₂).lin := by
  rw [s0DoublePrimeIncremental_eq d₁ d₂ candsOf hnd hset]
  exact ⟨rfl, rfl⟩

end MatchSlOptimizations

/-! ### Non-Vacuity Witnesses and Figure 1 (`fig:plai-flow`) Concrete Evaluation -/

section MatchSlWitnesses

/-- Concrete Figure 1 (`fig:plai-flow`, `main.tex:488-559`) backward-unification witness
for `matchSl_sound` and exact evaluation of `matchSl`:
* Variables: `X=0, Y=1, Z=2, A=3, B=4, _0=5, _1=6, _2=7`.
* Intermediate substitution `θ̄ = {X/f(_0), Y/f(_0), Z/_1, A/f(_0), B/f(_0)}` over
  `U₂ = {X, Y, Z, A, B}`, abstracted by `d₂ = [{{X,Y,A,B}, {Z}, ∅}, {X,Y,Z,A,B}, U₂]`.
* Exit substitution `θ' = {A/f(g(_2,_2)), B/f(g(_2,_2))}` over `U₁ = {A, B}`, abstracted
  by `d₁ = [{{A,B}, ∅}, ∅, {A,B}]`.
* Matching substitution `δ = {_0 / g(_2, _2)}` yields
  `θ_out = {X/f(g(_2,_2)), Y/f(g(_2,_2)), Z/_1, A/f(g(_2,_2)), B/f(g(_2,_2))}`.
We prove all hypotheses of `matchSl_sound` hold simultaneously, that `matchSl d₁ d₂`
computes `[{{X,Y,A,B}, {Z}, ∅}, {Z}, U₂]` (propagating non-linearity to `X, Y` via `S̄`
while preserving linearity of `Z`), and that `matchSl d₁ d₂` abstracts `θ_out`. -/
theorem example_fig1_plai_matchSl :
    let U₁ : Finset ℕ := {3, 4}
    let U₂ : Finset ℕ := {0, 1, 2, 3, 4}
    let d₁ : ShLinElem ℕ :=
      ⟨{{3, 4}, ∅}, ∅, U₁, by decide, by decide, by decide,
        fun x hx ↦ by
          rw [Finset.mem_sdiff] at hx
          have hcases : x = 3 ∨ x = 4 := by simpa [U₁] using hx.1
          exfalso
          rcases hcases with rfl | rfl
          · exact hx.2 (mem_varsOf_iff.2 ⟨{3, 4}, by decide, by decide⟩)
          · exact hx.2 (mem_varsOf_iff.2 ⟨{3, 4}, by decide, by decide⟩)⟩
    let d₂ : ShLinElem ℕ :=
      ⟨{{0, 1, 3, 4}, {2}, ∅}, U₂, U₂, by decide, by decide, by decide,
        fun _ hx ↦ (Finset.mem_sdiff.1 hx).1⟩
    let θ₁ : Subst paperLang ℕ := fun n ↦
      match n with
      | 3 => paperApp1 (paperApp2 (.var 7) (.var 7))
      | 4 => paperApp1 (paperApp2 (.var 7) (.var 7))
      | k => .var k
    let θ₂ : Subst paperLang ℕ := fun n ↦
      match n with
      | 0 => paperApp1 (.var 5)
      | 1 => paperApp1 (.var 5)
      | 2 => .var 6
      | 3 => paperApp1 (.var 5)
      | 4 => paperApp1 (.var 5)
      | k => .var k
    let δ : Subst paperLang ℕ := fun n ↦
      if n = 5 then paperApp2 (.var 7) (.var 7) else .var n
    let θout : Subst paperLang ℕ := fun n ↦
      match n with
      | 0 => paperApp1 (paperApp2 (.var 7) (.var 7))
      | 1 => paperApp1 (paperApp2 (.var 7) (.var 7))
      | 2 => .var 6
      | 3 => paperApp1 (paperApp2 (.var 7) (.var 7))
      | 4 => paperApp1 (paperApp2 (.var 7) (.var 7))
      | k => .var k
    shLinApprox d₁ θ₁ ∧
      shLinApprox d₂ θ₂ ∧
      IsConcreteMatch U₁ U₂ θ₁ θ₂ δ θout ∧
      shLinApprox (matchSl d₁ d₂) θout ∧
      (matchSl d₁ d₂).groups = {{0, 1, 3, 4}, {2}, ∅} ∧
      (matchSl d₁ d₂).lin = {2} := by
  intro U₁ U₂ d₁ d₂ θ₁ θ₂ δ θout
  have h1 : shLinApprox d₁ θ₁ := by
    refine shLinApprox_iff.2 ⟨fun v ↦ ?_, fun x hx ↦ absurd hx (Finset.notMem_empty x)⟩
    by_cases hv : v = 7
    · subst hv
      have hocc : occ θ₁ U₁ 7 = {3, 4} := by
        ext k
        simp only [mem_occ_iff, U₁, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.left
        · rintro (rfl | rfl) <;> simp [θ₁, Language.Term.varFinset]
      change occ θ₁ U₁ 7 ∈ d₁.groups
      rw [hocc]; decide
    · have hocc : occ θ₁ U₁ v = ∅ := by
        ext k
        simp only [mem_occ_iff, U₁, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) hk <;> exact hv (by simpa [θ₁, Language.Term.varFinset] using hk)
      change occ θ₁ U₁ v ∈ d₁.groups
      rw [hocc]; decide
  have h2 : shLinApprox d₂ θ₂ := by
    refine shLinApprox_iff.2 ⟨fun v ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hv5 : v = 5
      · subst hv5
        have hocc : occ θ₂ U₂ 5 = {0, 1, 3, 4} := by
          ext k
          simp only [mem_occ_iff, U₂, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl, hk⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · simp [θ₂, Language.Term.varFinset] at hk
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          · rintro (rfl | rfl | rfl | rfl) <;> simp [θ₂, Language.Term.varFinset]
        change occ θ₂ U₂ 5 ∈ d₂.groups
        rw [hocc]; decide
      · by_cases hv6 : v = 6
        · subst hv6
          have hocc : occ θ₂ U₂ 6 = {2} := by
            ext k
            simp only [mem_occ_iff, U₂, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl | rfl, hk⟩
              · simp [θ₂, Language.Term.varFinset] at hk
              · simp [θ₂, Language.Term.varFinset] at hk
              · rfl
              · simp [θ₂, Language.Term.varFinset] at hk
              · simp [θ₂, Language.Term.varFinset] at hk
            · rintro rfl; simp [θ₂, Language.Term.varFinset]
          change occ θ₂ U₂ 6 ∈ d₂.groups
          rw [hocc]; decide
        · have hocc : occ θ₂ U₂ v = ∅ := by
            ext k
            simp only [mem_occ_iff, U₂, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl | rfl | rfl | rfl) hk
            · exact hv5 (by simpa [θ₂, Language.Term.varFinset] using hk)
            · exact hv5 (by simpa [θ₂, Language.Term.varFinset] using hk)
            · exact hv6 (by simpa [θ₂, Language.Term.varFinset] using hk)
            · exact hv5 (by simpa [θ₂, Language.Term.varFinset] using hk)
            · exact hv5 (by simpa [θ₂, Language.Term.varFinset] using hk)
          change occ θ₂ U₂ v ∈ d₂.groups
          rw [hocc]; decide
    · rw [isLinearVar_iff, isLinearTerm_iff]
      have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by simpa [d₂, U₂] using hx
      intro v
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [θ₂, varCount_paperApp1, varCount_var]; split_ifs <;> omega)
  have hm : IsConcreteMatch U₁ U₂ θ₁ θ₂ δ θout := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      have hcases : x = 3 ∨ x = 4 := by simpa [U₁] using hx
      rcases hcases with rfl | rfl <;> rfl
    · intro x hx
      have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by simpa [U₂] using hx
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
        simp [θout, θ₂, δ, Language.Term.subst]
    · intro w hw
      have hne5 : w ≠ 5 := fun h ↦ by
        subst h
        exact hw (Finset.mem_biUnion.2 ⟨3, by decide, by simp [θ₂, Language.Term.varFinset]⟩)
      simp [δ, hne5]
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_biUnion.1 hv1 with ⟨x, hx1, hvx1⟩
      have hv7 : v = 7 := by
        have hcases : x = 3 ∨ x = 4 := by simpa [U₁] using hx1
        rcases hcases with rfl | rfl <;> simpa [θ₁, Language.Term.varFinset] using hvx1
      subst hv7
      rcases Finset.mem_biUnion.1 (Finset.mem_sdiff.1 hv2).1 with ⟨y, hy2, hvy2⟩
      have hcases : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by simpa [U₂] using hy2
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
        simp [θ₂, Language.Term.varFinset] at hvy2
  have hsound : shLinApprox (matchSl d₁ d₂) θout := matchSl_sound h1 h2 hm
  -- Exact computation of `s0Prime` and `s0DoublePrime` on Figure 1.
  have hs2' : s2Prime d₁ d₂ = {{2}, ∅} := by
    ext B
    simp only [mem_s2Prime_iff, d₁, d₂, U₁, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      · exact absurd h (by decide)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> exact ⟨by decide, by decide⟩
  have hs2'' : s2DoublePrime d₁ d₂ = {{0, 1, 3, 4}} := by
    ext B
    simp only [s2DoublePrime, Finset.mem_sdiff, hs2', d₂, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hnot⟩
      · rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
    · rintro rfl
      exact ⟨Or.inl rfl, by decide⟩
  have hsBar : sBar d₁ d₂ = {{0, 1, 3, 4}} := by
    ext B
    simp only [mem_sBar_iff, hs2'', d₁, Finset.mem_singleton, Finset.inter_empty, and_true]
  have hs0' : s0Prime d₁ d₂ = {({2}, U₂), (∅, U₂)} := by
    ext p
    simp only [mem_s0Prime_iff, hs2', d₂, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨B, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨{2}, Or.inl rfl, rfl⟩
      · exact ⟨∅, Or.inr rfl, rfl⟩
  have hpair_single :
      matchPair d₂ (sBar d₁ d₂) {3, 4} {{0, 1, 3, 4}} = ({0, 1, 3, 4}, {2}) := by
    let g0 : Finset ℕ := {0, 1, 3, 4}
    let X0 : Finset (Finset ℕ) := {g0}
    have hnl : nl X0 = ∅ := by
      ext v
      simp [mem_nl_iff, X0]
    have hbi1 : X0.biUnion id = g0 := by
      simp [X0]
    have hbi2 : (X0 ∩ sBar d₁ d₂).biUnion id = g0 := by
      rw [hsBar]
      change (X0 ∩ X0).biUnion id = g0
      rw [Finset.inter_self]
      exact hbi1
    refine Prod.ext ?_ ?_
    · change ({3, 4} : Finset ℕ) ∪ X0.biUnion id = g0
      rw [hbi1]
      decide
    · change (U₂ \ nl X0) \ (X0 ∩ sBar d₁ d₂).biUnion id = {2}
      rw [hnl, Finset.sdiff_empty, hbi2]
      decide
  have hs0'' : s0DoublePrime d₁ d₂ = {({0, 1, 3, 4}, {2}), (∅, U₂)} := by
    ext p
    rw [mem_s0DoublePrime_iff]
    simp only [hs2'', Finset.subset_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨B, hB, X, rfl | rfl, hEq, _, rfl⟩
      · have hBcases : B = {3, 4} ∨ B = ∅ := by simpa [d₁] using hB
        rcases hBcases with rfl | rfl
        · exact absurd hEq (by decide)
        · right
          simp [matchPair, d₂]
      · have hBcases : B = {3, 4} ∨ B = ∅ := by simpa [d₁] using hB
        rcases hBcases with rfl | rfl
        · left
          exact hpair_single
        · exact absurd (by simpa [d₁, d₂, U₁, U₂] using hEq) (by decide)
    · rintro (rfl | rfl)
      · refine ⟨{3, 4}, by decide, {{0, 1, 3, 4}}, Or.inr rfl, ?_, ?_, hpair_single.symm⟩
        · have hbi :
              ({({0, 1, 3, 4} : Finset ℕ)} : Finset (Finset ℕ)).biUnion id = {0, 1, 3, 4} := by
            simp
          rw [hbi]
          decide
        · simp [d₁]
      · refine ⟨∅, by decide, ∅, Or.inl rfl, by simp, by simp, ?_⟩
        simp [matchPair, d₂]
  have hgroups : (matchSl d₁ d₂).groups = {{0, 1, 3, 4}, {2}, ∅} := by
    rw [matchSl_groups, hs0', hs0'']
    ext g
    simp only [mem_sProj_iff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨L, (h | h) | (h | h)⟩
      · have hg := congrArg Prod.fst h; subst hg; exact Or.inr (Or.inl rfl)
      · have hg := congrArg Prod.fst h; subst hg; exact Or.inr (Or.inr rfl)
      · have hg := congrArg Prod.fst h; subst hg; exact Or.inl rfl
      · have hg := congrArg Prod.fst h; subst hg; exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨{2}, Or.inr (Or.inl rfl)⟩
      · exact ⟨U₂, Or.inl (Or.inl rfl)⟩
      · exact ⟨U₂, Or.inl (Or.inr rfl)⟩
  have hlin : (matchSl d₁ d₂).lin = {2} := by
    rw [matchSl_lin, hs0', hs0'']
    have hUeq : d₁.vars ∪ d₂.vars = U₂ := by decide
    rw [hUeq]
    ext v
    rw [mem_lProj_iff]
    simp only [d₁, Finset.empty_union, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hvU, hall⟩
      have hp := hall ({0, 1, 3, 4}, {2}) (Or.inr (Or.inl rfl))
      rcases hp with hv2 | hdiff
      · exact Finset.mem_singleton.1 hv2
      · rcases Finset.mem_sdiff.1 hdiff with ⟨hvU', hvnot⟩
        have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by simpa [U₂] using hvU'
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · exact absurd (by decide) hvnot
        · exact absurd (by decide) hvnot
        · rfl
        · exact absurd (by decide) hvnot
        · exact absurd (by decide) hvnot
    · rintro rfl
      refine ⟨by decide, fun p hp ↦ ?_⟩
      rcases hp with (rfl | rfl) | (rfl | rfl) <;> decide
  exact ⟨h1, h2, hm, hsound, hgroups, hlin⟩

/-- Second witness confirming that `nl(X)` is nontrivial and the `L₁ ∩ nl(X) = ∅`
guard in Figure 2 genuinely excludes overlapping candidate subsets `X`. -/
theorem witness_nl_nontrivial_pruning :
    let X : Finset (Finset ℕ) := {{0, 1}, {0, 2}}
    nl X = {0} ∧ ({0} : Finset ℕ) ∩ nl X ≠ ∅ ∧ ({1} : Finset ℕ) ∩ nl X = ∅ := by
  intro X
  have hnl : nl X = {0} := by
    ext v
    rw [mem_nl_iff]
    simp only [X, Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter]
    constructor
    · rintro ⟨B₁, rfl | rfl, B₂, rfl | rfl, hne, hv1, hv2⟩
      · exact absurd rfl hne
      · have h1 : v = 0 ∨ v = 1 := by simpa using hv1
        have h2 : v = 0 ∨ v = 2 := by simpa using hv2
        omega
      · have h1 : v = 0 ∨ v = 2 := by simpa using hv1
        have h2 : v = 0 ∨ v = 1 := by simpa using hv2
        omega
      · exact absurd rfl hne
    · rintro rfl
      exact ⟨{0, 1}, Or.inl rfl, {0, 2}, Or.inr rfl, by decide, by decide, by decide⟩
  rw [hnl]
  exact ⟨rfl, by decide, by decide⟩

end MatchSlWitnesses

end Papers.arxiv_2606_10056
